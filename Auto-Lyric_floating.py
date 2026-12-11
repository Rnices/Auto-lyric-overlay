# -*- coding: utf-8 -*-
from __future__ import annotations

import asyncio
import base64
import bisect
import ctypes
import html as html_lib
import importlib
import importlib.util
import io
import json
import math
import os
import re
import ssl
import subprocess
import sys
import threading
import time
import tkinter as tk
import traceback
import urllib.parse
import urllib.request
from ctypes import wintypes
from datetime import datetime, timezone
from tkinter import colorchooser, filedialog
from tkinter import font as tkfont


def _need(mod, pkg):
    if importlib.util.find_spec(mod) is None:
        kw = {}
        if sys.platform == "win32":
            kw["creationflags"] = 0x08000000
        subprocess.check_call([sys.executable, "-m", "pip", "install", pkg], **kw)
        importlib.invalidate_caches()


_need("numpy", "numpy")
_need("PIL", "pillow")

import numpy as np  # noqa: E402
from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont  # noqa: E402

LANCZOS = getattr(Image, "Resampling", Image).LANCZOS
IS_WIN = sys.platform == "win32"

# ----------------------------------------------------------------------------
#  Konstanta aplikasi
# ----------------------------------------------------------------------------
LYRIC_SOURCES = [
    ("auto", "Auto (Semua)"),
    ("lrclib", "LRCLIB"),
    ("musixmatch", "Musixmatch"),
    ("genius", "Genius"),
    ("apple", "Apple Music"),
    ("kazelyric", "KazeLyric"),
]
STEP_SYNC = 0.25
STEP_SEEK_FAST = 5.0
VK_VOLUME_MUTE, VK_VOLUME_DOWN, VK_VOLUME_UP = 0xAD, 0xAE, 0xAF

APP_DIR = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), "AutoLyrics")
CFG_PATH = os.path.join(APP_DIR, "widget.json")

DEFAULTS = dict(
    bx=None, by=None, rel=None,
    b_size=60, b_color="#7C6CF2", b_icon="bars", b_text="\u266A", b_image="",
    b_opacity=1.0, b_ring=True, b_snap=True,
    p_w=440, p_h=330, p_alpha=0.97, p_pinned=False, p_theme="dark", p_corner="soft",
    p_font=1.0,
)
APPEARANCE_KEYS = ("b_size", "b_color", "b_icon", "b_text", "b_image", "b_opacity", "b_ring",
                   "b_snap", "p_alpha", "p_theme", "p_corner", "p_font")
ACCENTS = ["#7C6CF2", "#4F8CF7", "#2FB8A6", "#F2778C", "#F2A93B", "#8E93A8"]
TEXT_PRESETS = ["\u266A", "\u266B", "\u263E", "\u2605", "\u2665", "\u2726", "\u273F", "\u2601"]

THEMES = {
    "dark": dict(
        bg="#181922", surface="#232431", hover="#2F3040", line="#2D2E3C",
        text="#F6F6FB", sub="#A2A3B7", dim="#8B8CA2", past="#4D4E62",
        rom_cur="#D6CCFF", rom_dim="#9A92C4", rom_past="#45425B",
        tr_cur="#A8F2E8", tr_dim="#74AEA6", tr_past="#37504E",
    ),
    "light": dict(
        bg="#F7F7FB", surface="#EBEBF3", hover="#DEDEEA", line="#DEDEE8",
        text="#16161F", sub="#62637A", dim="#8D8EA4", past="#BFC0CE",
        rom_cur="#5B46E0", rom_dim="#8E84CF", rom_past="#D0CBE8",
        tr_cur="#0A8577", tr_dim="#5AAEA3", tr_past="#C3E2DD",
    ),
}


# ----------------------------------------------------------------------------
#  Warna
# ----------------------------------------------------------------------------
def hex2rgb(c):
    c = c.lstrip("#")
    if len(c) == 3:
        c = "".join(ch * 2 for ch in c)
    return int(c[0:2], 16), int(c[2:4], 16), int(c[4:6], 16)


def rgb2hex(rgb):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(round(v)))) for v in rgb)


def mix(a, b, t):
    ra, rb = hex2rgb(a), hex2rgb(b)
    return rgb2hex([ra[i] + (rb[i] - ra[i]) * t for i in range(3)])


def luma(c):
    r, g, b = hex2rgb(c)
    return (0.2126 * r + 0.7152 * g + 0.0722 * b) / 255.0


def _rel_lum(c):
    def f(v):
        v /= 255.0
        return v / 12.92 if v <= 0.03928 else ((v + 0.055) / 1.055) ** 2.4
    r, g, b = hex2rgb(c)
    return 0.2126 * f(r) + 0.7152 * f(g) + 0.0722 * f(b)


def on_color(c):
    return "#FFFFFF" if 1.05 / (_rel_lum(c) + 0.05) >= 3.0 else "#14141C"


def contrast(a, b):
    la, lb = _rel_lum(a), _rel_lum(b)
    if la < lb:
        la, lb = lb, la
    return (la + 0.05) / (lb + 0.05)


def legible(c, bg, target, toward):
    cc = c
    for t in (0.0, 0.15, 0.3, 0.45, 0.6, 0.8, 1.0):
        cc = mix(c, toward, t)
        if contrast(cc, bg) >= target:
            break
    return cc


def clamp(v, lo, hi):
    return lo if v < lo else hi if v > hi else v


# ----------------------------------------------------------------------------
#  Pengaturan tersimpan
# ----------------------------------------------------------------------------
def _num(v, default, lo, hi, cast=float):
    try:
        x = float(v)
        if x != x:
            return default
        return cast(clamp(x, lo, hi))
    except (TypeError, ValueError, OverflowError):
        return default


def sanitize_cfg(cfg):
    d = DEFAULTS
    cfg["b_size"] = _num(cfg.get("b_size"), d["b_size"], 36, 140, int)
    cfg["b_opacity"] = _num(cfg.get("b_opacity"), d["b_opacity"], 0.2, 1.0)
    cfg["p_w"] = _num(cfg.get("p_w"), d["p_w"], 320, 4000, int)
    cfg["p_h"] = _num(cfg.get("p_h"), d["p_h"], 230, 3000, int)
    cfg["p_alpha"] = _num(cfg.get("p_alpha"), d["p_alpha"], 0.5, 1.0)
    cfg["p_font"] = _num(cfg.get("p_font"), d["p_font"], 0.7, 1.9)
    for k in ("b_ring", "b_snap", "p_pinned"):
        cfg[k] = bool(cfg.get(k, d[k]))
    if cfg.get("p_theme") not in THEMES:
        cfg["p_theme"] = d["p_theme"]
    if cfg.get("p_corner") not in ("soft", "round"):
        cfg["p_corner"] = d["p_corner"]
    if cfg.get("b_icon") not in ("bars", "text", "image"):
        cfg["b_icon"] = d["b_icon"]
    cfg["b_text"] = (str(cfg.get("b_text") or "").strip() or d["b_text"])[:2]
    cfg["b_image"] = str(cfg.get("b_image") or "")
    for k in ("bx", "by"):
        try:
            cfg[k] = None if cfg.get(k) is None else int(cfg[k])
        except (TypeError, ValueError, OverflowError):
            cfg[k] = None
    try:
        rel = cfg.get("rel")
        cfg["rel"] = [int(rel[0]), int(rel[1])] if rel else None
    except (TypeError, ValueError, IndexError, OverflowError):
        cfg["rel"] = None
    try:
        cfg["b_color"] = rgb2hex(hex2rgb(str(cfg.get("b_color"))))
    except Exception:
        cfg["b_color"] = d["b_color"]
    return cfg


def load_cfg(path):
    cfg = dict(DEFAULTS)
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            cfg.update({k: v for k, v in data.items() if k in DEFAULTS})
    except Exception:
        pass
    return sanitize_cfg(cfg)


def save_cfg(path, cfg):
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(cfg, f, ensure_ascii=False, indent=1)
        os.replace(tmp, path)
    except Exception:
        pass


# ----------------------------------------------------------------------------
#  Win32
# ----------------------------------------------------------------------------
WIN_OK = False
DWM_OK = True
GWL_EXSTYLE = -20
WS_EX_LAYERED, WS_EX_TOOLWINDOW, WS_EX_APPWINDOW = 0x00080000, 0x00000080, 0x00040000
WS_EX_NOACTIVATE = 0x08000000
SWP_NOSIZE, SWP_NOMOVE, SWP_NOZORDER, SWP_NOACTIVATE, SWP_FRAMECHANGED = 0x1, 0x2, 0x4, 0x10, 0x20
HWND_TOPMOST = -1
ULW_ALPHA = 2

if IS_WIN:
    try:
        _V = ctypes.c_void_p
        _u = ctypes.WinDLL("user32", use_last_error=True)
        _g = ctypes.WinDLL("gdi32", use_last_error=True)
        try:
            _d = ctypes.WinDLL("dwmapi")
        except OSError:
            _d = None

        class _BMIH(ctypes.Structure):
            _fields_ = [("biSize", wintypes.DWORD), ("biWidth", wintypes.LONG),
                        ("biHeight", wintypes.LONG), ("biPlanes", wintypes.WORD),
                        ("biBitCount", wintypes.WORD), ("biCompression", wintypes.DWORD),
                        ("biSizeImage", wintypes.DWORD), ("biXPelsPerMeter", wintypes.LONG),
                        ("biYPelsPerMeter", wintypes.LONG), ("biClrUsed", wintypes.DWORD),
                        ("biClrImportant", wintypes.DWORD)]

        class _BMI(ctypes.Structure):
            _fields_ = [("bmiHeader", _BMIH), ("bmiColors", wintypes.DWORD * 3)]

        class _BLEND(ctypes.Structure):
            _fields_ = [("BlendOp", ctypes.c_ubyte), ("BlendFlags", ctypes.c_ubyte),
                        ("SourceConstantAlpha", ctypes.c_ubyte), ("AlphaFormat", ctypes.c_ubyte)]

        class _MI(ctypes.Structure):
            _fields_ = [("cbSize", wintypes.DWORD), ("rcMonitor", wintypes.RECT),
                        ("rcWork", wintypes.RECT), ("dwFlags", wintypes.DWORD)]

        _u.GetParent.argtypes = [_V]
        _u.GetParent.restype = _V
        _u.GetAncestor.argtypes = [_V, wintypes.UINT]
        _u.GetAncestor.restype = _V
        _u.GetForegroundWindow.argtypes = []
        _u.GetForegroundWindow.restype = _V
        _u.GetWindowThreadProcessId.argtypes = [_V, ctypes.POINTER(wintypes.DWORD)]
        _u.GetWindowThreadProcessId.restype = wintypes.DWORD
        _u.SetWindowPos.argtypes = [_V, _V, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                    ctypes.c_int, wintypes.UINT]
        _u.SetWindowPos.restype = wintypes.BOOL
        _u.SetWindowRgn.argtypes = [_V, _V, wintypes.BOOL]
        _u.SetWindowRgn.restype = ctypes.c_int
        _g.CreateRoundRectRgn.argtypes = [ctypes.c_int] * 6
        _g.CreateRoundRectRgn.restype = _V
        _u.MonitorFromPoint.argtypes = [wintypes.POINT, wintypes.DWORD]
        _u.MonitorFromPoint.restype = _V
        _u.GetMonitorInfoW.argtypes = [_V, ctypes.POINTER(_MI)]
        _u.GetMonitorInfoW.restype = wintypes.BOOL
        _u.GetDC.argtypes = [_V]
        _u.GetDC.restype = _V
        _u.ReleaseDC.argtypes = [_V, _V]
        _u.ReleaseDC.restype = ctypes.c_int
        _g.CreateCompatibleDC.argtypes = [_V]
        _g.CreateCompatibleDC.restype = _V
        _g.DeleteDC.argtypes = [_V]
        _g.DeleteDC.restype = wintypes.BOOL
        _g.SelectObject.argtypes = [_V, _V]
        _g.SelectObject.restype = _V
        _g.DeleteObject.argtypes = [_V]
        _g.DeleteObject.restype = wintypes.BOOL
        _g.CreateDIBSection.argtypes = [_V, ctypes.POINTER(_BMI), wintypes.UINT,
                                        ctypes.POINTER(_V), _V, wintypes.DWORD]
        _g.CreateDIBSection.restype = _V
        _g.GetPixel.argtypes = [_V, ctypes.c_int, ctypes.c_int]
        _g.GetPixel.restype = wintypes.DWORD
        _u.UpdateLayeredWindow.argtypes = [_V, _V, ctypes.POINTER(wintypes.POINT),
                                           ctypes.POINTER(wintypes.SIZE), _V,
                                           ctypes.POINTER(wintypes.POINT), wintypes.DWORD,
                                           ctypes.POINTER(_BLEND), wintypes.DWORD]
        _u.UpdateLayeredWindow.restype = wintypes.BOOL
        if _d is not None:
            _d.DwmSetWindowAttribute.argtypes = [_V, wintypes.DWORD, _V, wintypes.DWORD]
            _d.DwmSetWindowAttribute.restype = ctypes.c_long
        _GETL = getattr(_u, "GetWindowLongPtrW", None) or _u.GetWindowLongW
        _SETL = getattr(_u, "SetWindowLongPtrW", None) or _u.SetWindowLongW
        _GETL.argtypes = [_V, ctypes.c_int]
        _GETL.restype = ctypes.c_ssize_t
        _SETL.argtypes = [_V, ctypes.c_int, ctypes.c_ssize_t]
        _SETL.restype = ctypes.c_ssize_t
        WIN_OK = True
    except Exception:
        WIN_OK = False


def enable_dpi_awareness():
    if not IS_WIN:
        return
    for fn in (lambda: ctypes.windll.shcore.SetProcessDpiAwareness(1),
               lambda: ctypes.windll.user32.SetProcessDPIAware()):
        try:
            fn()
            return
        except Exception:
            continue


enable_dpi_awareness()


def hwnd_of(widget):
    if not WIN_OK:
        return 0
    try:
        child = widget.winfo_id()
        return _u.GetAncestor(child, 2) or _u.GetParent(child) or child
    except Exception:
        return 0


def top_hwnd(win):
    try:
        if not win.winfo_ismapped():
            return 0
    except Exception:
        return 0
    return hwnd_of(win)


def no_activate(hwnd):
    if WIN_OK and hwnd:
        try:
            ex = _GETL(hwnd, GWL_EXSTYLE)
            _SETL(hwnd, GWL_EXSTYLE, ex | WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW)
        except Exception:
            pass


def keep_topmost(hwnd):
    if WIN_OK and hwnd:
        try:
            _u.SetWindowPos(hwnd, HWND_TOPMOST, 0, 0, 0, 0,
                            SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE)
        except Exception:
            pass


def fg_is_ours():
    if not WIN_OK:
        return True
    try:
        h = _u.GetForegroundWindow()
        if not h:
            return True
        pid = wintypes.DWORD(0)
        _u.GetWindowThreadProcessId(h, ctypes.byref(pid))
        return pid.value == os.getpid()
    except Exception:
        return True


def monitor_work_area(x, y):
    if not WIN_OK:
        return None
    try:
        mi = _MI()
        mi.cbSize = ctypes.sizeof(_MI)
        mon = _u.MonitorFromPoint(wintypes.POINT(int(x), int(y)), 2)
        if mon and _u.GetMonitorInfoW(mon, ctypes.byref(mi)):
            r = mi.rcWork
            return r.left, r.top, r.right, r.bottom
    except Exception:
        pass
    return None


def screen_pixel(x, y):
    if not WIN_OK:
        return None
    try:
        dc = _u.GetDC(None)
        try:
            c = _g.GetPixel(dc, int(x), int(y))
        finally:
            _u.ReleaseDC(None, dc)
        if c == 0xFFFFFFFF:
            return None
        return (c & 0xFF, (c >> 8) & 0xFF, (c >> 16) & 0xFF)
    except Exception:
        return None


def apply_corners(hwnd, w, h, mode, sc):
    soft_r, big_r = int(round(8 * sc)), int(round(22 * sc))
    if not WIN_OK:
        return (soft_r if mode == "soft" else big_r), False
    try:
        build = getattr(sys.getwindowsversion(), "build", 0)
    except Exception:
        build = 0
    region_r = int(round((14 * sc) if mode == "soft" else big_r))
    use_dwm = mode == "soft" and build >= 22000 and DWM_OK and _d is not None
    if not hwnd:
        return (soft_r, True) if use_dwm else (region_r, False)

    def dwm_pref(v):
        try:
            val = ctypes.c_int(v)
            return _d.DwmSetWindowAttribute(hwnd, 33, ctypes.byref(val), ctypes.sizeof(val))
        except Exception:
            return -1

    if use_dwm:
        _u.SetWindowRgn(hwnd, None, True)
        if dwm_pref(2) == 0:
            return soft_r, True
    elif build >= 22000 and _d is not None:
        dwm_pref(1)
    rgn = _g.CreateRoundRectRgn(0, 0, int(w) + 1, int(h) + 1, 2 * region_r, 2 * region_r)
    _u.SetWindowRgn(hwnd, rgn, True)
    return region_r, False


def send_media_key(vk):
    if not IS_WIN:
        return
    try:
        u = ctypes.windll.user32
        u.keybd_event(vk, 0, 0, 0)
        u.keybd_event(vk, 0, 0x0002, 0)
    except Exception:
        pass


class LayeredSurface:
    def __init__(self, hwnd):
        self.hwnd = hwnd
        self.dc = None
        self.bmp = None
        self.old = None
        self.bits = _V()
        self.dim = (0, 0)
        ex = _GETL(hwnd, GWL_EXSTYLE)
        _SETL(hwnd, GWL_EXSTYLE,
              (ex | WS_EX_LAYERED | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE) & ~WS_EX_APPWINDOW)
        _u.SetWindowPos(hwnd, None, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER
                        | SWP_NOACTIVATE | SWP_FRAMECHANGED)

    def _free(self):
        try:
            if self.dc and self.old:
                _g.SelectObject(self.dc, self.old)
            if self.bmp:
                _g.DeleteObject(self.bmp)
            if self.dc:
                _g.DeleteDC(self.dc)
        except Exception:
            pass
        self.dc = self.bmp = self.old = None

    def _alloc(self, w, h):
        self._free()
        screen = _u.GetDC(None)
        self.dc = _g.CreateCompatibleDC(screen)
        _u.ReleaseDC(None, screen)
        bmi = _BMI()
        bmi.bmiHeader.biSize = ctypes.sizeof(_BMIH)
        bmi.bmiHeader.biWidth = w
        bmi.bmiHeader.biHeight = -h
        bmi.bmiHeader.biPlanes = 1
        bmi.bmiHeader.biBitCount = 32
        bmi.bmiHeader.biCompression = 0
        bits = _V()
        self.bmp = _g.CreateDIBSection(self.dc, ctypes.byref(bmi), 0, ctypes.byref(bits), None, 0)
        if not self.bmp or not bits.value:
            raise OSError("CreateDIBSection gagal")
        self.bits = bits
        self.old = _g.SelectObject(self.dc, self.bmp)
        self.dim = (w, h)

    def present(self, rgba, x, y, alpha=255):
        h, w = rgba.shape[:2]
        if (w, h) != self.dim:
            self._alloc(w, h)
        a = rgba[..., 3].astype(np.uint16)
        pm = np.empty((h, w, 4), np.uint8)
        pm[..., 0] = (rgba[..., 2] * a + 127) // 255
        pm[..., 1] = (rgba[..., 1] * a + 127) // 255
        pm[..., 2] = (rgba[..., 0] * a + 127) // 255
        pm[..., 3] = rgba[..., 3]
        ctypes.memmove(self.bits.value, pm.ctypes.data, pm.nbytes)
        pt = wintypes.POINT(int(x), int(y))
        sz = wintypes.SIZE(w, h)
        src = wintypes.POINT(0, 0)
        bl = _BLEND(0, 0, int(clamp(alpha, 0, 255)), 1)
        ok = _u.UpdateLayeredWindow(self.hwnd, None, ctypes.byref(pt), ctypes.byref(sz),
                                    self.dc, ctypes.byref(src), 0, ctypes.byref(bl), ULW_ALPHA)
        return bool(ok)


# ----------------------------------------------------------------------------
#  Aset gambar (Pillow)
# ----------------------------------------------------------------------------
def to_photo(img):
    buf = io.BytesIO()
    img.save(buf, "PNG")
    return tk.PhotoImage(data=base64.b64encode(buf.getvalue()).decode("ascii"))


_BG_CACHE = {}


def panel_bg_image(w, h, r, bg, line, sc):
    key = (w, h, r, bg, line, sc)
    img = _BG_CACHE.get(key)
    if img is None:
        S = 3
        big = Image.new("RGB", (w * S, h * S), bg)
        ImageDraw.Draw(big).rounded_rectangle([0, 0, w * S - 1, h * S - 1], radius=r * S,
                                              outline=line, width=max(1, int(round(sc))) * S)
        img = big.resize((w, h), LANCZOS)
        if len(_BG_CACHE) > 6:
            _BG_CACHE.clear()
        _BG_CACHE[key] = img
    return img


def pill_image(w, h, fill, bg, S=4):
    img = Image.new("RGB", (w * S, h * S), bg)
    ImageDraw.Draw(img).rounded_rectangle([0, 0, w * S - 1, h * S - 1], radius=h * S // 2, fill=fill)
    return img.resize((w, h), LANCZOS)


def circle_image(d, fill, bg, S=4):
    img = Image.new("RGB", (d * S, d * S), bg)
    ImageDraw.Draw(img).ellipse([0, 0, d * S - 1, d * S - 1], fill=fill)
    return img.resize((d, d), LANCZOS)


def ring_swatch_image(d, fill, selected, ring, bg, S=4):
    pad = max(2, d // 8) if selected else 0
    tot = d + 2 * pad
    img = Image.new("RGB", (tot * S, tot * S), bg)
    dr = ImageDraw.Draw(img)
    if selected:
        dr.ellipse([0, 0, tot * S - 1, tot * S - 1], outline=ring, width=max(S, int(S * 1.5)))
    dr.ellipse([pad * S + S, pad * S + S, (pad + d) * S - S - 1, (pad + d) * S - S - 1], fill=fill)
    return img.resize((tot, tot), LANCZOS)


def rainbow_image(d, bg, selected, ring, S=4):
    pad = max(2, d // 8) if selected else 0
    tot = d + 2 * pad
    img = Image.new("RGB", (tot * S, tot * S), bg)
    dr = ImageDraw.Draw(img)
    if selected:
        dr.ellipse([0, 0, tot * S - 1, tot * S - 1], outline=ring, width=max(S, int(S * 1.5)))
    box = [pad * S + S, pad * S + S, (pad + d) * S - S - 1, (pad + d) * S - S - 1]
    cols = ["#F2465B", "#F2A93B", "#EAD84A", "#3CCB7F", "#3B9CF2", "#8E5CF2"]
    for i, c in enumerate(cols):
        dr.pieslice(box, -90 + i * 60, -30 + i * 60, fill=c)
    return img.resize((tot, tot), LANCZOS)


def knob_image(d, fill, edge, S=4):
    img = Image.new("RGBA", (d * S, d * S), (0, 0, 0, 0))
    dr = ImageDraw.Draw(img)
    dr.ellipse([0, 0, d * S - 1, d * S - 1], fill=edge)
    dr.ellipse([S, S, d * S - S - 1, d * S - S - 1], fill=fill)
    return img.resize((d, d), LANCZOS)


def switch_image(w, h, on, accent, off, knob, bg, S=4):
    img = Image.new("RGB", (w * S, h * S), bg)
    dr = ImageDraw.Draw(img)
    dr.rounded_rectangle([0, 0, w * S - 1, h * S - 1], radius=h * S // 2, fill=accent if on else off)
    m = max(2, h // 8) * S
    kd = h * S - 2 * m
    kx = (w * S - m - kd) if on else m
    dr.ellipse([kx, m, kx + kd - 1, m + kd - 1], fill=knob)
    return img.resize((w, h), LANCZOS)


def fade_image(w, h, color, down=True):
    r, g, b = hex2rgb(color)
    a = np.linspace(1.0, 0.0, h, dtype=np.float32) ** 1.35 * 255.0
    if not down:
        a = a[::-1]
    arr = np.zeros((h, w, 4), np.uint8)
    arr[..., 0], arr[..., 1], arr[..., 2] = r, g, b
    arr[..., 3] = a[:, None].astype(np.uint8)
    return Image.fromarray(arr)


_FONT_CACHE = {}


def pick_font(text, px):
    cp = ord(text[0]) if text else 0x266A
    if cp >= 0x1F000 or (0x2600 <= cp <= 0x26FF and cp not in (0x2669, 0x266A, 0x266B, 0x266C)):
        names = ["seguiemj.ttf", "seguisym.ttf"]
    elif 0x2190 <= cp <= 0x2BFF:
        names = ["seguisym.ttf"]
    elif cp >= 0x3000:
        names = ["YuGothB.ttc", "meiryob.ttc", "msgothic.ttc"]
    else:
        names = ["segoeuib.ttf", "arialbd.ttf"]
    names = names + ["DejaVuSans-Bold.ttf", "DejaVuSans.ttf"]
    key = (tuple(names), px)
    if key in _FONT_CACHE:
        return _FONT_CACHE[key]
    f = None
    for n in names:
        try:
            f = ImageFont.truetype(n, px)
            break
        except Exception:
            continue
    if f is None:
        try:
            f = ImageFont.load_default(px)
        except TypeError:
            f = ImageFont.load_default()
    _FONT_CACHE[key] = f
    return f


_IMG_CACHE = {}


def load_icon_image(path):
    if not path:
        return None
    try:
        key = (path, os.path.getmtime(path))
        if key not in _IMG_CACHE:
            im = Image.open(path)
            try:
                im.seek(0)
            except Exception:
                pass
            _IMG_CACHE.clear()
            _IMG_CACHE[key] = im.convert("RGBA")
        return _IMG_CACHE[key]
    except Exception:
        return None


BARS = [(0.30, 0.52, 0.24), (0.42, 0.36, 0.46), (0.52, 0.26, 0.34),
        (0.36, 0.46, 0.22), (0.24, 0.40, 0.50), (0.46, 0.30, 0.40)]
BARS_IDLE = (0.22, 0.30, 0.22)

_BASE_CACHE = {}


def _bubble_base(size, color, hover):
    key = (size, color, hover)
    base = _BASE_CACHE.get(key)
    if base is not None:
        return base
    S = 4
    pad = max(10, int(round(size * 0.24)))
    W = size + 2 * pad
    sh = Image.new("RGBA", (W, W), (0, 0, 0, 0))
    dy = size * 0.06
    ImageDraw.Draw(sh).ellipse([pad, pad + dy, pad + size, pad + size + dy], fill=(0, 0, 0, 120))
    sh = sh.filter(ImageFilter.GaussianBlur(max(1.5, size * 0.055)))
    n = size * S
    c1 = mix(color, "#FFFFFF", 0.20 if hover else 0.10)
    c2 = mix(color, "#000000", 0.26)
    g = np.linspace(0.0, 1.0, n, dtype=np.float32)
    t = ((g[None, :] + g[:, None]) / 2.0)[..., None]
    arr = (np.array(hex2rgb(c1), np.float32) * (1 - t)
           + np.array(hex2rgb(c2), np.float32) * t).astype(np.uint8)
    mask = Image.new("L", (n, n), 0)
    ImageDraw.Draw(mask).ellipse([0, 0, n - 1, n - 1], fill=255)
    disk = Image.fromarray(arr).convert("RGBA")
    disk.putalpha(mask)
    big = Image.new("RGBA", (W * S, W * S), (0, 0, 0, 0))
    big.alpha_composite(disk, (pad * S, pad * S))
    base = Image.alpha_composite(sh, big.reduce(S))
    if len(_BASE_CACHE) > 12:
        _BASE_CACHE.clear()
    _BASE_CACHE[key] = base
    return base


def render_bubble(size, color, icon, text, icon_img, ring, progress, playing, hover, phase):
    S = 4
    base = _bubble_base(size, color, hover)
    W = base.width
    pad = (W - size) // 2
    ov = Image.new("RGBA", (W * S, W * S), (0, 0, 0, 0))
    d = ImageDraw.Draw(ov)
    c = W * S / 2.0
    n = size * S
    x0 = pad * S

    if ring:
        tw = max(2.0, size * 0.055) * S
        gap = size * 0.075 * S
        ro = n / 2.0 + gap + tw
        rm = ro - tw / 2.0
        box = [c - ro, c - ro, c + ro, c + ro]
        rc = hex2rgb(mix(color, "#FFFFFF", 0.38))
        d.ellipse(box, outline=hex2rgb(color) + (70,), width=int(tw))
        if progress > 0.003:
            end = -90 + 360.0 * min(1.0, progress)
            d.arc(box, -90, end, fill=rc + (255,), width=int(tw))
            for ang in (-90.0, end):
                px_, py_ = c + rm * math.cos(math.radians(ang)), c + rm * math.sin(math.radians(ang))
                d.ellipse([px_ - tw / 2, py_ - tw / 2, px_ + tw / 2, py_ + tw / 2], fill=rc + (255,))

    if icon == "image" and icon_img is not None:
        mask = Image.new("L", (n, n), 0)
        ImageDraw.Draw(mask).ellipse([0, 0, n - 1, n - 1], fill=255)
        sq = min(icon_img.size)
        l, tp = (icon_img.width - sq) // 2, (icon_img.height - sq) // 2
        im2 = icon_img.crop((l, tp, l + sq, tp + sq)).resize((n, n), LANCZOS)
        im2.putalpha(ImageChops.multiply(mask, im2.getchannel("A")))
        ov.alpha_composite(im2, (x0, x0))
    elif icon == "text" and text:
        px = int(size * 0.46 * S)
        f = pick_font(text, px)
        for _ in range(8):
            if d.textlength(text, font=f) <= n * 0.62:
                break
            px = int(px * 0.85)
            f = pick_font(text, px)
        d.text((c, c), text, font=f, fill=hex2rgb(on_color(color)) + (255,),
               anchor="mm", embedded_color=True)
    else:
        hs = BARS[phase % len(BARS)] if playing else BARS_IDLE
        bw, gp = size * 0.085 * S, size * 0.07 * S
        xx = c - (3 * bw + 2 * gp) / 2.0
        fg = hex2rgb(on_color(color)) + (240,)
        for hf in hs:
            hh = hf * size * S
            d.rounded_rectangle([xx, c - hh / 2, xx + bw, c + hh / 2], radius=bw / 2, fill=fg)
            xx += bw + gp

    if hover:
        d.ellipse([x0, x0, x0 + n - 1, x0 + n - 1], outline=(255, 255, 255, 120),
                  width=max(1, int(S * 1.2)))

    return Image.alpha_composite(base, ov.reduce(S))


def ellipsize(font, text, maxw):
    if maxw <= 10 or font.measure(text) <= maxw:
        return text
    lo, hi = 0, len(text)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if font.measure(text[:mid] + "\u2026") <= maxw:
            lo = mid
        else:
            hi = mid - 1
    return text[:lo].rstrip() + "\u2026"


# ============================================================================
#  WIDGET BULAT MELAYANG
# ============================================================================
class Bubble:
    KEY = "#0A0A0F"

    def __init__(self, app):
        self.app = app
        self.win = tk.Toplevel(app.root)
        self.win.withdraw()
        self.win.overrideredirect(True)
        for opt, val in (("-topmost", True),):
            try:
                self.win.attributes(opt, val)
            except tk.TclError:
                pass
        try:
            self.win.configure(cursor="hand2")
        except tk.TclError:
            pass
        self.hwnd = 0
        self.layer = None
        self._ready = not WIN_OK
        self.cv = None
        self._photo = None
        self.x = self.y = 0
        self.size = self.pad = self.W = 0
        self.hover = False
        self.phase = 0
        self.progress = 0.0
        self.playing = False
        self._sig = None
        self._anim_id = None
        self._glide_id = None
        self._g0 = (0, 0)
        self._p0 = (0, 0)
        self._w0 = (0, 0)
        self._moved = False
        self._side0 = False
        w = self.win
        w.bind("<ButtonPress-1>", self._press)
        w.bind("<B1-Motion>", self._motion)
        w.bind("<ButtonRelease-1>", self._release)
        w.bind("<Enter>", lambda e: self._set_hover(True))
        w.bind("<Leave>", lambda e: self._set_hover(False))
        w.bind("<Button-3>", lambda e: app.bubble_menu(e.x_root, e.y_root))
        self.metrics()

    def metrics(self):
        self.size = int(round(self.app.cfg["b_size"] * self.app.sc))
        self.pad = max(10, int(round(self.size * 0.24)))
        self.W = self.size + 2 * self.pad

    def place_default(self):
        cfg, app = self.app.cfg, self.app
        if cfg["bx"] is None or cfg["by"] is None:
            sw, sh = app.root.winfo_screenwidth(), app.root.winfo_screenheight()
            l, t, r, b = app.work_area(sw - 10, sh // 3)
            self.x = r - int(10 * app.sc) - self.size - self.pad
            self.y = int(t + (b - t) * 0.36 - self.W / 2)
        else:
            self.x, self.y = int(cfg["bx"]), int(cfg["by"])
        self.clamp()

    def clamp(self):
        l, t, r, b = self.app.work_area(self.x + self.W // 2, self.y + self.W // 2)
        e = int(6 * self.app.sc)
        self.x = int(clamp(self.x, l + e - self.pad, r - e - self.size - self.pad))
        self.y = int(clamp(self.y, t + e - self.pad, b - e - self.size - self.pad))

    def apply(self, first=False):
        old = self.W
        self.metrics()
        if old and old != self.W:
            self.x += (old - self.W) // 2
            self.y += (old - self.W) // 2
        if first:
            self.place_default()
            if WIN_OK:
                self.win.geometry("%dx%d+%d+%d" % (self.W, self.W, -30000, -30000))
                self.win.deiconify()
                self.win.update_idletasks()
                self._arm_layer()
            else:
                self.win.geometry("%dx%d+%d+%d" % (self.W, self.W, self.x, self.y))
                self.win.deiconify()
                self.win.update_idletasks()
                self._finish_first()
            return
        self.clamp()
        self.win.geometry("%dx%d+%d+%d" % (self.W, self.W, self.x, self.y))
        self.win.update_idletasks()
        self._sig = None
        self.render(force=True)

    def _arm_layer(self, tries=0):
        mapped = bool(self.win.winfo_ismapped())
        if not mapped and tries < 80:
            self.win.after(25, lambda: self._arm_layer(tries + 1))
            return
        self.hwnd = hwnd_of(self.win) if mapped else 0
        if self.hwnd:
            try:
                self.layer = LayeredSurface(self.hwnd)
            except Exception:
                self.layer = None
        self._finish_first()

    def _finish_first(self):
        self._ready = True
        self._sig = None
        self.render(force=True)
        self.win.geometry("%dx%d+%d+%d" % (self.W, self.W, self.x, self.y))
        self.win.lift()
        self.keep_top()

    def keep_top(self):
        if self.hwnd and WIN_OK:
            keep_topmost(self.hwnd)
        else:
            try:
                self.win.lift()
            except tk.TclError:
                pass

    def render(self, force=False):
        if not self._ready:
            return
        c = self.app.cfg
        prog = self.progress if c["b_ring"] else 0.0
        sig = (self.W, c["b_color"], c["b_icon"], c["b_text"], c["b_image"], bool(c["b_ring"]),
               int(prog * 240), self.playing, self.phase if self.playing else 0, self.hover,
               float(c["b_opacity"]))
        if sig == self._sig and not force:
            return
        self._sig = sig
        icon_img = load_icon_image(c["b_image"]) if c["b_icon"] == "image" else None
        try:
            img = render_bubble(self.size, c["b_color"], c["b_icon"], c["b_text"], icon_img,
                                bool(c["b_ring"]), prog, self.playing, self.hover, self.phase)
        except Exception:
            img = render_bubble(self.size, c["b_color"], "bars", "", None, bool(c["b_ring"]), prog,
                                self.playing, self.hover, self.phase)
        alpha = int(255 * clamp(float(c["b_opacity"]), 0.2, 1.0))
        if self.layer is not None:
            try:
                if self.layer.present(np.asarray(img), self.x, self.y, alpha):
                    return
            except Exception:
                pass
            self.layer = None
        self._draw_fallback(img, alpha)

    def _draw_fallback(self, img, alpha):
        if self.cv is None:
            self.cv = tk.Canvas(self.win, width=self.W, height=self.W, bg=self.KEY,
                                highlightthickness=0, bd=0, cursor="hand2")
            self.cv.pack()
            try:
                self.win.attributes("-transparentcolor", self.KEY)
            except tk.TclError:
                pass
        try:
            self.win.attributes("-alpha", alpha / 255.0)
        except tk.TclError:
            pass
        flat = Image.new("RGBA", img.size, hex2rgb(self.KEY) + (255,))
        self._photo = to_photo(Image.alpha_composite(flat, img).convert("RGB"))
        self.cv.configure(width=self.W, height=self.W)
        self.cv.delete("all")
        self.cv.create_image(0, 0, image=self._photo, anchor="nw")

    def set_state(self, progress, playing):
        self.progress = float(progress)
        self.playing = bool(playing)
        self._ensure_anim()
        self.render()

    def _ensure_anim(self):
        if self.playing and self.app.cfg["b_icon"] == "bars" and self._anim_id is None:
            self._anim_id = self.win.after(260, self._anim)

    def _anim(self):
        self._anim_id = None
        if self.playing and self.app.cfg["b_icon"] == "bars":
            self.phase = (self.phase + 1) % len(BARS)
            self.render()
            self._anim_id = self.win.after(260, self._anim)

    def _set_hover(self, v):
        if self.hover != v:
            self.hover = v
            self.render()

    def _side(self):
        l, t, r, b = self.app.work_area(self.x + self.W // 2, self.y + self.W // 2)
        return (self.x + self.W / 2.0) > (l + r) / 2.0

    def _press(self, e):
        self._p0 = (e.x_root, e.y_root)
        self._w0 = (self.x, self.y)
        self._moved = False
        self._side0 = self._side()
        if self._glide_id is not None:
            try:
                self.win.after_cancel(self._glide_id)
            except Exception:
                pass
            self._glide_id = None

    def _motion(self, e):
        dx, dy = e.x_root - self._p0[0], e.y_root - self._p0[1]
        if not self._moved and abs(dx) + abs(dy) < max(4, int(5 * self.app.sc)):
            return
        self._moved = True
        self.move_to(self._w0[0] + dx, self._w0[1] + dy)

    def _release(self, e):
        if self._moved:
            if self.app.cfg["b_snap"]:
                self.snap()
            else:
                self.settled()
        else:
            self.app.toggle_panel()

    def move_to(self, x, y):
        x, y = int(x), int(y)
        dx, dy = x - self.x, y - self.y
        if dx == 0 and dy == 0:
            return
        self.x, self.y = x, y
        self.win.geometry("+%d+%d" % (x, y))
        self.app.on_bubble_moved(dx, dy)

    def snap(self):
        sc = self.app.sc
        l, t, r, b = self.app.work_area(self.x + self.W // 2, self.y + self.W // 2)
        e = int(10 * sc)
        left = (self.x + self.W / 2.0) < (l + r) / 2.0
        tx = (l + e - self.pad) if left else (r - e - self.size - self.pad)
        ty = int(clamp(self.y, t + e - self.pad, b - e - self.size - self.pad))
        self.glide(tx, ty)

    def glide(self, tx, ty, i=0, steps=9):
        if i == 0:
            self._g0 = (self.x, self.y)
        t = (i + 1) / float(steps)
        k = 1.0 - (1.0 - t) ** 3
        self.move_to(self._g0[0] + (tx - self._g0[0]) * k, self._g0[1] + (ty - self._g0[1]) * k)
        if i + 1 < steps:
            self._glide_id = self.win.after(14, lambda: self.glide(tx, ty, i + 1, steps))
        else:
            self._glide_id = None
            self.settled()

    def settled(self):
        cfg = self.app.cfg
        cfg["bx"], cfg["by"] = self.x, self.y
        if self._side() != self._side0:
            cfg["rel"] = None
            self.app.reanchor_panel()
        self.app.save()


# ============================================================================
#  TOOLTIP RINGAN
# ============================================================================
class Tip:
    def __init__(self, app):
        self.app = app
        self.win = None
        self.label = None
        self._id = None
        self._ready = not WIN_OK

    def _ensure(self):
        if self.win is not None:
            return
        app, th = self.app, self.app.th
        w = tk.Toplevel(app.root)
        w.withdraw()
        w.overrideredirect(True)
        try:
            w.attributes("-topmost", True)
        except tk.TclError:
            pass
        self.label = tk.Label(w, text="", bg=th["surface"], fg=th["text"], font=app.f_small, bd=0,
                              padx=app.px(10), pady=app.px(5), highlightthickness=1,
                              highlightbackground=th["line"])
        self.label.pack()
        self.win = w

    def prepare(self, tries=0):
        if self._ready:
            return
        self._ensure()
        w = self.win
        if tries == 0:
            w.geometry("+-30000+-30000")
            w.deiconify()
            w.update_idletasks()
        mapped = bool(w.winfo_ismapped())
        if not mapped and tries < 80:
            w.after(25, lambda: self.prepare(tries + 1))
            return
        if mapped:
            no_activate(hwnd_of(w))
        w.withdraw()
        self._ready = True

    def schedule(self, text, x, y, delay=550):
        self.cancel()
        self._id = self.app.root.after(delay, lambda: self._show(text, x, y))

    def _show(self, text, x, y):
        self._id = None
        if not self._ready:
            return
        self._ensure()
        app, th = self.app, self.app.th
        self.label.configure(text=text, bg=th["surface"], fg=th["text"], font=app.f_small,
                             highlightbackground=th["line"])
        w = self.win
        w.update_idletasks()
        tw, tht = w.winfo_reqwidth(), w.winfo_reqheight()
        l, t, r, b = app.work_area(x, y)
        px_ = int(clamp(x - tw // 2, l + 4, max(l + 4, r - tw - 4)))
        py_ = int(y + app.px(22))
        if py_ + tht > b - 4:
            py_ = int(y - tht - app.px(14))
        w.geometry("+%d+%d" % (px_, py_))
        w.deiconify()
        w.lift()

    def cancel(self):
        if self._id is not None:
            try:
                self.app.root.after_cancel(self._id)
            except Exception:
                pass
            self._id = None
        if self.win is not None and self._ready:
            try:
                self.win.withdraw()
            except Exception:
                pass


# ============================================================================
#  PENANGAN MOUSE BERBASIS DAERAH
# ============================================================================
class RegionMixin:
    def _reset_regions(self):
        self.regions = []
        self._hot = None
        self._armed = None
        self._mode = None
        try:
            self.cv.configure(cursor="")
        except tk.TclError:
            pass
        self.app.tip.cancel()

    def _region(self, key, box, hover=None, click=None, tip=None, cursor="hand2",
                press=None, motion=None, release=None):
        r = dict(key=key, box=box, hover=hover, click=click, tip=tip, cursor=cursor,
                 press=press, motion=motion, release=release)
        self.regions.append(r)
        return r

    def _region_at(self, x, y):
        for r in reversed(self.regions):
            x0, y0, x1, y1 = r["box"]
            if x0 <= x <= x1 and y0 <= y <= y1:
                return r
        return None

    def _set_hot(self, r, e=None):
        if r is self._hot:
            return
        old, self._hot = self._hot, r
        if old is not None and old["hover"]:
            old["hover"](False)
        self.app.tip.cancel()
        if r is not None:
            if r["hover"]:
                r["hover"](True)
            self.cv.configure(cursor=r["cursor"])
            if r["tip"] and e is not None:
                self.app.tip.schedule(r["tip"], e.x_root, e.y_root)
        else:
            self.cv.configure(cursor="")

    def _bind_regions(self):
        cv = self.cv
        cv.bind("<Motion>", self._rm_motion)
        cv.bind("<Leave>", self._rm_leave)
        cv.bind("<ButtonPress-1>", self._rm_press)
        cv.bind("<B1-Motion>", self._rm_drag)
        cv.bind("<ButtonRelease-1>", self._rm_release)

    def _rm_motion(self, e):
        if self._mode is None:
            self._set_hot(self._region_at(e.x, e.y), e)

    def _rm_leave(self, e):
        if self._mode is None:
            self._set_hot(None)

    def _rm_press(self, e):
        self.app.tip.cancel()
        try:
            self.win.focus_force()
        except Exception:
            pass
        r = self._region_at(e.x, e.y)
        self._armed = r
        if r is not None and r["press"]:
            self._mode = "region"
            r["press"](e)
        elif r is None and self._drag_zone(e):
            self._mode = "drag"
            self._drag_start(e)
        else:
            self._mode = None

    def _rm_drag(self, e):
        if self._mode == "drag":
            self._drag_move(e)
        elif self._mode == "region" and self._armed is not None and self._armed["motion"]:
            self._armed["motion"](e)

    def _rm_release(self, e):
        mode, armed = self._mode, self._armed
        self._mode = None
        self._armed = None
        if mode == "drag":
            self._drag_end(e)
        elif mode == "region":
            if armed is not None and armed["release"]:
                armed["release"](e)
        elif armed is not None and armed is self._region_at(e.x, e.y) and armed["click"]:
            armed["click"]()


# ============================================================================
#  JENDELA LIRIK
# ============================================================================
class Panel(RegionMixin):
    HEAD, FOOT = 60, 48
    MIN_W, MIN_H = 320, 230

    def __init__(self, app):
        self.app = app
        cfg = app.cfg
        self.win = tk.Toplevel(app.root)
        self.win.withdraw()
        self.win.overrideredirect(True)
        for opt, val in (("-topmost", True), ("-alpha", 0.0)):
            try:
                self.win.attributes(opt, val)
            except tk.TclError:
                pass
        self.cv = tk.Canvas(self.win, highlightthickness=0, bd=0, bg=app.th["bg"])
        self.cv.pack(fill="both", expand=True)
        self.win.update_idletasks()
        self.w = int(clamp(app.px(cfg["p_w"]), app.px(self.MIN_W), max(app.px(self.MIN_W), app.root.winfo_screenwidth())))
        self.h = int(clamp(app.px(cfg["p_h"]), app.px(self.MIN_H), max(app.px(self.MIN_H), app.root.winfo_screenheight())))
        self.x = self.y = 0
        self.visible = False
        self.shown_at = 0.0
        self.armed = False
        self.corner_dwm = False
        self._verified = False
        self.cur = -99
        self.blocks = []
        self.content_h = 0.0
        self.v_top = self.v_h = 0
        self._ph = []
        self._scroll = 0.0
        self._target = 0.0
        self._styled = (0, 0)
        self._anim_id = self._fade_id = self._cfg_id = self._rb_id = None
        self._built_size = (0, 0)
        self._hdata = ("", "", "")
        self._adj = 0.0
        self._status = None
        self._status_id = self._title_id = self._sub_id = self._src_id = self._adj_id = None
        self._adj_reg = None
        self._title_w = 100
        self._foot_cy = 0
        self._d0 = self._r0 = (0, 0, 0, 0)
        self.regions = []
        self._hot = self._armed = self._mode = None
        self._bind_regions()
        self.win.bind("<Key>", self._key)
        self.win.bind("<MouseWheel>", self._wheel)
        self.cv.bind("<Configure>", self._on_cfg)

    @property
    def hwnd(self):
        return top_hwnd(self.win)

    def _photo(self, img):
        ph = to_photo(img)
        self._ph.append(ph)
        return ph

    def clamp_xy(self, x, y):
        l, t, r, b = self.app.work_area(x + self.w // 2, y + self.h // 2)
        return int(clamp(x, l, max(l, r - self.w))), int(clamp(y, t, max(t, b - self.h)))

    def anchor(self):
        app, bub = self.app, self.app.bubble
        rel = app.cfg.get("rel")
        if rel:
            return self.clamp_xy(bub.x + int(rel[0]), bub.y + int(rel[1]))
        gap = app.px(10)
        l, t, r, b = app.work_area(bub.x + bub.W // 2, bub.y + bub.W // 2)
        dx, dy = bub.x + bub.pad, bub.y + bub.pad
        if dx + bub.size / 2.0 > (l + r) / 2.0:
            px_ = dx - gap - self.w
        else:
            px_ = dx + bub.size + gap
        return self.clamp_xy(int(px_), int(dy + bub.size / 2.0 - self.h / 2.0))

    def show(self, focus=True):
        if self.visible:
            return
        self.visible = True
        self.shown_at = time.time()
        self.armed = False
        self.x, self.y = self.anchor()
        self.win.geometry("%dx%d+%d+%d" % (self.w, self.h, self.x, self.y))
        try:
            self.win.attributes("-alpha", 0.0)
        except tk.TclError:
            pass
        self.win.deiconify()
        self.win.update_idletasks()
        self.apply_corners()
        self.build()
        self.win.lift()
        self._fade(float(self.app.cfg["p_alpha"]))
        self._ensure_corners()
        if focus:
            try:
                self.win.focus_force()
            except tk.TclError:
                pass

    def hide(self):
        if not self.visible:
            return
        self.visible = False
        self.app.tip.cancel()
        if self._anim_id is not None:
            try:
                self.win.after_cancel(self._anim_id)
            except Exception:
                pass
            self._anim_id = None

        def done():
            if not self.visible:
                self.win.withdraw()
        self._fade(0.0, done)

    def _fade(self, to, done=None):
        if self._fade_id is not None:
            try:
                self.win.after_cancel(self._fade_id)
            except Exception:
                pass
            self._fade_id = None
        try:
            cur = float(self.win.attributes("-alpha"))
        except Exception:
            cur = 0.0 if to > 0 else 1.0
        n = 7
        step = (to - cur) / n

        def run(i=0):
            try:
                self.win.attributes("-alpha", float(clamp(cur + step * (i + 1), 0.0, 1.0)))
            except tk.TclError:
                pass
            if i + 1 < n:
                self._fade_id = self.win.after(14, lambda: run(i + 1))
            else:
                self._fade_id = None
                if done:
                    done()
        run()

    def apply_corners(self):
        self.app.corner_r, self.corner_dwm = apply_corners(
            self.hwnd, self.w, self.h, self.app.cfg["p_corner"], self.app.sc)

    def _ensure_corners(self, tries=0):
        if not self.visible:
            return
        if WIN_OK and not self.win.winfo_ismapped() and tries < 60:
            self.win.after(20, lambda: self._ensure_corners(tries + 1))
            return
        old = self.app.corner_r
        self.apply_corners()
        keep_topmost(self.hwnd)
        if self.app.corner_r != old:
            self.build()
        if not self._verified and self.corner_dwm:
            self.win.after(380, self._verify_corners)

    def _verify_corners(self):
        global DWM_OK
        app = self.app
        if (self._verified or not self.visible or not self.corner_dwm
                or app.cfg["p_corner"] != "soft"):
            return
        self._verified = True
        if float(app.cfg["p_alpha"]) < 0.9:
            return
        sc = app.sc
        corner = screen_pixel(self.x + 1, self.y + 1)
        inside = screen_pixel(self.x + int(16 * sc), self.y + int(16 * sc))
        outside = screen_pixel(self.x - int(5 * sc), self.y - int(5 * sc))
        if corner is None or inside is None or outside is None:
            return
        d_in = max(abs(corner[i] - inside[i]) for i in range(3))
        d_out = max(abs(corner[i] - outside[i]) for i in range(3))
        if d_in + 4 < d_out:
            DWM_OK = False
            self.apply_corners()
            self.build()

    def apply_theme(self):
        self.cv.configure(bg=self.app.th["bg"])
        if self.visible:
            self.build()

    def invalidate_lyrics(self):
        if self.visible and self._rb_id is None:
            self._rb_id = self.win.after_idle(self._rebuild_now)

    def _rebuild_now(self):
        self._rb_id = None
        if self.visible:
            self.build()

    def build(self):
        app, th, cv, px = self.app, self.app.th, self.cv, self.app.px
        W, H = self.w, self.h
        if W < 100 or H < 100:
            return
        self._built_size = (W, H)
        cv.delete("all")
        cv.configure(bg=th["bg"])
        self._ph = []
        self._reset_regions()
        self._title_id = self._sub_id = self._src_id = self._adj_id = None
        hb, fb = px(self.HEAD), px(self.FOOT)
        inset = max(1, px(1))
        bg_img = panel_bg_image(W, H, app.corner_r, th["bg"], th["line"], app.sc)
        cv.create_image(0, 0, anchor="nw", image=self._photo(bg_img))
        self._build_lyrics(W, H, hb, fb)
        fh = px(30)
        cv.create_image(inset, hb, anchor="nw",
                        image=self._photo(fade_image(W - 2 * inset, fh, th["bg"], True)))
        cv.create_image(inset, H - fb - fh, anchor="nw",
                        image=self._photo(fade_image(W - 2 * inset, fh, th["bg"], False)))
        cv.create_image(0, 0, anchor="nw", image=self._photo(bg_img.crop((0, 0, W, hb))))
        cv.create_image(0, H - fb, anchor="nw", image=self._photo(bg_img.crop((0, H - fb, W, H))))
        self._build_header(W, hb)
        self._build_footer(W, H, fb)
        self.cur = self._calc_cur()
        if self.blocks:
            if app.synced:
                self._style(self.cur)
                self._scroll_to(self.cur, False)
            else:
                self._style_flat()

    def _build_lyrics(self, W, H, hb, fb):
        app, th, cv, px = self.app, self.app.th, self.cv, self.app.px
        self.v_top, self.v_h = hb, H - hb - fb
        self.blocks = []
        self._styled = (0, 0)
        self._scroll = 0.0
        self._target = 0.0
        self._status_id = None
        wrap = max(60, W - 2 * px(30))
        cx = W / 2.0
        if not app.orig:
            self._status = app.status_text()
            self._status_id = cv.create_text(cx, hb + self.v_h / 2.0, text=self._status, width=wrap,
                                             justify="center", font=app.f_status, fill=th["sub"],
                                             tags=("lyr",))
            self.content_h = 0.0
            return
        show_r = app.flag("romaji") and any(s.strip() for s in app.rom)
        show_t = app.flag("translate") and any(s.strip() for s in app.tr)
        far = th["bg"]
        gap_b, gap_s = px(24), px(5)
        y = float(px(10))
        for i, line in enumerate(app.orig):
            parts = [(line or "\u266A", app.f_orig, mix(th["dim"], far, 0.78), 0)]
            if show_r and i < len(app.rom) and app.rom[i].strip():
                parts.append((app.rom[i], app.f_rom, mix(th["rom_dim"], far, 0.78), 1))
            if show_t and i < len(app.tr) and app.tr[i].strip():
                parts.append((app.tr[i], app.f_tr, mix(th["tr_dim"], far, 0.78), 2))
            top = y
            ids, kinds = [], []
            for j, (txt, fnt, col, kind) in enumerate(parts):
                tid = cv.create_text(cx, hb + y, text=txt, width=wrap, anchor="n", justify="center",
                                     font=fnt, fill=col, tags=("lyr",))
                bb = cv.bbox(tid)
                hh = (bb[3] - bb[1]) if bb else px(22)
                y += hh + (gap_s if j < len(parts) - 1 else 0)
                ids.append(tid)
                kinds.append(kind)
            self.blocks.append(dict(ids=ids, kinds=kinds, top=top, h=y - top))
            y += gap_b
        self.content_h = y

    def _icon_btn(self, key, cx, cy, glyph, fallback, tip, cmd, active=False):
        app, th, cv, px = self.app, self.app.th, self.cv, self.app.px
        half = px(17)
        hov = cv.create_image(cx, cy, state="hidden",
                              image=self._photo(circle_image(px(32), th["surface"], th["bg"])))
        base = th["accent_fg"] if active else th["sub"]
        hi = th["accent_fg"] if active else th["text"]
        has_icons = bool(app.icon_family)
        txt = cv.create_text(cx, cy, text=glyph if has_icons else fallback,
                             font=app.f_icon if has_icons else app.f_chip, fill=base)

        def hover(on):
            cv.itemconfigure(hov, state="normal" if on else "hidden")
            cv.itemconfigure(txt, fill=hi if on else base)
        self._region(key, (cx - half, cy - half, cx + half, cy + half), hover, cmd, tip)

    def _chip(self, key, x, cy, label, on, cmd, tip):
        app, th, cv, px = self.app, self.app.th, self.cv, self.app.px
        w, h = app.f_chip.measure(label) + px(30), px(28)
        tint = 0.22 if luma(th["bg"]) < 0.5 else 0.16
        fill0 = mix(th["bg"], th["accent"], tint) if on else th["surface"]
        fill1 = mix(th["bg"], th["accent"], tint + 0.10) if on else th["hover"]
        p0 = self._photo(pill_image(w, h, fill0, th["bg"]))
        p1 = self._photo(pill_image(w, h, fill1, th["bg"]))
        it = cv.create_image(x, cy, image=p0, anchor="w")
        fg = legible(th["accent"], fill1, 4.5, th["toward"]) if on else th["sub"]
        hi = fg if on else th["text"]
        txt = cv.create_text(x + w / 2.0, cy, text=label, font=app.f_chip, fill=fg)

        def hover(v):
            cv.itemconfigure(it, image=p1 if v else p0)
            cv.itemconfigure(txt, fill=hi if v else fg)
        self._region(key, (x, cy - h / 2.0, x + w, cy + h / 2.0), hover, cmd, tip)
        return w

    def _build_header(self, W, hb):
        app, th, cv, px = self.app, self.app.th, self.cv, self.app.px
        pad, cy, bw = px(22), hb / 2.0, px(34)
        pinned = bool(app.cfg["p_pinned"])
        x = W - px(14) - bw / 2.0
        self._icon_btn("hide", x, cy, "\uE921", "\u2013", "Sembunyikan (Esc)", app.hide_panel)
        x -= bw
        self._icon_btn("more", x, cy, "\uE712", "\u22EF", "Menu",
                       lambda cx=x: app.open_menu(self.win.winfo_rootx() + cx,
                                                  self.win.winfo_rooty() + cy + px(18)))
        x -= bw
        self._icon_btn("pin", x, cy, "\uE718", "\u25CF",
                       "Lepas pin (T)" if pinned else "Pin: jendela tidak menutup otomatis (T)",
                       app.toggle_pin, active=pinned)
        self._title_w = int(x - bw / 2.0 - pad - px(6))
        self._title_id = cv.create_text(pad, cy - px(9), anchor="w", font=app.f_title,
                                        fill=th["text"], text="")
        self._sub_id = cv.create_text(pad, cy + px(11), anchor="w", font=app.f_sub,
                                      fill=th["sub"], text="")
        self._set_header()

    def _build_footer(self, W, H, fb):
        app, th, cv, px = self.app, self.app.th, self.cv, self.app.px
        cy = H - fb / 2.0
        self._foot_cy = cy
        x = px(22)
        for key, label, tip in (("romaji", "Romaji", "Tampilkan romaji (J)"),
                                ("translate", "Terjemahan", "Tampilkan terjemahan Indonesia (L)")):
            x += self._chip(key, x, cy, label, app.flag(key),
                            lambda k=key: app.toggle_flag(k), tip) + px(8)
        self._src_id = cv.create_text(W - px(30), cy, anchor="e", font=app.f_small,
                                      fill=th["dim"], text="")
        self._adj_id = cv.create_text(W - px(30), cy, anchor="e", font=app.f_small,
                                      fill=th["accent_fg"], text="")
        self._adj_reg = self._region("adj", (-9, -9, -9, -9), None,
                                     lambda: app.act("adjust_reset"),
                                     "Klik untuk mereset sinkron (R)")
        gx, gy = W - px(9), H - px(9)
        for k in (5, 10, 15):
            cv.create_line(gx - px(k), gy, gx, gy - px(k), fill=th["past"], width=1)

        def gpress(e):
            self._r0 = (e.x_root, e.y_root, self.w, self.h)

        def gmotion(e):
            l, t, r, b = app.work_area(self.x, self.y)
            w = int(clamp(self._r0[2] + e.x_root - self._r0[0], px(self.MIN_W), max(px(self.MIN_W), r - self.x)))
            h = int(clamp(self._r0[3] + e.y_root - self._r0[1], px(self.MIN_H), max(px(self.MIN_H), b - self.y)))
            self.w, self.h = w, h
            self.win.geometry("%dx%d+%d+%d" % (w, h, self.x, self.y))

        def grelease(e):
            app.cfg["p_w"] = int(round(self.w / app.sc))
            app.cfg["p_h"] = int(round(self.h / app.sc))
            app.save()
        self._region("grip", (W - px(26), H - px(26), W, H), None, None, None, "size_nw_se",
                     press=gpress, motion=gmotion, release=grelease)
        self._set_footer()

    def update(self, st):
        app = self.app
        hd = (str(st.get("title") or ""), str(st.get("artist") or ""), str(st.get("src") or ""))
        if hd != self._hdata:
            self._hdata = hd
            self._set_header()
        adj = float(st.get("adj") or 0.0)
        if abs(adj - self._adj) > 1e-6:
            self._adj = adj
            self._set_footer()
        if not app.orig:
            s = app.status_text()
            if s != self._status and self._status_id is not None:
                self._status = s
                self.cv.itemconfigure(self._status_id, text=s)
            return
        if app.synced and self.blocks:
            cur = self._calc_cur()
            if cur != self.cur:
                self.cur = cur
                self._style(cur)
                self._scroll_to(cur)

    def _set_header(self):
        if self._title_id is None:
            return
        app, cv = self.app, self.cv
        title, artist, _src = self._hdata
        cv.itemconfigure(self._title_id, text=ellipsize(app.f_title, title or "Auto Lyrics", self._title_w))
        cv.itemconfigure(self._sub_id, text=ellipsize(app.f_sub, artist or "Menunggu lagu\u2026", self._title_w))
        self._set_footer()

    def _set_footer(self):
        if self._src_id is None:
            return
        app, cv, px = self.app, self.cv, self.app.px
        src = self._hdata[2]
        cv.itemconfigure(self._src_id, text=src)
        sw = app.f_small.measure(src) if src else 0
        label = ("%+.2f dtk" % self._adj) if abs(self._adj) > 1e-6 else ""
        cv.itemconfigure(self._adj_id, text=label)
        ax = self.w - px(30) - sw - (px(16) if src else 0)
        cv.coords(self._adj_id, ax, self._foot_cy)
        if label:
            aw = app.f_small.measure(label)
            self._adj_reg["box"] = (ax - aw - px(6), self._foot_cy - px(12), ax + px(6), self._foot_cy + px(12))
        else:
            self._adj_reg["box"] = (-9, -9, -9, -9)

    def _calc_cur(self):
        app = self.app
        if not (app.synced and app.times):
            return -1
        return bisect.bisect_right(app.times, float(app.st.get("pos") or 0.0)) - 1

    def _kcolors(self, k):
        th = self.app.th
        bg = th["bg"]
        if k == 0:
            return th["text"], th["rom_cur"], th["tr_cur"]
        if k == 1:
            return th["dim"], th["rom_dim"], th["tr_dim"]
        if k > 1:
            f = min(0.78, 0.28 + 0.18 * (k - 2))
            return mix(th["dim"], bg, f), mix(th["rom_dim"], bg, f), mix(th["tr_dim"], bg, f)
        if k == -1:
            return th["past"], th["rom_past"], th["tr_past"]
        f = min(0.85, 0.30 + 0.2 * (-k - 2))
        return mix(th["past"], bg, f), mix(th["rom_past"], bg, f), mix(th["tr_past"], bg, f)

    def _style(self, cur):
        n = len(self.blocks)
        if not n:
            return
        lo, hi = max(0, cur - 9), min(n, cur + 10)
        plo, phi = self._styled
        for i in set(range(lo, hi)) | set(range(max(0, plo), min(n, phi))):
            blk = self.blocks[i]
            cols = self._kcolors(i - cur if cur >= 0 else i + 1)
            for tid, kind in zip(blk["ids"], blk["kinds"]):
                self.cv.itemconfigure(tid, fill=cols[kind])
        self._styled = (lo, hi)

    def _style_flat(self):
        th = self.app.th
        cols = (mix(th["text"], th["bg"], 0.12), mix(th["rom_cur"], th["bg"], 0.15),
                mix(th["tr_cur"], th["bg"], 0.15))
        for blk in self.blocks:
            for tid, kind in zip(blk["ids"], blk["kinds"]):
                self.cv.itemconfigure(tid, fill=cols[kind])

    def _scroll_to(self, cur, animate=True):
        if not self.blocks or not self.app.synced:
            return
        blk = self.blocks[int(clamp(cur, 0, len(self.blocks) - 1))]
        self._target = blk["top"] + blk["h"] / 2.0 - self.v_h * 0.46
        d = self._target - self._scroll
        if not animate or abs(d) > self.v_h * 1.6:
            if self._anim_id is not None:
                try:
                    self.win.after_cancel(self._anim_id)
                except Exception:
                    pass
                self._anim_id = None
            if d:
                self.cv.move("lyr", 0, -d)
            self._scroll = self._target
        elif self._anim_id is None:
            self._anim()

    def _anim(self):
        d = self._target - self._scroll
        again = abs(d) >= 0.7
        step = d * 0.26 if again else d
        self._scroll += step
        if step:
            self.cv.move("lyr", 0, -step)
        self._anim_id = self.win.after(16, self._anim) if again else None

    def _drag_zone(self, e):
        return e.y < self.app.px(self.HEAD)

    def _drag_start(self, e):
        self._d0 = (e.x_root, e.y_root, self.x, self.y)

    def _drag_move(self, e):
        x = self._d0[2] + e.x_root - self._d0[0]
        y = self._d0[3] + e.y_root - self._d0[1]
        self.x, self.y = self.clamp_xy(x, y)
        self.win.geometry("+%d+%d" % (self.x, self.y))

    def _drag_end(self, e):
        self.app.update_rel()
        self.app.save()

    def _on_cfg(self, e):
        if not self.visible or e.width < 100 or (e.width, e.height) == self._built_size:
            return
        if self._cfg_id is not None:
            try:
                self.win.after_cancel(self._cfg_id)
            except Exception:
                pass
        self._cfg_id = self.win.after(45, self._after_resize)

    def _after_resize(self):
        self._cfg_id = None
        if not self.visible:
            return
        self.w, self.h = self.win.winfo_width(), self.win.winfo_height()
        self.apply_corners()
        self.build()

    def _key(self, e):
        app = self.app
        k, ctrl, shift = e.keysym, bool(e.state & 0x4), bool(e.state & 0x1)
        if k == "Escape":
            app.hide_panel()
        elif ctrl and k in ("plus", "equal", "KP_Add"):
            app.zoom(1)
        elif ctrl and k in ("minus", "underscore", "KP_Subtract"):
            app.zoom(-1)
        elif ctrl and k in ("0", "KP_0"):
            app.zoom(0)
        elif ctrl:
            return
        elif k in ("Left", "Right"):
            step = STEP_SEEK_FAST if shift else STEP_SYNC
            app.act("adjust", -step if k == "Left" else step)
        elif k in ("Up", "Down"):
            app.nudge_alpha(0.04 if k == "Up" else -0.04)
        elif k.lower() == "r":
            app.act("adjust_reset")
        elif k.lower() == "j":
            app.toggle_flag("romaji")
        elif k.lower() == "l":
            app.toggle_flag("translate")
        elif k.lower() == "t":
            app.toggle_pin()

    def _wheel(self, e):
        d = 1 if e.delta > 0 else -1
        if e.state & 0x4:
            self.app.zoom(d)
        elif self.blocks and not self.app.synced:
            lim = max(0.0, self.content_h - self.v_h + self.app.px(24))
            self._target = clamp(self._target - d * self.app.px(60), 0.0, lim)
            if self._anim_id is None:
                self._anim()


# ============================================================================
#  JENDELA "SESUAIKAN WIDGET"
# ============================================================================
class Customizer(RegionMixin):
    W = 352

    def __init__(self, app):
        self.app = app
        self.win = tk.Toplevel(app.root)
        self.win.withdraw()
        self.win.overrideredirect(True)
        try:
            self.win.attributes("-topmost", True)
        except tk.TclError:
            pass
        self.cv = tk.Canvas(self.win, highlightthickness=0, bd=0, bg=app.th["bg"])
        self.cv.pack(fill="both", expand=True)
        self.win.update_idletasks()
        self.visible = False
        self._r = int(round(8 * app.sc))
        self.entry = None
        self.h = 0
        self.x = self.y = 0
        self._ph = []
        self._d0 = (0, 0, 0, 0)
        self.regions = []
        self._hot = self._armed = self._mode = None
        self._bind_regions()
        self.win.bind("<Escape>", lambda e: self.close())

    @property
    def hwnd(self):
        return top_hwnd(self.win)

    def _photo(self, img):
        ph = to_photo(img)
        self._ph.append(ph)
        return ph

    def _ctx(self):
        app = self.app
        return app, app.th, self.cv, app.cfg, app.px, app.px(self.W), app.px(24)

    def open(self):
        if self.visible:
            self.win.lift()
            return
        self.visible = True
        self._build()
        self.x, self.y = self._anchor()
        self._finish()
        self.win.deiconify()
        self.win.lift()
        self._ensure_corners()
        try:
            self.win.focus_force()
        except tk.TclError:
            pass

    def _ensure_corners(self, tries=0):
        if not self.visible:
            return
        if WIN_OK and not self.win.winfo_ismapped() and tries < 60:
            self.win.after(20, lambda: self._ensure_corners(tries + 1))
            return
        r, _dwm = apply_corners(self.hwnd, self.app.px(self.W), self.h, self.app.cfg["p_corner"], self.app.sc)
        keep_topmost(self.hwnd)
        if r != self._r:
            self.rebuild()

    def close(self):
        if not self.visible:
            return
        self.visible = False
        self.app.tip.cancel()
        self.win.withdraw()
        self.app.save()

    def rebuild(self):
        if not self.visible:
            return
        self._build()
        self._clamp()
        self._finish()

    def _anchor(self):
        app = self.app
        W, H, gap = app.px(self.W), self.h, app.px(12)
        if app.panel.visible:
            p = app.panel
            rx, ry, rw, rh = p.x, p.y, p.w, p.h
        else:
            b = app.bubble
            rx, ry, rw, rh = b.x + b.pad, b.y + b.pad, b.size, b.size
        l, t, r, bt = app.work_area(rx + rw // 2, ry + rh // 2)
        x = (rx - gap - W) if rx + rw / 2.0 > (l + r) / 2.0 else (rx + rw + gap)
        y = ry + rh / 2.0 - H / 2.0
        return int(clamp(x, l, max(l, r - W))), int(clamp(y, t, max(t, bt - H)))

    def _clamp(self):
        W = self.app.px(self.W)
        l, t, r, b = self.app.work_area(self.x + W // 2, self.y + self.h // 2)
        self.x = int(clamp(self.x, l, max(l, r - W)))
        self.y = int(clamp(self.y, t, max(t, b - self.h)))

    def _finish(self):
        app, th, cv = self.app, self.app.th, self.cv
        W, H = app.px(self.W), self.h
        self.win.geometry("%dx%d+%d+%d" % (W, H, self.x, self.y))
        self.win.update_idletasks()
        r, _dwm = apply_corners(self.hwnd, W, H, app.cfg["p_corner"], app.sc)
        self._r = r
        bg = cv.create_image(0, 0, anchor="nw", image=self._photo(
            panel_bg_image(W, H, r, th["bg"], th["line"], app.sc)))
        cv.tag_lower(bg)

    def _drag_zone(self, e):
        return e.y < self.app.px(48)

    def _drag_start(self, e):
        self._d0 = (e.x_root, e.y_root, self.x, self.y)

    def _drag_move(self, e):
        self.x = self._d0[2] + e.x_root - self._d0[0]
        self.y = self._d0[3] + e.y_root - self._d0[1]
        self.win.geometry("+%d+%d" % (self.x, self.y))

    def _drag_end(self, e):
        pass

    def _build(self):
        app, th, cv, cfg, px, W, pad = self._ctx()
        cv.delete("all")
        cv.configure(bg=th["bg"])
        self._reset_regions()
        self._ph = []
        if self.entry is not None:
            self.entry.destroy()
            self.entry = None
        y = px(20)
        cv.create_text(pad, y + px(8), anchor="w", text="Sesuaikan widget", font=app.f_title, fill=th["text"])
        self._close_btn(W - pad - px(8), y + px(8))
        y += px(48)
        y = self._caption("Widget bulat", y)
        y = self._slider("Ukuran", y, 40, 112, "b_size", "{:d}")
        y = self._swatches("Warna", y)
        y = self._segment("Ikon", y, "b_icon", [("bars", "Bar"), ("text", "Teks"), ("image", "Gambar")])
        if cfg["b_icon"] == "text":
            y = self._icon_text(y)
        elif cfg["b_icon"] == "image":
            y = self._icon_image(y)
        y = self._slider("Transparansi", y, 35, 100, "b_opacity", "{:d}%", scale=100)
        y = self._switch("Cincin progres lagu", y, "b_ring")
        y = self._switch("Tempel ke tepi layar", y, "b_snap")
        y += px(10)
        y = self._caption("Jendela lirik", y)
        y = self._segment("Tema", y, "p_theme", [("dark", "Gelap"), ("light", "Terang")])
        y = self._segment("Sudut", y, "p_corner", [("soft", "Halus"), ("round", "Bulat")])
        y = self._slider("Transparansi", y, 50, 100, "p_alpha", "{:d}%", scale=100)
        y += px(12)
        y = self._buttons(y)
        self.h = y + px(22)

    def _close_btn(self, cx, cy):
        app, th, cv, cfg, px, W, pad = self._ctx()
        hov = cv.create_image(cx, cy, state="hidden",
                              image=self._photo(circle_image(px(30), th["surface"], th["bg"])))
        has = bool(app.icon_family)
        txt = cv.create_text(cx, cy, text="\uE711" if has else "\u2715",
                             font=app.f_icon if has else app.f_chip, fill=th["sub"])

        def hover(on):
            cv.itemconfigure(hov, state="normal" if on else "hidden")
            cv.itemconfigure(txt, fill=th["text"] if on else th["sub"])
        self._region("close", (cx - px(16), cy - px(16), cx + px(16), cy + px(16)), hover, self.close, "Tutup")

    def _caption(self, text, y):
        app, th, cv, cfg, px, W, pad = self._ctx()
        cv.create_text(pad, y + px(8), anchor="w", text=text, font=app.f_chip, fill=th["sub"])
        return y + px(30)

    def _slider(self, label, y, vmin, vmax, key, fmt, scale=1):
        app, th, cv, cfg, px, W, pad = self._ctx()
        cur = float(cfg[key]) * scale
        cv.create_text(pad, y + px(9), anchor="w", text=label, font=app.f_label, fill=th["text"])
        vt = cv.create_text(W - pad, y + px(9), anchor="e", text=fmt.format(int(round(cur))),
                            font=app.f_small, fill=th["sub"])
        ty = y + px(33)
        x0, x1 = pad + px(8), W - pad - px(8)
        frac = clamp((cur - vmin) / float(vmax - vmin), 0.0, 1.0)
        cv.create_line(x0, ty, x1, ty, width=px(4), capstyle="round", fill=th["hover"])
        fill_id = cv.create_line(x0, ty, x0 + (x1 - x0) * frac, ty, width=px(4), capstyle="round",
                                 fill=th["accent"])
        knob = cv.create_image(x0 + (x1 - x0) * frac, ty, image=self._photo(
            knob_image(px(16), "#FFFFFF", th["line"] if luma(th["bg"]) < 0.5 else "#BDBDCB")))

        def setv(e):
            f = clamp((e.x - x0) / float(x1 - x0), 0.0, 1.0)
            v = int(round(vmin + f * (vmax - vmin)))
            fx = x0 + (x1 - x0) * ((v - vmin) / float(vmax - vmin))
            cv.coords(fill_id, x0, ty, fx, ty)
            cv.coords(knob, fx, ty)
            cv.itemconfigure(vt, text=fmt.format(v))
            nv = v if scale == 1 else v / float(scale)
            if cfg[key] != nv:
                cfg[key] = nv
                app.cfg_changed(key)

        self._region("s_" + key, (pad, ty - px(14), W - pad, ty + px(14)), None, None, None, "hand2",
                     press=setv, motion=setv, release=lambda e: app.save())
        return y + px(50)

    def _switch(self, label, y, key):
        app, th, cv, cfg, px, W, pad = self._ctx()
        w, h, cy = px(40), px(22), y + px(15)
        cv.create_text(pad, cy, anchor="w", text=label, font=app.f_label, fill=th["text"])
        imgs = {on: self._photo(switch_image(w, h, on, th["accent"], th["hover"], "#FFFFFF", th["bg"]))
                for on in (True, False)}
        it = cv.create_image(W - pad, cy, image=imgs[bool(cfg[key])], anchor="e")

        def click():
            cfg[key] = not cfg[key]
            cv.itemconfigure(it, image=imgs[bool(cfg[key])])
            app.cfg_changed(key)
            app.save()
        self._region("sw_" + key, (pad, cy - px(16), W - pad, cy + px(16)), None, click)
        return y + px(36)

    def _segment(self, label, y, key, options):
        app, th, cv, cfg, px, W, pad = self._ctx()
        cy, sh = y + px(16), px(28)
        cv.create_text(pad, cy, anchor="w", text=label, font=app.f_label, fill=th["text"])
        widths = [max(px(54), app.f_chip.measure(t) + px(26)) for _, t in options]
        total = sum(widths) + px(4)
        x = W - pad - total
        cv.create_image(x, cy, anchor="w", image=self._photo(pill_image(total, sh, th["surface"], th["bg"])))
        xx = x + px(2)
        for (val, text), w in zip(options, widths):
            sel = cfg[key] == val
            if sel:
                cv.create_image(xx, cy, anchor="w",
                                image=self._photo(pill_image(w, sh - px(4), th["accent"], th["surface"])))
            cv.create_text(xx + w / 2.0, cy, text=text, font=app.f_chip,
                           fill=th["on_accent"] if sel else th["sub"])

            def click(v=val):
                if cfg[key] != v:
                    cfg[key] = v
                    app.cfg_changed(key)
                    app.save()
                    self.rebuild()
            self._region("seg_%s_%s" % (key, val), (xx, cy - sh / 2.0, xx + w, cy + sh / 2.0), None, click)
            xx += w
        return y + px(42)

    def _swatches(self, label, y):
        app, th, cv, cfg, px, W, pad = self._ctx()
        cy = y + px(18)
        cv.create_text(pad, cy, anchor="w", text=label, font=app.f_label, fill=th["text"])
        d = px(22)
        cell = d + 2 * max(2, d // 8)
        n = len(ACCENTS) + 1
        x0 = W - pad - n * cell - (n - 1) * px(2)
        cur = str(cfg["b_color"]).lower()
        known = [a.lower() for a in ACCENTS]
        for i in range(n):
            cx = x0 + i * (cell + px(2)) + cell / 2.0
            if i < len(ACCENTS):
                col = ACCENTS[i]
                img = ring_swatch_image(d, col, cur == col.lower(), th["text"], th["bg"])
                click = (lambda c=col: self._set_color(c))
            else:
                img = rainbow_image(d, th["bg"], cur not in known, th["text"])
                click = self._pick_color
            cv.create_image(cx, cy, image=self._photo(img))
            self._region("sw%d" % i, (cx - cell / 2.0, cy - cell / 2.0, cx + cell / 2.0, cy + cell / 2.0),
                         None, click, "Warna kustom\u2026" if i == len(ACCENTS) else None)
        return y + px(44)

    def _set_color(self, c):
        self.app.cfg["b_color"] = c
        self.app.cfg_changed("b_color")
        self.app.save()
        self.rebuild()

    def _pick_color(self):
        try:
            _rgb, hx = colorchooser.askcolor(color=self.app.cfg["b_color"], parent=self.win,
                                             title="Warna widget")
        except Exception:
            hx = None
        if hx:
            self._set_color(hx)

    def _icon_text(self, y):
        app, th, cv, cfg, px, W, pad = self._ctx()
        cy = y + px(16)
        cv.create_text(pad, cy, anchor="w", text="Teks atau emoji", font=app.f_label, fill=th["text"])
        ent = tk.Entry(self.win, font=app.f_label, bg=th["surface"], fg=th["text"],
                       insertbackground=th["text"], relief="flat", bd=0, highlightthickness=1,
                       highlightbackground=th["line"], highlightcolor=th["accent"], justify="center")
        ent.insert(0, cfg["b_text"])
        ent.bind("<KeyRelease>", lambda e: self._on_text(ent))
        ent.bind("<FocusOut>", lambda e: self._on_text(ent))
        ent.bind("<Button-1>", lambda e: (self.win.focus_force(), ent.focus_set()))
        cv.create_window(W - pad, cy, window=ent, anchor="e", width=px(64), height=px(30))
        self.entry = ent
        y2, cell = y + px(46), px(36)
        for i, g in enumerate(TEXT_PRESETS):
            cx = pad + cell / 2.0 + i * cell
            sel = cfg["b_text"] == g
            base = th["accent_fg"] if sel else th["sub"]
            it = cv.create_text(cx, y2, text=g, font=app.f_label, fill=base)

            def hover(on, it=it, base=base):
                cv.itemconfigure(it, fill=th["text"] if on else base)
            self._region("tp%d" % i, (cx - cell / 2.0, y2 - px(15), cx + cell / 2.0, y2 + px(15)), hover,
                         (lambda g=g: self._set_text(g)))
        return y + px(68)

    def _on_text(self, ent):
        self.app.cfg["b_text"] = ent.get().strip()[:2] or "\u266A"
        self.app.bubble.render(force=True)
        self.app.save()

    def _set_text(self, g):
        self.app.cfg["b_text"] = g
        self.app.bubble.render(force=True)
        self.app.save()
        self.rebuild()

    def _icon_image(self, y):
        app, th, cv, cfg, px, W, pad = self._ctx()
        cy = y + px(17)
        name = os.path.basename(cfg["b_image"]) if cfg["b_image"] else "Belum ada gambar"
        cv.create_text(pad, cy, anchor="w", text=ellipsize(app.f_small, name, px(150)),
                       font=app.f_small, fill=th["sub"])
        bw = px(118)
        self._pill_button("Pilih gambar\u2026", W - pad - bw, cy, bw, "ghost", self._pick_image)
        return y + px(44)

    def _pick_image(self):
        try:
            path = filedialog.askopenfilename(
                parent=self.win, title="Pilih gambar untuk widget",
                filetypes=[("Gambar", "*.png *.jpg *.jpeg *.webp *.bmp *.gif"), ("Semua file", "*.*")])
        except Exception:
            path = ""
        if path and load_icon_image(path) is not None:
            self.app.cfg["b_image"] = path
            self.app.cfg_changed("b_image")
            self.app.save()
            self.rebuild()

    def _pill_button(self, label, x, cy, w, kind, cmd):
        app, th, cv, cfg, px, W, pad = self._ctx()
        h = px(32)
        fill = th["accent"] if kind == "primary" else th["surface"]
        over = mix(fill, "#FFFFFF" if luma(fill) < 0.5 else "#000000", 0.10)
        p0 = self._photo(pill_image(w, h, fill, th["bg"]))
        p1 = self._photo(pill_image(w, h, over, th["bg"]))
        it = cv.create_image(x, cy, image=p0, anchor="w")
        cv.create_text(x + w / 2.0, cy, text=label, font=app.f_chip,
                       fill=th["on_accent"] if kind == "primary" else th["text"])

        def hover(v):
            cv.itemconfigure(it, image=p1 if v else p0)
        self._region("btn_" + label, (x, cy - h / 2.0, x + w, cy + h / 2.0), hover, cmd)

    def _buttons(self, y):
        app, th, cv, cfg, px, W, pad = self._ctx()
        cy = y + px(18)
        self._pill_button("Atur ulang", pad, cy, px(96), "ghost", self._reset)
        self._pill_button("Selesai", W - pad - px(96), cy, px(96), "primary", self.close)
        return y + px(36)

    def _reset(self):
        self.app.reset_appearance()
        self.rebuild()


# ============================================================================
#  ORKESTRATOR
# ============================================================================
DEFAULT_STATUS = "Putar lagu di YouTube Music, YouTube, Spotify, atau Discord.\nLirik otomatis muncul di sini."


class FloatingLyrics:
    def __init__(self, root, get_state=None, actions=None, sources=None, cfg_path=CFG_PATH):
        self.root = root
        self.get_state = get_state or (lambda: {})
        self.actions = dict(actions or {})
        self.sources = list(sources or LYRIC_SOURCES)
        self.cfg_path = cfg_path
        self.cfg = load_cfg(cfg_path)
        self.sc = self._scale()
        self.flags = {"romaji": True, "translate": True}
        self.times, self.orig, self.rom, self.tr = [], [], [], []
        self.synced = False
        self.status = ""
        self.st = {}
        self.corner_r = int(round(8 * self.sc))
        self._n = 0
        self._tick_id = None
        self._make_theme()
        self._make_fonts()
        self._src_var = tk.StringVar(master=root, value="auto")
        self._pin_var = tk.BooleanVar(master=root, value=bool(self.cfg["p_pinned"]))
        self.tip = Tip(self)
        self.tip.prepare()
        self.bubble = Bubble(self)
        self.panel = Panel(self)
        self.cust = Customizer(self)
        self.bubble.apply(first=True)
        self._poll()
        if self.cfg["p_pinned"]:
            self.show_panel(focus=False)
        self._tick_id = root.after(150, self._tick)

    def _scale(self):
        if WIN_OK:
            try:
                dpi = ctypes.windll.user32.GetDpiForSystem()
                if dpi:
                    return clamp(dpi / 96.0, 1.0, 3.0)
            except Exception:
                pass
        try:
            return clamp(self.root.winfo_fpixels("1i") / 96.0, 1.0, 3.0)
        except Exception:
            return 1.0

    def px(self, v):
        return int(round(v * self.sc))

    def _make_theme(self):
        th = dict(THEMES.get(self.cfg["p_theme"], THEMES["dark"]))
        acc = self.cfg["b_color"]
        try:
            hex2rgb(acc)
        except Exception:
            acc = self.cfg["b_color"] = DEFAULTS["b_color"]
        th["accent"] = acc
        th["on_accent"] = on_color(acc)
        th["toward"] = "#FFFFFF" if luma(th["bg"]) < 0.5 else th["text"]
        th["accent_fg"] = legible(acc, th["bg"], 3.6, th["toward"])
        self.th = th

    def _make_fonts(self):
        px = self.px
        try:
            fams = set(tkfont.families(self.root))
        except Exception:
            fams = set()
        base = "Segoe UI"
        semi_ok = "Segoe UI Semibold" in fams
        semi, sw = ("Segoe UI Semibold", "normal") if semi_ok else (base, "bold")

        def mk(family, size, weight="normal"):
            return tkfont.Font(root=self.root, family=family, size=-max(7, int(round(size))), weight=weight)
        self.f_title = mk(semi, px(15), sw)
        self.f_sub = mk(base, px(12))
        self.f_chip = mk(semi, px(12.5), sw)
        self.f_small = mk(base, px(12))
        self.f_label = mk(base, px(13))
        self.f_menu = mk(base, px(13))
        self.f_status = mk(base, px(14))
        self.f_orig = mk(semi, px(19), sw)
        self.f_rom = mk(base, px(14))
        self.f_tr = mk(base, px(14))
        self.icon_family = None
        for fam in ("Segoe Fluent Icons", "Segoe MDL2 Assets"):
            if fam in fams:
                self.icon_family = fam
                break
        self.f_icon = mk(self.icon_family, px(15)) if self.icon_family else None
        self._apply_font_scale(rebuild=False)

    def _apply_font_scale(self, rebuild=True):
        fs = float(self.cfg["p_font"])
        self.f_orig.configure(size=-self.px(19 * fs))
        self.f_rom.configure(size=-self.px(14 * fs))
        self.f_tr.configure(size=-self.px(14 * fs))
        if rebuild and self.panel.visible:
            self.panel.build()

    def work_area(self, x, y):
        wa = monitor_work_area(x, y)
        if wa:
            return wa
        return 0, 0, self.root.winfo_screenwidth(), self.root.winfo_screenheight()

    def flag(self, name):
        if name in self.st:
            return bool(self.st[name])
        return bool(self.flags[name])

    def status_text(self):
        return str(self.st.get("status") or self.status or DEFAULT_STATUS)

    def save(self):
        save_cfg(self.cfg_path, self.cfg)

    def post(self, fn, *args):
        self.root.after(0, lambda: fn(*args))

    def set_lyrics(self, times, orig, rom=None, tr=None):
        self.orig = [str(s) for s in (orig or [])]
        self.times = [float(t) for t in (times or [])]
        self.synced = bool(self.times) and len(self.times) == len(self.orig)
        self.rom = [str(s or "") for s in (rom or [])]
        self.tr = [str(s or "") for s in (tr or [])]
        self.panel.invalidate_lyrics()

    def set_extra(self, rom=None, tr=None):
        if rom is not None:
            self.rom = [str(s or "") for s in rom]
        if tr is not None:
            self.tr = [str(s or "") for s in tr]
        self.panel.invalidate_lyrics()

    def set_status(self, text):
        self.status = text or ""

    def act(self, name, *args):
        fn = self.actions.get(name)
        try:
            if fn:
                fn(*args)
            elif name == "volume" and args:
                send_media_key({"mute": VK_VOLUME_MUTE, "down": VK_VOLUME_DOWN, "up": VK_VOLUME_UP}.get(args[0], 0))
            elif name == "quit":
                self.root.destroy()
        except Exception:
            pass

    def toggle_panel(self):
        if self.panel.visible:
            self.hide_panel()
        else:
            self.show_panel()

    def show_panel(self, focus=True):
        self.panel.show(focus)
        self._poll()

    def hide_panel(self):
        self.panel.hide()

    def toggle_pin(self):
        self.cfg["p_pinned"] = not self.cfg["p_pinned"]
        self._pin_var.set(bool(self.cfg["p_pinned"]))
        self.panel.shown_at = time.time()
        if self.panel.visible:
            self.panel.build()
        self.save()

    def toggle_flag(self, name):
        new = not self.flag(name)
        self.flags[name] = new
        if name in self.st:
            self.st[name] = new
        self.act(name, new)
        self.panel.invalidate_lyrics()

    def zoom(self, d):
        c = self.cfg
        c["p_font"] = 1.0 if d == 0 else round(clamp(float(c["p_font"]) + 0.1 * d, 0.7, 1.9), 2)
        self._apply_font_scale()
        self.save()

    def nudge_alpha(self, d):
        self.cfg["p_alpha"] = round(clamp(float(self.cfg["p_alpha"]) + d, 0.5, 1.0), 2)
        try:
            self.panel.win.attributes("-alpha", self.cfg["p_alpha"])
        except tk.TclError:
            pass
        self.save()
        self.cust.rebuild()

    def on_bubble_moved(self, dx, dy):
        p = self.panel
        if p.visible:
            p.x, p.y = p.clamp_xy(p.x + dx, p.y + dy)
            p.win.geometry("+%d+%d" % (p.x, p.y))

    def reanchor_panel(self):
        p = self.panel
        if p.visible:
            p.x, p.y = p.anchor()
            p.win.geometry("+%d+%d" % (p.x, p.y))

    def update_rel(self):
        b, p = self.bubble, self.panel
        self.cfg["rel"] = [int(p.x - b.x), int(p.y - b.y)]

    def apply_theme(self):
        self._make_theme()
        self.panel.apply_theme()
        self.cust.rebuild()
        self.bubble.render(force=True)

    def cfg_changed(self, key):
        c = self.cfg
        if key == "b_size":
            self.bubble.apply()
        elif key in ("b_icon", "b_text", "b_image", "b_ring", "b_opacity"):
            self.bubble.render(force=True)
            self.bubble._ensure_anim()
        elif key in ("b_color", "p_theme"):
            self.apply_theme()
        elif key == "p_corner":
            if self.panel.visible:
                self.panel.apply_corners()
                self.panel.build()
        elif key == "p_alpha":
            if self.panel.visible:
                try:
                    self.panel.win.attributes("-alpha", float(c["p_alpha"]))
                except tk.TclError:
                    pass

    def reset_appearance(self):
        for k in APPEARANCE_KEYS:
            self.cfg[k] = DEFAULTS[k]
        self.cfg["rel"] = None
        self._make_theme()
        self._apply_font_scale(rebuild=False)
        self.bubble.apply()
        if self.panel.visible:
            try:
                self.panel.win.attributes("-alpha", float(self.cfg["p_alpha"]))
            except tk.TclError:
                pass
            self.panel.apply_corners()
            self.panel.build()
        self.bubble.render(force=True)
        self.save()

    def open_customizer(self):
        if self.cust.visible:
            self.cust.close()
        else:
            self.cust.open()

    def _new_menu(self, parent=None):
        th = self.th
        return tk.Menu(parent or self.root, tearoff=0, bg=th["surface"], fg=th["text"],
                       activebackground=th["accent"], activeforeground=th["on_accent"],
                       disabledforeground=th["dim"], bd=0, relief="flat", font=self.f_menu,
                       activeborderwidth=0)

    def _popup(self, m, x, y):
        try:
            m.tk_popup(int(x), int(y))
        finally:
            try:
                m.grab_release()
            except Exception:
                pass

    def open_menu(self, x, y):
        self.tip.cancel()
        m = self._new_menu()
        self._src_var.set(str(self.st.get("source") or self._src_var.get() or "auto"))
        self._pin_var.set(bool(self.cfg["p_pinned"]))
        src = self._new_menu(m)
        for key, label in self.sources:
            src.add_radiobutton(label=label, variable=self._src_var, value=key,
                                command=lambda k=key: self.act("source", k))
        m.add_cascade(label="Sumber lirik", menu=src)
        m.add_command(label="Muat ulang lirik", command=lambda: self.act("reload"))
        m.add_separator()
        m.add_command(label="Teks lebih besar", accelerator="Ctrl +", command=lambda: self.zoom(1))
        m.add_command(label="Teks lebih kecil", accelerator="Ctrl \u2212", command=lambda: self.zoom(-1))
        m.add_command(label="Ukuran teks normal", accelerator="Ctrl 0", command=lambda: self.zoom(0))
        m.add_separator()
        vol = self._new_menu(m)
        vol.add_command(label="Bisukan / aktifkan suara", command=lambda: self.act("volume", "mute"))
        vol.add_command(label="Kecilkan", command=lambda: self.act("volume", "down"))
        vol.add_command(label="Besarkan", command=lambda: self.act("volume", "up"))
        m.add_cascade(label="Volume", menu=vol)
        m.add_separator()
        m.add_checkbutton(label="Pin jendela", accelerator="T", variable=self._pin_var,
                          command=self.toggle_pin)
        m.add_command(label="Sesuaikan widget\u2026", command=self.open_customizer)
        m.add_separator()
        m.add_command(label="Keluar", command=self.quit)
        self._popup(m, x, y)

    def bubble_menu(self, x, y):
        self.tip.cancel()
        m = self._new_menu()
        self._pin_var.set(bool(self.cfg["p_pinned"]))
        m.add_command(label="Tutup lirik" if self.panel.visible else "Buka lirik", command=self.toggle_panel)
        m.add_checkbutton(label="Pin jendela", accelerator="T", variable=self._pin_var,
                          command=self.toggle_pin)
        m.add_separator()
        m.add_command(label="Sesuaikan widget\u2026", command=self.open_customizer)
        m.add_separator()
        m.add_command(label="Keluar", command=self.quit)
        self._popup(m, x, y)

    def _poll(self):
        try:
            st = self.get_state() or {}
        except Exception:
            st = {}
        self.st = st
        try:
            dur = float(st.get("dur") or 0.0)
            pos = float(st.get("pos") or 0.0)
        except (TypeError, ValueError):
            dur = pos = 0.0
        prog = pos / dur if dur > 5 else 0.0
        self.bubble.set_state(clamp(prog, 0.0, 1.0), bool(st.get("playing")))
        if self.panel.visible:
            self.panel.update(st)

    def _tick(self):
        self._tick_id = None
        try:
            self._poll()
            self._n += 1
            p = self.panel
            if p.visible:
                if fg_is_ours():
                    p.armed = True
                elif p.armed and not self.cfg["p_pinned"] and time.time() - p.shown_at > 0.8:
                    self.hide_panel()
            if self._n % 25 == 0:
                self.bubble.keep_top()
                if p.visible:
                    keep_topmost(p.hwnd)
        except Exception:
            pass
        try:
            self._tick_id = self.root.after(120 if self.panel.visible else 350, self._tick)
        except tk.TclError:
            pass

    def quit(self):
        self.save()
        try:
            self.act("quit")
        finally:
            try:
                self.root.destroy()
            except Exception:
                pass


# ============================================================================
#  KONEKSI MEDIA WINDOWS & PENCARI LIRIK OTOMATIS (TANPA BLOKING STARTUP)
# ============================================================================
_SSL_CTX = ssl.create_default_context()
_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
       "(KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36")

JUNK_RE = re.compile(
    r"[\(\[\{][^\)\]\}]*\b(?:official|video|audio|lyrics?|lirik|mv|m/v|hd|hq|4k|"
    r"remaster(?:ed)?|visuali[sz]er|clip|live|karaoke|ost|resmi)\b[^\)\]\}]*[\)\]\}]",
    re.I,
)
RE_KANA = re.compile(r"[\u3040-\u30FF]")
RE_JP_ANY = re.compile(r"[\u3040-\u30FF\u4E00-\u9FFF]")
_KKS = None
_KKS_DONE = False


def _http_get(url, params=None, timeout=5.0):
    if params:
        sep = "&" if "?" in url else "?"
        url = url + sep + urllib.parse.urlencode(params)
    req = urllib.request.Request(url, headers={"User-Agent": _UA, "Accept": "*/*"})
    with urllib.request.urlopen(req, timeout=timeout, context=_SSL_CTX) as resp:
        return resp.read().decode("utf-8", errors="replace")


def _http_json(url, params=None, timeout=5.0):
    return json.loads(_http_get(url, params=params, timeout=timeout))


def _init_kakasi_bg():
    global _KKS, _KKS_DONE
    try:
        import pykakasi  # noqa: E402
        _KKS = pykakasi.kakasi()
    except Exception:
        try:
            kw = {"stdin": subprocess.DEVNULL, "stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
            if IS_WIN:
                kw["creationflags"] = 0x08000000
            subprocess.check_call([sys.executable, "-m", "pip", "install", "pykakasi"], **kw)
            importlib.invalidate_caches()
            import pykakasi  # noqa: E402
            _KKS = pykakasi.kakasi()
        except Exception:
            _KKS = None
    _KKS_DONE = True


def _clean_artist(a):
    a = (a or "").split("•")[0].split("·")[0]
    a = re.sub(r"\s*-\s*topic$|vevo$", "", a, flags=re.I)
    return re.sub(r"\s+", " ", a).strip(" -|–,")


def _clean_title(s):
    s = JUNK_RE.sub("", s or "")
    s = re.sub(r"\s*[\(\[]?\b(?:feat|ft)\b\.?.*$", "", s, flags=re.I)
    s = re.sub(r"\s*-\s*topic$|vevo$", "", s, flags=re.I)
    return re.sub(r"\s+", " ", s).strip(" -|–")


def _parse_lrc(txt):
    out = []
    for ln in (txt or "").splitlines():
        tags = re.findall(r"\[(\d+):(\d+(?:\.\d+)?)\]", ln)
        lyric = re.sub(r"\[\d+:\d+(?:\.\d+)?\]", "", ln).strip() or "\u266A"
        for m, s in tags:
            out.append((int(m) * 60 + float(s), lyric))
    out.sort(key=lambda x: x[0])
    return [t for t, _ in out], [l for _, l in out]


def _fetch_lrclib(artist, title, dur=None):
    t, a = _clean_title(title), _clean_title(_clean_artist(artist))
    item = None
    if a and t:
        try:
            params = {"artist_name": a, "track_name": t}
            if dur and dur > 10:
                params["duration"] = int(round(dur))
            cand = _http_json("https://lrclib.net/api/get", params=params, timeout=4.5)
            if isinstance(cand, dict) and (cand.get("syncedLyrics") or cand.get("plainLyrics")):
                item = cand
        except Exception:
            pass
    if not item:
        for q in ([f"{a} {t}".strip(), t] if a else [t]):
            if not q:
                continue
            try:
                res = _http_json("https://lrclib.net/api/search", params={"q": q}, timeout=4.5)
                items = [i for i in (res or [])[:6] if i.get("syncedLyrics") or i.get("plainLyrics")]
                if items:
                    item = min(
                        enumerate(items),
                        key=lambda p: (
                            not p[1].get("syncedLyrics"),
                            abs((p[1].get("duration") or 0) - dur) if (dur and p[1].get("duration")) else 0,
                            p[0],
                        ),
                    )[1]
                    break
            except Exception:
                continue
    if not item:
        return None
    if item.get("syncedLyrics"):
        times, orig = _parse_lrc(item["syncedLyrics"])
        if orig:
            return times, orig, "LRCLIB"
    if item.get("plainLyrics"):
        orig = [ln.strip() for ln in item["plainLyrics"].splitlines() if ln.strip()]
        if orig:
            return [], orig, "LRCLIB"
    return None


def _fetch_musixmatch(artist, title, dur=None):
    t, a = _clean_title(title), _clean_title(_clean_artist(artist))
    if not t:
        return None
    try:
        tr = _http_json(
            "https://apic-desktop.musixmatch.com/ws/1.1/token.get",
            params={"app_id": "web-desktop-app-v1.0", "t": str(int(time.time() * 1000))},
            timeout=4.5,
        )
        tok = tr.get("message", {}).get("body", {}).get("user_token")
        if not tok or "UpgradeOnly" in tok:
            return None
        params = {
            "format": "json",
            "namespace": "lyrics_richsynched",
            "subtitle_format": "lrc",
            "app_id": "web-desktop-app-v1.0",
            "q_track": t,
            "usertoken": tok,
            "t": str(int(time.time() * 1000)),
        }
        if a:
            params["q_artist"] = a
        if dur and dur > 10:
            params["f_subtitle_length"] = int(round(dur))
            params["f_subtitle_length_max_deviation"] = 5
        r = _http_json("https://apic-desktop.musixmatch.com/ws/1.1/macro.subtitles.get", params=params, timeout=5.0)
        calls = r.get("message", {}).get("body", {}).get("macro_calls", {})
        subs = calls.get("track.subtitles.get", {}).get("message", {}).get("body", {}).get("subtitle_list")
        if subs:
            times, orig = _parse_lrc(subs[0].get("subtitle", {}).get("subtitle_body", ""))
            if orig:
                return times, orig, "Musixmatch"
        plain = calls.get("track.lyrics.get", {}).get("message", {}).get("body", {}).get("lyrics", {}).get("lyrics_body", "")
        if plain:
            orig = [ln.strip() for ln in plain.splitlines() if ln.strip() and "NOT for Commercial use" not in ln]
            if orig:
                return [], orig, "Musixmatch"
    except Exception:
        pass
    return None


def _fetch_genius(artist, title, _dur=None):
    t, a = _clean_title(title), _clean_title(_clean_artist(artist))
    q = f"{a} {t}".strip() or t
    if not q:
        return None
    try:
        r = _http_json("https://genius.com/api/search/multi", params={"per_page": 5, "q": q}, timeout=5.0)
        url = None
        for sec in r.get("response", {}).get("sections", []):
            if sec.get("type") in ("top_hit", "song"):
                for hit in sec.get("hits", []):
                    if hit.get("type") == "song":
                        u = hit.get("result", {}).get("url", "")
                        if "genius.com" in u:
                            url = u
                            break
            if url:
                break
        if not url:
            return None
        page = _http_get(url, timeout=6.0)
        blocks = re.findall(r'<div[^>]*data-lyrics-container="true"[^>]*>(.*?)</div>', page, flags=re.S | re.I)
        lines = []
        for b in blocks:
            txt = re.sub(r"<br\s*/?>", "\n", b, flags=re.I)
            txt = html_lib.unescape(re.sub(r"<[^>]+>", "", txt))
            for ln in txt.splitlines():
                ln = re.sub(r"\s+", " ", ln).strip()
                if ln and ln not in ("Embed", "Cancel", "How to Format Lyrics?"):
                    lines.append(ln)
        if lines:
            return [], lines, "Genius"
    except Exception:
        pass
    return None


def _fetch_apple(artist, title, dur=None):
    t, a = _clean_title(title), _clean_title(_clean_artist(artist))
    q = f"{a} {t}".strip() or t
    if not q:
        return None
    try:
        ir = _http_json("https://itunes.apple.com/search", params={"term": q, "entity": "song", "limit": 5}, timeout=4.5)
        results = ir.get("results", [])
        if results:
            best = results[0]
            tid = best.get("trackId")
            if tid:
                for ep in (
                    f"https://lyrics.paxsenix.org/apple-music/lyrics?id={tid}",
                    f"https://api.paxsenix.org/lyrics/applemusic?id={tid}",
                ):
                    try:
                        data = _http_json(ep, timeout=4.5)
                        lrc_raw = data.get("syncedLyrics") or data.get("lrc")
                        if lrc_raw:
                            times, orig = _parse_lrc(lrc_raw)
                            if orig:
                                return times, orig, "Apple Music"
                    except Exception:
                        continue
            res = _fetch_lrclib(best.get("artistName") or a, best.get("trackName") or t, dur)
            if res:
                return res[0], res[1], "Apple Music (Synced)"
    except Exception:
        pass
    return None


def _fetch_kazelyric(artist, title, _dur=None):
    t, a = _clean_title(title), _clean_title(_clean_artist(artist))
    q = f"{a} {t}".strip() or t
    if not q:
        return None
    skip = ("share this:", "baca juga:", "related posts", "posted in", "tagged", "leave a comment")
    for base in ("https://www.kazelyric.com", "https://kazelyrics.com"):
        try:
            posts = _http_json(f"{base}/wp-json/wp/v2/posts", params={"search": q, "per_page": 5}, timeout=5.0)
            if isinstance(posts, list) and posts:
                txt = re.sub(r"<br\s*/?>", "\n", posts[0].get("content", {}).get("rendered", ""), flags=re.I)
                txt = re.sub(r"</(?:p|div|li|h[1-6])>", "\n", txt, flags=re.I)
                txt = html_lib.unescape(re.sub(r"<[^>]+>", "", txt))
                lines = [
                    re.sub(r"\s+", " ", ln).strip()
                    for ln in txt.splitlines()
                    if re.sub(r"\s+", " ", ln).strip() and not any(s in ln.lower() for s in skip)
                ]
                if len(lines) >= 4:
                    return [], lines, "KazeLyric"
        except Exception:
            pass
    return None


def _fetch_lyrics(source_mode, artist, title, dur=None):
    runners = {
        "lrclib": [_fetch_lrclib],
        "musixmatch": [_fetch_musixmatch],
        "genius": [_fetch_genius],
        "apple": [_fetch_apple],
        "kazelyric": [_fetch_kazelyric],
    }.get(source_mode, [_fetch_lrclib, _fetch_musixmatch, _fetch_apple, _fetch_genius, _fetch_kazelyric])
    for fn in runners:
        res = fn(artist, title, dur)
        if res and res[1]:
            return res
    return None


def _make_romaji(lines):
    if _KKS is None or not any(RE_KANA.search(ln) for ln in lines):
        return [""] * len(lines)
    out = []
    for ln in lines:
        if not RE_JP_ANY.search(ln):
            out.append("")
            continue
        rom = " ".join(p["hepburn"].strip() for p in _KKS.convert(ln) if p["hepburn"].strip())
        rom = re.sub(r"\s+([,.!?！？。、])", r"\1", rom)
        out.append(rom if rom.lower() != ln.lower() else "")
    return out


def _translate_id(lines):
    payload = "\n".join(ln if ln != "\u266A" else "" for ln in lines)
    if not payload.strip():
        return [""] * len(lines)
    try:
        data = _http_json(
            "https://translate.googleapis.com/translate_a/single",
            params={"client": "gtx", "sl": "auto", "tl": "id", "dt": "t", "q": payload},
            timeout=5.0,
        )
        if len(data) > 2 and data[2] == "id":
            return [""] * len(lines)
        full = "".join(seg[0] for seg in data[0] if seg and seg[0]).split("\n")
        if len(full) < len(lines):
            full += [""] * (len(lines) - len(full))
        return [
            "" if (not tr.strip() or orig == "\u266A" or tr.strip().lower() == orig.lower()) else tr.strip()
            for orig, tr in zip(lines, full[:len(lines)])
        ]
    except Exception:
        return [""] * len(lines)


_PS_SMTC_SCRIPT = r"""
[Console]::OutputEncoding = [System.Text.Encoding]::UTF8
Add-Type -AssemblyName System.Runtime.WindowsRuntime
$asTaskGeneric = ([System.WindowsRuntimeSystemExtensions].GetMethods() | Where-Object {
    $_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncOperation`1'
})[0]
Function Await($WinRtTask, $ResultType) {
    $asTask = $asTaskGeneric.MakeGenericMethod($ResultType)
    $netTask = $asTask.Invoke($null, @($WinRtTask))
    $netTask.Wait(-1) | Out-Null
    $netTask.Result
}
[Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager,Windows.Media.Control,ContentType=WindowsRuntime] | Out-Null
$mgr = Await ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager]::RequestAsync()) ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionManager])
while ($true) {
    try {
        $sessions = $mgr.GetSessions()
        $chosen = $null
        foreach ($s in $sessions) {
            $pb = $s.GetPlaybackInfo()
            if ($pb -and $pb.PlaybackStatus -eq 'Playing') { $chosen = $s; break }
        }
        if (-not $chosen) {
            $chosen = $mgr.GetCurrentSession()
            if (-not $chosen -and $sessions.Count -gt 0) { $chosen = $sessions[0] }
        }
        if ($chosen) {
            $props = Await ($chosen.TryGetMediaPropertiesAsync()) ([Windows.Media.Control.GlobalSystemMediaTransportControlsSessionMediaProperties])
            $pb = $chosen.GetPlaybackInfo()
            $tl = $chosen.GetTimelineProperties()
            $playing = ($pb -and $pb.PlaybackStatus -eq 'Playing')
            $pos = if ($tl) { [double]$tl.Position.TotalSeconds } else { 0.0 }
            $dur = if ($tl) { [double]$tl.EndTime.TotalSeconds } else { 0.0 }
            if ($playing -and $tl -and $tl.LastUpdatedTime) {
                $delta = ([DateTimeOffset]::Now - $tl.LastUpdatedTime).TotalSeconds
                if ($delta -gt 0 -and $delta -lt 7200) { $pos += $delta }
            }
            $obj = @{
                ok = $true
                title = [string]$props.Title
                artist = [string]$props.Artist
                playing = [bool]$playing
                pos = $pos
                dur = $dur
            }
            Write-Output ($obj | ConvertTo-Json -Compress)
        } else {
            Write-Output '{"ok":false}'
        }
    } catch {
        Write-Output '{"ok":false}'
    }
    Start-Sleep -Milliseconds 300
}
"""


def _main():
    enable_dpi_awareness()
    root = tk.Tk()
    root.withdraw()

    LOCK = threading.Lock()
    CACHE = {}
    STOP = threading.Event()
    S = dict(
        gen=0,
        key=None,
        title="",
        artist="",
        src="",
        playing=False,
        pos0=0.0,
        t0=time.time(),
        dur=0.0,
        adj=0.0,
        romaji=True,
        translate=True,
        source="auto",
        status=DEFAULT_STATUS,
        orig=[],
        rom=None,
        tr=None,
    )

    def get_state():
        with LOCK:
            pos = S["pos0"] + (time.time() - S["t0"] if S["playing"] else 0.0) + S["adj"]
            return dict(
                title=S["title"],
                artist=S["artist"],
                src=S["src"],
                playing=S["playing"],
                pos=max(0.0, pos),
                dur=S["dur"],
                adj=S["adj"],
                status=S["status"],
                romaji=S["romaji"],
                translate=S["translate"],
                source=S["source"],
            )

    def trigger_fetch(force_reload=False):
        with LOCK:
            if not S["key"]:
                return
            S["gen"] += 1
            gen = S["gen"]
            artist, title = S["key"]
            dur = S["dur"]
            src_mode = S["source"]
            ck = (src_mode, artist.lower(), title.lower())
            if force_reload:
                CACHE.pop(ck, None)
            if ck in CACHE:
                ent = CACHE[ck]
                S["src"] = ent["src"]
                S["orig"] = ent["orig"]
                S["rom"] = ent["rom"]
                S["tr"] = ent["tr"]
                S["status"] = "" if ent["orig"] else f"Lirik tidak ditemukan ({title})."
                ui.post(ui.set_lyrics, ent["times"], ent["orig"], ent["rom"] or [], ent["tr"] or [])
                return
            S["src"] = ""
            S["orig"], S["rom"], S["tr"] = [], None, None
            S["status"] = f"Mencari lirik:\n{title}..."
        ui.post(ui.set_lyrics, [], [], [], [])

        def _worker():
            res = _fetch_lyrics(src_mode, artist, title, dur)
            times, orig, actual_src = res if res else ([], [], "")
            rom = _make_romaji(orig) if orig else []
            CACHE[ck] = {"times": times, "orig": orig, "rom": rom, "tr": None, "src": actual_src}
            with LOCK:
                if S["gen"] != gen:
                    return
                S["src"] = actual_src
                S["orig"] = orig
                S["rom"] = rom
                S["status"] = "" if orig else f"Lirik tidak ditemukan untuk:\n{title}"
                need_tr = bool(orig and S["translate"])
            ui.post(ui.set_lyrics, times, orig, rom, [])
            if need_tr:
                tr = _translate_id(orig)
                CACHE[ck]["tr"] = tr
                with LOCK:
                    if S["gen"] != gen:
                        return
                    S["tr"] = tr
                ui.post(ui.set_extra, None, tr)

        threading.Thread(target=_worker, daemon=True).start()

    def on_romaji(v):
        with LOCK:
            S["romaji"] = bool(v)

    def on_translate(v):
        with LOCK:
            S["translate"] = bool(v)
            need = bool(v and S["orig"] and S["tr"] is None)
            gen, key, src_mode, lines = S["gen"], S["key"], S["source"], list(S["orig"])
        if need and key:
            def _tr_job():
                tr = _translate_id(lines)
                ck = (src_mode, key[0].lower(), key[1].lower())
                if ck in CACHE:
                    CACHE[ck]["tr"] = tr
                with LOCK:
                    if S["gen"] == gen:
                        S["tr"] = tr
                ui.post(ui.set_extra, None, tr)
            threading.Thread(target=_tr_job, daemon=True).start()

    def on_source(k):
        with LOCK:
            S["source"] = k
        trigger_fetch(force_reload=False)

    def on_adjust(d):
        with LOCK:
            S["adj"] = round(S["adj"] + d, 2)

    def on_adjust_reset():
        with LOCK:
            S["adj"] = 0.0

    def apply_media(raw_title, raw_artist, playing, pos_sec, dur_sec):
        raw_title = (raw_title or "").strip()
        raw_artist = (raw_artist or "").strip()
        if not raw_title:
            with LOCK:
                S["playing"] = False
            return
        if not raw_artist and " - " in raw_title:
            artist, title = [p.strip() for p in raw_title.split(" - ", 1)]
        else:
            artist, title = _clean_artist(raw_artist), raw_title
        if dur_sec > 0:
            pos_sec = min(pos_sec, dur_sec)
        new_key = (artist, title)
        changed = False
        with LOCK:
            if new_key != S["key"]:
                S["key"] = new_key
                S["title"] = title
                S["artist"] = artist
                S["adj"] = 0.0
                changed = True
            S["playing"] = bool(playing)
            S["pos0"] = max(0.0, float(pos_sec))
            S["t0"] = time.time()
            S["dur"] = max(0.0, float(dur_sec))
        if changed:
            trigger_fetch(force_reload=False)

    ui = FloatingLyrics(
        root,
        get_state,
        actions=dict(
            romaji=on_romaji,
            translate=on_translate,
            source=on_source,
            reload=lambda: trigger_fetch(force_reload=True),
            adjust=on_adjust,
            adjust_reset=on_adjust_reset,
            quit=STOP.set,
        ),
    )

    def _media_watcher():
        if not IS_WIN:
            return
        # Coba modul winrt / winsdk dulu jika sudah terpasang
        MM = PS = None
        try:
            from winrt.windows.media.control import (  # noqa: E402
                GlobalSystemMediaTransportControlsSessionManager as MM,
                GlobalSystemMediaTransportControlsSessionPlaybackStatus as PS,
            )
        except Exception:
            try:
                from winsdk.windows.media.control import (  # noqa: E402
                    GlobalSystemMediaTransportControlsSessionManager as MM,
                    GlobalSystemMediaTransportControlsSessionPlaybackStatus as PS,
                )
            except Exception:
                MM = None

        if MM is not None:
            async def _run_winrt():
                mgr = None
                while not STOP.is_set():
                    try:
                        if mgr is None:
                            mgr = await MM.request_async()
                        sessions = list(mgr.get_sessions())
                        chosen = None
                        for sess in sessions:
                            pb = sess.get_playback_info()
                            if pb and pb.playback_status == PS.PLAYING:
                                chosen = sess
                                break
                        if chosen is None:
                            chosen = mgr.get_current_session() or (sessions[0] if sessions else None)
                        if chosen is not None:
                            props = await chosen.try_get_media_properties_async()
                            pb = chosen.get_playback_info()
                            tl = chosen.get_timeline_properties()
                            playing = bool(pb and pb.playback_status == PS.PLAYING)
                            pos_sec = tl.position.total_seconds() if (tl and hasattr(tl.position, "total_seconds")) else 0.0
                            dur_sec = tl.end_time.total_seconds() if (tl and hasattr(tl.end_time, "total_seconds")) else 0.0
                            if playing and tl and getattr(tl, "last_updated_time", None) is not None:
                                lu = tl.last_updated_time
                                now_dt = datetime.now(lu.tzinfo) if lu.tzinfo else datetime.now(timezone.utc)
                                delta = (now_dt - lu).total_seconds()
                                if 0.0 <= delta < 7200.0:
                                    pos_sec += delta
                            apply_media(props.title if props else "", props.artist if props else "", playing, pos_sec, dur_sec)
                        else:
                            with LOCK:
                                S["playing"] = False
                    except Exception:
                        mgr = None
                    await asyncio.sleep(0.3)

            loop = asyncio.new_event_loop()
            asyncio.set_event_loop(loop)
            loop.run_until_complete(_run_winrt())
            return

        # Fallback bawaan Windows: PowerShell WinRT (tanpa perlu install library tambahan)
        encoded = base64.b64encode(_PS_SMTC_SCRIPT.encode("utf-16le")).decode("ascii")
        proc = None
        while not STOP.is_set():
            try:
                proc = subprocess.Popen(
                    ["powershell", "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass", "-EncodedCommand", encoded],
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.DEVNULL,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    creationflags=0x08000000,
                )
                while not STOP.is_set() and proc.stdout:
                    line = proc.stdout.readline()
                    if not line:
                        break
                    line = line.strip()
                    if not line.startswith("{"):
                        continue
                    try:
                        data = json.loads(line)
                    except Exception:
                        continue
                    if data.get("ok"):
                        apply_media(
                            data.get("title", ""),
                            data.get("artist", ""),
                            bool(data.get("playing")),
                            float(data.get("pos") or 0.0),
                            float(data.get("dur") or 0.0),
                        )
                    else:
                        with LOCK:
                            S["playing"] = False
            except Exception:
                time.sleep(1.0)
            finally:
                if proc is not None:
                    try:
                        proc.kill()
                    except Exception:
                        pass
                    proc = None

    threading.Thread(target=_init_kakasi_bg, daemon=True).start()
    threading.Thread(target=_media_watcher, daemon=True).start()
    root.mainloop()


if __name__ == "__main__":
    try:
        _main()
    except Exception:
        err = traceback.format_exc()
        try:
            with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "error.log"), "w", encoding="utf-8") as f:
                f.write(err)
        except Exception:
            pass
        if IS_WIN:
            ctypes.windll.user32.MessageBoxW(None, err[:1500], "Auto Lyrics Error", 0x10)