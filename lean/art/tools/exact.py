"""Counting on the grey render, and exact layers that can be laid over a painting. Used by the block-outs with things that a painter cannot count.

After `blockout_classics.shot`, call `layers(out, name, things, over)`:

- `things` names the counted objects. Each one gets a colour of its own in a flat render without light, outlines or soft edges. Every pixel is then read back:
  how many pixels of each thing are seen, and which part of the thing that is (against a render of the thing alone).
- `over` names the objects of the overlay, a part of `things` or more. OUT/<name>-mask.png is white where they are seen, with soft edges, and
  OUT/<name>-overlay.png is the grey render with this mask as its alpha. What stands in front of them (a hand, a robot) is cut out already.
- `bare` names what a second grey render, OUT/<name>-bare.png, leaves out: a painter who gets this one cannot draw a wrong number of them.
"""
import os

import bpy
import numpy as np

import scene as S


def _pixels(path):
    im = bpy.data.images.load(path, check_existing=False)
    im.colorspace_settings.name = "Non-Color"
    a = np.empty(S.W * S.H * 4, dtype=np.float32)
    im.pixels.foreach_get(a)
    bpy.data.images.remove(im)
    return a.reshape(S.H, S.W, 4)[::-1].copy()              # row 0 is the top


def _flat(path, colours, aa):
    """Renders each object in one flat colour; objects that are not named are black."""
    sc = bpy.context.scene
    for o in sc.objects:
        o.color = (*colours.get(o.name, (0, 0, 0)), 1)
    sh = sc.display.shading
    sh.light, sh.color_type, sh.show_shadows, sh.show_cavity, sh.show_object_outline = "FLAT", "OBJECT", False, False, False
    sh.background_type, sh.background_color = "VIEWPORT", (0, 0, 0)
    sc.display.render_aa = aa
    sc.render.dither_intensity = 0
    sc.view_settings.view_transform = "Raw"
    sc.render.filepath = path
    bpy.ops.render.render(write_still=True)
    return _pixels(path)


def _save(path, a):
    im = bpy.data.images.new("out", S.W, S.H, alpha=True)
    im.colorspace_settings.name = "Non-Color"
    im.alpha_mode = "STRAIGHT"
    im.pixels.foreach_set(a[::-1].astype(np.float32).ravel())
    im.filepath_raw, im.file_format = path, "PNG"
    im.save()
    bpy.data.images.remove(im)


def layers(out, name, things, over, bare=()):
    sc = bpy.context.scene
    if bare:
        for t in bare:
            bpy.data.objects[t].hide_render = True
        sc.render.filepath = os.path.join(out, f"{name}-bare.png")
        bpy.ops.render.render(write_still=True)
        for t in bare:
            bpy.data.objects[t].hide_render = False
    clay = _pixels(os.path.join(out, f"{name}.png"))
    code = {}
    for i, t in enumerate(things):                          # 5 steps of each colour: far enough apart to be read back without doubt
        j = i + 1
        code[t] = tuple(0.2 * c for c in (j % 6, j // 6 % 6, j // 36 % 6))
    assert len(things) < 215 and all(t in bpy.data.objects for t in things + over)
    tmp = os.path.join(out, f"{name}-id.png")

    def count(p):
        key = np.rint(p[..., :3] * 5).astype(int)
        assert np.abs(p[..., :3] * 5 - key).max() < 0.05, "only the flat colours are in the render"
        key = key[..., 0] + 6 * key[..., 1] + 36 * key[..., 2]
        return key

    ids = count(_flat(tmp, code, "OFF"))
    got = {}
    others = [o for o in sc.objects if not o.hide_render]
    for o in others:
        o.hide_render = True
    for i, t in enumerate(things):
        o = bpy.data.objects[t]
        o.hide_render = False
        alone = int((count(_flat(tmp, code, "OFF")) == i + 1).sum())
        o.hide_render = True
        ys, xs = np.nonzero(ids == i + 1)
        got[t] = {"pixels": len(xs), "part_seen": round(len(xs) / max(alone, 1), 3), "centre_px": [round(float(xs.mean()), 1), round(float(ys.mean()), 1)] if len(xs) else None}
    for o in others:
        o.hide_render = False
    white = {t: (1, 1, 1) for t in over}
    mask = _flat(tmp, white, "32")[..., :1]
    os.remove(tmp)
    _save(os.path.join(out, f"{name}-mask.png"), np.concatenate([mask, mask, mask, np.ones_like(mask)], 2))
    _save(os.path.join(out, f"{name}-overlay.png"), np.concatenate([clay[..., :3], mask], 2))
    return got
