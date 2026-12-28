"""Counting on the grey render, and exact layers that can be laid over a painting. Used by the block-outs with things that a painter cannot count.

After `blockout_classics.shot`, call `layers(out, name, things, over)`:

- `things` names the counted objects. Each one gets a colour of its own in a flat render without light, outlines or soft edges. Every pixel is then read back:
  how many pixels of each thing are seen, and which part of the thing that is (against a render of the thing alone).
- `over` names the objects of the overlay, a part of `things` or more. OUT/<name>-mask.png is white where they are seen, with soft edges, and
  OUT/<name>-overlay.png is the grey render with this mask as its alpha. What stands in front of them (a hand, a robot) is cut out already.
- `frames` is a list of (names, (x0, x1, y0, y1)): the rim of a board, posts, a tray. They go into the overlay too, `GROW` metres wider on the
  outside than in the render: a painter makes a rim a little shorter or moves it, and the exact one has to cover that. The box is the inside of
  the rim: what lies outside it moves outwards. OUT/<name>.png and -bare.png are not changed by this.
- `arms` names the parts of the arms in the layer. They are drawn in the overlay as a painter does it, with an outline and clear colours (`drawn`).
- `bare` names what a second grey render, OUT/<name>-bare.png, leaves out: a painter who gets this one cannot draw a wrong number of them.
"""
import os

import bpy
import numpy as np
from mathutils import Vector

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


GROW = 0.016                                                # about four pixels in the pictures of the boards


def round_own_middle(name):
    """The box for a post or a bowl: all of it moves outwards from its middle."""
    o = bpy.data.objects[name]
    pts = [o.matrix_world @ Vector(c) for c in o.bound_box]
    x, y = (sum(p[i] for p in pts) / 8 for i in (0, 1))
    return [name], (x, x, y, y)


def _wider(frames):
    """Gives each object of the frames a wider mesh; returns the old ones."""
    old = {}
    for names, (x0, x1, y0, y1) in frames:
        for n in names:
            o = bpy.data.objects[n]
            old[n] = o.data
            o.data = o.data.copy()
            M, back = o.matrix_world.copy(), o.matrix_world.inverted()
            for v in o.data.vertices:
                w = M @ v.co
                w.x += GROW * ((w.x > x1 + 1e-6) - (w.x < x0 - 1e-6))
                w.y += GROW * ((w.y > y1 + 1e-6) - (w.y < y0 - 1e-6))
                v.co = back @ w
    bpy.context.view_layer.update()
    return old


# What a painter makes of the colours of the figures: (colour of the figure, colour in the paintings). Others become a little lighter.
PAINTED = (((0.937, 0.878, 0.769), (1.0, 0.953, 0.80)), ((0.953, 0.604, 0.604), (0.985, 0.61, 0.58)), ((0.894, 0.831, 0.71), (0.965, 0.92, 0.78)),
           ((0.75, 0.7, 0.62), (0.74, 0.72, 0.67)), ((0.153, 0.427, 0.412), (0.10, 0.52, 0.49)))
INK = np.array((0.125, 0.075, 0.085), dtype=np.float32)


def _grow(m, r):
    """The mask m, r pixels larger to every side, with a soft edge."""
    k, got = int(np.ceil(r)), m.copy()
    p = np.pad(m, k)
    for dy in range(-k, k + 1):
        for dx in range(-k, k + 1):
            w = min(1.0, r + 0.5 - (dx * dx + dy * dy) ** 0.5)
            if w > 0:
                got = np.maximum(got, w * p[k + dy:k + dy + m.shape[0], k + dx:k + dx + m.shape[1]])
    return got


def drawn(clay, mask, arm, plain):
    """Draws the arms as a painter does: clear colours in two tones, and a dark outline of 3 pixels round them. Nothing moves.

    `arm` is the soft mask of the arms, `plain` the render of all colours without light. Returns the picture and the mask of the layer.
    The outline lies outside the arm, and where the arm meets another thing of the layer it lies on the arm, so that nothing exact is covered.
    """
    known = np.array([a for a, _ in PAINTED], dtype=np.float32)
    far = np.abs(plain[..., None, :3] - known).sum(-1)
    kind = far.argmin(-1)
    colour = np.where(far.min(-1)[..., None] < 0.06, np.array([b for _, b in PAINTED], dtype=np.float32)[kind], np.minimum(1, plain[..., :3] * 1.12))
    kind = np.where(far.min(-1) < 0.06, kind, len(PAINTED))
    grey = lambda a: a[..., :3] @ np.array((0.3, 0.59, 0.11), dtype=np.float32)
    lit = grey(clay) / np.maximum(grey(plain), 0.05)
    p = np.pad(lit, 2, mode="edge")                         # without the grain of the render
    lit = sum(p[i:i + lit.shape[0], j:j + lit.shape[1]] for i in range(5) for j in range(5)) / 25
    inside = arm > 0.98
    dark = np.clip((np.percentile(lit[inside], 35) - lit) / 0.04 + 0.5, 0, 1)[..., None]
    colour = colour * (1 - dark * np.array((0.13, 0.19, 0.17), dtype=np.float32))
    other = np.clip(mask - arm, 0, 1)
    ink = np.maximum(_grow(arm, 3) * (1 - arm) * (1 - other), _grow(other, 2) * arm)
    for k in np.unique(kind[inside]):                       # a thin line where the hand comes out of the sleeve
        a, b = (inside & (kind == k)).astype(np.float32), (inside & (kind != k)).astype(np.float32)
        if a.sum() > 60 and b.sum() > 60:
            ink = np.maximum(ink, 0.8 * _grow(a, 1) * b)
    whole = np.maximum(mask, _grow(arm, 3) * (1 - other))
    rgb = np.where(arm[..., None] > 0, colour * arm[..., None] + (clay[..., :3] * other[..., None] + INK * (1 - arm - other).clip(0)[..., None]), clay[..., :3])
    ink = np.where(whole > 0, np.minimum(1, ink / np.maximum(whole, 1e-6)), 0)[..., None]
    return rgb * (1 - ink) + INK * ink, whole


def _plain(path):
    """The colours of all things without light."""
    sc = bpy.context.scene
    sh = sc.display.shading
    _flat(path, {}, "OFF")                                  # sets everything but the colours
    sh.color_type = "MATERIAL"
    bpy.ops.render.render(write_still=True)
    return np.maximum(_pixels(path), 0) ** (1 / 2.2)            # the palettes are in sRGB, and Workbench got them linear


def layers(out, name, things, over, bare=(), frames=(), arms=()):
    sc = bpy.context.scene
    if bare:
        for t in bare:
            bpy.data.objects[t].hide_render = True
        sc.render.filepath = os.path.join(out, f"{name}-bare.png")
        bpy.ops.render.render(write_still=True)
        for t in bare:
            bpy.data.objects[t].hide_render = False
    clay = _pixels(os.path.join(out, f"{name}.png"))
    rims = [n for names, _ in frames for n in names]
    if frames:
        old = _wider(frames)
        sc.render.filepath = os.path.join(out, f"{name}-wide.png")
        bpy.ops.render.render(write_still=True)
        clay = _pixels(sc.render.filepath)
        os.remove(sc.render.filepath)
        for n, d in old.items():
            bpy.data.objects[n].data = d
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
    white = {t: (1, 1, 1) for t in list(over) + rims}
    _wider(frames)
    mask = _flat(tmp, white, "32")[..., :1]
    if arms:
        plain = _plain(tmp)
        arm = np.minimum(_flat(tmp, {t: (1, 1, 1) for t in arms}, "32")[..., :1], mask)
        picture, whole = drawn(clay, mask[..., 0], arm[..., 0], plain)
        clay, mask = picture, whole[..., None]
    os.remove(tmp)
    _save(os.path.join(out, f"{name}-mask.png"), np.concatenate([mask, mask, mask, np.ones_like(mask)], 2))
    _save(os.path.join(out, f"{name}-overlay.png"), np.concatenate([clay[..., :3], mask], 2))
    return got


def _rim(m):
    """The pixels of m that have a neighbour outside it, as (row, column)."""
    p = np.pad(m, 1)
    return np.argwhere(m & ~(p[:-2, 1:-1] & p[2:, 1:-1] & p[1:-1, :-2] & p[1:-1, 2:])).astype(np.float32)


def gaps(out, name, who=("tla", "mac")):
    """After `layers`: how many pixels each friend, as it is seen, keeps from the layer. `who`: the names of the figures."""
    a = _pixels(os.path.join(out, f"{name}-mask.png"))[..., 0]
    P, got, tmp = _rim(a > 0.02), {}, os.path.join(out, f"{name}-who.png")
    for one in who:
        root = bpy.data.objects[f"{one}-root"]
        parts = {o.name: (1, 1, 1) for o in root.children_recursive}
        Q = _rim(_flat(tmp, parts, "OFF")[..., 0] > 0.5)
        got[one] = round(min(float(np.sqrt(((P[i:i + 500, None] - Q[None]) ** 2).sum(2).min())) for i in range(0, len(P), 500)))
    os.remove(tmp)
    return got


def apart(out, name, who=("tla", "mac"), least=40):
    """After `layers`: stops when a friend is nearer to the layer than `least` pixels, because a painter moves the figures a little."""
    got = gaps(out, name, who)
    print("gaps", got)
    assert min(got.values()) >= least, f"{name}: a friend is too near to the layer: {got}, at least {least} pixels"
    return got
