"""rec.py THEME: writes lean/art/THEME/hero/record.json from spec_THEME.py and the counts of the last run."""
import hashlib, importlib.util, json, os, sys
R=os.path.expanduser('~/claudia/lean-layouts'); th=sys.argv[1]; item=sys.argv[2] if len(sys.argv)>2 else 'hero'; T=th if item=='hero' else f'{th}-{item}'; S='/tmp/claude-1000/s/615438550849/scratchpad'
sp=importlib.util.spec_from_file_location('spec',f'{S}/spec_{T}.py'); m=importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
sha=lambda p: hashlib.sha256(open(f'{R}/{p}','rb').read()).hexdigest()
C=json.load(open(f'{S}/out-gpu/blockout_{T.replace("-","_")}/counts.json')); d=f'lean/art/{th}/{item}'; Z='1600x1000' if item[:5]!='scene' else '1200x750'; w='lean/art/workflows/qwen-edit-layout.json'
script=f'lean/art/tools/blockout_{T.replace("-","_")}.py'
files={k:{'file':f'{d}/{k}.webp','sha256':sha(f'{d}/{k}.webp')} for k in ('layout','layout-bare','overlay','mask')}
rec={'theme':th,'item':item,'date':'2026-12-28','status':'block-out ready, not painted; not chosen; not canon','says':m.says,'standsFor':m.stands,'source':m.source,
 'blockout':{'script':script,'sha256':sha(script),'exactLayers':{'script':'lean/art/tools/exact.py','sha256':sha('lean/art/tools/exact.py')},'run':f'blender-python {script} OUT_DIR','files':files},
 'counts':m.counts,'onTheLayout':C,'mustBeTrue':[{'what':a,'layout':b,'painting':None} for a,b in m.must(C)],'checkThePainting':m.check,
 'overlay':{'what':m.over,'how':['Paint from layout-bare.webp: it has none of the counted things of the overlay.','Scale the painting to '+Z.replace('x',' by ')+' pixels, without cropping, and run the command. What stands in front of the exact things is cut out already.','mask.webp is the same area in white on black.','To make the exact things look painted, change light and texture inside the mask only. Do not move, add or recolour anything.'],
  'command':f"magick PAINTING -resize '{Z}!' {d}/overlay.webp -composite OUT",'limits':m.limits,'checked':m.checked},
 'steps':[{'workflow':w,'workflowSha256':sha(w),'inputs':['Quote-Anchors-Hold.png 72fe39ab0051',f'{d}/layout-bare.webp'],'models':'lean/art/models.json','seeds':[1701,1702,1703,1704],'steps':4,
  'prompt':'Redraw picture 2 as a finished, richly detailed warm 2D storybook illustration in exactly the style of picture 1: clean dark ink outlines, soft painterly shading. Keep the composition, the camera and every object of picture 2 exactly where it is, with the same outline and the same size. '+m.prompt,
  'negative_prompt':m.neg+', candle, book, digits, numbers, letters, text, signs, signature, crown, headdress, jewellery, mustache, second tail, extra robots, robot with tail, human, 3d render, grey clay, blurry',
  'note':'This workflow runs at cfg 1, where a negative prompt has no effect. So the things to leave out also stand at the end of the prompt.'},{'step':'lay the overlay over the painting','command':f"magick PAINTING -resize '{Z}!' {d}/overlay.webp -composite OUT"}],'candidates':[]}
old=f'{R}/{d}/record.json'; old=json.load(open(old)) if os.path.exists(old) else {}
if old.get('rejected'): rec['earlierLayout']={'note':'These paintings were made with an earlier layout.','rejected':old['rejected'],'painted':old.get('painted')}
elif old.get('earlierLayout'): rec['earlierLayout']=old['earlierLayout']
json.dump(rec,open(f'{R}/{d}/record.json','w'),ensure_ascii=False,indent=1); open(f'{R}/{d}/record.json','a').write('\n'); print('ok',th)
