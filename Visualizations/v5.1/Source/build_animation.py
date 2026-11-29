from pathlib import Path
import hashlib, json, re, zipfile
root=Path(__file__).resolve().parents[1]
src=root/'Source'
base=root/'Baseline'/'CRF_Visualization_v5_Complete.zip'
with zipfile.ZipFile(base) as z:
    name=next(n for n in z.namelist() if n.endswith('/Collatz_Runyan_3D_Visualization_Suite_v5.html'))
    raw=z.read(name)
assert hashlib.sha256(raw).hexdigest()=='e72ead6c81469be5d8ab18fa1dfbd62a8ac6f88fded85a3ee5dda459449be9a5', 'Unexpected v5 baseline'
s=raw.decode('utf-8')
def replace(old,new):
    global s
    assert s.count(old)==1,old[:100]
    s=s.replace(old,new,1)
replace('V5.0 · UNIFIED RESEARCH EDITION','V5.1 · ANIMATION EDITION')
replace('<title>Collatz–Runyan | 3D research suite</title>','<title>Collatz–Runyan | 3D research suite v5.1</title>')
replace('</style><script>','''[hidden]{display:none!important}.anim-controls{display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin:12px 0;font-size:13px}.anim-controls button{padding:7px 10px}.anim-controls select,.anim-controls input[type=number]{background:#142338;color:#e4edf8;border:1px solid #344960;border-radius:6px;padding:7px;max-width:100%}.anim-controls button:disabled{opacity:.45;cursor:not-allowed}.anim-controls span{color:#aebed0}</style><script>''')
replace('<div id="fallbacknote" class="fallbacknote"></div>',(src/'animation_controls.html').read_text()+'<div id="fallbacknote" class="fallbacknote"></div>')
replace('</section><details class="audit">','</section>'+(src/'animation_panel.html').read_text()+'<details class="audit">')
replace("activate('v5_g6');</script></body></html>",(src/'animation.js').read_text()+"\nactivate('v5_g6');</script></body></html>")
# Validate full serialized view payload, not just names or selected fields.
def payload(t):
    m=re.search(r'const views\s*=\s*',t); _,end=json.JSONDecoder().raw_decode(t,m.end());return t[m.end():end]
assert payload(s)==payload(raw.decode('utf-8'))
assert len(json.loads(payload(s)))==85
out=root/'Collatz_Runyan_3D_Visualization_Suite_v5_1.html';out.write_bytes(s.encode('utf-8'))
print('PASS: all 85 serialized plot objects byte-identical; animation interface generated.')
