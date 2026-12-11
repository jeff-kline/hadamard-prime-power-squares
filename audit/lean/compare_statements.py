import re,sys
def decls(t):
    # split into top-level declarations: docstring + theorem header up to ':=' (statement text only)
    out={}
    for m in re.finditer(r'(/--(?:(?!-/).)*?-/\s*)?theorem\s+(\w+)(.*?):=', t, re.S):
        out[m.group(2)]=re.sub(r'\s+',' ',(m.group(1) or '')+'theorem '+m.group(2)+m.group(3)).strip()
    return out
old=decls(open(sys.argv[1]).read()); new={}
for f in sys.argv[2:]: new.update(decls(open(f).read()))
for k,v in old.items():
    print(k, 'SAME' if new.get(k)==v else ('MISSING' if k not in new else 'DIFFERENT'))
