"""Independent implementation of docs/hashing.md; standard library only."""
import json, sys
P = 2013265921
INITIAL = [1774958255, 1185780729, 1621102414, 1796380621, 588815102, 1932426223, 1925334750, 747903232, 89648862, 360728943, 977184635, 1425273457, 256487465, 1200041953, 572403254, 448208942, 1215789478, 944884184, 953948096, 547326025, 646827752, 889997530, 1536873262, 86189867, 1065944411, 32019634, 333311454, 456061748, 1963448500, 1827584334, 1391160226, 1348741381, 88424255, 104111868, 1763866748, 79691676, 1988915530, 1050669594, 359890076, 573163527, 222820492, 159256268, 669703072, 763177444, 889367200, 256335831, 704371273, 25886717, 51754520, 1833211857, 454499742, 1384520381, 777848065, 1053320300, 1851729162, 344647910, 401996362, 1046925956, 5351995, 1212119315, 754867989, 36972490, 751272725, 506915399]
FINAL = [1922082829, 1870549801, 1502529704, 1990744480, 1700391016, 1702593455, 321330495, 528965731, 183414327, 1886297254, 1178602734, 1923111974, 744004766, 549271463, 1781349648, 542259047, 1536158148, 715456982, 503426110, 340311124, 1558555932, 1226350925, 742828095, 1338992758, 1641600456, 1843351545, 301835475, 43203215, 386838401, 1520185679, 1235297680, 904680097, 1491801617, 1581784677, 913384905, 247083962, 532844013, 107190701, 213827818, 1979521776, 1358282574, 1681743681, 1867507480, 1530706910, 507181886, 695185447, 1172395131, 1250800299, 1503161625, 817684387, 498481458, 494676004, 1404253825, 108246855, 59414691, 744214112, 890862029, 1342765939, 1417398904, 1897591937, 1066647396, 1682806907, 1015795079, 1619482808]
INTERNAL = [1518359488, 1765533241, 945325693, 422793067, 311365592, 1311448267, 1629555936, 1009879353, 190525218, 786108885, 557776863, 212616710, 605745517]
V = [-2,1,2,pow(2,-1,P),3,4,-pow(2,-1,P),-3,-4,pow(256,-1,P),pow(4,-1,P),pow(8,-1,P),pow(2**27,-1,P),-pow(256,-1,P),-pow(16,-1,P),-pow(2**27,-1,P)]

def external(s):
    m = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]
    t = [sum(a*b for a,b in zip(row,s[j:j+4])) % P for j in range(0,16,4) for row in m]
    return [(t[i]+sum(t[i%4::4]))%P for i in range(16)]

def permutation(s):
    s = external(list(s))
    for r in range(4):
        s = external([pow(x+c,7,P) for x,c in zip(s,INITIAL[16*r:16*r+16])])
    for c in INTERNAL:
        s[0] = pow(s[0]+c,7,P)
        total = sum(s)
        s = [(total+v*x)%P for v,x in zip(V,s)]
    for r in range(4):
        s = external([pow(x+c,7,P) for x,c in zip(s,FINAL[16*r:16*r+16])])
    return s

def compress(a,b):
    raw=permutation(list(a)+list(b))
    return [(x+y)%P for x,y in zip(raw,a)]
def obj(tag,small=(),payload=()):
    assert len(small)<=7 and all(0<=x<2**30 for x in small)
    h=[tag]+list(map(int,small))+[0]*(7-len(small))
    state=compress([0]*8,h)
    for block in payload:
        state=compress(state,block)
    return state
def decl_addr(tag,fields,payload):
    scope=b'vleanaddr'
    prefix=[int.from_bytes(scope[i:i+3],'big') for i in (0,3,6)]
    version=int.from_bytes(bytes([1,4,36,0]),'big')
    return obj(tag,prefix+[version]+list(fields),payload)
def digits(n):
    n=int(n); assert n>=0
    d=[]
    while n: d.append(n%(2**24)); n//=2**24
    return d
def packed(tag,values,prefix=()):
    blocks=[values[i:i+8]+[0]*max(0,i+8-len(values)) for i in range(6,len(values),8)]
    return obj(tag,[len(values)]+values[:6],list(prefix)+blocks)
def level(l):
    if l=='zero': return obj(1)
    k,v=next(iter(l.items()))
    if k=='param': return obj(5,[v])
    return obj({'succ':2,'max':3,'imax':4}[k],payload=[level(x) for x in ([v] if k=='succ' else v)])
def levels(ls): return obj(6,[len(ls)],[level(x) for x in ls])
outputs={}
def ref(r):
    if 'digest' in r: return r['digest']
    c,f=r['ref'].split('/',1); return outputs[c][f]
def expr(e,block=None,relative=False,opened=False):
    k,v=next(iter(e.items()))
    sub=lambda x:expr(x,block,relative,opened)
    if k=='mdata': return sub(v)
    if k=='fvar':
        if not opened: raise ValueError('free variable in closed expression')
        return obj(27,[v[0]],[sub(v[1])])
    if k=='bvar': return obj(16,[v])
    if k=='sort': return obj(17,payload=[level(v)])
    if k=='const': return obj(18,payload=[ref(v[0]),levels(v[1])])
    if k=='member':
        role,i,j,ls=v
        if relative is True and role==0: return obj(26,[i],[levels(ls)])
        if relative=='interface': return obj(18,payload=[obj(60,[role,i,j]),levels(ls)])
        assert block is not None
        return obj(18,payload=[decl_addr(54,[role,i,j],[block]),levels(ls)])
    if k in ('app','lam','pi','let'): return obj({'app':19,'lam':20,'pi':21,'let':22}[k],payload=[sub(x) for x in v])
    if k=='proj': return obj(23,[v[1]],[ref(v[0]),sub(v[2])])
    if k=='nat': return packed(24,digits(v))
    if k=='str': return packed(25,list(map(ord,v)))
    raise ValueError(k)
def name(parts):
    d=obj(32)
    for x in parts: d=packed(33,list(map(ord,x)),[d]) if isinstance(x,str) else packed(34,digits(x['num']),[d])
    return d
def node(left,right): return obj(83,payload=[left,right])
def tree(xs,export):
    if not xs:return obj(86 if export else 84)
    if len(xs)==1:return xs[0]
    m=1<<((len(xs)-1).bit_length()-1)
    children=[tree(xs[:m],export),tree(xs[m:],export)]
    return obj(85,payload=children) if export else node(*children)
def compute(c):
    k=c['kind']; d=None
    if k=='permutation':return {'output':permutation(c['input'])}
    if k=='compress':d=compress(c['a'],c['b'])
    elif k=='level':d=level(c['level'])
    elif k=='level_list':d=levels(c['levels'])
    elif k=='expr':d=expr(c['expr'])
    elif k=='judgment':
        code=c['code']
        operand=level if code==5 else lambda e:expr(e,opened=True)
        left,right=operand(c['left']),operand(c['right'])
        fact=obj(90,[code,c['kl'],c['kr']],[left,right])
        address,info=obj(57,payload=[fact]),obj(73)
        return dict(left=left,right=right,address=address,info=info,core=obj(81,payload=[address,info,obj(80,[0])]))
    elif k=='name':d=name(c['lean_name'])
    elif k in ('axiom','theorem','def','opaque'):
        a,b={'axiom':(48,64),'theorem':(50,66),'def':(49,65),'opaque':(51,67)}[k]
        t=expr(c['type']); v=[expr(c['value'])] if k in ('def','opaque') else []
        return {'address':decl_addr(a,[c['u']],[name(c['lean_name']),t]+v),'info':obj(b,[c['u']],([name(c['lean_name'])] if k=='opaque' else [])+[t]+(v if k=='def' else []))}
    elif k in ('block','nested_block'):
        out={}; specs=[]
        for i,t in enumerate(c['types']):
            ds=[name(t['lean_name']),expr(t['type'],relative=True)];out[f'rel.ind.{i}.type']=ds[1]
            for j,ct in enumerate(t['ctors']):
                ds.append(name(ct['lean_name']))
                ds.append(expr(ct['type'],relative=True));out[f'rel.ctor.{i}.{j}.type']=ds[-1]
            specs.append(obj(53,[len(t['ctors'])],ds))
        structural = obj(52, [c['u'], c['numParams'], len(specs)], specs)
        params = c['numParams']
        def members(block):
            mode = 'interface' if block is None else False
            term = lambda e: expr(e, block, relative=mode)
            ctor = lambda x: (ref(x) if isinstance(x, dict) else
                              obj(60, [1]+x) if block is None else decl_addr(54, [1]+x, [block]))
            constructors = []
            for i, t in enumerate(c['types']):
                yield [0,i,0], f'ind.{i}', obj(68, [
                    c['u'], params, t['numIndices'], len(t['ctors']), t['isRec']
                ], [name(t['lean_name']),term(t['type'])])
                for j, ct in enumerate(t['ctors']):
                    constructors.append(([1,i,j], f'ctor.{i}.{j}', obj(69, [
                        c['u'], params, ct['numFields']
                    ], [name(ct['lean_name']),term(ct['type'])])))
            yield from constructors
            # Auxiliary recursors follow the original recursors, ordered by their suffix.
            recs = [t['rec'] for t in c['types']] + c.get('auxiliary', [])
            for i, r in enumerate(recs):
                rules = [obj(71, [rr['nfields']], [ctor(rr['ctor']), term(rr['rhs'])])
                         for rr in r['rules']]
                yield [2,i,0], f'rec.{i}', obj(70, [
                    r['u'], params, r['numIndices'], r['numMotives'], r['numMinors'], r['k'], len(rules)
                ], [name(r['lean_name']),term(r['type'])]+rules)
        interfaces = [obj(59, coord, [info]) for coord, _, info in members(None)]
        b = obj(58, payload=[structural, obj(61, [len(interfaces)], interfaces)])
        out['block'] = b
        for coord, key, info in members(b):
            out[f'{key}.address'] = decl_addr(54, coord, [b])
            out[f'{key}.info'] = info
        return out
    elif k=='quot':
        p=obj(55,payload=[ref(c['eq'])]);out={'package':p}
        for m in c['members']:
            out[f"quot.{m['kind']}.address"]=decl_addr(56,[m['kind']],[p]);out[f"quot.{m['kind']}.info"]=obj(72,[m['u']],[expr(m['type'])])
        return out
    elif k=='axset':
        xs=sorted(set(tuple(ref(x)) for x in c['addrs']));d=obj(80,[len(xs)],xs)
    elif k=='core':d=obj(81,payload=[ref(c[x]) for x in ('address','info','axset')])
    elif k=='imports':d=obj(87,[len(c['items'])],[ref(x) for x in c['items']])
    elif k=='leaf':d=obj(82,payload=[ref(c['core'])])
    elif k=='node':d=node(ref(c['left']),ref(c['right']))
    elif k in ('empty','export_empty'):d=obj(84 if k=='empty' else 86)
    elif k=='tree':d=tree([ref(x) for x in c['items']],c['tree']=='export')
    else:raise ValueError(k)
    return {'digest':d}
def main():
    with open(sys.argv[1],encoding='utf-8') as f:cases=json.load(f)['cases']
    bad=0;fields=0
    for c in cases:
        actual=compute(c);outputs[c['name']]=actual
        wrong=[f for f in sorted(set(actual)|set(c['expect'])) if actual.get(f)!=c['expect'].get(f)]
        if wrong: print(c['name']+': '+', '.join(wrong));bad+=1
        fields+=len(actual)
    print(f'{len(cases)} cases, {fields} fields, {bad} mismatching cases')
    return bool(bad)
if __name__=='__main__':sys.exit(main())
