"""Independent finite checks. Cell centres have integer addresses at double resolution."""
from itertools import product


def boundary(v):
    for i,x in enumerate(v):
        if x%2:
            for k in (-1,1):
                yield v[:i]+(x+k,)+v[i+1:]

def initial(v):
    return not v or (initial(v[:-1]) if not v[-1] else v[-1]==2)

def change(v,i,x):
    return v[:i]+(x,)+v[i+1:]

def up(v,i):
    return change(v,i,3*v[i])

def graphs(tag):
    col = {v:sum(z%2 for z in v)+int(u) for v,u in tag.items()}
    assert min(col.values())==1 and max(col.values())==len(next(iter(col)))
    adj = {v:set() for v in tag}
    parent = {v:v for v in tag}
    def find(v):
        while parent[v]!=v:
            parent[v]=parent[parent[v]]
            v=parent[v]
        return v
    for v in tag:
        for w in boundary(v):
            assert not tag[v] or tag[w]
            if col[v]==col[w]:
                a,b=find(v),find(w)
                assert a!=b
                parent[a]=b
                adj[v].add(w)
                adj[w].add(v)
    return adj,col

def local_test(tag,adj,col,side,d):
    # Use the same deterministic lower-anchored flag on every closed cube.
    # Ignore the optional initial joining edges: this can only increase lengths.
    sites=list(product(range(side+1),repeat=d))
    if len(sites)>1200:
        # All vertices on the boundary of the central subcube and its interior.
        m=min(side//2, int(1000**(1/d))//2-1)
        sites=list(product(range(side//2-m,side//2+m+1),repeat=d))
    trees={}
    for v in tag:
        if v in trees: continue
        trees[v]=(v,0)
        todo=[v]
        while todo:
            a=todo.pop()
            for b in adj[a]:
                if b not in trees:
                    trees[b]=(a,trees[a][1]+1)
                    todo.append(b)
    def distance(a,b):
        ans=0
        while a!=b:
            if trees[a][1]<trees[b][1]: a,b=b,a
            if trees[a][1]==0: return 10**9
            ans+=1
            a=trees[a][0]
        return ans
    flags={}
    for p in sites:
        a=tuple(2*x for x in p)
        flags[p]={col[a]:a}
        for j in range(d):
            a=change(a,j,a[j]+(1 if p[j]<side else -1))
            flags[p][col[a]]=a
        assert len(flags[p])==d
    count=0
    for p in sites:
        for j in range(d):
            q=change(p,j,p[j]+1)
            if q not in flags: continue
            h=min(distance(flags[p][k],flags[q][k]) for k in range(1,d+1))
            # Two adjacent grid vertices have nearby flag nodes in some color.
            assert h<=8*d, (p,q,h)
            count+=1
    print('local sampled unit pairs',count)

def run(d,n):
    shape=[1]*d
    tag={v:initial(v) for v in product(range(3),repeat=d)}
    adj,col=graphs(tag)
    checks=0
    for it in range(n*d):
        i=it%d
        shape[i]*=3
        new={}
        for v in product(*(range(2*m+1) for m in shape)):
            x=v[i]
            new[v]=tag[change(v,i,x//3)] if not x%3 else not x%2
        g,c=graphs(new)
        for v in adj:
            u=up(v,i)
            assert col[v]==c[u]
            for w in adj[v]:
                r=up(w,i)
                if u[i]==r[i]:
                    assert r in g[u]
                else:
                    j=min(u[i],r[i])
                    for b in range(j,j+3):
                        assert change(u,i,b+1) in g[change(u,i,b)]
        for v in new:
            if v[i]%3:
                x=v[i]
                m=x//3*3
                assert all(change(v,i,w[i])==w for w in g[v])
                assert len(g[v]) in (1,2)
                a,b=change(v,i,m),change(v,i,m+3)
                targets=[z for z in [a,b] if c[z]==c[v]]
                assert targets
                for t in targets:
                    for j in range(min(t[i],x),max(t[i],x)):
                        assert change(v,i,j+1) in g[change(v,i,j)]
                    assert abs(t[i]-x)<=2
                checks+=1
        tag,adj,col=new,g,c
    local_test(tag,adj,col,shape[0],d)
    print('dimension',d,'rounds',n,'cells',len(tag),'new-node checks',checks)

for d,n in [(1,6),(2,4),(3,3),(4,2),(5,1)]:
    run(d,n)
