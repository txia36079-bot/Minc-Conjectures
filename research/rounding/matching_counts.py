"""Enumerate weighted matchings of every size with a column-mask DP."""
def match_counts(A):
    d={0:1}
    for row in A:
        nxt=d.copy()
        for i,v in enumerate(row):
            if not v:continue
            u=1<<i
            for s,x in d.items():
                if not s&u:nxt[s|u]=nxt.get(s|u,0)+x*v
        d=nxt
    z=[0]*(len(A)+1)
    for s,x in d.items():z[s.bit_count()]+=x
    return z
