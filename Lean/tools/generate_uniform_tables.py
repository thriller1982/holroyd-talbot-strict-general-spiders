from collections import defaultdict
import argparse

class P:
    def __init__(self,x):
        self.d={(0,0,0):x} if isinstance(x,int) else x
    def __add__(self,q):
        q=q if isinstance(q,P) else P(q)
        d=defaultdict(int,self.d)
        for k,v in q.d.items(): d[k]+=v
        return P({k:v for k,v in d.items() if v})
    __radd__=__add__
    def __mul__(self,q):
        q=q if isinstance(q,P) else P(q)
        d=defaultdict(int)
        for k,v in self.d.items():
            for j,u in q.d.items():
                d[tuple(x+y for x,y in zip(k,j))]+=v*u
        return P({k:v for k,v in d.items() if v})
    __rmul__=__mul__
    def __sub__(self,q):return self+(-1*q)
    def __rsub__(self,q):return (-1*self)+q
    def __pow__(self,p):
        res=P(1)
        for i in range(p):res=res*self
        return res
def poly(low,i):
    xx,yy,zz = P({(1,0,0):1}), P({(0,1,0):1}), P({(0,0,1):1})
    h=3*(yy+zz) if low else P(3)
    r=(xx+3)*h
    N=6*(xx+3)*zz+(8*(xx+3)-4)*yy if low else 8*(xx+3)-4+yy
    m=N+r; g=N-r; u=r*(r-h)*(r-2*h)
    J=(m-h)*(m-2*h)*(m-3*h)*(m-4*h)
    z=N*(N-h); H=z*((m-3*h)*(m-4*h)+(r-h)*(N-2*h))
    a=g*(N-h)*(N-2*h)+2*u; v=r*g*(m-3*h)
    e=(r-h)*(m-4*h); f=z+2*r*(r-h)
    P0=9*a*e*f+9*z*v*e-2*v*f*g*(m-3*h)
    Q=9*u*e*f+3*z*v*e; R0=6*e*(r*(m-2*h)+f)
    R=v*R0; U=2*r if low else r
    V=5*N-4*r+6*h if low else N+2*r+h
    L=U+V; Z=V*J-L*H; W=(a+v)*U-u*L
    S=g*m*U*W*V*J; T=(m-2*h)*L*L*r*N*Z
    K=P0*(r*V*J-(r*V-U*N)*H)-Q*m*V*J
    return [P0, T*(P0*U-Q*L)+h*R0*S*L, T*((m-2*h)*K-R*g*(m-h)*Z)+h*R0*S*(m-2*h)*m*V*J][i].d


def main():
    parser = argparse.ArgumentParser(description="Generate candidate coefficient tables; Lean checks them independently.")
    parser.add_argument("--branch", choices=("low", "high"), required=True)
    parser.add_argument("--index", type=int, choices=(1, 2, 3), required=True)
    args = parser.parse_args()
    low = args.branch == "low"
    table = poly(low, args.index - 1)
    terms = [f"⟨{i},{j},{k},{c}⟩" for (i,j,k), c in sorted(table.items())]
    print("[")
    print(",\n".join("  " + ", ".join(terms[n:n+4]) for n in range(0, len(terms), 4)))
    print("]")

if __name__ == "__main__":
    main()
