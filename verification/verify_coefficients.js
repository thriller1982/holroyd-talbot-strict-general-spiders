function values(k,x,y) {
  let a0=3n+x, h=(k==1 ? 3n+3n*y : 3n), r=a0*h
  let N=(k==1 ? 6n*a0+(8n*a0-4n)*y : 8n*a0-4n+y)
  let m=N+r, g=N-r, u=r*(r-h)*(r-2n*h)
  let J=(m-h)*(m-2n*h)*(m-3n*h)*(m-4n*h)
  let z=N*(N-h), H=z*((m-3n*h)*(m-4n*h)+(r-h)*(N-2n*h))
  let a=g*(N-h)*(N-2n*h)+2n*u, v=r*g*(m-3n*h)
  let e=(r-h)*(m-4n*h), f=z+2n*r*(r-h)
  let P=9n*a*e*f+9n*z*v*e-2n*v*f*g*(m-3n*h)
  let Q=9n*u*e*f+3n*z*v*e, R0=6n*e*(r*(m-2n*h)+f)
  let R=v*R0, U=(k==1 ? 2n*r : r)
  let V=(k==1 ? 5n*N-4n*r+6n*h : N+2n*r+h)
  let L=U+V, Z=V*J-L*H, W=(a+v)*U-u*L
  let S=g*m*U*W*V*J, T=(m-2n*h)*L*L*r*N*Z
  let B=P*(r*V*J-(r*V-U*N)*H)-Q*m*V*J
  return [P, T*(P*U-Q*L) + h*R0*S*L,
    T*((m-2n*h)*B-R*g*(m-h)*Z) + h*R0*S*(m-2n*h)*m*V*J]
}
function coeff(v) {
  let b=v.map(t=>0n), f=1n, t=[1n]
  for(let j=0; v.length>0; j++) {
    if(v[0]%f!=0n) throw Error()
    for(let i=0; i<=j; i++) b[i]+=v[0]/f*t[i]
    v=v.slice(1).map((w,i)=>w-v[i])
    t=[0n,...t].map((w,i)=>w-BigInt(j)*(t[i]||0n))
    f*=BigInt(j+1)
  }
  return b
}
for(let k of [1,2]) for(let j of [0,1,2]) {
  let I=Array.from({length:[8,19,25][j]},(_,i)=>BigInt(i))
  let T=I.map(x=>coeff(I.map(y=>values(k,x,y)[j])))
  let a=I.flatMap(i=>coeff(T.map(row=>row[i])))
  if(a[0]<=0n || a.some(v=>v<0n)) throw Error()
  let b=a.filter(v=>v>0n)
  console.log(k,j+1,b.length,b.reduce((v,w)=>v<w?v:w))
}
