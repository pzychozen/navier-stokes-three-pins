"""Exact algebra checks for Paper II. Run with Python and SymPy, no fitting."""
import sympy as sy

s, z = sy.symbols("s z", real=True)
r = sy.Symbol("r", positive=True)
a, w, nu, L = sy.symbols("a w nu L", positive=True)


def zero(expr):
    assert sy.simplify(sy.expand(expr)) == 0, expr


def cylindrical():
    # Differentiate with r and physical z independent, then compare to (s,z).
    # A general quadratic has arbitrary value, first and second derivatives at any point.
    jet = lambda k: sum(v*t for v,t in zip(sy.symbols(k+"0:6"), (1,s,z,s*s,s*z,z*z)))
    P, Q = jet("p"), jet("q")
    R = lambda f: f.subs(s, r**2+z**2)
    psi = r**2*R(P)
    ur, uz = -psi.diff(z)/r, psi.diff(r)/r
    zero((r*ur).diff(r)/r+uz.diff(z))
    zero(2*r*ur+2*z*uz-R(4*z*P-2*(s-z**2)*P.diff(z)))
    zero(uz-R(2*P+2*(s-z**2)*P.diff(s)))
    op = lambda f: 4*s*f.diff(s,2)+10*f.diff(s)+4*z*f.diff(s,z)+f.diff(z,2)
    zero((ur.diff(z)-uz.diff(r))/r+R(op(P)))
    swirl = r*R(Q)
    zero((swirl.diff(r,2)+swirl.diff(r)/r+swirl.diff(z,2)-swirl/r**2)/r-R(op(Q)))
    zero((swirl**2/r).diff(z)/r-R((Q**2).diff(z)+2*z*(Q**2).diff(s)))
    g = sy.exp(-s/L**2)
    fg = a*z*g
    qg = w*g
    F = -(r**2*R(fg)).diff(z)/r
    # Evaluate directly at the stagnation ring, where meridional advection vanishes.
    ring = {r:L, z:L/sy.sqrt(2)}
    zero(F.subs(ring))
    zero((r**2*R(fg)).diff(r).subs(ring))
    zero((-nu*r*R(op(qg))).subs(ring)-4*nu*w*sy.exp(-sy.Rational(3,2))/L)
    print("Cylindrical identities and force at the ring verified.")


def angular():
    # Use numerical degrees, symbolic derivatives and all lower coefficients.
    for n in range(7):
        polys = []
        for k in "abc":
            polys.append(sum(sy.Function(k+str(j))(s)*z**j for j in range(n+1)))
        p, h, q = polys
        A, B, C = (v.coeff(z,n) for v in polys)
        V = (4*z*p-2*(s-z**2)*p.diff(z), 2*p+2*(s-z**2)*p.diff(s))
        top = lambda f: sy.expand(f).coeff(z,2*n+1)
        adv = lambda f: sum(t*f.diff(k) for t,k in zip(V,(s,z)))
        zero(top(adv(h)-(q**2).diff(z)-2*z*(q**2).diff(s))-
             2*((n+2)*A*B.diff(s)-n*A.diff(s)*B-(C**2).diff(s)))
        zero(top(adv(q)-2*(p.diff(z)+2*z*p.diff(s))*q)-
             2*(n+2)*(A*C.diff(s)-C*A.diff(s)))
        d = 2*n+5
        b = -(4*s*p.diff(s,2)+10*p.diff(s)+4*z*p.diff(s,z)+p.diff(z,2))
        ar = A.subs(s,r**2)
        zero(sy.expand(b).coeff(z,n).subs(s,r**2)+ar.diff(r,2)+(d-1)*ar.diff(r)/r)
    n = sy.Symbol("n")
    d = 2*n+5
    f, c = (sy.Function(k)(r) for k in ("a","c"))
    b = -f.diff(r,2)-(d-1)*f.diff(r)/r
    defect = (n+2)*f*b.diff(r)-n*b*f.diff(r)-(c**2).diff(r)
    J = (n+2)*f*b-c*c+(n+1)*f.diff(r)**2
    zero(r*(J.diff(r)-defect)+2*(n+1)*(d-1)*f.diff(r)**2)
    boundary = (r**7*J+21*r**6*f*f.diff(r)).subs({n:1,c:0})
    zero((boundary.diff(r)-11*r**6*f.diff(r)**2-r**7*defect.subs({n:1,c:0})).doit())
    print("Angular degrees 0..6 and general radial identity verified.")


def twins(radii, lam=3):
    """Match energy and enstrophy by a two-moment correction, all data rational."""
    assert lam > 0 and all(q>0 and isinstance(q,sy.Rational) for q in radii)
    poly = s*sy.prod((1-s/q**2)**2 for q in radii)
    # Integral with density s^(3/2) exp(-(lam+1)s), divided by its total.
    def moment(p):
        return sum(c*sy.rf(sy.Rational(5,2),j)/(lam+1)**j
                   for (j,),c in sy.Poly(p,s).terms())
    m = [moment(poly*s**i) for i in range(4)]
    det = m[1]*m[3]-m[2]**2
    assert det>0
    f, g = (m[1]*m[2]-m[0]*m[3])/det, (m[0]*m[2]-m[1]**2)/det
    P = poly*(1+f*s+g*s**2)
    D = P*sy.exp(-lam*s)
    zero(moment(P))
    zero(moment((4*s-10)*P))
    zero(D.subs(s,0))
    zero(D.diff(s).subs(s,0)-1)
    for q in radii:
        zero(D.subs(s,q*q))
        zero(D.diff(s).subs(s,q*q))
    for sign in (1,-1):
        W = sy.exp(-s)+sign*D
        # Cartesian vorticity, independent of the transformed equation.
        x,y = sy.symbols("x y")
        X = sy.Matrix([x,y,z])
        E = sy.exp(-s)
        U = sy.Matrix([-x*(1-2*z*z)*E/2-y*W, -y*(1-2*z*z)*E/2+x*W,
                       z*(1-x*x-y*y)*E]).subs(s,X.dot(X))
        G = U.jacobian(X)
        omega_z = G[1,0]-G[0,1]
        origin = {x:0,y:0,z:0}
        assert G.subs(origin)==sy.Matrix([[-sy.S.Half,-1,0],[1,-sy.S.Half,0],[0,0,1]])
        rate = (omega_z+sum(omega_z.diff(k,2) for k in X)/10).subs(origin)/2
        zero(rate-sign)
    print(f"Radii {radii}, lambda={lam}, f={f}, g={g}, center rates +1 and -1")
    return f,g


if __name__=="__main__":
    cylindrical()
    angular()
    for rs in [(sy.S.One,sy.Rational(21,25)), (sy.S.One,sy.Rational(39,50)),
               (sy.S.One,sy.Rational(1,2),sy.Rational(1,4))]:
        twins(rs)
