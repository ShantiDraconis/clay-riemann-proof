# Finite DN positivity — paper proof

For the concrete DN in BaezDuarte/Defs.lean, V_N is the finite-dimensional span of rho_k in L2(0,infty), hence closed. Each generator belongs to L2: bounded on (0,1), and equal to 1/(kt) on (1,infty). If DN=0, chi belongs to V_N. On t>1 the a.e. identity forces sum c_k/k=0. Substituting x=1/t, on every interval (m,m+1), m>=1, the identity forces sum c_k floor(x/k)=-1. On (1,2) this yields c_1=-1. Across any prime p>N with p>=2 the jump is c_1, but both adjacent interval values equal -1, forcing c_1=0, contradiction. For N=0 the residual is exactly 1. Thus every finite DN is strictly positive. The zero set of finite DN is empty. This is a paper proof, not a newly compiled Lean certificate.

DN antitone and nonnegative imply Dinf=inf DN exists. Finite positivity does not imply Dinf=0 or Dinf>0. RH equivalence is documented in BaezDuarteGap.lean. No global closure claimed.

FINITE_ZERO_SET_EMPTY_PAPER=true
FINITE_ZERO_SET_EMPTY_LEAN=unverified
OPEN_MATH=true
CLOSED_MATH=false
OPEN_BRIDGE=true
CLOSED_BRIDGE=false
FAIL_CLOSED=true
FAIL_OPEN=false
