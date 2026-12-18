module

/- SPDX-License-Identifier: MIT -/
public import General.StrictEndpointArithmetic
public import General.StrictLayerMarginals

@[expose] public section

namespace General.Strict.Uniform.Constants

def variance (k : Constants) := k.r*k.N/(k.m*(k.m-1))
def W₀ (k : Constants) := k.U*k.Ω/(k.v*k.L₀^2)
def wStar (k : Constants) := (k.m-1)*k.Z/(k.m*k.V*k.J)
def eps (k : Constants) := (k.g/(k.m-2)) * k.W₀/(k.m*k.variance*k.wStar)

theorem wStar_eq (k : Constants) (hm : k.m ≠ 0) (hV : k.V ≠ 0) (hJ : k.J ≠ 0) :
    k.wStar = ((k.m-1)/k.N)*(k.dMax-k.affineDensity k.dMax)
    ∨ k.N = 0 := by
  by_cases hN : k.N = 0
  · exact Or.inr hN
  · left
    rw [dMax_sub_affineDensity_max k hm hV hJ]
    unfold wStar
    field_simp

theorem W₀_eq_spectral (k : Constants) (hL : k.L₀ ≠ 0) (hv : k.v ≠ 0)
    (hN : k.N ≠ 0) (hz : k.z ≠ 0) (hN2 : k.N-2 ≠ 0) :
    k.W₀ = k.dMin*((1+k.lam3)*k.dMin-k.lam3)/(k.s-k.lam3) := by
  have hd : k.denom3 ≠ 0 := mul_ne_zero hz hN2
  rw [s_sub_lam3 k hN hz hN2]
  have ha : k.a+k.v = k.denom3+k.u := by
    unfold a v denom3 z m g u
    ring
  unfold W₀ dMin Ω lam3
  rw [ha]
  field_simp

theorem eps_matches_polynomial (k : Constants)
    (hm : k.m ≠ 0) (hm1 : k.m-1 ≠ 0) (hm2 : k.m-2 ≠ 0)
    (hV : k.V ≠ 0) (hJ : k.J ≠ 0) (hL : k.L₀ ≠ 0)
    (hr : k.r ≠ 0) (hN : k.N ≠ 0) (hv : k.v ≠ 0) (hZ : k.Z ≠ 0) :
    k.R*k.eps = k.epsR := by
  unfold R eps variance W₀ wStar epsR S T₀
  field_simp

#print axioms W₀_eq_spectral
#print axioms eps_matches_polynomial

end General.Strict.Uniform.Constants
