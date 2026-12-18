module

/- SPDX-License-Identifier: MIT -/
public import General.StrictUniformSigns
public import General.StrictCombinedSpectrum

@[expose] public section

namespace General.Strict.Uniform

/- These rational definitions are the manuscript's unscaled forms. The
   integer certificate uses the exact same expressions at homogenizer 1. -/

structure Constants where
  r : ℚ
  N : ℚ
  low : Bool

namespace Constants

def m (k : Constants) := k.N + k.r
def g (k : Constants) := k.N - k.r
def u (k : Constants) := k.r*(k.r-1)*(k.r-2)
def J (k : Constants) := (k.m-1)*(k.m-2)*(k.m-3)*(k.m-4)
def z (k : Constants) := k.N*(k.N-1)
def H (k : Constants) := k.z*((k.m-3)*(k.m-4)+(k.r-1)*(k.N-2))
def a (k : Constants) := k.g*(k.N-1)*(k.N-2)+2*k.u
def v (k : Constants) := k.r*k.g*(k.m-3)
def e (k : Constants) := (k.r-1)*(k.m-4)
def f (k : Constants) := k.z+2*k.r*(k.r-1)
def P (k : Constants) := 9*k.a*k.e*k.f+9*k.z*k.v*k.e-2*k.v*k.f*k.g*(k.m-3)
def Q (k : Constants) := 9*k.u*k.e*k.f+3*k.z*k.v*k.e
def R₀ (k : Constants) := 6*k.e*(k.r*(k.m-2)+k.f)
def R (k : Constants) := k.v*k.R₀
def U (k : Constants) := if k.low then 2*k.r else k.r
def V (k : Constants) := if k.low then 5*k.N-4*k.r+6 else k.N+2*k.r+1
def L₀ (k : Constants) := k.U+k.V
def Z (k : Constants) := k.V*k.J-k.L₀*k.H
def Ω (k : Constants) := (k.a+k.v)*k.U-k.u*k.L₀
def S (k : Constants) := k.g*k.m*k.U*k.Ω*k.V*k.J
def T₀ (k : Constants) := (k.m-2)*k.L₀^2*k.r*k.N*k.Z
def X (k : Constants) := k.r*k.V*k.J-(k.r*k.V-k.U*k.N)*k.H
def b (k : Constants) := k.g*(k.m-1)/(k.N*(k.m-2))
def epsR (k : Constants) := k.R₀*k.S/k.T₀
def dMin (k : Constants) := k.U/k.L₀
def dMax (k : Constants) := 1-k.H/k.J
def affineDensity (k : Constants) (D : ℚ) := (k.U*k.N+(k.r*k.V-k.U*k.N)*D)/(k.m*k.V)
def phi (k : Constants) (D : ℚ) :=
  (k.P+k.R*k.b)*k.affineDensity D-k.Q-k.R*k.b*D+k.epsR
def P₂ (k : Constants) := k.T₀*(k.P*k.U-k.Q*k.L₀)+k.R₀*k.S*k.L₀
def P₃ (k : Constants) := k.T₀*((k.m-2)*(k.P*k.X-k.Q*k.m*k.V*k.J)-
  k.R*k.g*(k.m-1)*k.Z)+k.R₀*k.S*(k.m-2)*k.m*k.V*k.J

theorem affineDensity_min (k : Constants) (hm : k.m ≠ 0) (hV : k.V ≠ 0)
    (hL : k.L₀ ≠ 0) : k.affineDensity k.dMin = k.dMin := by
  have h1 : k.U*k.N*k.L₀+(k.r*k.V-k.U*k.N)*k.U = k.U*k.m*k.V := by
    unfold L₀ m
    ring
  unfold affineDensity dMin
  apply (div_eq_iff (mul_ne_zero hm hV)).mpr
  rw [show k.U*k.N+(k.r*k.V-k.U*k.N)*(k.U/k.L₀) =
        (k.U*k.N*k.L₀+(k.r*k.V-k.U*k.N)*k.U)/k.L₀ by field_simp]
  rw [h1]
  ring

theorem affineDensity_max (k : Constants) (hm : k.m ≠ 0) (hV : k.V ≠ 0)
    (hJ : k.J ≠ 0) : k.affineDensity k.dMax = k.X/(k.m*k.V*k.J) := by
  have hh : (k.U*k.N+(k.r*k.V-k.U*k.N)*(1-k.H/k.J))*k.J = k.X := by
    unfold X
    field_simp
    ring
  unfold affineDensity dMax
  apply (div_eq_iff (mul_ne_zero hm hV)).mpr
  rw [← hh]
  field_simp

theorem dMax_sub_affineDensity_max (k : Constants) (hm : k.m ≠ 0) (hV : k.V ≠ 0)
    (hJ : k.J ≠ 0) :
    k.dMax-k.affineDensity k.dMax = k.N*k.Z/(k.m*k.V*k.J) := by
  rw [affineDensity_max k hm hV hJ]
  have hh : (k.J-k.H)*(k.m*k.V)-k.X = k.N*k.Z := by
    unfold m X Z L₀
    ring
  unfold dMax
  rw [← hh]
  field_simp

theorem phi_min (k : Constants) (hm : k.m ≠ 0) (hV : k.V ≠ 0)
    (hL : k.L₀ ≠ 0) (hT : k.T₀ ≠ 0) : k.phi k.dMin = k.P₂/(k.T₀*k.L₀) := by
  unfold phi
  rw [affineDensity_min k hm hV hL]
  unfold dMin epsR P₂
  field_simp
  ring

theorem phi_max (k : Constants) (hm : k.m ≠ 0) (hV : k.V ≠ 0) (hJ : k.J ≠ 0)
    (hN : k.N ≠ 0) (hm2 : k.m-2 ≠ 0) (hT : k.T₀ ≠ 0) :
    k.phi k.dMax = k.P₃/(k.T₀*(k.m-2)*k.m*k.V*k.J) := by
  have hZ := dMax_sub_affineDensity_max k hm hV hJ
  unfold phi
  rw [show (k.P+k.R*k.b)*k.affineDensity k.dMax-k.Q-k.R*k.b*k.dMax+k.epsR =
      k.P*k.affineDensity k.dMax-k.Q-k.R*k.b*(k.dMax-k.affineDensity k.dMax)+k.epsR by ring]
  rw [hZ, affineDensity_max k hm hV hJ]
  unfold b epsR P₃
  field_simp

theorem phi_affine (k : Constants) (D x y : ℚ) :
    k.phi D * (y-x) = k.phi x * (y-D) + k.phi y * (D-x) := by
  unfold phi affineDensity
  simp only [div_eq_mul_inv]
  ring

theorem phi_pos_of_endpoints (k : Constants) {D : ℚ} (hx : k.dMin ≤ D) (hy : D ≤ k.dMax)
    (h1 : 0 < k.phi k.dMin) (h2 : 0 < k.phi k.dMax) : 0 < k.phi D := by
  by_cases h : D = k.dMin
  · simpa [h]
  · have hlt : k.dMin < D := lt_of_le_of_ne hx (Ne.symm h)
    have hxy : 0 < k.dMax-k.dMin := sub_pos.mpr (hlt.trans_le hy)
    have hp : 0 < k.phi D * (k.dMax-k.dMin) := by
      rw [phi_affine]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le (sub_nonneg.mpr hy))
        (mul_pos h2 (sub_pos.mpr hlt))
    exact pos_of_mul_pos_left hp hxy.le

theorem phi_nonpos_of_spectral (k : Constants) {D α β ε : ℚ}
    (hP : 0 < k.P) (hR : 0 < k.R) (hb : 0 < k.b) (hε : k.R*ε = k.epsR)
    (ha : k.affineDensity D ≤ α)
    (hβ : β ≤ k.b*(D-α)-ε)
    (hspectral : k.P*α ≤ k.Q+k.R*β) : k.phi D ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_left hβ hR.le
  have h2 := mul_le_mul_of_nonneg_left ha (add_nonneg hP.le (mul_nonneg hR.le hb.le))
  unfold phi
  rw [← hε]
  nlinarith only [h1,h2,hspectral]

theorem spectral_polynomial (k : Constants) {α β : ℚ}
    (hr : 0 < k.r) (he : 0 < k.e) (hf : 0 < k.f) (hv : 0 < k.v)
    (hCombined : (k.a*α-k.u)/k.v ≤
      ((k.z*(1-3*α)+2*k.r*(k.m-2)*β)/k.f)/3 + 2*β/3 +
        2*α/(9*(k.r*k.e/k.v))) :
    k.P*α ≤ k.Q+k.R*β := by
  have hd : 0 < 9*k.v*k.e*k.f := by positivity
  have hge : k.r*k.g*(k.m-3) = k.v := rfl
  have hMul := mul_le_mul_of_nonneg_right hCombined hd.le
  have hLeft : (k.a*α-k.u)/k.v*(9*k.v*k.e*k.f) =
      (k.a*α-k.u)*(9*k.e*k.f) := by field_simp
  have hRight : (((k.z*(1-3*α)+2*k.r*(k.m-2)*β)/k.f)/3 + 2*β/3 +
        2*α/(9*(k.r*k.e/k.v)))*(9*k.v*k.e*k.f) =
      (k.z*(1-3*α)+2*k.r*(k.m-2)*β)*(3*k.v*k.e) +
      6*β*k.v*k.e*k.f + 2*α*k.v*k.f*k.g*(k.m-3) := by
    rw [← hge] at hv ⊢
    have hg : k.g ≠ 0 := by
      intro h
      simp [h] at hv
    have hm : k.m-3 ≠ 0 := by
      intro h
      simp [h] at hv
    field_simp
    ring
  rw [hLeft,hRight] at hMul
  unfold P Q R R₀
  nlinarith only [hMul]

#print axioms phi_min
#print axioms phi_max
#print axioms spectral_polynomial

end Constants


open Constants

def paperConstants (r N : Int) : Constants :=
  ⟨(r : ℚ), (N : ℚ), decide (3*N < 8*r-4)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem certificate_cast (r N : Int) :
    let k := paperConstants r N
    let low := decide (3*N < 8*r-4)
    ((p1 r N : Int) : ℚ) = k.P ∧
    ((p2 low r N : Int) : ℚ) = k.P₂ ∧
    ((p3 low r N : Int) : ℚ) = k.P₃ := by
  by_cases h : 3*N < 8*r-4 <;>
    simp only [p1,p2,p3,paperConstants,h,decide_true,decide_false,polynomials,
      Id.run, pure,addForm,subForm,Cert.Form.eval,Constants.P,Constants.P₂,
      Constants.P₃,Constants.X,Constants.R,Constants.R₀,Constants.Q,Constants.T₀,
      Constants.S,Constants.Z,Constants.Ω,Constants.a,Constants.u,Constants.e,
      Constants.f,Constants.v,Constants.z,Constants.g,Constants.m,Constants.J,
      Constants.H,Constants.V,Constants.U,Constants.L₀, ↓reduceIte, pow_two,
      Int.cast_mul,Int.cast_add,Int.cast_sub, Int.cast_ofNat, Int.cast_one, one_mul, mul_one, Bool.false_eq_true, mul_assoc, true_and, eq_self]

theorem paper_constants_signed (r N : Int) (hr : 3 ≤ r) (hN : 2*r ≤ N) :
    let k := paperConstants r N
    0 < k.P ∧ 0 < k.P₂ ∧ 0 < k.P₃ := by
  let k := paperConstants r N
  obtain ⟨hp,hP₂,hP₃⟩ := uniform_polynomials_pos r N hr hN
  obtain ⟨e1,e2,e3⟩ := certificate_cast r N
  change 0 < k.P ∧ 0 < k.P₂ ∧ 0 < k.P₃
  rw [← e1,← e2,← e3]
  exact ⟨by exact_mod_cast hp,by exact_mod_cast hP₂,by exact_mod_cast hP₃⟩

/-- The end-of-section contradiction, once the spectral and star-density
    bounds have been normalized to the displayed constants. -/
theorem paper_endpoints_contradiction (r N : Int) (hr : 3 ≤ r) (hN : 2*r ≤ N)
    {D α β ε : ℚ}
    (hD : (paperConstants r N).dMin ≤ D) (hD' : D ≤ (paperConstants r N).dMax)
    (hZ : 0 < (paperConstants r N).Z)
    (hε : (paperConstants r N).R*ε = (paperConstants r N).epsR)
    (hα : (paperConstants r N).affineDensity D ≤ α)
    (hβ : β ≤ (paperConstants r N).b*(D-α)-ε)
    (hSpectral : (paperConstants r N).P*α ≤ (paperConstants r N).Q+(paperConstants r N).R*β) :
    False := by
  let k := paperConstants r N
  have hr' : (3 : ℚ) ≤ k.r := by dsimp [k,paperConstants]; exact_mod_cast hr
  have hn' : 2*k.r ≤ k.N := by dsimp [k,paperConstants]; exact_mod_cast hN
  have hrpos : 0 < k.r := by linarith
  have hnm : 0 < k.N := by linarith
  have hgb : 0 < k.g := by unfold g; linarith
  have hm : 8 < k.m := by unfold m; linarith
  have he : 0 < k.e := by unfold e; exact mul_pos (by linarith) (by linarith)
  have hz : 0 < k.z := by unfold z; exact mul_pos hnm (by linarith)
  have hf : 0 < k.f := by
    unfold f
    exact add_pos hz (mul_pos (mul_pos (by norm_num) hrpos) (by linarith))
  have hV : 0 < k.V := by unfold V; split <;> linarith
  have hU : 0 < k.U := by unfold U; split <;> linarith
  have hL : 0 < k.L₀ := add_pos hU hV
  have hJ : 0 < k.J := by
    unfold J
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hT : 0 < k.T₀ := by
    unfold T₀
    exact mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (sq_pos_of_pos hL)) hrpos) hnm) hZ
  have hR : 0 < k.R := by
    unfold R R₀ v
    exact mul_pos (mul_pos (mul_pos hrpos hgb) (by linarith))
      (mul_pos (mul_pos (by norm_num) he) (add_pos (mul_pos hrpos (by linarith)) hf))
  have hb : 0 < k.b := by unfold b; exact div_pos (mul_pos hgb (by linarith)) (mul_pos hnm (by linarith))
  obtain ⟨hp,hP₂,hP₃⟩ := paper_constants_signed r N hr hN
  have hm' : 0 < k.m := by linarith
  have hm2 : 0 < k.m-2 := by linarith
  have hmin : 0 < k.phi k.dMin := by
    rw [phi_min k hm'.ne' hV.ne' hL.ne' hT.ne']
    exact div_pos hP₂ (mul_pos hT hL)
  have hmax : 0 < k.phi k.dMax := by
    rw [phi_max k hm'.ne' hV.ne' hJ.ne' hnm.ne' hm2.ne' hT.ne']
    exact div_pos hP₃ (mul_pos (mul_pos (mul_pos (mul_pos hT hm2) hm') hV) hJ)
  exact (not_lt_of_ge (phi_nonpos_of_spectral k hp hR hb hε hα hβ hSpectral))
    (phi_pos_of_endpoints k hD hD' hmin hmax)

#print axioms certificate_cast
#print axioms paper_endpoints_contradiction


namespace Constants

def denom3 (k : Constants) := k.z*(k.N-2)
def s (k : Constants) := k.r/k.N
def lam2 (k : Constants) := k.r*(k.r-1)/k.z
def lam3 (k : Constants) := k.u/k.denom3

theorem s_sub_lam3 (k : Constants) (hN : k.N ≠ 0) (hz : k.z ≠ 0)
    (hN2 : k.N-2 ≠ 0) : k.s-k.lam3 = k.v/k.denom3 := by
  have he : k.r*(k.N-1)*(k.N-2)-k.u = k.v := by unfold u v g m; ring
  unfold s lam3
  rw [← he, sub_div]
  have hc : k.r*(k.N-1)*(k.N-2)/k.denom3 = k.r/k.N := by
    have hn1 : k.N-1 ≠ 0 := by intro h; exact hz (by simp [z,h])
    unfold denom3 z
    field_simp
  rw [hc]

theorem one_sub_s_add_lam3 (k : Constants) (hN : k.N ≠ 0) (hz : k.z ≠ 0)
    (hN2 : k.N-2 ≠ 0) : 1-k.s+2*k.lam3 = k.a/k.denom3 := by
  have he : k.g*(k.N-1)*(k.N-2)+2*k.u = k.a := rfl
  rw [← he, add_div, lam3, ← mul_div_assoc 2]
  have hc : k.g*(k.N-1)*(k.N-2)/k.denom3 = 1-k.s := by
    have hn1 : k.N-1 ≠ 0 := by intro h; exact hz (by simp [z,h])
    unfold denom3 z g s
    field_simp
  rw [hc]

theorem lam2_add_lam3 (k : Constants) (hz : k.z ≠ 0) (hN2 : k.N-2 ≠ 0) :
    k.lam2+k.lam3 = k.r*k.e/k.denom3 := by
  have he : k.r*(k.r-1)*(k.N-2)+k.u = k.r*k.e := by unfold e m u; ring
  rw [← he, add_div, lam3, lam2]
  have hc : k.r*(k.r-1)*(k.N-2)/k.denom3 = k.r*(k.r-1)/k.z := by
    unfold denom3
    field_simp
  rw [hc]

theorem one_add_lam2 (k : Constants) (hz : k.z ≠ 0) :
    1+2*k.lam2 = k.f/k.z := by
  unfold lam2 f
  field_simp

theorem s_add_lam2 (k : Constants) (hN : k.N ≠ 0) (hN1 : k.N-1 ≠ 0) :
    k.s+k.lam2 = k.r*(k.m-2)/k.z := by
  unfold s lam2 m z
  field_simp
  ring

/-- Convert the combined inequality in the spectral normalization into the
    polynomial inequality used by the existing certificate. -/
theorem normalize_combined (k : Constants) {α β : ℚ}
    (hr : 0 < k.r) (he : 0 < k.e) (hf : 0 < k.f) (hv : 0 < k.v)
    (hN : 2 < k.N)
    (hCombined : ((1-k.s+2*k.lam3)*α-k.lam3)/(k.s-k.lam3) ≤
      ((1-3*α+2*(k.s+k.lam2)*β)/(1+2*k.lam2))/3 + 2*β/3 +
        2*α/(9*((k.lam2+k.lam3)/(k.s-k.lam3)))) :
    k.P*α ≤ k.Q+k.R*β := by
  have hN0 : k.N ≠ 0 := by linarith
  have hN1 : k.N-1 ≠ 0 := by linarith
  have hN2 : k.N-2 ≠ 0 := by linarith
  have hz : k.z ≠ 0 := mul_ne_zero hN0 hN1
  have hd : k.denom3 ≠ 0 := mul_ne_zero hz hN2
  have hA : ((1-k.s+2*k.lam3)*α-k.lam3)/(k.s-k.lam3) = (k.a*α-k.u)/k.v := by
    rw [one_sub_s_add_lam3 k hN0 hz hN2, s_sub_lam3 k hN0 hz hN2, lam3]
    have hv' := hv.ne'
    field_simp
  have hB : (k.lam2+k.lam3)/(k.s-k.lam3) = k.r*k.e/k.v := by
    rw [lam2_add_lam3 k hz hN2, s_sub_lam3 k hN0 hz hN2]
    have hv' := hv.ne'
    field_simp
  have hC : (1-3*α+2*(k.s+k.lam2)*β)/(1+2*k.lam2) =
      (k.z*(1-3*α)+2*k.r*(k.m-2)*β)/k.f := by
    rw [s_add_lam2 k hN0 hN1, one_add_lam2 k hz]
    have hf' := hf.ne'
    field_simp
  rw [hA,hB,hC] at hCombined
  exact spectral_polynomial k hr he hf hv hCombined

#print axioms normalize_combined

end Constants

end General.Strict.Uniform
