module

/- SPDX-License-Identifier: MIT -/
public import General.StrictSlackConstants

@[expose] public section

namespace General.Strict.Uniform.Constants

def c (k : Constants) := k.U/k.V
def cFirst (k : Constants) := 2*k.r/(5*k.N-4*k.r+6)
def cSecond (k : Constants) := k.r/(k.N+2*k.r+1)

theorem c_is_max (r N : Int) (hr : 2 ≤ r) (hN : 2*r ≤ N) :
    let k := paperConstants r N
    k.c = max k.cFirst k.cSecond := by
  intro k
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hn' : 2*(r : ℚ) ≤ N := by exact_mod_cast hN
  have hd1 : 0 < 5*(N : ℚ)-4*r+6 := by linarith
  have hd2 : 0 < (N : ℚ)+2*r+1 := by linarith
  by_cases hb : 3*N < 8*r-4
  · have hb' : (3 : ℚ)*N < 8*(r : ℚ)-4 := by exact_mod_cast hb
    have hc : k.cSecond ≤ k.cFirst := by
      change (r : ℚ)/((N : ℚ)+2*r+1) ≤ 2*(r : ℚ)/(5*N-4*r+6)
      apply (div_le_div_iff₀ hd2 hd1).mpr
      nlinarith only [mul_nonneg (show 0 ≤ (r : ℚ) by linarith)
        (show 0 ≤ 8*(r : ℚ)-4-3*N by linarith)]
    rw [max_eq_left hc]
    simp [k,paperConstants,c,U,V,cFirst,hb]
  · have hb'' : 8*r-4 ≤ 3*N := le_of_not_gt hb
    have hb' : (8 : ℚ)*r-4 ≤ 3*(N : ℚ) := by exact_mod_cast hb''
    have hc : k.cFirst ≤ k.cSecond := by
      change 2*(r : ℚ)/(5*N-4*r+6) ≤ (r : ℚ)/((N : ℚ)+2*r+1)
      apply (div_le_div_iff₀ hd1 hd2).mpr
      nlinarith only [mul_nonneg (show 0 ≤ (r : ℚ) by linarith)
        (show 0 ≤ 3*(N : ℚ)-(8*(r : ℚ)-4) by linarith)]
    rw [max_eq_right hc]
    simp [k,paperConstants,c,U,V,cSecond,hb]

theorem uniform_c_range (r N : Int) (hr : 3 ≤ r) (hN : 2*r ≤ N) :
    let k := paperConstants r N
    0 < k.s ∧ k.s^2 ≤ k.c ∧ k.c < k.s ∧ k.s < 1 := by
  intro k
  have hr' : (3 : ℚ) ≤ r := by exact_mod_cast hr
  have hn' : 2*(r : ℚ) ≤ N := by exact_mod_cast hN
  have hd1 : 0 < 5*(N : ℚ)-4*r+6 := by linarith
  have hd2 : 0 < (N : ℚ)+2*r+1 := by linarith
  have hn0 : (0 : ℚ) < N := by linarith
  have hp : (0 : ℚ) < r := by linarith
  have hs : k.s = (r : ℚ)/N := rfl
  have hc : k.c = max k.cFirst k.cSecond := c_is_max r N (by omega) hN
  refine ⟨div_pos hp hn0,?_,?_,?_⟩
  · rw [hc]
    apply le_trans _ (le_max_left _ _)
    change ((r : ℚ)/N)^2 ≤ 2*(r : ℚ)/(5*N-4*r+6)
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hn0) hd1).mpr
    have hh : 0 ≤ ((N : ℚ)-2*r)*(2*N-r)+2*r*((r : ℚ)-3) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
    nlinarith only [mul_nonneg hh hp.le]
  · rw [hc,max_lt_iff,hs]
    constructor
    · change 2*(r : ℚ)/(5*N-4*r+6) < (r : ℚ)/N
      apply (div_lt_div_iff₀ hd1 hn0).mpr
      nlinarith only [mul_pos hp (show 0 < 3*(N : ℚ)-4*r+6 by linarith)]
    · change (r : ℚ)/((N : ℚ)+2*r+1) < (r : ℚ)/N
      exact div_lt_div_of_pos_left hp hn0 (by linarith)
  · rw [hs]
    exact (Rat.div_lt_iff hn0).mpr (by linarith)

theorem uniform_lam_range (r N : Int) (hr : 3 ≤ r) (hN : 2*r ≤ N) :
    let k := paperConstants r N
    0 < k.lam2 ∧ 0 ≤ k.lam3 ∧ k.lam3 < k.c ∧ k.lam3 < k.s := by
  intro k
  have hr' : (3 : ℚ) ≤ k.r := by dsimp [k,paperConstants]; exact_mod_cast hr
  have hn' : 2*k.r ≤ k.N := by dsimp [k,paperConstants]; exact_mod_cast hN
  have hn : 0 < k.N := by linarith
  have hN1 : 0 < k.N-1 := by linarith
  have hN2 : 0 < k.N-2 := by linarith
  have hz : 0 < k.z := mul_pos hn hN1
  have hd : 0 < k.denom3 := mul_pos hz hN2
  have h2 : 0 < k.lam2 := div_pos (mul_pos (by linarith) (by linarith)) hz
  have h3 : 0 ≤ k.lam3 := div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hd.le
  obtain ⟨hs,hcs,hc,h1⟩ := uniform_c_range r N hr hN
  change 0 < k.s at hs
  change k.s^2 ≤ k.c at hcs
  change k.c < k.s at hc
  change k.s < 1 at h1
  have hA : (k.r-1)/(k.N-1) ≤ k.s := by
    unfold s
    apply (div_le_div_iff₀ hN1 hn).mpr
    linarith only [hn', hr', show k.N-k.r ≥ 0 by linarith,
      show (k.r-1)*k.N-k.r*(k.N-1) = k.r-k.N by ring]
  have hB : (k.r-2)/(k.N-2) ≤ k.s := by
    unfold s
    apply (div_le_div_iff₀ hN2 hn).mpr
    linarith only [show k.N-k.r ≥ 0 by linarith,
      show (k.r-2)*k.N-k.r*(k.N-2) = 2*(k.r-k.N) by ring]
  have hC : k.lam3 = k.s*((k.r-1)/(k.N-1))*((k.r-2)/(k.N-2)) := by
    unfold lam3 denom3 z s u
    field_simp
  have hprod : k.lam3 ≤ k.s^3 := by
    rw [hC, pow_succ, pow_two]
    have hA' := mul_le_mul_of_nonneg_left hA hs.le
    have hB' : 0 ≤ (k.r-2)/(k.N-2) := div_nonneg (by linarith) hN2.le
    exact mul_le_mul hA' hB hB' (mul_nonneg hs.le hs.le)
  have hcub : k.s^3 < k.s^2 := by
    have hx := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hs)
    nlinarith only [hx]
  have hX := hprod.trans_lt (hcub.trans_le hcs)
  exact ⟨h2,h3,hX,hX.trans hc⟩

theorem affineDensity_of_large {k : Constants} {α D G : ℚ}
    (hm : 0 < k.m) (hN : 0 < k.N) (hV : 0 < k.V)
    (hα : α = (k.r/k.m)*D+(k.N/k.m)*G)
    (hLarge : k.c*(1-D) ≤ G) :
    k.affineDensity D ≤ α := by
  have h := mul_le_mul_of_nonneg_left hLarge (div_nonneg hN.le hm.le)
  have he : k.affineDensity D = (k.r/k.m)*D+(k.N/k.m)*(k.c*(1-D)) := by
    unfold affineDensity c
    field_simp
    ring
  rw [hα,he]
  linarith only [h]

theorem affineDensity_bounds {k : Constants} {α D : ℚ}
    (hm : 0 < k.m) (hN : 0 < k.N) (hV : 0 < k.V) (hU : 0 < k.U)
    (hc : k.c < k.s)
    (hαD : α ≤ D) (hLarge : k.affineDensity D ≤ α) :
    k.dMin ≤ D ∧ k.dMin ≤ α := by
  have hL : 0 < k.L₀ := add_pos hU hV
  have hp : 0 < k.r*k.V-k.U*k.N := by
    unfold c s at hc
    exact sub_pos.mpr ((div_lt_div_iff₀ hV hN).mp hc)
  have hD : k.dMin ≤ D := by
    have hd := (div_le_iff₀ (mul_pos hm hV)).mp (hLarge.trans hαD)
    unfold c at hc
    apply (div_le_iff₀ hL).mpr
    unfold L₀
    have ht : k.N*(k.U-D*(k.U+k.V)) ≤ 0 := by
      have hh : k.N*(k.U-D*(k.U+k.V)) =
          k.U*k.N+(k.r*k.V-k.U*k.N)*D-D*(k.m*k.V) := by unfold m; ring
      rw [hh]
      exact sub_nonpos.mpr hd
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ht hN)
  refine ⟨hD,?_⟩
  have ha : k.affineDensity k.dMin ≤ k.affineDensity D := by
    unfold affineDensity
    have hh := mul_le_mul_of_nonneg_left hD hp.le
    exact div_le_div_of_nonneg_right (by linarith only [hh]) (mul_pos hm hV).le
  rw [affineDensity_min k hm.ne' hV.ne' hL.ne'] at ha
  exact ha.trans hLarge

#print axioms uniform_c_range
#print axioms uniform_lam_range
#print axioms affineDensity_bounds

end General.Strict.Uniform.Constants
