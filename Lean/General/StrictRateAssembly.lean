module

/- SPDX-License-Identifier: MIT -/
public import General.StrictCoefficientProducts
public import General.StrictRecoveryArithmetic

@[expose] public section

namespace General.Strict.PathRates

/-- Algebra behind the ratio `s/p`, after a zero contribution to the
    numerator has been discarded if needed. -/
theorem denominator_bound {s num next prev D R : ℚ}
    (hs : 0 < s) (hnum : 0 < num) (hprev : 0 < prev) (hnext : 0 ≤ next)
    (hNum : num ≤ prev) (hD : D = num+next) (hR : R = s*(prev+next)) :
    R/prev ≤ s/(num/D) := by
  have hD' : 0 < D := by linarith
  have hn := hnum.ne'
  have hDne := hD'.ne'
  have hp := (div_pos hnum hD').ne'
  have he : s/(num/D) = s*D/num := by field_simp
  rw [he,hD,hR]
  apply (div_le_div_iff₀ hprev hnum).mpr
  have hh := mul_nonneg (sub_nonneg.mpr hNum) (mul_nonneg hs.le hnext)
  nlinarith only [hh]

/-- The six coefficient bounds appearing in the paper reduce the three
    candidate lower bounds to the two endpoint recovery inequalities. -/
theorem merge_denominator_rates {X Y H J s t B₁ B₂ B₃ : ℚ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : 2 ≤ s)
    (hH₁ : X*(B₁+1) ≤ H) (hH₂ : X*(B₂+2) ≤ H) (hH₃ : X*(B₃+8/5) ≤ H)
    (hJ₁ : Y*(B₁+3-t+(s-2)/20) ≤ J)
    (hJ₂ : Y*(B₂+5-t) ≤ J)
    (hJ₃ : Y*(B₃+4-t+s/10) ≤ J)
    (hRec₁ : (t-3-(s-2)/20)*Y ≤ X)
    (hRec₂ : B₃ ≤ B₂ → (t-5)*Y ≤ 2*X) :
    (X+Y)*max B₁ (max B₂ B₃) ≤ H+J := by
  have h₁ : (X+Y)*B₁ ≤ H+J := by nlinarith only [hH₁,hJ₁,hRec₁]
  have h₃ : (X+Y)*B₃ ≤ H+J := by
    have hsmall : t-4-s/10 ≤ t-3-(s-2)/20 := by linarith only [hs]
    have hh := (mul_le_mul_of_nonneg_right hsmall hY).trans hRec₁
    nlinarith only [hH₃,hJ₃,hh,hX]
  by_cases h : B₃ ≤ B₂
  · have h₂ : (X+Y)*B₂ ≤ H+J := by nlinarith only [hH₂,hJ₂,hRec₂ h]
    rw [max_eq_left h]
    rcases le_total B₁ B₂ with hh|hh
    · rwa [max_eq_right hh]
    · rwa [max_eq_left hh]
  · rw [max_eq_right (le_of_not_ge h)]
    rcases le_total B₁ B₃ with hh|hh
    · rwa [max_eq_right hh]
    · rwa [max_eq_left hh]

theorem recovery_B₂_merge {X Y₀ Y₁ : ℚ} {t : ℕ}
    (ht : 6 ≤ t) (hY₀ : 0 ≤ Y₀) (hY₁ : 0 ≤ Y₁)
    (h0 : ((t : ℚ)-1)*Y₀ ≤ X) (h1 : (2 : ℚ)^t*Y₁/15 ≤ X) :
    ((t : ℚ)-5)*(Y₀+Y₁) ≤ 2*X := by
  have hh : (15 : ℚ)*((t : ℚ)-5) ≤ (2 : ℚ)^t := by
    have hh := recovery_B₂_power t ht
    have hc := (show (0 : ℚ) ≤ (15 : ℚ)*(t-5 : ℕ) by positivity)
    have h' : (15 : ℚ)*(t-5 : ℕ) ≤ (2 : ℚ)^t := by exact_mod_cast hh
    simpa only [Nat.cast_sub (show 5 ≤ t by omega),Nat.cast_ofNat] using h'
  have hh' : ((t : ℚ)-5) ≤ (2 : ℚ)^t/15 := (le_div_iff₀ (by norm_num)).mpr (by linarith only [hh])
  have h2 := mul_le_mul_of_nonneg_right hh' hY₁
  have h3 := mul_le_mul_of_nonneg_right (show (t : ℚ)-5 ≤ (t : ℚ)-1 by linarith) hY₀
  nlinarith only [h0,h1,h2,h3,show (2 : ℚ)^t/15*Y₁ = (2 : ℚ)^t*Y₁/15 by ring]

theorem derivative_L2_global {w s : ℚ} (hs : 0 < s) (hw : 12*s/5 ≤ w) :
    s/15 ≤ (w-2*s)^2/w := by
  have hw0 : 0 < w := by linarith
  apply (le_div_iff₀ hw0).mpr
  have h1 : 0 ≤ w-12*s/5 := by linarith
  have h2 : 0 ≤ w-5*s/3 := by linarith
  have hP := mul_nonneg h1 h2
  nlinarith only [hP]

/-- Scalar derivation of the three H multipliers from the product bounds. -/
theorem initial_numerator_bounds {X H w n h e r A d S g : ℚ}
    (hX : 0 ≤ X) (hh : 0 ≤ h) (hs : S = r-h) (hW : n-2*h-e-1 ≤ w)
    (hW' : A+2*r+d-2*h-e-1 ≤ w) (hg : g ≤ (3*n-12*r)/5)
    (hrate₁ : X*(w-g-(S-1)+1) ≤ H)
    (hrate₂ : X*(w-2*(S-1)+1) ≤ H)
    (hrate₃ : X*(w-d-(8/5)*(S-1)+1) ≤ H) :
    X*((2*n+7*r)/5-h-e+1) ≤ H ∧
    X*(n-2*r-h-e+2) ≤ H ∧
    X*(A+2*r/5-h-e+8/5) ≤ H := by
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hs,hW,hg]) hX).trans hrate₁
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hs,hW,hh]) hX).trans hrate₂
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hs,hW',hh]) hX).trans hrate₃

/-- Scalar derivation of the three J multipliers, including the extra
    copy of the coefficient from `(1+z)J`. -/
theorem shortened_numerator_bounds {Y J w n h e r A d S g t : ℚ}
    (hY : 0 ≤ Y) (hh : 0 ≤ h) (hs : S = r-h) (hW : n-2*h-e-1-t ≤ w)
    (hW' : A+2*r+d-2*h-e-1-t ≤ w) (hg : g ≤ (3*n-12*r)/5)
    (hrate₁ : Y*(w-g-(19/20)*(S-2)+2) ≤ J)
    (hrate₂ : Y*(w-2*(S-2)+2) ≤ J)
    (hrate₃ : Y*(w-d-(3/2)*(S-2)+2) ≤ J) :
    Y*((2*n+7*r)/5-h-e+3-t+(S-2)/20) ≤ J ∧
    Y*(n-2*r-h-e+5-t) ≤ J ∧
    Y*(A+2*r/5-h-e+4-t+S/10) ≤ J := by
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hs,hW,hg]) hY).trans hrate₁
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hs,hW,hh]) hY).trans hrate₂
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hs,hW',hh]) hY).trans hrate₃

#print axioms denominator_bound
#print axioms merge_denominator_rates
#print axioms recovery_B₂_merge
#print axioms shortened_numerator_bounds

end General.Strict.PathRates
