module

/- SPDX-License-Identifier: MIT -/
public import General.StrictSeriesForest

@[expose] public section

namespace General.Strict.PathRates

open Finset

theorem rate_from_count_budget {s num next prev D B : ℚ}
    (hs : 0 < s) (hD : 0 < D) (hB : 0 < B) (hnum : 0 ≤ num) (hnext : 0 ≤ next)
    (hn : num ≤ prev) (hd : num+next ≤ D) (hRate : B*prev ≤ s*(prev+next)) :
    num/D ≤ s/B := by
  apply (div_le_div_iff₀ hD hB).mpr
  by_cases he : num = 0
  · rw [he,zero_mul]
    exact mul_nonneg hs.le hD.le
  have hp : 0 < prev := (lt_of_le_of_ne hnum (Ne.symm he)).trans_le hn
  apply le_of_mul_le_mul_right _ hp
  have hr := mul_le_mul_of_nonneg_right hRate hnum
  have h1 := mul_nonneg (sub_nonneg.mpr hn) (mul_nonneg hs.le hnext)
  have h2 := mul_le_mul_of_nonneg_right hd (mul_nonneg hs.le hp.le)
  nlinarith only [hr,h1,h2]

/-- Parameters and the width bounds needed for the first-shortened forest
    in the quantitative rate estimate. -/
structure RateBudget {m : ℕ} (w l : Fin m → ℕ) (s : ℕ) (n A r h e : ℚ) : Prop where
  positiveRank : 0 < s
  nonnegIn : 0 ≤ h
  rank : (s : ℚ) = r-h
  lengths : ∀ j, w j ≤ l j
  lowerWidth : n-2*h-e-1 ≤ forestWidth w
  lowerBySelected : A+2*r+forestDelta l-2*h-e-1 ≤ forestWidth w
  lowerGrowth : 2*(s : ℚ)+forestDelta l ≤ forestWidth w
  lowerGrowthB2 : bound3 A r h e ≤ bound2 n r h e → 12*(s : ℚ)/5 ≤ forestWidth w
  gainBound : forestGain l ≤ (3*n-12*r)/5
  positiveBound : 0 < targetBound n A r h e

/-- Finish the principal-only case, including a discarded hub term whose
    contribution to the numerator is zero. -/
theorem principal_rate {m s : ℕ} {w l : Fin m → ℕ} {n A r h e num D : ℚ}
    (hBudget : RateBudget w l s n A r h e) (hD : 0 < D)
    (hnum : 0 ≤ num) (hn : num ≤ forestCoeff w (s-1))
    (hd : num+forestCoeff w s ≤ D) :
    num/D ≤ (s : ℚ)/targetBound n A r h e := by
  exact rate_from_count_budget (by exact_mod_cast hBudget.positiveRank) hD hBudget.positiveBound
    hnum (forestCoeff_nonneg _ _) hn hd (forest_single_rate_bound hBudget.positiveRank
      hBudget.nonnegIn hBudget.rank hBudget.lengths hBudget.lowerWidth hBudget.lowerBySelected
      hBudget.gainBound)

/-- Finish the mixed case. Here v is the effective second forest after
    the first shortening, so each of its paths is strictly shorter than
    the original leg, and it is obtained from w by removing endpoints. -/
theorem mixed_rate {m s : ℕ} {w v l : Fin m → ℕ} {T : Finset (Fin m)} {n A r h e num D : ℚ}
    (hBudget : RateBudget w l s n A r h e) (hD : 0 < D)
    (hv : ∀ j, v j+1 ≤ l j)
    (hEnds : ∀ j, w j = v j + if j ∈ T then 1 else 0)
    (hnum : 0 ≤ num)
    (hn : num ≤ forestCoeff w (s-1) + seriesShift (forestCoeff v) (s-1))
    (hd : num+forestCoeff w s+seriesShift (forestCoeff v) s ≤ D) :
    num/D ≤ (s : ℚ)/targetBound n A r h e := by
  by_cases h1 : s=1
  · subst s
    simp only [Nat.reduceSub,seriesShift,add_zero] at hn hd
    apply principal_rate hBudget hD hnum hn
    exact (le_add_of_nonneg_right (forestCoeff_nonneg _ _)).trans hd
  · let q := s-2
    have he : s=q+2 := by dsimp [q]; have := hBudget.positiveRank; omega
    have hsQ : (s : ℚ) = (q : ℚ)+2 := by rw [he,Nat.cast_add,Nat.cast_ofNat]
    have hA := forest_mixed_rate_bound (q:=q) hBudget.nonnegIn
      (hsQ ▸ hBudget.rank) hBudget.lengths hv hEnds hBudget.lowerWidth hBudget.lowerBySelected
      (hsQ ▸ hBudget.lowerGrowth) (fun h => hsQ ▸ hBudget.lowerGrowthB2 h) hBudget.gainBound
    have hj : s-1 = q+1 := by omega
    rw [hj] at hn
    change num ≤ forestCoeff w (q+1) + forestCoeff v q at hn
    rw [he] at hd
    change num+forestCoeff w (q+2)+forestCoeff v (q+1) ≤ D at hd
    rw [hsQ]
    exact rate_from_count_budget (by positivity) hD hBudget.positiveBound hnum
      (add_nonneg (forestCoeff_nonneg _ _) (forestCoeff_nonneg _ _)) hn
      (by linarith only [hd]) hA

#print axioms principal_rate
#print axioms mixed_rate

end General.Strict.PathRates
