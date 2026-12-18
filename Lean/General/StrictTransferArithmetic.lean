module

/- SPDX-License-Identifier: MIT -/
public import Init.Data.Rat.Lemmas
public import Init.GrindInstances.Ring.Rat
public import Init.Grind.Ordered.Rat

@[expose] public section

namespace General.Strict

/-- Scalar conclusion of the transfer lemma. The probabilistic comparison
    and the uniform-layer estimate provide the hypotheses. -/
theorem transfer_scalar
    {q pi best D G eta : Rat}
    (hpi : pi ≤ best) (hbest : best < 1)
    (hDG : G ≤ D) (hD : D ≤ 1)
    (hc : q ≤ pi*D+(1-pi)*G)
    (hg : G ≤ eta*(1-D))
    (hgs : D < 1 → G < eta*(1-D))
    (heta : (1-best)*eta ≤ best) :
    q ≤ best ∧ (q = best → D = 1) := by
  have hd : 0 ≤ D-G := (Rat.le_iff_sub_nonneg _ _).mp hDG
  have hdiff : 0 ≤ (best-pi)*(D-G) :=
    Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hpi) hd
  have hw : q ≤ best*D+(1-best)*G := by grind
  have hremain : 0 < 1-best := by grind
  have hb₁ := Rat.mul_le_mul_of_nonneg_left hg (by grind : 0 ≤ 1-best)
  have hb₂ := Rat.mul_le_mul_of_nonneg_right heta (by grind : 0 ≤ 1-D)
  have hle : q ≤ best := by grind
  refine ⟨hle, ?_⟩
  intro heq
  by_cases hn : D < 1
  · have hh := Rat.mul_lt_mul_of_pos_left (hgs hn) hremain
    grind
  · grind

/-- At D=1 the outside conditional density vanishes, provided it is nonnegative. -/
theorem outside_zero_of_full {D G eta : Rat}
    (hD : D = 1) (hG : 0 ≤ G) (hg : G ≤ eta*(1-D)) : G = 0 := by
  subst D
  have hzero : (1 : Rat) - 1 = 0 := by grind
  rw [hzero, Rat.mul_zero] at hg
  grind

/-- An affine expression positive at both ends is positive throughout
    the interval. This is the final interpolation step in the uniform estimate. -/
theorem affine_positive_between_rat {a b d lo hi : Rat}
    (hlo : lo ≤ d) (hhi : d ≤ hi)
    (h₁ : 0 < a*lo+b) (h₂ : 0 < a*hi+b) : 0 < a*d+b := by
  by_cases h : 0 ≤ a
  · have hm := Rat.mul_le_mul_of_nonneg_left hlo h
    grind
  · have hm := Rat.mul_le_mul_of_nonneg_left hhi (by grind : 0 ≤ -a)
    grind

/-- The selected-coordinate marginal lower bound implies the two
    cross-multiplied threshold bounds used in the transfer argument. -/
theorem marginal_thresholds {r n m best : Rat}
    (hr : 0 < r) (hn : r < n+1)
    (h₁ : 2*n+7*r-4 ≤ 5*m) (h₂ : n-2*r ≤ m)
    (hbest : 0 ≤ best)
    (hMarginal : r/(n+1) ≤ best) :
    (1-best)*(2*r/(5*(m-r)-4*r+6)) ≤ best ∧
    (1-best)*(r/((m-r)+2*r+1)) ≤ best := by
  have hn' : 0 < n+1 := by grind
  have hnum := Rat.mul_le_mul_of_nonneg_right hMarginal (Rat.le_of_lt hn')
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hn')] at hnum
  have hden₁ : 0 < 5*(m-r)-4*r+6 := by grind
  have hden₂ : 0 < (m-r)+2*r+1 := by grind
  have hb₁ := Rat.mul_le_mul_of_nonneg_left
    (by grind : 2*(n+1-r) ≤ 5*(m-r)-4*r+6) hbest
  have hb₂ := Rat.mul_le_mul_of_nonneg_left
    (by grind : n+1-r ≤ (m-r)+2*r+1) hbest
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hden₁
    rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hden₁)]
    grind
  · apply Rat.le_of_mul_le_mul_right _ hden₂
    rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hden₂)]
    grind

#print axioms transfer_scalar
#print axioms marginal_thresholds
#print axioms affine_positive_between_rat

end General.Strict
