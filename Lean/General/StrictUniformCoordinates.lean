module

/- SPDX-License-Identifier: MIT -/
public import General.StrictKneserEnergy

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

def uniformMean (r : ℕ) (f : Vec m) : ℚ := inner r (unitVec m r) f

def coordVec (r : ℕ) (i : Fin m) : Vec m := layerMono r {i}

def coordLinear (r : ℕ) (w : Fin m → ℚ) : Vec m :=
  ∑ i, w i • coordVec r i

theorem uniformMean_eq_average_empty (r : ℕ) (f : Vec m) :
    uniformMean r f = average r f (∅ : VertSet m) := by
  unfold uniformMean inner average
  have he : disjointLayer (∅ : VertSet m) r = uniformLayer m r := by
    simp [disjointLayer, uniformLayer]
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  simp [unitVec_apply_of_mem hA]

theorem uniformMean_layerMono (r : ℕ) (hr : r ≤ m) (S : VertSet m) :
    uniformMean r (layerMono r S) = fallingRatio m r S.card := by
  rw [uniformMean_eq_average_empty, average_layerMono]
  by_cases h : S.card ≤ r
  · have hh := average_monomial_falling (A := (∅ : VertSet m)) h (by simpa using hr)
    simpa [fallingRatio, prod_one_sub_coord] using hh
  · have hz : r.descFactorial S.card = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have hsum : (∑ A ∈ disjointLayer (∅ : VertSet m) r, monomial S A) = 0 := by
      apply Finset.sum_eq_zero
      intro A hA
      have ha := (Finset.mem_powersetCard.mp hA).2
      have hn : ¬ S ⊆ A := fun hs => h (ha ▸ Finset.card_le_card hs)
      simp [monomial, hn]
    simp [average, hsum, fallingRatio, hz]

theorem inner_layerMono_product (r : ℕ) (hr : r ≤ m) (S T : VertSet m) :
    inner r (layerMono r S) (layerMono r T) =
      fallingRatio m r (S ∪ T).card := by
  rw [← uniformMean_layerMono r hr (S ∪ T)]
  unfold uniformMean inner
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  have hr := mem_uniformLayer.mp hA
  simp only [layerMono,hr,ite_true,unitVec_apply_of_mem hA,one_mul,monomial,
    Finset.union_subset_iff]
  by_cases hs : S ⊆ A <;> by_cases ht : T ⊆ A <;> simp [hs,ht]

theorem inner_coordinates (r : ℕ) (hr : r ≤ m) (i j : Fin m) :
    inner r (coordVec r i) (coordVec r j) =
       if i = j then fallingRatio m r 1 else fallingRatio m r 2 := by
  rw [coordVec, coordVec, inner_layerMono_product r hr]
  by_cases h : i = j
  · subst j
    simp
  · have hh : ({i} ∪ {j} : VertSet m).card = 2 := by
      change (insert i {j} : VertSet m).card = 2
      rw [Finset.card_insert_of_notMem (by simpa using h)]
      simp
    rw [hh, ite_eq_right h]

/-- At every rank-r input the sum of all point indicators equals r. -/
theorem sum_coordVec (m r : ℕ) :
    (∑ i : Fin m, coordVec r i) = (r : ℚ) • unitVec m r := by
  classical
  funext A
  rw [Finset.sum_apply]
  by_cases hA : A.card = r
  · simp only [coordVec, layerMono, hA, ite_true, monomial, Finset.singleton_subset_iff,
      Pi.smul_apply, smul_eq_mul, unitVec_apply_of_mem (mem_uniformLayer.mpr hA), mul_one]
    rw [Finset.sum_boole]
    have hfilter : Finset.univ.filter (· ∈ A) = A := by ext i; simp
    rw [hfilter,hA]
  · simp [coordVec,layerMono,unitVec,hA]

theorem coordLinear_mem {r : ℕ} (w : Fin m → ℚ) :
    coordLinear r w ∈ degreeBelow m r 2 := by
  unfold coordLinear
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (layerMono_mem_degreeBelow (S := {i}) (by simp))

/-- Covariance against one coordinate, valid for arbitrary coefficients of
    sum zero. This is the variance constant in the paper. -/
theorem inner_coordLinear_coord {r : ℕ} {w : Fin m → ℚ}
    (hr : r ≤ m) (hw : (∑ i, w i) = 0) (j : Fin m) :
    inner r (coordLinear r w) (coordVec r j) =
      (fallingRatio m r 1 - fallingRatio m r 2) * w j := by
  classical
  unfold coordLinear
  rw [inner_sum_left]
  simp only [inner_smul_left, inner_coordinates r hr]
  have hs : ∀ i : Fin m,
      w i * (if i = j then fallingRatio m r 1 else fallingRatio m r 2) =
        w i * fallingRatio m r 2 +
          if i = j then w i * (fallingRatio m r 1 - fallingRatio m r 2) else 0 := by
    intro i
    by_cases h : i = j
    · simp [h]; ring
    · simp [h]
  simp_rw [hs]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul, zero_add]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [mul_comm]
  · intro i _ hi
    simp [hi]

/-- The uniform norm-squared of a centered coordinate-linear form. -/
theorem inner_coordLinear_self {r : ℕ} {w : Fin m → ℚ} (hr : r ≤ m) (hw : (∑ i, w i) = 0) :
    inner r (coordLinear r w) (coordLinear r w) =
      (fallingRatio m r 1 - fallingRatio m r 2) * (∑ i, w i ^ 2) := by
  conv => lhs; arg 3; unfold coordLinear
  rw [inner_sum_right]
  simp only [inner_smul_right, inner_coordLinear_coord hr hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring


theorem coord_mean (r : ℕ) (hr : r ≤ m) (i : Fin m) :
    uniformMean r (coordVec r i) = fallingRatio m r 1 := by
  simpa [coordVec] using uniformMean_layerMono r hr ({i} : VertSet m)

theorem fallingRatio_one (m r : ℕ) : fallingRatio m r 1 = (r : ℚ) / m := by
  simp [fallingRatio]

def coordVariance (m r : ℕ) : ℚ := fallingRatio m r 1 - fallingRatio m r 2

theorem coordVariance_pos {r : ℕ} (h0 : 0 < r) (hr : r < m) :
    0 < coordVariance m r := by
  have hm : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hn : (0 : ℚ) < (↑(m-1) : ℚ) := by exact_mod_cast (show 0 < m-1 by omega)
  have hdiv : (↑(r-1) : ℚ)/(↑(m-1) : ℚ) < 1 := (Rat.div_lt_iff hn).mpr (by
    simp only [one_mul]
    exact_mod_cast (show r-1 < m-1 by omega))
  have hp : (0 : ℚ) < (r : ℚ)/(m : ℚ) := by
    rw [div_eq_mul_inv]
    exact mul_pos (by exact_mod_cast h0) (Rat.inv_pos.mpr hm)
  have hs : fallingRatio m r 2 =
      ((↑(r-1) : ℚ)/(↑(m-1) : ℚ))*((r : ℚ)/(m : ℚ)) := by
    unfold fallingRatio
    rw [show (2 : ℕ) = 1+1 by decide, Nat.descFactorial_succ r 1, Nat.descFactorial_succ m 1,
      Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
    simp
  unfold coordVariance
  rw [fallingRatio_one, hs]
  have hmul := Rat.mul_lt_mul_of_pos_right hdiv hp
  grind

/-- Coefficients of the centered first-degree projection, obtained from
    the coordinate covariances of the original function. -/
def projectionWeights (r : ℕ) (f : Vec m) (i : Fin m) : ℚ :=
  (inner r f (coordVec r i) - uniformMean r f * fallingRatio m r 1) /
    coordVariance m r

theorem projectionWeights_sum_zero {r : ℕ} (hm : 0 < m) (f : Vec m) :
    (∑ i, projectionWeights r f i) = 0 := by
  unfold projectionWeights
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [← inner_sum_right, sum_coordVec, inner_smul_right,
    inner_swap r f (unitVec m r)]
  change ((r : ℚ) * uniformMean r f - (∑ _i : Fin m, uniformMean r f) * fallingRatio m r 1) *
    (coordVariance m r)⁻¹ = 0
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, fallingRatio_one]
  rw [show ((m : ℚ) * uniformMean r f) * ((r : ℚ)/(m : ℚ)) = (r : ℚ) * uniformMean r f by
    calc
      _ = uniformMean r f * (((r : ℚ)/(m : ℚ))*(m : ℚ)) := by ring
      _ = _ := by rw [Rat.div_mul_cancel hm',mul_comm]]
  simp

theorem coordLinear_mean_zero {r : ℕ} (hr : r ≤ m) {w : Fin m → ℚ}
    (hw : (∑ i, w i) = 0) : uniformMean r (coordLinear r w) = 0 := by
  unfold uniformMean coordLinear
  rw [inner_sum_right]
  simp only [inner_smul_right]
  change (∑ i, w i * uniformMean r (coordVec r i)) = 0
  simp_rw [coord_mean r hr]
  rw [← Finset.sum_mul, hw, zero_mul]

theorem inner_projection_coord {r : ℕ} (h0 : 0 < r) (hr : r < m) (f : Vec m)
    (j : Fin m) :
    inner r (coordLinear r (projectionWeights r f)) (coordVec r j) =
      inner r f (coordVec r j) - uniformMean r f * fallingRatio m r 1 := by
  rw [inner_coordLinear_coord hr.le (projectionWeights_sum_zero (by omega) f)]
  change coordVariance m r * projectionWeights r f j = _
  rw [projectionWeights, mul_comm, Rat.div_mul_cancel (ne_of_gt (coordVariance_pos h0 hr))]

/-- The formula really is the degree-one orthogonal projection: it lies
    in the degree-one layer, is orthogonal to constants, and removing it
    together with the mean leaves a residual orthogonal to all linear
    coordinate functions. -/
theorem degree_one_projection_spec {r : ℕ} (h0 : 0 < r) (hr : r < m) (f : Vec m) :
    let L := coordLinear r (projectionWeights r f)
    L ∈ degreeBelow m r 2 ∧
    (∀ g ∈ degreeBelow m r 1, inner r L g = 0) ∧
    (∀ g ∈ degreeBelow m r 2, inner r (f - uniformMean r f • unitVec m r - L) g = 0) := by
  classical
  let L := coordLinear r (projectionWeights r f)
  have hmean : uniformMean r L = 0 :=
    coordLinear_mean_zero hr.le (projectionWeights_sum_zero (by omega) f)
  have hu : inner r L (unitVec m r) = 0 := (inner_swap _ _ _).trans hmean
  change L ∈ degreeBelow m r 2 ∧
    (∀ g ∈ degreeBelow m r 1, inner r L g = 0) ∧
    (∀ g ∈ degreeBelow m r 2, inner r (f - uniformMean r f • unitVec m r - L) g = 0)
  refine ⟨coordLinear_mem _, ?_, ?_⟩
  · intro g hg
    rw [degreeBelow_one, Submodule.mem_span_singleton] at hg
    obtain ⟨c,hc⟩ := hg
    rw [← hc, inner_smul_right, hu, mul_zero]
  · let resid := f - uniformMean r f • unitVec m r - L
    have hc : degreeBelow m r 2 ≤ LinearMap.ker (uniformForm m r resid) := by
      apply Submodule.span_le.mpr
      rintro g ⟨S,hs,rfl⟩
      change inner r resid (layerMono r S) = 0
      have hh : S.card = 0 ∨ S.card = 1 := by omega
      rcases hh with hh | hh
      · have he : S = ∅ := Finset.card_eq_zero.mp hh
        rw [he]
        change inner r resid (unitVec m r) = 0
        rw [show resid = f - uniformMean r f • unitVec m r - L from rfl,
          inner_sub_left, inner_sub_left, inner_smul_left, inner_unit_self hr.le, hu]
        simp only [uniformMean, mul_one, sub_zero]
        rw [inner_swap r f (unitVec m r), sub_self]
      · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp hh
        change inner r resid (coordVec r j) = 0
        rw [show resid = f - uniformMean r f • unitVec m r - L from rfl,
          inner_sub_left, inner_sub_left, inner_smul_left,
          show inner r (unitVec m r) (coordVec r j) = fallingRatio m r 1 from coord_mean r hr.le j,
          show inner r L (coordVec r j) = _ from inner_projection_coord h0 hr f j]
        exact sub_self _
    intro g hg
    exact hc hg

#print axioms degree_one_projection_spec
#print axioms uniformMean_layerMono
#print axioms inner_coordLinear_coord
#print axioms inner_coordLinear_self

end General.Strict.Kneser
