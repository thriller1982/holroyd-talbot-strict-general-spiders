module

/- SPDX-License-Identifier: MIT -/
public import General.StrictThirdEstimate

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

theorem coord_triple_kernel (r : ℕ) (hr : r ≤ m) (i k j : Fin m) :
    inner r (coordVec r i * coordVec r k) (coordVec r j) =
    fallingRatio m r 3 +
    (fallingRatio m r 2 - fallingRatio m r 3) *
      ((if i = k then 1 else 0) + (if i = j then 1 else 0) + (if k = j then 1 else 0)) +
    (fallingRatio m r 1 - 3 * fallingRatio m r 2 + 2 * fallingRatio m r 3) *
      (if i = j ∧ k = j then 1 else 0) := by
  rw [coordVec, coordVec, coordVec, layerMono_mul, inner_layerMono_product r hr]
  have hu : (({i} ∪ {k}) ∪ {j} : VertSet m) = insert i (insert k {j}) := by ext x; simp
  rw [hu]
  by_cases hkj : k = j
  · subst k
    by_cases hij : i = j
    · subst i
      simp
      ring
    · rw [show (insert i (insert j {j}) : VertSet m).card = 2 by simp [Finset.card_insert_of_notMem, hij]]
      simp [hij]
  · by_cases hik : i = k
    · subst i
      rw [Finset.insert_idem, Finset.card_insert_of_notMem (by simpa using hkj)]
      simp [hkj]
    · by_cases hij : i = j
      · subst i
        rw [Finset.insert_eq_of_mem (by simp), Finset.card_insert_of_notMem (by simpa using hkj)]
        simp [hik, hkj]
      · rw [Finset.card_insert_of_notMem (by simp [hik,hij]),
            Finset.card_insert_of_notMem (by simpa using hkj)]
        simp [hik,hij,hkj]

theorem coordLinear_square_expand {r : ℕ} (w : Fin m → ℚ) :
    coordLinear r w * coordLinear r w =
      ∑ i, ∑ k, (w i * w k) • (coordVec r i * coordVec r k) := by
  funext A
  simp only [coordLinear, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Exact third mixed moment of a centered linear form and one coordinate. -/
theorem inner_coordLinear_sq_coord {r : ℕ} (hr : r ≤ m) {w : Fin m → ℚ}
    (hw : (∑ i, w i) = 0) (j : Fin m) :
    inner r (coordLinear r w * coordLinear r w) (coordVec r j) =
      (fallingRatio m r 1 - 3 * fallingRatio m r 2 + 2 * fallingRatio m r 3) * w j ^ 2 +
      (fallingRatio m r 2 - fallingRatio m r 3) * (∑ i, w i ^ 2) := by
  classical
  have hd : (∑ i : Fin m, ∑ k : Fin m, w i * w k * (if i = k then 1 else 0)) =
      ∑ i, w i ^ 2 := by simp [mul_ite, pow_two]
  have hi : (∑ i : Fin m, ∑ k : Fin m, w i * w k * (if i = j then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i = j <;> simp [h, ← Finset.mul_sum, hw]
  have hk : (∑ i : Fin m, ∑ k : Fin m, w i * w k * (if k = j then 1 else 0)) = 0 := by
    simp [mul_ite, ← Finset.sum_mul, hw]
  have hb : (∑ i : Fin m, ∑ k : Fin m, w i * w k * (if i = j ∧ k = j then 1 else 0)) =
      w j ^ 2 := by
    simp [ite_and, mul_ite, pow_two]
  rw [coordLinear_square_expand, inner_sum_left]
  simp_rw [inner_sum_left, inner_smul_left, coord_triple_kernel r hr]
  let p := fallingRatio m r 1
  let q := fallingRatio m r 2
  let t := fallingRatio m r 3
  have he (i k : Fin m) :
      w i * w k * (t + (q-t) * ((if i = k then 1 else 0) + (if i = j then 1 else 0) +
        (if k = j then 1 else 0)) + (p-3*q+2*t) * (if i = j ∧ k = j then 1 else 0)) =
      t * (w i * w k) + (q-t) * (w i * w k * (if i = k then 1 else 0)) +
      (q-t) * (w i * w k * (if i = j then 1 else 0)) +
      (q-t) * (w i * w k * (if k = j then 1 else 0)) +
      (p-3*q+2*t) * (w i * w k * (if i = j ∧ k = j then 1 else 0)) := by ring
  change (∑ i : Fin m, ∑ k : Fin m, w i * w k * (t + (q-t) * ((if i = k then 1 else 0) + (if i = j then 1 else 0) + (if k = j then 1 else 0)) + (p-3*q+2*t) * (if i = j ∧ k = j then 1 else 0))) = (p-3*q+2*t) * w j ^ 2 + (q-t) * (∑ i, w i ^ 2)
  simp_rw [he, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  rw [hd, hi, hk, hb, hw]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  ring

theorem first_square_ratio {r : ℕ} (hm : 3 ≤ m) (hr : 3 ≤ r) :
    fallingRatio m r 1 - 3 * fallingRatio m r 2 + 2 * fallingRatio m r 3 =
      coordVariance m r * (((m : ℚ) - 2 * r) / ((m : ℚ) - 2)) := by
  have hm2 : (2 : ℚ) < m := by exact_mod_cast (show 2 < m by omega)
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hm1' : 1 ≤ m := by omega
  have hm2' : 2 ≤ m := by omega
  unfold coordVariance fallingRatio
  rw [show (3 : ℕ) = 2+1 by decide, Nat.descFactorial_succ r 2,
      Nat.descFactorial_succ m 2]
  rw [show (2 : ℕ) = 1+1 by decide, Nat.descFactorial_succ r 1,
      Nat.descFactorial_succ m 1]
  simp only [Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_sub hr2,
    Nat.cast_sub hm1', Nat.cast_sub hm2', Nat.cast_one, Nat.cast_ofNat]
  have h0 : (m : ℚ) ≠ 0 := by linarith
  have h1 : (m : ℚ)-1 ≠ 0 := by linarith
  have h2 : (m : ℚ)-2 ≠ 0 := by linarith
  field_simp
  ring

/-- The measured degree-one projection of the square, expressed solely in
    terms of the centered coefficients of the original linear form. -/
theorem projectionWeights_coordLinear_sq {r : ℕ} (hr : 3 ≤ r) (hrm : r < m)
    {w : Fin m → ℚ} (hw : (∑ i, w i) = 0) (j : Fin m) :
    projectionWeights r (coordLinear r w * coordLinear r w) j =
      (((m : ℚ) - 2*r) / ((m : ℚ) - 2)) *
        (w j ^ 2 - (∑ i, w i ^ 2) / m) := by
  let Q := coordLinear r w * coordLinear r w
  let a := (((m : ℚ) - 2*r) / ((m : ℚ) - 2))
  let C := (fallingRatio m r 2 - fallingRatio m r 3) * (∑ i, w i ^ 2) -
    uniformMean r Q * fallingRatio m r 1
  let v := coordVariance m r
  have hv : v ≠ 0 := ne_of_gt (coordVariance_pos (by omega) hrm)
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he (k : Fin m) : projectionWeights r Q k = a * w k ^ 2 + C/v := by
    unfold projectionWeights
    rw [show Q = coordLinear r w * coordLinear r w from rfl, inner_coordLinear_sq_coord hrm.le hw,
        first_square_ratio (by omega) hr]
    change (v*a*w k^2 + _ - _)/v = _
    rw [show v*a*w k^2 + (fallingRatio m r 2 - fallingRatio m r 3) * (∑ i, w i ^ 2) -
      uniformMean r Q * fallingRatio m r 1 = (a*w k^2)*v + C by dsimp [C]; ring,
      add_div, mul_div_cancel_right₀ _ hv]
  have hsum := projectionWeights_sum_zero (r:=r) (by omega : 0 < m) Q
  simp_rw [he] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin] at hsum
  change projectionWeights r Q j = _
  rw [he]
  have hc : C/v = -(a * ∑ i, w i ^ 2)/m := by
    apply (eq_div_iff hm).mpr
    linarith only [hsum]
  rw [hc]
  ring

/-- For the genuine projected family indicator, the mixed inner product
    giving the paper's beta is exactly a cubic sum of its linear weights. -/
theorem projected_square_mixed_cubic {r : ℕ} (hr : 3 ≤ r) (hrm : r < m) (f : Vec m) :
    let w := projectionWeights r f
    let L := coordLinear r w
    let u := projectionWeights r (L * L)
    inner r f (coordLinear r u) =
      coordVariance m r * (((m : ℚ)-2*r)/((m : ℚ)-2)) * (∑ i, w i ^ 3) := by
  let w := projectionWeights r f
  let L := coordLinear r w
  let u := projectionWeights r (L * L)
  let a := (((m : ℚ)-2*r)/((m : ℚ)-2))
  let v := coordVariance m r
  let p := fallingRatio m r 1
  let α := uniformMean r f
  let M := (∑ i, w i ^ 2) / (m : ℚ)
  change inner r f (coordLinear r u) = v*a*(∑ i, w i^3)
  have hw : (∑ i, w i) = 0 := projectionWeights_sum_zero (by omega) f
  have hu : (∑ i, u i) = 0 := projectionWeights_sum_zero (by omega) _
  have hh (i : Fin m) : inner r f (coordVec r i) = v * w i + α * p := by
    have h := inner_projection_coord (by omega : 0 < r) hrm f i
    rw [inner_coordLinear_coord hrm.le hw] at h
    change v * w i = inner r f (coordVec r i) - α*p at h
    linarith only [h]
  have hU (i : Fin m) : u i = a * (w i^2 - M) :=
    projectionWeights_coordLinear_sq hr hrm hw i
  have hpoly (i : Fin m) : u i * (v * w i + α*p) =
      (v*a)*w i^3 - (v*a*M)*w i + (α*p)*u i := by
    rw [hU]
    ring
  unfold coordLinear
  rw [inner_sum_right]
  simp only [inner_smul_right, hh, hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hw, hu, mul_zero, sub_zero, add_zero]

/-- The nonnegative weighted square behind the strict correction to beta.
    No extra hypotheses on the weights beyond their zero sum and cap. -/
theorem centered_cubic_gap {w : Fin m → ℚ} (hm : 0 < m)
    (hw : (∑ i, w i) = 0) {cap : ℚ} (hc : 0 < cap)
    (hmax : ∀ i, w i ≤ cap) :
    (∑ i, w i^3) ≤ cap * (∑ i, w i^2) - (∑ i, w i^2)^2 / ((m : ℚ)*cap) := by
  let S := ∑ i, w i^2
  let D := (m : ℚ)*cap
  have hD : 0 < D := mul_pos (by exact_mod_cast hm) hc
  let z := S / D
  have hz : z * D = S := Rat.div_mul_cancel (ne_of_gt hD)
  have hnom : (∑ i, (cap - w i) * (w i + z)^2) ≥ 0 := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hmax i)) (sq_nonneg _)
  have he (i : Fin m) : (cap - w i) * (w i + z)^2 =
      (cap - 2*z)*w i^2 - w i^3 + (2*cap*z-z^2)*w i + cap*z^2 := by ring
  simp_rw [he] at hnom
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hnom
  change _ ≤ cap*S - S^2/D
  have hD' : (m : ℚ) * (cap*z^2) = z*S := calc
    _ = z*(z*D) := by dsimp [D]; ring
    _ = _ := by rw [hz]
  have hQ : z*S = S^2/D := by dsimp [z]; ring
  rw [hD', hQ] at hnom
  rw [← hQ]
  change 0 ≤ (cap-2*z)*S - (∑ i,w i^3) + S^2/D at hnom
  rw [← hQ] at hnom
  linarith only [hnom, show (cap-2*z)*S = cap*S-2*(z*S) by ring]

#print axioms projectionWeights_coordLinear_sq
#print axioms projected_square_mixed_cubic
#print axioms centered_cubic_gap

end General.Strict.Kneser
