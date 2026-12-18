module

/- SPDX-License-Identifier: MIT -/
public import General.StrictArrayCovariance

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

theorem fallingRatio_two_cast {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    fallingRatio m r 2 = (r : ℚ)*((r : ℚ)-1)/((m : ℚ)*((m : ℚ)-1)) := by
  unfold fallingRatio
  rw [show (2 : ℕ) = 1+1 by decide, Nat.descFactorial_succ r 1, Nat.descFactorial_succ m 1]
  simp only [Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_sub hr, Nat.cast_one]
  rw [mul_comm (r : ℚ), mul_comm (m : ℚ)]

theorem coordVariance_cast {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    coordVariance m r = (r : ℚ)*((m : ℚ)-r)/((m : ℚ)*((m : ℚ)-1)) := by
  rw [coordVariance, fallingRatio_one, fallingRatio_two_cast (by omega) hr]
  have h : (1 : ℚ) < m := by exact_mod_cast (show 1 < m by omega)
  have h0 : (m : ℚ) ≠ 0 := by linarith
  have h1 : (m : ℚ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem edgeCovFactor_cast {m r : ℕ} (hm : 4 ≤ m) (hr : 3 ≤ r) :
    edgeCovFactor m r =
      (r : ℚ)*((r : ℚ)-1)*((m : ℚ)-r)*((m : ℚ)-r-1) /
      ((m : ℚ)*((m : ℚ)-1)*((m : ℚ)-2)*((m : ℚ)-3)) := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  unfold edgeCovFactor fallingRatio
  rw [show (4 : ℕ) = 3+1 by decide, Nat.descFactorial_succ r 3, Nat.descFactorial_succ m 3]
  rw [show (3 : ℕ) = 2+1 by decide, Nat.descFactorial_succ r 2, Nat.descFactorial_succ m 2]
  rw [show (2 : ℕ) = 1+1 by decide, Nat.descFactorial_succ r 1, Nat.descFactorial_succ m 1]
  simp only [Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_sub hr2,
    Nat.cast_sub hr, Nat.cast_sub hm1, Nat.cast_sub hm2, Nat.cast_sub hm3,
    Nat.cast_one, Nat.cast_ofNat]
  have hh : (3 : ℚ) < m := by exact_mod_cast (show 3 < m by omega)
  have h0 : (m : ℚ) ≠ 0 := by linarith
  have h1 : (m : ℚ)-1 ≠ 0 := by linarith
  have h2 : (m : ℚ)-2 ≠ 0 := by linarith
  have h3 : (m : ℚ)-3 ≠ 0 := by linarith
  field_simp
  ring

theorem edgeCovFactor_nonneg {m r : ℕ} (hr : 3 ≤ r) (hm : 3*r ≤ m) :
    0 ≤ edgeCovFactor m r := by
  rw [edgeCovFactor_cast (by omega) hr]
  have hR : (3 : ℚ) ≤ r := by exact_mod_cast hr
  have hM : (3 : ℚ) < m := by exact_mod_cast (show 3 < m by omega)
  have hMR : (r : ℚ) + 1 ≤ m := by exact_mod_cast (show r+1 ≤ m by omega)
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem edgeCovFactor_le_coordVariance_sq {m r : ℕ} (hr : 3 ≤ r) (hm : 3*r ≤ m) :
    edgeCovFactor m r ≤ (coordVariance m r)^2 := by
  rw [edgeCovFactor_cast (by omega) hr, coordVariance_cast (by omega) (by omega)]
  let M := (m : ℚ)
  let R := (r : ℚ)
  let N := M-R
  have hR : 0 < R := by dsimp [R]; exact_mod_cast (show 0 < r by omega)
  have hM : 3 < M := by dsimp [M]; exact_mod_cast (show 3 < m by omega)
  have hMR : 3*R ≤ M := by dsimp [M,R]; exact_mod_cast hm
  have hN : 0 < N := by dsimp [N]; linarith
  have hA : 0 < M*(M-1) := mul_pos (by linarith) (by linarith)
  have hB : 0 < (M-2)*(M-3) := mul_pos (by linarith) (by linarith)
  change R*(R-1)*N*(N-1)/(M*(M-1)*(M-2)*(M-3)) ≤ (R*N/(M*(M-1)))^2
  have hprod : R*N ≤ 2*M^2/9 := by
    have h := mul_nonneg (show 0 ≤ M-3*R by linarith) (show 0 ≤ 2*M-3*R by linarith)
    dsimp [N]
    nlinarith only [h]
  have hbalance : 0 ≤ R*N*(M-2)*(M-3) - (R-1)*(N-1)*M*(M-1) := by
    have h := mul_nonneg (show 0 ≤ 4*M-6 by linarith) (show 0 ≤ 2*M^2/9 - R*N by linarith)
    have hsq := mul_nonneg (show 0 ≤ M by linarith) (sq_nonneg (M/3-1))
    have he : R*N*(M-2)*(M-3) - (R-1)*(N-1)*M*(M-1) =
        (4*M-6)*(2*M^2/9-R*N)+M*(M/3-1)^2 := by dsimp [N]; ring
    rw [he]
    exact add_nonneg h hsq
  rw [div_pow, show M*(M-1)*(M-2)*(M-3) = (M*(M-1))*((M-2)*(M-3)) by ring]
  apply (div_le_div_iff₀ (mul_pos hA hB) (sq_pos_of_pos hA)).mpr
  have hscale := mul_nonneg hbalance (mul_nonneg (mul_nonneg hR.le hN.le) hA.le)
  nlinarith only [hscale]

def squareArray (w : Fin m → ℚ) : EdgeArray m :=
  fun i j => if i = j then 0 else w i * w j

theorem squareArray_symmetric (w : Fin m → ℚ) (i j : Fin m) :
    squareArray w i j = squareArray w j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [squareArray, h, Ne.symm h, mul_comm]

theorem squareArray_norm_le (w : Fin m → ℚ) :
    edgeNormSq (squareArray w) ≤ (∑ i, w i^2)^2 := by
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum, edgeNormSq]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i = j
  · subst j
    simp [squareArray, mul_nonneg (sq_nonneg (w i)) (sq_nonneg (w i))]
  · rw [squareArray, ite_eq_right h, mul_pow]

theorem second_square_norm_bound {r : ℕ} (hr : 3 ≤ r) (hm : 3*r ≤ m)
    {w : Fin m → ℚ} (hw : (∑ i, w i) = 0) :
    let L := coordLinear r w
    let Q₂ := edgePoly r (centeredArray (squareArray w))
    inner r Q₂ Q₂ ≤ 2*(inner r L L)^2 := by
  intro L Q₂
  let A := squareArray w
  let B := centeredArray A
  have hS := squareArray_symmetric w
  have hD (i : Fin m) : A i i = 0 := by simp [A, squareArray]
  change inner r (edgePoly r B) (edgePoly r B) ≤ 2*(inner r L L)^2
  rw [edgePoly_norm_sq (by omega) (centeredArray_symmetric hS) (centeredArray_diag hD)
    (centeredArray_row_zero A (by omega))]
  change 2*edgeCovFactor m r * edgeNormSq B ≤
    2*(inner r (coordLinear r w) (coordLinear r w))^2
  rw [inner_coordLinear_self (by omega) hw]
  change _ ≤ 2*(coordVariance m r * ∑ i, w i^2)^2
  rw [mul_pow]
  have hn := (centeredArray_norm_le (by omega) hS hD).trans (squareArray_norm_le w)
  calc
    _ ≤ 2*edgeCovFactor m r*(∑ i, w i^2)^2 :=
      mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) (edgeCovFactor_nonneg hr hm))
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (edgeCovFactor_le_coordVariance_sq hr hm) (sq_nonneg _))
        (by norm_num)

#print axioms second_square_norm_bound

end General.Strict.Kneser
