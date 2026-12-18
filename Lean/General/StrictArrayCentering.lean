module

/- SPDX-License-Identifier: MIT -/
public import General.StrictSquaredProjection

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

abbrev EdgeArray (m : ℕ) := Fin m → Fin m → ℚ
def edgeRow (A : EdgeArray m) (i : Fin m) : ℚ := ∑ j, A i j

def vertexArray (a : Fin m → ℚ) : EdgeArray m :=
  fun i j => if i = j then 0 else a i + a j

def arrayCenterWeights (A : EdgeArray m) (i : Fin m) : ℚ :=
  (edgeRow A i - (∑ k, edgeRow A k) / (2 * ((m : ℚ)-1))) / ((m : ℚ)-2)

def centeredArray (A : EdgeArray m) : EdgeArray m :=
  fun i j => A i j - vertexArray (arrayCenterWeights A) i j

def edgeNormSq (A : EdgeArray m) : ℚ := ∑ i, ∑ j, (A i j)^2

theorem vertexArray_symmetric (a : Fin m → ℚ) (i j : Fin m) :
    vertexArray a i j = vertexArray a j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [vertexArray, h, Ne.symm h, add_comm]

theorem edgeRow_vertexArray (a : Fin m → ℚ) (i : Fin m) :
    edgeRow (vertexArray a) i = ((m : ℚ)-2)*a i + ∑ j, a j := by
  classical
  have he (j : Fin m) : vertexArray a i j = a i + a j -
      (if j = i then 2*a i else 0) := by
    by_cases h : j = i
    · subst j
      simp [vertexArray]
      ring
    · simp [vertexArray, h, Ne.symm h]
  simp_rw [edgeRow, he]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  simp
  ring

theorem arrayCenterWeights_sum {A : EdgeArray m} (hm : 3 ≤ m) :
    (∑ i, arrayCenterWeights A i) = (∑ i, edgeRow A i) / (2*((m : ℚ)-1)) := by
  have hm' : (2 : ℚ) < m := by exact_mod_cast (show 2 < m by omega)
  have h2 : (m : ℚ)-2 ≠ 0 := by linarith
  have h1 : (m : ℚ)-1 ≠ 0 := by linarith
  simp only [arrayCenterWeights, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  field_simp
  ring

theorem centeredArray_row_zero (A : EdgeArray m) (hm : 3 ≤ m) (i : Fin m) :
    edgeRow (centeredArray A) i = 0 := by
  have hm' : (2 : ℚ) < m := by exact_mod_cast (show 2 < m by omega)
  have h2 : (m : ℚ)-2 ≠ 0 := by linarith
  unfold edgeRow centeredArray
  rw [Finset.sum_sub_distrib]
  change edgeRow A i - edgeRow (vertexArray (arrayCenterWeights A)) i = 0
  rw [edgeRow_vertexArray, arrayCenterWeights_sum hm]
  unfold arrayCenterWeights
  rw [mul_comm, Rat.div_mul_cancel h2]
  ring

theorem centeredArray_symmetric {A : EdgeArray m}
    (hA : ∀ i j, A i j = A j i) (i j : Fin m) :
    centeredArray A i j = centeredArray A j i := by
  unfold centeredArray
  rw [hA i j, vertexArray_symmetric _ i j]

theorem centeredArray_diag {A : EdgeArray m} (hA : ∀ i, A i i = 0) (i : Fin m) :
    centeredArray A i i = 0 := by simp [centeredArray, vertexArray, hA]

theorem edge_vertex_orthogonal {A : EdgeArray m} (hS : ∀ i j, A i j = A j i)
    (hD : ∀ i, A i i = 0) (hR : ∀ i, edgeRow A i = 0) (a : Fin m → ℚ) :
    (∑ i, ∑ j, A i j * vertexArray a i j) = 0 := by
  have he (i j : Fin m) : A i j * vertexArray a i j = a i * A i j + a j * A i j := by
    by_cases h : i = j
    · subst j
      simp [hD]
    · simp [vertexArray, h]
      ring
  simp_rw [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a j * A i j)]
  have hc : ∀ j, (∑ i, A i j) = 0 := by
    intro j
    calc
      _ = ∑ i, A j i := Finset.sum_congr rfl fun i _ => hS i j
      _ = 0 := hR j
  have hr : ∀ i, (∑ j, A i j) = 0 := hR
  simp [← Finset.mul_sum, hc, hr]

/-- Row-centering is Euclidean orthogonal projection (ordered-pair normalization). -/
theorem centeredArray_pythagoras {A : EdgeArray m} (hm : 3 ≤ m)
    (hS : ∀ i j, A i j = A j i) (hD : ∀ i, A i i = 0) :
    edgeNormSq A = edgeNormSq (centeredArray A) +
      edgeNormSq (vertexArray (arrayCenterWeights A)) := by
  let B := centeredArray A
  let C := vertexArray (arrayCenterWeights A)
  have he (i j : Fin m) : A i j ^ 2 = B i j ^ 2 + C i j ^ 2 + 2*(B i j*C i j) := by
    dsimp [B,C,centeredArray]
    ring
  have ho : (∑ i, ∑ j, B i j * C i j) = 0 :=
    edge_vertex_orthogonal (centeredArray_symmetric hS) (centeredArray_diag hD)
      (centeredArray_row_zero A hm) _
  change edgeNormSq A = edgeNormSq B + edgeNormSq C
  simp only [edgeNormSq]
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ho, mul_zero, add_zero]

theorem centeredArray_norm_le {A : EdgeArray m} (hm : 3 ≤ m)
    (hS : ∀ i j, A i j = A j i) (hD : ∀ i, A i i = 0) :
    edgeNormSq (centeredArray A) ≤ edgeNormSq A := by
  rw [centeredArray_pythagoras hm hS hD]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

#print axioms centeredArray_norm_le

end General.Strict.Kneser
