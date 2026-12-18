module

/- SPDX-License-Identifier: MIT -/
public import General.StrictArrayCentering

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

def edgeMono (r : ℕ) (i j : Fin m) : Vec m := layerMono r {i,j}

def edgePoly (r : ℕ) (A : EdgeArray m) : Vec m :=
  ∑ i, ∑ j, A i j • edgeMono r i j

def edgeCovFactor (m r : ℕ) : ℚ :=
  fallingRatio m r 2 - 2*fallingRatio m r 3 + fallingRatio m r 4

theorem edgePoly_degree {r : ℕ} (A : EdgeArray m) :
    edgePoly r A ∈ degreeBelow m r 3 := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply layerMono_mem_degreeBelow
  have hh := Finset.card_insert_le (s:=({j} : VertSet m)) i
  simp at hh
  omega

theorem edge_kernel {r : ℕ} (hr : r ≤ m) {i j k l : Fin m}
    (hij : i ≠ j) (hkl : k ≠ l) :
    inner r (edgeMono r k l) (edgeMono r i j) =
    fallingRatio m r 4 +
      (fallingRatio m r 3 - fallingRatio m r 4) *
        ((if k = i then 1 else 0) + (if k = j then 1 else 0) +
         (if l = i then 1 else 0) + (if l = j then 1 else 0)) +
      edgeCovFactor m r * ((if k = i ∧ l = j then 1 else 0) +
                        (if k = j ∧ l = i then 1 else 0)) := by
  rw [edgeMono, edgeMono, inner_layerMono_product r hr]
  have hu : ({k,l} ∪ {i,j} : VertSet m) = insert k (insert l (insert i {j})) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hu]
  have hji := Ne.symm hij
  have hlk := Ne.symm hkl
  by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hli : l = i <;> by_cases hlj : l = j
  all_goals simp_all [edgeCovFactor]
  all_goals ring

/-- Pairing the row-centered polynomial with an off-diagonal edge. -/
theorem edgePoly_inner_edge {r : ℕ} (hr : r ≤ m) {B : EdgeArray m}
    (hS : ∀ i j, B i j = B j i) (hD : ∀ i, B i i = 0)
    (hR : ∀ i, edgeRow B i = 0) {i j : Fin m} (hij : i ≠ j) :
    inner r (edgePoly r B) (edgeMono r i j) = 2*edgeCovFactor m r*B i j := by
  classical
  let c := fallingRatio m r 4
  let d := fallingRatio m r 3 - c
  let e := edgeCovFactor m r
  have he (k l : Fin m) : B k l * inner r (edgeMono r k l) (edgeMono r i j) =
      c * B k l + d*(if k = i then B k l else 0) +
      d*(if k = j then B k l else 0) + d*(if l = i then B k l else 0) +
      d*(if l = j then B k l else 0) + e*(if k = i ∧ l = j then B k l else 0) +
      e*(if k = j ∧ l = i then B k l else 0) := by
    by_cases hkl : k = l
    · subst l
      simp only [hD, zero_mul, ite_self, mul_zero, add_zero]
    · rw [edge_kernel hr hij hkl]
      change B k l * (c+d*(_+_+_+_)+e*(_+_)) = _
      split_ifs <;> ring
  have hr' (k : Fin m) : (∑ l, B k l) = 0 := hR k
  have hc' (l : Fin m) : (∑ k, B k l) = 0 := by
    calc
      _ = ∑ k, B l k := Finset.sum_congr rfl fun k _ => hS k l
      _ = 0 := hr' l
  have hs₁ (x : Fin m) : (∑ k : Fin m, ∑ l : Fin m, if k = x then B k l else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = x <;> simp [hk, hr']
  have hs₂ (x : Fin m) : (∑ k : Fin m, ∑ l : Fin m, if l = x then B k l else 0) = 0 := by
    simp [hc']
  have hp (x y : Fin m) :
      (∑ k : Fin m, ∑ l : Fin m, if k = x ∧ l = y then B k l else 0) = B x y := by
    simp [ite_and]
  unfold edgePoly
  rw [inner_sum_left]
  simp_rw [inner_sum_left, inner_smul_left, he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs₁, hs₁, hs₂, hs₂, hp, hp, hS j i]
  simp only [hr', Finset.sum_const_zero, mul_zero, zero_add, add_zero]
  dsimp only [e]
  ring

/-- The uniform norm-squared is exactly twice the covariance factor times
    the ordered-edge coefficient norm after row-centering. -/
theorem edgePoly_norm_sq {r : ℕ} (hr : r ≤ m) {B : EdgeArray m}
    (hS : ∀ i j, B i j = B j i) (hD : ∀ i, B i i = 0)
    (hR : ∀ i, edgeRow B i = 0) :
    inner r (edgePoly r B) (edgePoly r B) = 2*edgeCovFactor m r * edgeNormSq B := by
  conv => lhs; arg 3; unfold edgePoly
  rw [inner_sum_right]
  simp_rw [inner_sum_right, inner_smul_right]
  unfold edgeNormSq
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp [hD]
  · rw [edgePoly_inner_edge hr hS hD hR h]
    ring

#print axioms edgePoly_norm_sq

theorem edgePoly_inner_coord_zero {r : ℕ} (hr : r ≤ m) {B : EdgeArray m}
    (hS : ∀ i j, B i j = B j i) (hD : ∀ i, B i i = 0)
    (hR : ∀ i, edgeRow B i = 0) (j : Fin m) :
    inner r (edgePoly r B) (coordVec r j) = 0 := by
  classical
  let t := fallingRatio m r 3
  let d := fallingRatio m r 2 - t
  have he (k l : Fin m) : B k l * inner r (edgeMono r k l) (coordVec r j) =
      t*B k l + d*(if k = j then B k l else 0) + d*(if l = j then B k l else 0) := by
    by_cases hkl : k = l
    · subst l
      simp [hD]
    · have hM : edgeMono r k l = coordVec r k * coordVec r l := by
        rw [coordVec, coordVec, layerMono_mul, edgeMono]
        congr 1
      rw [hM, coord_triple_kernel r hr k l j]
      change B k l * (t+d*(_+_+_)+_*_) = _
      by_cases hkj : k = j <;> by_cases hlj : l = j
      all_goals simp_all
      all_goals ring
  have hr' (k : Fin m) : (∑ l, B k l) = 0 := hR k
  have hc' (l : Fin m) : (∑ k, B k l) = 0 := by
    calc
      _ = ∑ k, B l k := Finset.sum_congr rfl fun k _ => hS k l
      _ = 0 := hr' l
  have hs : (∑ k : Fin m, ∑ l : Fin m, if k = j then B k l else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = j <;> simp [hk, hr']
  unfold edgePoly
  rw [inner_sum_left]
  simp_rw [inner_sum_left, inner_smul_left, he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs]
  simp [hr', hc']

theorem edgePoly_inner_unit_zero {r : ℕ} (h0 : 0 < r) (hr : r ≤ m) {B : EdgeArray m}
    (hS : ∀ i j, B i j = B j i) (hD : ∀ i, B i i = 0)
    (hR : ∀ i, edgeRow B i = 0) :
    inner r (edgePoly r B) (unitVec m r) = 0 := by
  have h : inner r (edgePoly r B) (∑ j, coordVec r j) = 0 := by
    rw [inner_sum_right]
    simp_rw [edgePoly_inner_coord_zero hr hS hD hR]
    simp
  rw [sum_coordVec, inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (show r ≠ 0 by omega))

theorem edgePoly_orthogonal_below_two {r : ℕ} (h0 : 0 < r) (hr : r ≤ m) {B : EdgeArray m}
    (hS : ∀ i j, B i j = B j i) (hD : ∀ i, B i i = 0)
    (hR : ∀ i, edgeRow B i = 0) :
    ∀ g ∈ degreeBelow m r 2, inner r (edgePoly r B) g = 0 := by
  have h : degreeBelow m r 2 ≤ LinearMap.ker (uniformForm m r (edgePoly r B)) := by
    apply Submodule.span_le.mpr
    rintro g ⟨S,hs,rfl⟩
    change inner r (edgePoly r B) (layerMono r S) = 0
    have hh : S.card = 0 ∨ S.card = 1 := by omega
    rcases hh with hh | hh
    · rw [Finset.card_eq_zero.mp hh]
      exact edgePoly_inner_unit_zero h0 hr hS hD hR
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp hh
      exact edgePoly_inner_coord_zero hr hS hD hR j
  intro g hg
  exact h hg

#print axioms edgePoly_orthogonal_below_two

end General.Strict.Kneser
