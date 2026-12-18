module

/- SPDX-License-Identifier: MIT -/
public import General.StrictActualPathRate

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

theorem shiftSequence_preserves_stableAt (xs : List (V × V)) {F : VS → Prop} {u v : V}
    (huv : u ≠ v) (hOff : ∀ p ∈ xs, p.1 ≠ p.2 ∧ ShiftEndpointsDisjoint p (u,v))
    (hStable : StableAt F u v) : StableAt (ordinaryShiftSequence F xs) u v := by
  induction xs generalizing F with
  | nil => exact hStable
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have hh := hOff _ List.mem_cons_self
    exact ih (fun q hq => hOff q (List.mem_cons_of_mem _ hq))
      (stableAt_preserved_disjoint hh.1 huv hh.2 hStable)

theorem oddShort_finalShift_stable (j : Fin m) (hj : ell j % 2 = 1) (h1 : ell j = 1) (r : ℕ) :
    (TraceBranch.odd (ell:=ell) j hj).ambient r =
      ordinaryShiftSequence (fun A => Independent A ∧ card A = r) (spiderPairs ell) := by
  unfold TraceBranch.ambient
  apply shift_eq_of_stableAt (terminalSingle_ne_centre j hj)
  apply shiftSequence_preserves_stableAt _ (terminalSingle_ne_centre j hj) ?_
  · apply stableAt_leaf_neighbor r (terminalSingle_ne_centre j hj)
    intro t hE
    have hLeaf : terminalSingle j hj = leaf j (by omega) := by
      unfold terminalSingle leaf
      exact congrArg (Vertex.arm j) (Fin.ext (by omega))
    obtain ⟨z,_,hz⟩ := leaf_isLeaf (ell:=ell) j (by omega)
    rw [← hLeaf] at hz
    exact (hz t hE).trans (hz _ (edge_symm.mp (centre_terminalSingle_edge j hj))).symm
  · intro p hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    have hu := terminalSingle_lone j hj a
    have hv := centre_lone a
    exact ⟨pair_ne a,hu.1.symm,hv.1.symm,hu.2.symm,hv.2.symm⟩

theorem leaf_mark_distinct {i j : Fin m} (hi : 0 < ell i) (hj : ell j % 2 = 1)
    (h : i ≠ j ∨ ell j ≠ 1) : leaf i hi ≠ terminalSingle j hj := by
  intro he
  have heArm : i = j := by
    have hh := congrArg armTag he
    exact Option.some.inj hh
  subst j
  have hePos : ell i - 1 = 0 := congrArg (fun x : V => match x with | .centre => 0 | .arm _ a => a.val) he
  exact h.elim (fun h => h rfl) (fun h => h (by omega))

theorem leaf_marginal_ambient (b : TraceBranch ell) (r : ℕ) (i : Fin m) (hi : 0 < ell i) :
    marginalCount (b.ambient r) (leaf i hi) =
      marginalCount (fun A => Independent A ∧ card A = r) (leaf i hi) := by
  cases b with
  | even h =>
    exact leaf_marginal_after_pairs r i hi
  | odd j hj =>
    by_cases h : i ≠ j ∨ ell j ≠ 1
    · unfold TraceBranch.ambient
      rw [shift_marginal_off (terminalSingle_ne_centre j hj) (leaf_mark_distinct hi hj h)
        (by intro h; cases h)]
      exact leaf_marginal_after_pairs r i hi
    · have hJ : ell j = 1 := Classical.byContradiction (fun hh => h (Or.inr hh))
      rw [oddShort_finalShift_stable j hj hJ]
      exact leaf_marginal_after_pairs r i hi

theorem marginal_as_conditional_single (F : VS → Prop) (x : V)
    (hx : x ∈ selectedVertices ell) :
    (conditionalFamilyFinset F {x} ∅).card = marginalCount F x := by
  classical
  unfold marginalCount
  rw [← familyFinset_card]
  congr 1
  ext A
  simp [conditionalFamilyFinset,selectTrace_mem,hx]

theorem traceArmCard_singleton (x : V) {i : Fin m} (hi : armTag x = some i) (j : Fin m) :
    traceArmCard ({x} : Finset V) j = if j=i then 1 else 0 := by
  classical
  unfold traceArmCard traceOnArm
  by_cases hj : j=i
  · subst j
    simp [Finset.filter_singleton,hi]
  · have hh : armTag x ≠ some j := fun e => hj (Option.some.inj (e.symm.trans hi))
    simp [Finset.filter_singleton,hh,hj]

theorem branch_single_marginal_mono (b : TraceBranch ell) (r : ℕ) (hr : 0 < r)
    {x y : V} (hx : x ∈ selectedVertices ell) (hy : y ∈ selectedVertices ell)
    (hA : armTag x = armTag y)
    (hOn : b.enabled ({x} : Finset V) = true → b.enabled ({y} : Finset V) = true) :
    marginalCount (b.ambient r) x ≤ marginalCount (b.ambient r) y := by
  classical
  rw [← marginal_as_conditional_single _ _ hx,← marginal_as_conditional_single _ _ hy]
  apply (Nat.cast_le (α := ℚ)).mp
  have hxs : ({x} : Finset V) ⊆ selectedFinset ell := Finset.singleton_subset_iff.mpr ((mem_selectedFinset x).mpr hx)
  have hys : ({y} : Finset V) ⊆ selectedFinset ell := Finset.singleton_subset_iff.mpr ((mem_selectedFinset y).mpr hy)
  rw [branch_conditional_coefficient b r {x} ∅ (by simpa) hxs (Finset.empty_subset _) (by simp),
    branch_conditional_coefficient b r {y} ∅ (by simpa) hys (Finset.empty_subset _) (by simp)]
  obtain ⟨i,hi⟩ := selected_has_arm hx
  have hj : armTag y = some i := hA.symm.trans hi
  have hh : traceArmCard ({x} : Finset V) = traceArmCard ({y} : Finset V) := by
    funext j
    rw [traceArmCard_singleton x hi j,traceArmCard_singleton y hj j]
  rw [hh]
  simp only [Finset.card_singleton,add_le_add_iff_left]
  apply seriesShift_mono
  intro q
  unfold hubProduct
  by_cases h1 : b.enabled ({x} : Finset V) = true
  · rw [h1,hOn h1]
  · have h1' : b.enabled ({x} : Finset V) = false := Bool.eq_false_iff.mpr h1
    rw [h1']
    simp only [Bool.false_eq_true,ite_false]
    split
    · exact signedForest_nonneg _ _
    · exact le_rfl

theorem leaf_selected (i : Fin m) (hi : 0 < ell i) : leaf i hi ∈ selectedVertices ell := by
  apply (selectedVertices_iff _).mpr
  exact ⟨by change (ell i-1-(ell i-1)) % 2 = 0; simp, fun h => by cases h⟩

theorem leaf_enabled_of_long (b : TraceBranch ell) (i : Fin m) (hi : 0 < ell i)
    (hLong : 1 < ell i) : b.enabled ({leaf i hi} : Finset V) = true := by
  classical
  cases b with
  | even => rfl
  | odd j hj =>
    change decide (Disjoint (forbiddenSingles j) ({leaf i hi} : Finset V)) = true
    apply decide_eq_true
    apply Finset.disjoint_left.mpr
    intro x hF hx
    have e : x = leaf i hi := Finset.mem_singleton.mp hx
    subst x
    obtain ⟨k,_,hk,he⟩ := (mem_forbiddenSingles j (leaf i hi)).mp hF
    exact leaf_mark_distinct hi hk (by
      by_cases h : i=k
      · subst k
        exact Or.inr (by omega)
      · exact Or.inl h) he

theorem selected_le_leaf_marginal (b : TraceBranch ell) (r : ℕ) (hr : 0 < r)
    (hl : ∀ i, 0 < ell i) (x : V) (hx : x ∈ selectedVertices ell) :
    ∃ i : Fin m, marginalCount (b.ambient r) x ≤
      marginalCount (fun A => Independent A ∧ card A = r) (leaf i (hl i)) := by
  cases x with
  | centre => exact (((selectedVertices_iff _).mp hx).2 rfl).elim
  | arm i k =>
    refine ⟨i,?_⟩
    rw [← leaf_marginal_ambient b r i (hl i)]
    by_cases h : 1 < ell i
    · exact branch_single_marginal_mono b r hr hx (leaf_selected i (hl i)) rfl
        (fun _ => leaf_enabled_of_long b i (hl i) h)
    · have hEq : Vertex.arm i k = leaf i (hl i) := by
        unfold leaf
        exact congrArg (Vertex.arm i) (Fin.ext (by have := k.isLt; omega))
      rw [hEq]

#print axioms leaf_marginal_ambient
#print axioms selected_le_leaf_marginal

end General.Strict
