module

/- SPDX-License-Identifier: MIT -/
public import General.StrictEvenHubMarginal
public import General.StrictAmbientRank

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

theorem spider_pairs_ne (p : V × V) (hp : p ∈ spiderPairs ell) : p.1 ≠ p.2 := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact pair_ne q

theorem TraceBranch.ambient_rank (b : TraceBranch ell) (r : ℕ) {A : VS} (h : b.ambient r A) :
    card A = r := by
  cases b with
  | even => exact ((spiderShift_rank r A).mp h).2
  | odd j hj =>
    obtain ⟨B,hB,rfl⟩ := (movedSet_image (terminalSingle_ne_centre j hj)).mp h
    rw [movedSet_card]
    exact ((spiderShift_rank r B).mp hB).2

theorem TraceBranch.ambient_card (b : TraceBranch ell) (r : ℕ) :
    familyCard (b.ambient r) = familyCard (fun A : VS => Independent A ∧ card A = r) := by
  cases b with
  | even => exact shiftSequence_preserves_size (spiderPairs ell) spider_pairs_ne
  | odd j hj =>
    rw [TraceBranch.ambient,ordinaryShift_preserves_size (terminalSingle_ne_centre j hj)]
    exact shiftSequence_preserves_size (spiderPairs ell) spider_pairs_ne

theorem TraceBranch.pure_retained (b : TraceBranch ell) (r : ℕ) {A : VS}
    (hRank : card A = r) (hSel : ∀ x, Has A x → x ∈ selectedVertices ell) :
    b.ambient r A := by
  have hp := pure_selected_retained hRank hSel
  cases b with
  | even => exact hp
  | odd j hj =>
    have hubAbsent : ¬ Has A .centre := fun h => ((selectedVertices_iff _).mp (hSel _ h)).2 rfl
    by_cases h : Has A (terminalSingle j hj)
    · exact Or.inr (Or.inl ⟨h,hubAbsent,Or.inl hp⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h,hubAbsent,hp⟩))

theorem selectedFinset_capacity {r : ℕ} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InStrictRange ell r) : 2*r ≤ (selectedFinset ell).card := by
  classical
  rw [selectedFinset,List.toFinset_card_of_nodup selectedVertices_nodup]
  exact selected_vertices_capacity hm hl hr

theorem selectedFinset_nonempty {r : ℕ} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InStrictRange ell r) (hr0 : 0 < r) : (selectedFinset ell).Nonempty :=
  Finset.card_pos.mp (by have := selectedFinset_capacity hm hl hr; omega)

noncomputable def bestMarginalCount (b : TraceBranch ell) (r : ℕ) : ℕ :=
  (selectedFinset ell).sup (marginalCount (b.ambient r))

theorem bestMarginalCount_bounds (b : TraceBranch ell) (r : ℕ) (x : V)
    (hx : x ∈ selectedVertices ell) : marginalCount (b.ambient r) x ≤ bestMarginalCount b r :=
  Finset.le_sup ((mem_selectedFinset x).mpr hx)

theorem bestMarginalCount_lt (b : TraceBranch ell) (r : ℕ) (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InStrictRange ell r) (hr0 : 0 < r) :
    bestMarginalCount b r < familyCard (b.ambient r) := by
  classical
  obtain ⟨x,hx,hbest⟩ := Finset.exists_mem_eq_sup _ (selectedFinset_nonempty hm hl hr hr0)
    (marginalCount (b.ambient r))
  have hB := selectedFinset_capacity hm hl hr
  have hR : r ≤ ((selectedFinset ell).erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨T,hT,hTr⟩ := Finset.exists_subset_card_eq hR
  let A := traceWitness T
  have hA : b.ambient r A := b.pure_retained r ((traceWitness_card T).trans hTr)
    (fun y hy => (mem_selectedFinset y).mp
      (Finset.mem_of_mem_erase (hT ((traceWitness_has T y).mp hy))))
  rw [bestMarginalCount,hbest,marginalCount,← familyFinset_card,← familyFinset_card]
  apply Finset.card_lt_card
  have hSub : familyFinset (fun A => b.ambient r A ∧ Has A x) ⊆ familyFinset (b.ambient r) :=
    fun B hB => mem_familyFinset.mpr (mem_familyFinset.mp hB).1
  apply lt_of_le_of_ne hSub
  intro he
  have hIn : A ∈ familyFinset (b.ambient r) := mem_familyFinset.mpr hA
  rw [← he] at hIn
  exact Finset.ne_of_mem_erase (hT ((traceWitness_has T x).mp (mem_familyFinset.mp hIn).2)) rfl

theorem bestMarginalCount_upper (b : TraceBranch ell) (r M : ℕ) (hr : 0 < r)
    (hl : ∀ i, 0 < ell i)
    (hM : ∀ i, marginalCount (fun A : VS => Independent A ∧ card A = r) (leaf i (hl i)) ≤ M) :
    bestMarginalCount b r ≤ M := by
  apply Finset.sup_le
  intro x hx
  obtain ⟨i,hi⟩ := selected_le_leaf_marginal b r hr hl x ((mem_selectedFinset x).mp hx)
  exact hi.trans (hM i)

theorem bestMarginalCount_lower (b : TraceBranch ell) (r : ℕ) (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) :
    familyCard (b.ambient r) * r ≤ (allVertices ell).card * bestMarginalCount b r := by
  apply marginal_max_lower r _ (fun A h => b.ambient_rank r h)
    (bestMarginalCount_bounds b r)
  intro x
  cases b with
  | odd j hj =>
    exact odd_all_coord_dominated (fun A => Independent A ∧ card A = r) j hj x
  | even he =>
    let i : Fin m := ⟨0,hm⟩
    have hh := he i
    have hp := hl i
    let p : PairIndex ell := ⟨i,⟨0,by omega⟩⟩
    exact even_all_coord_dominated he r p x

theorem allVertices_card_formula : (allVertices ell).card = (∑ i, ell i) + 1 := by
  classical
  rw [allVertices,List.toFinset_card_of_nodup (vertices ell).nodup]
  change ((Vertex.centre : V) :: (indices m).flatMap (armVertices ell)).length = _
  rw [List.length_cons,← indices_sum_eq_finset_sum]
  congr 1
  generalize indices m = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [armVertices,ih]

theorem selectedFinset_card_formula : (selectedFinset ell).card = ∑ i, selectedWidth (ell i) := by
  classical
  rw [selectedFinset,List.toFinset_card_of_nodup selectedVertices_nodup,selectedVertices_length,
    ← indices_sum_eq_finset_sum]
  generalize indices m = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [total_cons,ih]

theorem forestWidth_cast_finsetSum (w : Fin m → ℕ) :
    forestWidth w = ((∑ i, w i : ℕ) : ℚ) := by
  rw [forestWidth,sumQ,← indices_sum_eq_finset_sum]
  generalize indices m = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [ih]

theorem n_ge_four_rank {r : ℕ} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InStrictRange ell r) : 4*r ≤ ∑ i, ell i := by
  have hb := betaSum_strictRange hm hl hr
  rw [betaSum,forestWidth_cast_finsetSum] at hb
  have hb' : 2*r ≤ ∑ i, beta (ell i) := by exact_mod_cast hb
  have h : 2*(∑ i, beta (ell i)) ≤ ∑ i, ell i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have := hl i
    unfold beta
    omega
  omega

theorem floor_le_targetBound (n A r h e : ℕ) :
    ((Transfer.comparisonAmbient n A r : ℕ) : ℚ) - h - e ≤ targetBound n A r h e := by
  have h1n : ((2*n+7*r)/5)*5 ≤ 2*n+7*r := Nat.div_mul_le_self _ _
  have h1 : (((2*n+7*r)/5 : ℕ) : ℚ) ≤ (2*(n : ℚ)+7*r)/5 := by
    have hh : (((2*n+7*r)/5 : ℕ) : ℚ)*5 ≤ 2*(n : ℚ)+7*r := by exact_mod_cast h1n
    linarith
  have h2n : (2*r)/5*5 ≤ 2*r := Nat.div_mul_le_self _ _
  have h2 : (((2*r)/5 : ℕ) : ℚ) ≤ 2*(r : ℚ)/5 := by
    have hh : (((2*r)/5 : ℕ) : ℚ)*5 ≤ 2*(r : ℚ) := by exact_mod_cast h2n
    linarith
  -- In range, n ≥ 2r; without it the first term dominates the truncated zero.
  have hb : ((n-2*r : ℕ) : ℚ) - h - e ≤ targetBound n A r h e := by
    by_cases hN : 2*r ≤ n
    · rw [Nat.cast_sub hN]
      push_cast
      exact (le_max_left (bound2 n r h e) _).trans (le_max_right _ _)
    · have hZ : n - 2*r = 0 := by omega
      rw [hZ,Nat.cast_zero]
      exact (show 0-(h : ℚ)-e ≤ bound1 n r h e by
        unfold bound1
        have hN : 0 ≤ (2*(n : ℚ)+7*r)/5 := by positivity
        linarith).trans (le_max_left _ _)
  unfold Transfer.comparisonAmbient
  simp only [Nat.cast_max,Nat.cast_add]
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  apply max_le
  · have hh : (((2*n+7*r)/5 : ℕ) : ℚ) - h - e ≤ targetBound n A r h e :=
      (show (((2*n+7*r)/5 : ℕ) : ℚ) - h - e ≤ bound1 n r h e by
        unfold bound1
        linarith).trans (le_max_left _ _)
    linarith
  · apply max_le
    · linarith
    · have hh : (A : ℚ)+(((2*r)/5 : ℕ) : ℚ)-h-e ≤ targetBound n A r h e :=
        (show (A : ℚ)+(((2*r)/5 : ℕ) : ℚ)-h-e ≤ bound3 A r h e by
          unfold bound3
          linarith).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith

#print axioms n_ge_four_rank
#print axioms floor_le_targetBound

end General.Strict
