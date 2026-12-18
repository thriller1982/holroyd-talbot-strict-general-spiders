module

/- SPDX-License-Identifier: MIT -/
public import General.StrictArmTraceGeometry
public import General.StrictActualOptional

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

theorem traceOnArm_mono {T U : Finset V} (h : T ⊆ U) (i : Fin m) :
    traceOnArm T i ⊆ traceOnArm U i :=
  fun _ hx => mem_traceOnArm.mpr ⟨h (mem_traceOnArm.mp hx).1,(mem_traceOnArm.mp hx).2⟩

noncomputable def subsetArmEquiv (O : Finset V) (hO : O ⊆ selectedFinset ell) :
    ↥O.powerset ≃ ((i : Fin m) → ↥((traceOnArm O i).powerset)) := by
  classical
  refine ⟨fun T i => ⟨traceOnArm T.val i,Finset.mem_powerset.mpr
    (traceOnArm_mono (Finset.mem_powerset.mp T.property) i)⟩, ?_, ?_, ?_⟩
  · intro R
    refine ⟨(Finset.univ : Finset (Fin m)).biUnion (fun i => (R i).val),Finset.mem_powerset.mpr ?_⟩
    intro x hx
    obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact (mem_traceOnArm.mp (Finset.mem_powerset.mp (R i).property hx)).1
  · intro R
    apply Subtype.ext
    exact traceOnArm_biUnion ((Finset.mem_powerset.mp R.property).trans hO)
  · intro R
    funext j
    apply Subtype.ext
    ext x
    rw [mem_traceOnArm]
    constructor
    · rintro ⟨hmem,ht⟩
      obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp hmem
      have hh := (mem_traceOnArm.mp ((Finset.mem_powerset.mp (R i).property) hx)).2
      have e : i = j := Option.some.inj (hh.symm.trans ht)
      exact e ▸ hx
    · intro hx
      exact ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩,
        (mem_traceOnArm.mp ((Finset.mem_powerset.mp (R j).property) hx)).2⟩

theorem traceOnArm_union_card {H R : Finset V} (hd : Disjoint H R) (i : Fin m) :
    (traceOnArm (H ∪ R) i).card = (traceOnArm H i).card + (traceOnArm R i).card := by
  classical
  unfold traceOnArm
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
    (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd)

theorem sum_rank_trace_optional {H O : Finset V}
    (_hH : H ⊆ selectedFinset ell) (hO : O ⊆ selectedFinset ell) (hd : Disjoint H O)
    (base : Fin m → ℤ) (q : ℕ)
    (hLo : ∀ i, -2 ≤ base i - (traceOnArm H i).card - (traceOnArm O i).card) :
    (∑ R ∈ O.powerset, delaySeries (H ∪ R).card
      (signedForest (fun i => base i - (traceOnArm (H ∪ R) i).card)) q) =
      delaySeries H.card (signedForest (fun i =>
        base i - (traceOnArm H i).card + (traceOnArm O i).card)) q := by
  classical
  let e := subsetArmEquiv O hO
  rw [← Finset.sum_coe_sort]
  rw [← e.symm.sum_comp]
  by_cases hh : H.card ≤ q
  · unfold delaySeries
    rw [ite_eq_left hh]
    have h := sum_optional_signedForest (traceOnArm O)
      (fun i => base i - (traceOnArm H i).card) hLo (q-H.card)
    rw [← h]
    apply Finset.sum_congr rfl
    intro R _
    let U := (e.symm R).val
    have hu : U ⊆ O := Finset.mem_powerset.mp (e.symm R).property
    have hEq (i : Fin m) : traceOnArm U i = (R i).val := congrArg Subtype.val
      (congrFun (e.apply_symm_apply R) i)
    have hCard : U.card = ∑ i, (R i).val.card := by
      rw [traceOnArm_card_sum (hu.trans hO)]
      simp only [hEq]
    have hAr (i : Fin m) : (traceOnArm (H ∪ U) i).card =
        (traceOnArm H i).card + (R i).val.card := by
      rw [traceOnArm_union_card (Finset.disjoint_of_subset_right hu hd),hEq]
    have hTotal : (H ∪ U).card = H.card + ∑ i, (R i).val.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hu hd),hCard]
    change delaySeries (H ∪ U).card
      (signedForest (fun i => base i - (traceOnArm (H ∪ U) i).card)) q = _
    rw [hTotal,← delaySeries_comp]
    have hLen : (fun i => base i - ((traceOnArm (H ∪ U) i).card : ℤ)) =
        fun i => base i - (traceOnArm H i).card - (R i).val.card := by
      funext i
      rw [hAr]
      push_cast
      ring
    rw [hLen]
    exact ite_eq_left hh
  · unfold delaySeries
    rw [ite_eq_right hh]
    apply Finset.sum_eq_zero
    intro R _
    have hl : H.card ≤ (H ∪ (e.symm R).val).card := Finset.card_le_card Finset.subset_union_left
    exact ite_eq_right (by omega)

#print axioms subsetArmEquiv
#print axioms sum_rank_trace_optional

end General.Strict
