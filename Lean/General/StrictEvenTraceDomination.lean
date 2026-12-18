module

/- SPDX-License-Identifier: MIT -/
public import General.StrictAmbientTraceRank

@[expose] public section

namespace General.Strict

open PairSeat
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

theorem pathCoeff_length_mono {a b k : ℕ} (h : a ≤ b) :
    PathRates.pathCoeff a k ≤ PathRates.pathCoeff b k := by
  unfold PathRates.pathCoeff
  exact Nat.choose_le_choose k (by omega)

theorem loneSet_equal_of_agrees {A S : VS} (h : LoneAgrees A S) :
    loneSet A = loneSet S := by
  classical
  ext v
  simp only [loneSet,Finset.mem_filter,mem_asFiniteSet]
  exact ⟨fun ⟨ha,hv⟩ => ⟨(h v hv).mp ha,hv⟩,fun ⟨hs,hv⟩ => ⟨(h v hv).mpr hs,hv⟩⟩

theorem allEven_loneSet (hE : ∀ i, ell i % 2 = 0) (S : VS) :
    loneSet S = (if S .centre then ({Vertex.centre} : Finset V) else ∅) := by
  classical
  ext v
  simp only [loneSet,Finset.mem_filter,mem_asFiniteSet]
  have hl : loneCoordinate v ↔ v = .centre := by
    rw [loneCoordinate_iff]
    exact ⟨fun h => h.elim id (fun ⟨i,hi,_⟩ => (by have hh := hE i; omega : False).elim),Or.inl⟩
  rw [hl]
  by_cases h : Has S .centre
  · have hh : S .centre = true := h
    simp only [hh,ite_true,Finset.mem_singleton]
    exact ⟨And.right,fun e => ⟨e.symm ▸ h,e⟩⟩
  · have hh : S .centre = false := Bool.eq_false_iff.mpr h
    simp only [hh,Bool.false_eq_true,ite_false,Finset.notMem_empty,iff_false]
    rintro ⟨hv,rfl⟩
    exact h hv

theorem allEven_lone_compatible (hE : ∀ i, ell i % 2 = 0) (S : VS) : LoneCompatible S := by
  intro i hi
  have hh := hE i
  omega

theorem allEven_hub_boundary (hE : ∀ i, ell i % 2 = 0) (S : VS) (i : Fin m) :
    ArmBoundary S i ↔ Has S .centre := by
  have he := hE i
  unfold ArmBoundary
  constructor
  · rintro (⟨hc,_⟩|⟨ho,_⟩)
    · exact hc
    · omega
  · exact fun h => Or.inl ⟨h,he⟩

theorem allEven_weight_domination (hE : ∀ i, ell i % 2 = 0)
    (S T : VS) (hS : Has S .centre) (hT : ¬ Has T .centre)
    (L : ArmTraces ell) (i : Fin m) (a : Fin (ell i / 2)) (ha : a ∉ L i) (r : ℕ) :
    (fixedTraceRank S L r).card ≤
      (fixedTraceRank T (Function.update L i (insert a (L i))) r).card := by
  classical
  let L' := Function.update L i (insert a (L i))
  have hs : (loneSet S).card = 1 := by
    rw [allEven_loneSet hE S]
    simp [show S .centre = true from hS]
  have ht : (loneSet T).card = 0 := by
    rw [allEven_loneSet hE T]
    simp [show T .centre = false from Bool.eq_false_iff.mpr hT]
  have hLi : (L' i).card = (L i).card+1 := by simp [L',Finset.card_insert_of_notMem ha]
  have hLj (j : Fin m) (hj : j ≠ i) : (L' j).card = (L j).card := by
    simp [L',Function.update_of_ne hj]
  have hSum : (∑ j, (L' j).card) = (∑ j, (L j).card)+1 := by
    have he : (fun j => (L' j).card) = fun j => (L j).card + if j=i then 1 else 0 := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [hLi]
      · simp [hj,hLj j hj]
    rw [he,Finset.sum_add_distrib]
    simp
  have hIds : eligibleRankVectors S L r = eligibleRankVectors T L' r := by
    ext k
    simp only [eligibleRankVectors,Finset.mem_filter,Finset.mem_univ,true_and,hs,ht,hSum]
    omega
  change _ ≤ (fixedTraceRank T L' r).card
  rw [fixedTraceRank_card _ _ _ (allEven_lone_compatible hE S),
      fixedTraceRank_card _ _ _ (allEven_lone_compatible hE T),hIds]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.prod_le_prod 
  intro j _
  rw [armCompletionLayer_card,armCompletionLayer_card,
    ite_eq_left ((allEven_hub_boundary hE S j).mpr hS),
    ite_eq_right (fun h => hT ((allEven_hub_boundary hE T j).mp h))]
  by_cases hj : j = i
  · subst j
    rw [hLi]
    apply pathCoeff_length_mono
    omega
  · rw [hLj j hj]
    exact pathCoeff_length_mono (Nat.sub_le _ _)

theorem pairLeft_ne_centre (p : PairIndex ell) : pairLeft p ≠ (.centre : V) := by
  rcases p with ⟨i,a⟩
  intro h
  cases h

theorem exchange_centre_leftTrace (S : VS) (i : Fin m) (a : Fin (ell i / 2))
    (hS : Has S .centre) :
    leftTrace (exchange (pairLeft ⟨i,a⟩) .centre S) =
      Function.update (leftTrace S) i (insert a (leftTrace S i)) := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    ext b
    rw [mem_leftTrace,Finset.mem_insert,mem_leftTrace]
    by_cases h : b = a
    · subst b
      rw [exchange_has_left]
      exact ⟨fun _ => Or.inl rfl,fun _ => hS⟩
    · have hne : pairLeft (⟨i,b⟩ : PairIndex ell) ≠ pairLeft ⟨i,a⟩ := by
        intro he
        have hPair := pairLeft_injective he
        exact h (heq_iff_eq.mp (Sigma.ext_iff.mp hPair).2)
      rw [exchange_has_of_ne hne (pairLeft_ne_centre _)]
      simp [h]
  · rw [Function.update_of_ne hj]
    ext b
    rw [mem_leftTrace,mem_leftTrace]
    have hne : pairLeft (⟨j,b⟩ : PairIndex ell) ≠ pairLeft ⟨i,a⟩ :=
      fun he => hj (congrArg Sigma.fst (pairLeft_injective he))
    exact exchange_has_of_ne hne (pairLeft_ne_centre _) S

noncomputable def evenTraceWeight (r : ℕ) (S : VS) : ℕ :=
  (fixedTraceRank S (leftTrace S) r).card

/-- All-even weight function on actual trace sets, in the exact form
    needed by weighted single-pass stabilization. -/
theorem evenTraceWeight_exchange (hE : ∀ i, ell i % 2 = 0)
    (r : ℕ) (p : PairIndex ell) (S : VS)
    (hS : Has S .centre) (hP : ¬ Has S (pairLeft p)) :
    evenTraceWeight r S ≤ evenTraceWeight r (exchange (pairLeft p) .centre S) := by
  rcases p with ⟨i,a⟩
  unfold evenTraceWeight
  rw [exchange_centre_leftTrace S i a hS]
  exact allEven_weight_domination hE S _ hS
    (fun hc => hP ((exchange_has_right (pairLeft_ne_centre _) S).mp hc)) _ i a
    (fun ha => hP ((mem_leftTrace S i a).mp ha)) r

#print axioms evenTraceWeight_exchange

end General.Strict
