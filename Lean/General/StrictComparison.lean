module

/- SPDX-License-Identifier: MIT -/
public import General.StrictCompareMass

@[expose] public section

namespace General.Strict.Transfer

open Finset

variable {α : Type*} [DecidableEq α]

theorem residual_containment {A B I O X : Finset α} (hBA : B ⊆ A) (hXB : X ⊆ B)
    (hX : Compatible I O X) :
    X ⊆ I ∪ ((A \ (I ∪ O)) ∩ B) := by
  intro x hx
  by_cases hxi : x ∈ I
  · exact Finset.mem_union_left _ hxi
  · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_,hXB hx⟩)
    exact Finset.mem_sdiff.mpr ⟨hBA (hXB hx),fun hxio =>
      (Finset.mem_union.mp hxio).elim hxi (fun hxo => Finset.disjoint_left.mp hX.2 hxo hx)⟩

theorem residual_inter_empty {A B I O : Finset α} (h : B \ (I∪O) = ∅)
    {Y : Finset α} (hY : Y ⊆ A \ (I∪O)) : Y ∩ B = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hjY,hjB⟩ := Finset.mem_inter.mp hj
  have hmem := Finset.mem_sdiff.mpr ⟨hjB,(Finset.mem_sdiff.mp (hY hjY)).2⟩
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem

theorem residual_insert_hit {B I Y : Finset α} {i : α} (hi : i ∈ B) :
    insert i I ∪ (Y ∩ B) = I ∪ ((insert i Y) ∩ B) := by
  ext x
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_inter]
  constructor
  · rintro ((rfl | hI) | ⟨hY,hB⟩)
    · exact Or.inr ⟨Or.inl rfl,hi⟩
    · exact Or.inl hI
    · exact Or.inr ⟨Or.inr hY,hB⟩
  · rintro (hI | ⟨rfl | hY,hB⟩)
    · exact Or.inl (Or.inr hI)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨hY,hB⟩

theorem sdiff_insert_left_prescription (A I O : Finset α) (i : α) :
    A \ (insert i I ∪ O) = (A \ (I ∪ O)).erase i := by
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
  tauto

theorem sdiff_insert_right_prescription (A I O : Finset α) (i : α) :
    A \ (I ∪ insert i O) = (A \ (I ∪ O)).erase i := by
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
  tauto

/-- The manuscript's conditional marginal cap in cross-multiplied form.
    It is vacuous when the mass of a prescription is zero. -/
def MarginalCap (A B : Finset α) (r : ℕ) (w : Finset α → ℚ) : Prop :=
  ∀ I O : Finset α, I ⊆ B → O ⊆ B → Disjoint I O → I.card ≤ r →
    r-I.card < (A \ (I∪O)).card →
    ∀ i ∈ B \ (I∪O),
      totalMass B w (insert i I) O ≤ hitChance (A \ (I∪O)) (r-I.card) * totalMass B w I O

/-- Conditional domination for increasing events. Nonnegative finite weights
    are allowed without normalization; the conditional claim follows by
    dividing by the mass of the prescription. -/
theorem conditional_comparison {A B : Finset α} {r : ℕ} {w : Finset α → ℚ}
    {E : Finset α → Prop} (hBA : B ⊆ A)
    (hn : ∀ X ⊆ B, 0 ≤ w X) (hSupp : ∀ X ⊆ B, r < X.card → w X = 0)
    (hInc : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ B → E X → E Y)
    (hCap : MarginalCap A B r w) (I O : Finset α)
    (hI : I ⊆ B) (hO : O ⊆ B) (hIO : Disjoint I O)
    (hrI : I.card ≤ r) (hrU : r-I.card ≤ (A \ (I∪O)).card) :
    eventMass B w I O E ≤
      eventProb (A \ (I∪O)) (r-I.card) (residualEvent I B E) * totalMass B w I O := by
  classical
  induction hsize : (B \ (I∪O)).card using Nat.strong_induction_on generalizing I O with
  | ind d ih =>
    let U := A \ (I∪O)
    let C := B \ (I∪O)
    let s := r-I.card
    change C.card = d at hsize
    change s ≤ U.card at hrU
    change eventMass B w I O E ≤ eventProb U s (residualEvent I B E)*totalMass B w I O
    have hCU : C ⊆ U := by
      intro x hx
      obtain ⟨hxB,hxN⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hBA hxB,hxN⟩
    by_cases hC : C.Nonempty
    · by_cases h0 : s = 0
      · apply comparison_base hn hSupp hInc hI hrU
        · intro Y hY
          obtain ⟨_,hy⟩ := Finset.mem_powersetCard.mp hY
          rw [h0,Finset.card_eq_zero] at hy
          rw [hy,Finset.empty_inter,Finset.union_empty]
        · intro X _ hX hXr
          have hcard : X.card ≤ I.card := by dsimp [s] at h0; omega
          exact (Finset.eq_of_subset_of_card_le hX.1 hcard).ge
      · by_cases hfull : s = U.card
        · have hh : I ∪ (U ∩ B) ⊆ B := Finset.union_subset hI Finset.inter_subset_right
          apply comparison_base hn hSupp hInc hh hrU
          · intro Y hY
            obtain ⟨hYU,hy⟩ := Finset.mem_powersetCard.mp hY
            have hEq := Finset.eq_of_subset_of_card_le hYU (hfull.symm.trans_le hy.ge)
            rw [hEq]
          · exact fun _ hX hP _ => residual_containment hBA hX hP
        · have hs : 0 < s := Nat.pos_of_ne_zero h0
          have hsU : s < U.card := lt_of_le_of_ne hrU hfull
          have hInc' : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ U →
              residualEvent I B E X → residualEvent I B E Y := by
            intro X Y hxy _ hEX
            apply hInc _ (Finset.union_subset hI Finset.inter_subset_right) hEX
            exact Finset.union_subset_union (fun _ hx => hx) (Finset.inter_subset_inter hxy (fun _ hx => hx))
          have hDummy (i : α) (hiU : i ∈ U) (hiC : i ∉ C) (X : Finset α)
              (_ : X ⊆ U.erase i) : residualEvent I B E (insert i X) ↔ residualEvent I B E X := by
            have hiB : i ∉ B := fun hiB => hiC (Finset.mem_sdiff.mpr ⟨hiB,(Finset.mem_sdiff.mp hiU).2⟩)
            have he : (insert i X) ∩ B = X ∩ B := by
              ext a
              simp only [Finset.mem_inter,Finset.mem_insert]
              exact ⟨fun ⟨h,hB'⟩ => ⟨h.resolve_left (fun he' => hiB (he' ▸ hB')),hB'⟩,
                fun ⟨hx,hb⟩ => ⟨Or.inr hx,hb⟩⟩
            rw [residualEvent,residualEvent,he]
          obtain ⟨i,hi,hgood⟩ := choose_nondecreasing_coordinate hCU hC hs hsU hInc' hDummy
          let I' := insert i I
          let O' := insert i O
          have hiU : i ∈ U := hCU hi
          obtain ⟨hiB,hiN⟩ := Finset.mem_sdiff.mp hi
          have hiI : i ∉ I := fun hx => hiN (Finset.mem_union_left _ hx)
          have hiO : i ∉ O := fun hx => hiN (Finset.mem_union_right _ hx)
          have hIc : I'.card = I.card+1 := Finset.card_insert_of_notMem hiI
          have hnewI : I' ⊆ B := Finset.insert_subset_iff.mpr ⟨hiB,hI⟩
          have hnewO : O' ⊆ B := Finset.insert_subset_iff.mpr ⟨hiB,hO⟩
          have hD1 : Disjoint I' O := Finset.disjoint_insert_left.mpr ⟨hiO,hIO⟩
          have hD0 : Disjoint I O' := Finset.disjoint_insert_right.mpr ⟨hiI,hIO⟩
          have hsmall1 : (B \ (I'∪O)).card < d := by
            rw [show B \ (I'∪O) = C.erase i from sdiff_insert_left_prescription B I O i,
              Finset.card_erase_of_mem hi,hsize]
            have hh := Finset.card_pos.mpr hC
            omega
          have hsmall0 : (B \ (I∪O')).card < d := by
            rw [show B \ (I∪O') = C.erase i from sdiff_insert_right_prescription B I O i,
              Finset.card_erase_of_mem hi,hsize]
            have hh := Finset.card_pos.mpr hC
            omega
          have hU1 : A \ (I'∪O) = U.erase i := sdiff_insert_left_prescription A I O i
          have hU0 : A \ (I∪O') = U.erase i := sdiff_insert_right_prescription A I O i
          have hs1 : r-I'.card = s-1 := by rw [hIc]; dsimp [s]; omega
          have hcap1 : r-I'.card ≤ (A \ (I'∪O)).card := by
            rw [hs1,hU1,Finset.card_erase_of_mem hiU]
            omega
          have hcap0 : r-I.card ≤ (A \ (I∪O')).card := by
            rw [hU0,Finset.card_erase_of_mem hiU]
            change s ≤ _
            omega
          have h1 := ih _ hsmall1 I' O hnewI hO hD1 (by rw [hIc]; dsimp [s] at hs; omega) hcap1 rfl
          have h0' := ih _ hsmall0 I O' hI hnewO hD0 hrI hcap0 rfl
          rw [hU1,hs1] at h1
          rw [hU0] at h0'
          change eventMass B w I O' E ≤ eventProb (U.erase i) s (residualEvent I B E)*totalMass B w I O' at h0'
          have hER : ∀ Y ⊆ U.erase i, residualEvent I' B E Y ↔ residualEvent I B E (insert i Y) := by
            intro Y _
            simp only [residualEvent, I', residual_insert_hit hiB]
          rw [eventProb_congr hER] at h1
          exact split_mass_domination (totalMass_split B w I O i) (eventMass_split B w I O E i)
            (uniform_event_split hiU hs hsU) (hCap I O hI hO hIO hrI hsU i hi) h1 h0' hgood
    · have hCE : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      apply comparison_base hn hSupp hInc hI hrU
      · intro Y hY
        have hY' := (Finset.mem_powersetCard.mp hY).1
        have hE := residual_inter_empty hCE hY'
        rw [hE,Finset.union_empty]
      · intro X hXB hXP _
        have hh := residual_containment hBA hXB hXP
        have hE := residual_inter_empty hCE (show U ⊆ A \ (I∪O) from Finset.Subset.rfl)
        rwa [hE,Finset.union_empty] at hh

#print axioms conditional_comparison

end General.Strict.Transfer
