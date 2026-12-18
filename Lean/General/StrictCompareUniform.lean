module

/- SPDX-License-Identifier: MIT -/
public import General.StrictTransferTrace
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

namespace General.Strict.Transfer

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

noncomputable def eventLayer (U : Finset α) (s : ℕ) (E : Finset α → Prop) : Finset (Finset α) := by
  classical
  exact (U.powersetCard s).filter E

omit [DecidableEq α] in
@[simp] theorem mem_eventLayer {U : Finset α} {s : ℕ} {E : Finset α → Prop} {X : Finset α} :
    X ∈ eventLayer U s E ↔ X ⊆ U ∧ X.card = s ∧ E X := by
  classical
  simp [eventLayer, and_assoc]

noncomputable def eventProb (U : Finset α) (s : ℕ) (E : Finset α → Prop) : ℚ :=
  ((eventLayer U s E).card : ℚ)/(U.card.choose s : ℚ)

omit [DecidableEq α] in
theorem eventProb_nonneg (U : Finset α) (s : ℕ) (E : Finset α → Prop) :
    0 ≤ eventProb U s E := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [DecidableEq α] in
theorem eventProb_congr {U : Finset α} {s : ℕ} {E F : Finset α → Prop}
    (h : ∀ X ⊆ U, E X ↔ F X) : eventProb U s E = eventProb U s F := by
  have he : eventLayer U s E = eventLayer U s F := by
    ext X
    simp only [mem_eventLayer]
    exact ⟨fun ⟨hX,hc,hE⟩ => ⟨hX,hc,(h X hX).mp hE⟩,fun ⟨hX,hc,hF⟩ => ⟨hX,hc,(h X hX).mpr hF⟩⟩
  simp only [eventProb,he]

/-- The normalized density of an increasing event on a uniform layer
    cannot decrease when the sampled rank is raised. -/
theorem uniform_event_rank_mono {U : Finset α} {s t : ℕ} {E : Finset α → Prop}
    (hst : s ≤ t) (ht : t ≤ U.card)
    (hInc : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ U → E X → E Y) :
    eventProb U s E ≤ eventProb U t E := by
  classical
  let A := eventLayer U s E
  let B := eventLayer U t E
  let b := (U.card-s).choose (t-s)
  let a := t.choose s
  have hdeg : A.card*b ≤ B.card*a := by
    apply Finset.card_mul_le_card_mul (· ⊆ ·)
    · intro X hX
      obtain ⟨hXU,hXs,hXE⟩ := mem_eventLayer.mp hX
      have he : B.bipartiteAbove (· ⊆ ·) X = (U.powersetCard t).filter (X ⊆ ·) := by
        ext Y
        rw [Finset.mem_bipartiteAbove,Finset.mem_filter,Finset.mem_powersetCard]
        constructor
        · rintro ⟨hy,hxy⟩
          obtain ⟨hyu,hyt,_⟩ := mem_eventLayer.mp hy
          exact ⟨⟨hyu,hyt⟩,hxy⟩
        · rintro ⟨⟨hyu,hyt⟩,hxy⟩
          exact ⟨mem_eventLayer.mpr ⟨hyu,hyt,hInc hxy hyu hXE⟩,hxy⟩
      rw [he,Finset.card_filter_powersetCard_subset X U t hXU (hXs.trans_le hst),hXs]
    · intro Y hY
      have hh : A.bipartiteBelow (· ⊆ ·) Y ⊆ Y.powersetCard s := by
        intro X hX
        obtain ⟨hXA,hXY⟩ := Finset.mem_filter.mp hX
        exact Finset.mem_powersetCard.mpr ⟨hXY,(mem_eventLayer.mp hXA).2.1⟩
      have hc := Finset.card_le_card hh
      rwa [Finset.card_powersetCard,(mem_eventLayer.mp hY).2.1] at hc
  have hb : 0 < b := Nat.choose_pos (by omega)
  have hposA : (0 : ℚ) < (U.card.choose s) := by exact_mod_cast Nat.choose_pos (hst.trans ht)
  have hposB : (0 : ℚ) < (U.card.choose t) := by exact_mod_cast Nat.choose_pos ht
  have hChoose : U.card.choose t * a = U.card.choose s * b := Nat.choose_mul hst
  have hcross : (A.card*U.card.choose t)*b ≤ (B.card*U.card.choose s)*b := calc
    _ = (A.card*b)*U.card.choose t := by ac_rfl
    _ ≤ (B.card*a)*U.card.choose t := Nat.mul_le_mul_right _ hdeg
    _ = B.card*(U.card.choose t*a) := by ac_rfl
    _ = _ := by rw [hChoose,Nat.mul_assoc]
  apply (div_le_div_iff₀ hposA hposB).mpr
  exact_mod_cast Nat.le_of_mul_le_mul_right hcross hb

noncomputable def eventCountHit (U : Finset α) (s : ℕ) (E : Finset α → Prop) (i : α) : ℕ :=
  ((eventLayer U s E).filter (i ∈ ·)).card

theorem uniform_hit_card {U : Finset α} {s : ℕ} {i : α}
    (hi : i ∈ U) (hs : 0 < s) :
    ((U.powersetCard s).filter (i ∈ ·)).card = (U.card-1).choose (s-1) := by
  have he : (U.powersetCard s).filter (i ∈ ·) = (U.powersetCard s).filter ({i} ⊆ ·) := by ext X; simp
  rw [he,Finset.card_filter_powersetCard_subset _ _ _ (by simpa using hi) (by simpa using (show 1 ≤ s by omega))]
  simp

theorem event_hit_remove {U : Finset α} {s : ℕ} {E : Finset α → Prop} {i : α}
    (hi : i ∈ U) (hs : 0 < s) :
    eventCountHit U s E i = (eventLayer (U.erase i) (s-1) (fun X => E (insert i X))).card := by
  classical
  let A := eventLayer (U.erase i) (s-1) (fun X => E (insert i X))
  let B := (eventLayer U s E).filter (i ∈ ·)
  change B.card = A.card
  symm
  apply Finset.card_bij (fun X _ => insert i X)
  · intro X hX
    obtain ⟨hXU,hXs,hXE⟩ := mem_eventLayer.mp hX
    have hn : i ∉ X := fun hh => (Finset.notMem_erase i U) (hXU hh)
    apply Finset.mem_filter.mpr
    refine ⟨mem_eventLayer.mpr ⟨Finset.insert_subset_iff.mpr ⟨hi,hXU.trans (Finset.erase_subset _ _)⟩,?_,hXE⟩,
      Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hn,hXs]
    omega
  · intro X hx Y hy he
    have hnX : i ∉ X := fun hh => (Finset.notMem_erase i U) ((mem_eventLayer.mp hx).1 hh)
    have hnY : i ∉ Y := fun hh => (Finset.notMem_erase i U) ((mem_eventLayer.mp hy).1 hh)
    have h := congrArg (fun T : Finset α => T.erase i) he
    simpa [hnX,hnY] using h
  · intro Y hY
    obtain ⟨hYu,hYi⟩ := Finset.mem_filter.mp hY
    obtain ⟨hYU,hYs,hYE⟩ := mem_eventLayer.mp hYu
    refine ⟨Y.erase i,mem_eventLayer.mpr ⟨Finset.erase_subset_erase _ hYU,?_,?_⟩,Finset.insert_erase hYi⟩
    · rw [Finset.card_erase_of_mem hYi,hYs]
    · simpa only [Finset.insert_erase hYi] using hYE

theorem event_miss_remove {U : Finset α} {s : ℕ} {E : Finset α → Prop} {i : α} :
    (eventLayer (U.erase i) s E) = (eventLayer U s E).filter (i ∉ ·) := by
  ext X
  simp only [mem_eventLayer,Finset.mem_filter]
  constructor
  · exact fun ⟨hX,hc,hE⟩ => ⟨⟨hX.trans (Finset.erase_subset _ _),hc,hE⟩,
      fun hi => (Finset.notMem_erase _ _) (hX hi)⟩
  · rintro ⟨⟨hX,hc,hE⟩,hi⟩
    exact ⟨fun a ha => Finset.mem_erase.mpr ⟨fun he => hi (he ▸ ha),hX ha⟩,hc,hE⟩

theorem eventCount_split {U : Finset α} {s : ℕ} {E : Finset α → Prop} {i : α} :
    eventCountHit U s E i + (eventLayer (U.erase i) s E).card = (eventLayer U s E).card := by
  rw [event_miss_remove]
  exact Finset.card_filter_add_card_filter_not (s:=eventLayer U s E) (i ∈ ·)

theorem eventCount_hit_sum (U : Finset α) (s : ℕ) (E : Finset α → Prop) :
    (∑ i ∈ U, eventCountHit U s E i) = (eventLayer U s E).card*s := by
  classical
  unfold eventCountHit
  rw [show (∑ i ∈ U, ((eventLayer U s E).filter (i ∈ ·)).card) =
      ∑ i ∈ U, ∑ X ∈ eventLayer U s E, if i ∈ X then 1 else 0 by
        simp only [Finset.sum_boole, Nat.cast_id]]
  rw [Finset.sum_comm]
  simp only [Finset.sum_boole, Nat.cast_id]
  calc
    _ = ∑ X ∈ eventLayer U s E, s := by
      apply Finset.sum_congr rfl
      intro X hX
      obtain ⟨hXU,hXs,_⟩ := mem_eventLayer.mp hX
      rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hXU,hXs]
    _ = _ := by simp

#print axioms uniform_event_rank_mono
#print axioms event_hit_remove
#print axioms eventCount_hit_sum


def hitChance (U : Finset α) (s : ℕ) : ℚ := (s : ℚ)/U.card

theorem uniform_split_scaled {U : Finset α} {s : ℕ} {E : Finset α → Prop} {i : α}
    (hi : i ∈ U) (hs : 0 < s) (hsU : s < U.card) :
    let t := hitChance U s
    let Z := (U.card.choose s : ℚ)
    t*eventProb (U.erase i) (s-1) (fun X => E (insert i X)) =
      (eventCountHit U s E i : ℚ)/Z ∧
    (1-t)*eventProb (U.erase i) s E =
      ((eventLayer (U.erase i) s E).card : ℚ)/Z := by
  intro t Z
  have hcard := Finset.card_erase_of_mem hi
  have hyes := Kneser.choose_quotient_eq_falling (N:=U.card) (r:=s) (j:=1) hs hsU.le
  change ((U.card-1).choose (s-1) : ℚ)/Z = Kneser.fallingRatio U.card s 1 at hyes
  rw [Kneser.fallingRatio_one] at hyes
  change ((U.card-1).choose (s-1) : ℚ)/Z = t at hyes
  have hno := Kneser.antiStar_quotient (m:=U.card) (r:=s) (by omega) hsU
  have hh : ((U.card-1).choose s : ℚ)/Z = 1-t := by
    have hn : (U.card : ℚ) ≠ 0 := by exact_mod_cast (show U.card ≠ 0 by omega)
    rw [hno]
    dsimp [t,hitChance]
    field_simp
  have hC : (((U.card-1).choose (s-1) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show s-1 ≤ U.card-1 by omega))
  have hD : (((U.card-1).choose s : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show s ≤ U.card-1 by omega))
  constructor
  · rw [event_hit_remove hi hs, eventProb, hcard, ← hyes]
    field_simp
  · rw [eventProb, hcard, ← hh]
    field_simp

theorem uniform_event_split {U : Finset α} {s : ℕ} {E : Finset α → Prop} {i : α}
    (hi : i ∈ U) (hs : 0 < s) (hsU : s < U.card) :
    eventProb U s E =
      hitChance U s*eventProb (U.erase i) (s-1) (fun X => E (insert i X)) +
      (1-hitChance U s)*eventProb (U.erase i) s E := by
  obtain ⟨h1,h2⟩ := uniform_split_scaled (E:=E) hi hs hsU
  rw [h1,h2,← add_div,← Nat.cast_add,eventCount_split]
  rfl

noncomputable def eventBias (U : Finset α) (s : ℕ) (E : Finset α → Prop) (i : α) : ℚ :=
  (eventCountHit U s E i : ℚ) - hitChance U s * ((eventLayer U s E).card : ℚ)

theorem eventBias_sum {U : Finset α} {s : ℕ} (hU : 0 < U.card) (E : Finset α → Prop) :
    (∑ i ∈ U, eventBias U s E i) = 0 := by
  unfold eventBias
  rw [Finset.sum_sub_distrib]
  rw [← Nat.cast_sum,eventCount_hit_sum,Nat.cast_mul,Finset.sum_const,nsmul_eq_mul]
  have hn : (U.card : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hU
  unfold hitChance
  field_simp
  ring

theorem eventBias_factor {U : Finset α} {s : ℕ} {E : Finset α → Prop} {i : α}
    (hi : i ∈ U) (hs : 0 < s) (hsU : s < U.card) :
    let t := hitChance U s
    let Z := (U.card.choose s : ℚ)
    eventBias U s E i =
      Z*t*(1-t)*(eventProb (U.erase i) (s-1) (fun X => E (insert i X)) -
                  eventProb (U.erase i) s E) := by
  intro t Z
  have hZ : Z ≠ 0 := by dsimp [Z]; exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hsU.le)
  obtain ⟨h1,h2⟩ := uniform_split_scaled (E:=E) hi hs hsU
  change _ = (eventCountHit U s E i : ℚ)/Z at h1
  have he := uniform_event_split (E:=E) hi hs hsU
  have hA := (eq_div_iff hZ).mp h1
  have hB := (div_eq_iff hZ).mp (show ((eventLayer U s E).card : ℚ)/Z = _ from he)
  unfold eventBias
  rw [← hA,hB]
  change _ = _
  ring

theorem eventBias_iff {U : Finset α} {s : ℕ} {E : Finset α → Prop} {i : α}
    (hi : i ∈ U) (hs : 0 < s) (hsU : s < U.card) :
    0 ≤ eventBias U s E i ↔ eventProb (U.erase i) s E ≤
      eventProb (U.erase i) (s-1) (fun X => E (insert i X)) := by
  rw [eventBias_factor hi hs hsU]
  have hY : (0 : ℚ) < U.card.choose s := by exact_mod_cast Nat.choose_pos hsU.le
  have hU : (0 : ℚ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
  have hT : 0 < hitChance U s := div_pos (by exact_mod_cast hs) hU
  have hL : 0 < 1-hitChance U s := by
    apply sub_pos.mpr
    exact (Rat.div_lt_iff hU).mpr (by rw [one_mul]; exact_mod_cast hsU)
  have hp := mul_pos (mul_pos hY hT) hL
  exact ⟨fun h => sub_nonneg.mp (nonneg_of_mul_nonneg_right h hp), fun h =>
    mul_nonneg hp.le (sub_nonneg.mpr h)⟩

/-- If the event ignores all dummy coordinates, at least one remaining real
    coordinate has a nonnegative split difference. -/
theorem choose_nondecreasing_coordinate {U C : Finset α} {s : ℕ} {E : Finset α → Prop}
    (hCU : C ⊆ U) (hC : C.Nonempty) (hs : 0 < s) (hsU : s < U.card)
    (hInc : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ U → E X → E Y)
    (hDummy : ∀ i ∈ U, i ∉ C → ∀ X ⊆ U.erase i, E (insert i X) ↔ E X) :
    ∃ i ∈ C, eventProb (U.erase i) s E ≤
      eventProb (U.erase i) (s-1) (fun X => E (insert i X)) := by
  classical
  have hD (i : α) (hi : i ∈ U) (hiC : i ∉ C) : eventBias U s E i ≤ 0 := by
    have hcap : s ≤ (U.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    have hmon := uniform_event_rank_mono (U:=U.erase i) (E:=E) (by omega : s-1 ≤ s) hcap
      (fun {_ _} hXY hYU hEX => hInc hXY (hYU.trans (Finset.erase_subset _ _)) hEX)
    rw [eventBias_factor hi hs hsU, eventProb_congr (hDummy i hi hiC)]
    have hY : (0 : ℚ) ≤ U.card.choose s := Nat.cast_nonneg _
    have hU : (0 : ℚ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
    have hT : 0 ≤ hitChance U s := div_nonneg (Nat.cast_nonneg _) hU.le
    have hL : 0 ≤ 1-hitChance U s := by
      apply sub_nonneg.mpr
      exact ((Rat.div_lt_iff hU).mpr (by rw [one_mul]; exact_mod_cast hsU)).le
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hY hT) hL) (sub_nonpos.mpr hmon)
  by_contra hx
  have hReal (i : α) (hi : i ∈ C) : eventBias U s E i < 0 := by
    by_contra h
    exact hx ⟨i,hi,(eventBias_iff (hCU hi) hs hsU).mp (le_of_not_gt h)⟩
  obtain ⟨i,hi⟩ := hC
  have hh : (∑ j ∈ U, eventBias U s E j) < ∑ _j ∈ U, (0 : ℚ) := by
    apply Finset.sum_lt_sum
    · intro j hj
      by_cases hjC : j ∈ C
      · exact (hReal j hjC).le
      · exact hD j hj hjC
    · exact ⟨i,hCU hi,hReal i hi⟩
  simp only [eventBias_sum (by omega : 0 < U.card) E, Finset.sum_const_zero, lt_self_iff_false] at hh

#print axioms uniform_event_split
#print axioms choose_nondecreasing_coordinate

end General.Strict.Transfer
