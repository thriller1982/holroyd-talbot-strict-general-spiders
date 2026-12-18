module

/- SPDX-License-Identifier: MIT -/
public import General.StrictOddShiftCounts
public import General.StrictConditionalPolynomials

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

theorem terminalSingle_other_ne {i j : Fin m} (h : i ≠ j)
    (hi : ell i % 2 = 1) (hj : ell j % 2 = 1) :
    terminalSingle i hi ≠ terminalSingle j hj := by
  intro he
  apply h
  exact congrArg (fun x : V => match x with | .centre => none | .arm a _ => some a) he
    |> Option.some.inj

theorem oddFlag_marked_arm (S : VS) (j : Fin m) (hj : ell j % 2 = 1)
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    ArmBoundary S j ∧ ¬ ArmBoundary (exchange (terminalSingle j hj) .centre S) j := by
  refine ⟨Or.inr ⟨hj,hy⟩,?_⟩
  rintro (⟨_,he⟩|⟨_,hh⟩)
  · omega
  · exact hc ((exchange_has_left S).mp hh)

theorem oddFlag_other_arm (S : VS) (j : Fin m) (hj : ell j % 2 = 1)
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) (i : Fin m) (hi : i ≠ j) :
    (ArmBoundary S i ↔ ∃ h : ell i % 2 = 1, Has S (terminalSingle i h)) ∧
    (ArmBoundary (exchange (terminalSingle j hj) .centre S) i ↔ ell i % 2 = 0 ∨
      ∃ h : ell i % 2 = 1, Has S (terminalSingle i h)) := by
  have hC : Has (exchange (terminalSingle j hj) .centre S) .centre :=
    (exchange_has_right (terminalSingle_ne_centre j hj) S).mpr hy
  have hOther (h : ell i % 2 = 1) :
      Has (exchange (terminalSingle j hj) .centre S) (terminalSingle i h) ↔
        Has S (terminalSingle i h) :=
    exchange_has_of_ne (terminalSingle_other_ne hi h hj) (terminalSingle_ne_centre i h) S
  unfold ArmBoundary
  constructor
  · simp [hc]
  · simp only [hC,hOther,true_and]

theorem oddFlag_marked_common (S : VS) (j : Fin m) (hj : ell j % 2 = 1)
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    ∀ i, (ArmBoundary S i ∨ ArmBoundary (exchange (terminalSingle j hj) .centre S) i) ↔
      i = j ∨ ArmBoundary (exchange (terminalSingle j hj) .centre S) i := by
  intro i
  by_cases hi : i = j
  · subst i
    simp [(oddFlag_marked_arm S j hj hy hc).1]
  · obtain ⟨hS,hT⟩ := oddFlag_other_arm S j hj hy hc i hi
    rw [hS,hT]
    simp [hi,or_left_comm]

theorem markedOpposite_compatible_iff (S : VS) (j : Fin m) (hj : ell j % 2 = 1)
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    LoneCompatible (exchange (terminalSingle j hj) .centre S) ↔
      ∀ i (_hi : i ≠ j) (ho : ell i % 2 = 1), ¬ Has S (terminalSingle i ho) := by
  have hC : Has (exchange (terminalSingle j hj) .centre S) .centre :=
    (exchange_has_right (terminalSingle_ne_centre j hj) S).mpr hy
  constructor
  · intro h i hi ho ha
    exact h i ho hC ((exchange_has_of_ne (terminalSingle_other_ne hi ho hj)
      (terminalSingle_ne_centre i ho) S).mpr ha)
  · intro h i ho _ ha
    by_cases hi : i = j
    · subst i
      exact hc ((exchange_has_left S).mp ha)
    · exact h i hi ho ((exchange_has_of_ne (terminalSingle_other_ne hi ho hj)
        (terminalSingle_ne_centre i ho) S).mp ha)

theorem signed_path_of_nat_sub_one {b u : ℕ} (h : u ≤ b) (k : ℕ) :
    signedPathCoeff ((b : ℤ) - u - 1) k = pathCoeff (b-u-1) k := by
  have hn : ¬ (b : ℤ) - u - 1 < -1 := by omega
  unfold signedPathCoeff
  rw [ite_eq_right hn]
  congr 1
  omega

/-- Exact coefficient difference in the hub-to-mark transfer, valid
    also if every paired left vertex has already been selected. -/
theorem move_special_coefficient {b u : ℕ} (h : u ≤ b) (k : ℕ) :
    pathCoeff (b-u) k =
      pathCoeff (b-u-1) k + shiftN (signedPathCoeff ((b : ℤ)-u-2)) k := by
  have hx : 0 ≤ (b : ℤ) - u := by omega
  have hh := signedPathCoeff_recurrence hx k
  rw [signed_path_of_nat_sub_one h k] at hh
  have hNat : (b : ℤ) - u = ((b-u : ℕ) : ℤ) := by omega
  rw [hNat,signedPathCoeff_of_nat] at hh
  rw [hNat]
  exact hh

theorem loneSet_card_exchange (S : VS) {u v : V} (h : u ≠ v)
    (hu : loneCoordinate u) (hv : loneCoordinate v) :
    (loneSet (exchange u v S)).card = (loneSet S).card := by
  let L : ArmTraces ell := fun _ => ∅
  have hh := exchange_card u v (traceSet S L L)
  rw [exchangeLone_traceSet S L L h hu hv,traceSet_card,traceSet_card] at hh
  simpa [L] using hh

theorem marked_rank_vectors_eq (S : VS) (L : ArmTraces ell) (r : ℕ)
    (j : Fin m) (hj : ell j % 2 = 1) :
    eligibleRankVectors (exchange (terminalSingle j hj) .centre S) L r =
      eligibleRankVectors S L r := by
  classical
  unfold eligibleRankVectors
  rw [loneSet_card_exchange S (terminalSingle_ne_centre j hj)
    (terminalSingle_lone j hj) centre_lone]

noncomputable def movedMarkedFactor (T : VS) (L : ArmTraces ell)
    (j i : Fin m) (k : ℕ) : ℕ :=
  if i = j then shiftN (signedPathCoeff ((ell i/2 : ℕ) - ((L i).card : ℤ) - 2)) k
    else (flaggedArmLayer L (ArmBoundary T) i k).card

theorem oddShift_markFibre_exact_coefficient (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ)
    (hs : LoneCompatible S) (ht : LoneCompatible (exchange (terminalSingle j hj) .centre S))
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    (afterOddTraceRank j hj S L r).card =
      (fixedTraceRank S L r).card +
        ∑ k ∈ eligibleRankVectors S L r, ∏ i,
          movedMarkedFactor (exchange (terminalSingle j hj) .centre S) L j i (k i).val := by
  classical
  let T := exchange (terminalSingle j hj) .centre S
  let bans := fun i => ArmBoundary S i ∨ ArmBoundary T i
  have hfRun (k : ArmRankVectors ell) :
      (∏ i, (flaggedArmLayer L (ArmBoundary T) i (k i).val).card) =
      (∏ i, (flaggedArmLayer L bans i (k i).val).card) +
        ∏ i, movedMarkedFactor T L j i (k i).val := by
    have hC := oddFlag_marked_common S j hj hy hc
    obtain ⟨hbS,hbT⟩ := oddFlag_marked_arm S j hj hy hc
    have he (i : Fin m) (hi : i ≠ j) :
        (flaggedArmLayer L bans i (k i).val).card =
          (flaggedArmLayer L (ArmBoundary T) i (k i).val).card := by
      have hh : bans i ↔ ArmBoundary T i := (hC i).trans (by simp [hi,T])
      rw [flaggedArmLayer_card,flaggedArmLayer_card,propext hh]
    have hAt :
        (flaggedArmLayer L (ArmBoundary T) j (k j).val).card =
          (flaggedArmLayer L bans j (k j).val).card + movedMarkedFactor T L j j (k j).val := by
      have hB : bans j := Or.inl hbS
      rw [flaggedArmLayer_card,flaggedArmLayer_card,ite_eq_right hbT,ite_eq_left hB,
        movedMarkedFactor,ite_eq_left rfl]
      exact move_special_coefficient (by simpa using (Finset.card_le_univ (s := L j))) _
    have hE := Finset.mem_univ j
    rw [← Finset.prod_erase_mul _ _ hE,← Finset.prod_erase_mul _ _ hE,
      ← Finset.prod_erase_mul _ _ hE,hAt]
    have hRest :
        (∏ i ∈ (Finset.univ : Finset (Fin m)).erase j,
          (flaggedArmLayer L bans i (k i).val).card) =
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j,
          (flaggedArmLayer L (ArmBoundary T) i (k i).val).card := by
      apply Finset.prod_congr rfl
      intro i hi
      exact he i (Finset.ne_of_mem_erase hi)
    have hMove :
        (∏ i ∈ (Finset.univ : Finset (Fin m)).erase j,
          movedMarkedFactor T L j i (k i).val) =
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j,
          (flaggedArmLayer L (ArmBoundary T) i (k i).val).card := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [movedMarkedFactor,ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [hRest,hMove,Nat.mul_add]
  have hOld := oddShift_markFibre_card j hj S L r hs ht hy hc
  change _ + (flaggedTraceRank S L bans r).card = _ + (fixedTraceRank T L r).card at hOld
  have hF : (fixedTraceRank T L r).card =
      (flaggedTraceRank S L bans r).card +
        ∑ k ∈ eligibleRankVectors S L r, ∏ i, movedMarkedFactor T L j i (k i).val := by
    rw [← flaggedTraceRank_eq_fixed T L r ht,flaggedTraceRank_card,flaggedTraceRank_card]
    rw [show eligibleRankVectors T L r = eligibleRankVectors S L r from
      marked_rank_vectors_eq _ _ _ _ _]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact hfRun k
  rw [hF] at hOld
  change _ = (fixedTraceRank S L r).card +
    ∑ k ∈ eligibleRankVectors S L r, ∏ i, movedMarkedFactor T L j i (k i).val
  omega

#print axioms oddFlag_marked_common
#print axioms oddShift_markFibre_exact_coefficient

end General.Strict
