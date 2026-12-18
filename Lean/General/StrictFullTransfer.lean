module

/- SPDX-License-Identifier: MIT -/
public import General.StrictComparison

@[expose] public section

namespace General.Strict.Transfer

open Finset
open Kneser

variable {m : ℕ}

theorem event_traceLayer {B : VertSet m} {E : VertSet m → Prop} {r : ℕ} :
    eventLayer (univ : VertSet m) r (fun X => E (X∩B)) = traceLayer B E r := by
  ext X
  simp

theorem uniform_residual_yes {B : VertSet m} {E : VertSet m → Prop} {r : ℕ} {i : Fin m}
    (hr : 0 < r) (hi : i ∈ B) :
    eventProb (univ \ ({i} ∪ ∅) : VertSet m) (r-1) (residualEvent {i} B E) =
      starDensity r (traceLayer B E r) i := by
  have hu : i ∈ (univ : VertSet m) := Finset.mem_univ _
  have hU : (univ \ ({i} ∪ ∅) : VertSet m) = univ.erase i := by ext x; simp
  have hE : ∀ Y ⊆ (univ.erase i : VertSet m),
      residualEvent {i} B E Y ↔ E ((insert i Y) ∩ B) := by
    intro Y _
    rw [residualEvent, Finset.singleton_union]
    have hh : insert i (Y ∩ B) = (insert i Y) ∩ B := by
      simpa using residual_insert_hit (I:=(∅ : VertSet m)) (Y:=Y) hi
    rw [hh]
  have hc := event_hit_remove (E:=fun X : VertSet m => E (X∩B)) hu hr
  rw [hU,eventProb_congr hE,eventProb,← hc, eventCountHit,event_traceLayer,← starCount,
    starDensity,Finset.card_erase_of_mem hu,Finset.card_univ,Fintype.card_fin]

theorem uniform_residual_no {B : VertSet m} {E : VertSet m → Prop} {r : ℕ} {i : Fin m} :
    eventProb (univ \ (∅ ∪ {i}) : VertSet m) r (residualEvent ∅ B E) =
      antiStarDensity r (traceLayer B E r) i := by
  have hu : i ∈ (univ : VertSet m) := Finset.mem_univ _
  have hU : (univ \ (∅ ∪ {i}) : VertSet m) = univ.erase i := by ext x; simp
  have hE : ∀ Y ⊆ (univ.erase i : VertSet m),
      residualEvent ∅ B E Y ↔ E (Y∩B) := by simp [residualEvent]
  rw [hU,eventProb_congr hE,eventProb, event_miss_remove (U:=(univ : VertSet m)),
    event_traceLayer,← antiStarCount,antiStarDensity,Finset.card_erase_of_mem hu,
    Finset.card_univ,Fintype.card_fin]

/-- Complete Section 2 transfer theorem for a finitely supported rational
    distribution on subsets of B, given the conditional marginal cap. -/
theorem strict_transfer (r N : ℕ) (hr : 3 ≤ r) (hN : 2*r ≤ N)
    (B : VertSet ((r+N-1)+1)) (hB : B.Nonempty)
    (E : VertSet ((r+N-1)+1) → Prop) (hInc : IncreasingOn B E)
    (hInt : ∀ X ⊆ B, ∀ Y ⊆ B, E X → E Y → ¬ Disjoint X Y)
    (w : VertSet ((r+N-1)+1) → ℚ) (best : ℚ)
    (hn : ∀ X ⊆ B, 0 ≤ w X) (hSupp : ∀ X ⊆ B, r < X.card → w X = 0)
    (hNorm : totalMass B w ∅ ∅ = 1)
    (hCap : MarginalCap univ B r w)
    (hbest : best < 1) (hmax : ∀ j ∈ B, totalMass B w {j} ∅ ≤ best)
    (heta : (1-best)*max (2*(r : ℚ)/(5*N-4*r+6)) ((r : ℚ)/(N+2*r+1)) ≤ best) :
    let q := eventMass B w ∅ ∅ E
    q ≤ best ∧ (q = best → ∃ j ∈ B, ∀ X ⊆ B, X.card ≤ r → E X → j ∈ X) := by
  let m₀ := (r+N-1)+1
  intro q
  have hglobal : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ B → E X → E Y := hInc
  apply transfer_from_conditional_comparison r N (by omega) hN B hB E hInc hInt
    (fun j => totalMass B w {j} ∅) q best hbest hmax heta
  intro j hj
  let p := totalMass B w {j} ∅
  have hu : j ∈ (univ : VertSet m₀) := Finset.mem_univ _
  have hC : ((univ : VertSet m₀).erase j).card = m₀-1 := by
    rw [Finset.card_erase_of_mem hu,Finset.card_univ,Fintype.card_fin]
  have hyes : r - ({j} : VertSet m₀).card ≤ (univ \ ({j} ∪ ∅) : VertSet m₀).card := by
    rw [show (univ \ ({j} ∪ ∅) : VertSet m₀) = univ.erase j by ext x; simp,hC,Finset.card_singleton]
    dsimp [m₀]
    omega
  have hno : r - (∅ : VertSet m₀).card ≤ (univ \ (∅ ∪ {j}) : VertSet m₀).card := by
    rw [show (univ \ (∅ ∪ {j}) : VertSet m₀) = univ.erase j by ext x; simp,hC,Finset.card_empty]
    dsimp [m₀]; omega
  have h₁ := conditional_comparison (I:={j}) (O:=∅) (E:=E) (Finset.subset_univ B) hn hSupp
    hglobal hCap (by simp [hj]) (Finset.empty_subset _) (by simp)
    (by rw [Finset.card_singleton]; omega) hyes
  have h₀ := conditional_comparison (I:=∅) (O:={j}) (E:=E) (Finset.subset_univ B) hn hSupp
    hglobal hCap (Finset.empty_subset _) (by simp [hj]) (by simp) (by simp) hno
  rw [Finset.card_singleton,uniform_residual_yes (by omega) hj] at h₁
  rw [Finset.card_empty,Nat.sub_zero,uniform_residual_no] at h₀
  have hp := totalMass_split B w ∅ ∅ j
  have hq := eventMass_split B w ∅ ∅ E j
  change totalMass B w ∅ ∅ = p + totalMass B w ∅ {j} at hp
  rw [hNorm] at hp
  change q = eventMass B w {j} ∅ E + eventMass B w ∅ {j} E at hq
  have hp₀ : totalMass B w ∅ {j} = 1-p := by dsimp [p]; linarith only [hp]
  rw [hp₀] at h₀
  rw [hq]
  simpa only [p,mul_comm] using add_le_add h₁ h₀

#print axioms strict_transfer

end General.Strict.Transfer
