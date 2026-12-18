module

/- SPDX-License-Identifier: MIT -/
public import General.StrictTailConnectivity

@[expose] public section

namespace General.Strict

open PairSeat

variable {α : Type}

/-- Any small distinct trace avoiding i extends to a pure r-tail avoiding i,
    provided there are at least r+1 ground coordinates. -/
theorem exists_rank_lift_avoiding {U S : List α} {i : α} {r : Nat}
    (hU : U.Nodup) (hS : S.Nodup) (hsub : ∀ a ∈ S, a ∈ U)
    (hi : i ∉ S) (hr : S.length ≤ r) (hsize : r+1 ≤ U.length) :
    ∃ T, PureTail U r T ∧ i ∉ T ∧ ∀ a ∈ S, a ∈ T := by
  obtain ⟨C,hC,hdis⟩ :=
    exists_pure_tail_avoiding (U := U) (k := r-S.length) (forbidden := i::S)
      hU (by simp only [List.length_cons]; omega)
  refine ⟨S++C, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hS, hC.1, fun a ha b hb he => hdis b hb (List.mem_cons.mpr (Or.inr (he ▸ ha)))⟩
  · rw [List.length_append, hC.2.1]
    omega
  · intro a ha
    exact (List.mem_append.mp ha).elim (hsub a) (hC.2.2 a)
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact hi h
    · exact hdis i h (.head _)
  · exact fun a ha => List.mem_append.mpr (Or.inl ha)

/-- Transfer equality's combinatorial conclusion: once no avoiding full-rank
    lift lies in the increasing event, every event trace of size ≤ r contains i. -/
theorem common_of_no_avoiding_lift {U B : List α} {i : α} {r : Nat}
    {event : List α → Prop}
    (hU : U.Nodup) (hBU : ∀ a ∈ B, a ∈ U) (hsize : r+1 ≤ U.length)
    (hinc : ∀ S T, (∀ a ∈ S, a ∈ T) → event S → event T)
    (hNo : ∀ T, PureTail U r T → i ∉ T → ¬ event (select T (fun x => x ∈ B))) :
    ∀ S, S.Nodup → (∀ a ∈ S, a ∈ B) → S.length ≤ r → event S → i ∈ S := by
  classical
  intro S hS hSB hr he
  apply Classical.byContradiction
  intro hn
  obtain ⟨T, hT, hiT, hST⟩ := exists_rank_lift_avoiding hU hS (fun a ha => hBU a (hSB a ha))
    hn hr hsize
  exact hNo T hT hiT (hinc S _ (fun a ha => mem_select.mpr ⟨hST a ha, hSB a ha⟩) he)

#print axioms exists_rank_lift_avoiding
#print axioms common_of_no_avoiding_lift

end General.Strict
