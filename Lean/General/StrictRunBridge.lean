module

/- SPDX-License-Identifier: MIT -/
public import General.StrictShiftSlices
public import General.StrictRunProducts

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

/-- Promotion of a right-only set has the same image definition as
    local run compression, even on the ambient space of all sets. -/
theorem ordinaryShift_eq_runShift {u v : V} (huv : u ≠ v) (F : VS → Prop) :
    ordinaryShift F u v =
      RunProducts.shift (fun A => ¬ Has A u ∧ Has A v) (exchange u v) F := by
  classical
  funext A
  apply propext
  unfold RunProducts.shift
  have flip_back (X : VS) := exchange_exchange huv X
  constructor
  · intro ha
    rcases ha with ⟨hu,hv,hf⟩ | ⟨hu,hv,hf|hf⟩ | ⟨hu,hv,hf,he⟩ | ⟨hu,hv,hf⟩
    · exact ⟨A,hf,ite_eq_right (by simp [hu])⟩
    · exact ⟨A,hf,ite_eq_right (by simp [hu])⟩
    · by_cases h : F A
      · exact ⟨A,h,ite_eq_right (by simp [hu])⟩
      · have hh : (¬ Has (exchange u v A) u ∧ Has (exchange u v A) v) ∧
            ¬ F (exchange u v (exchange u v A)) := by
          simpa [exchange_has_right huv,flip_back] using And.intro (And.intro hv hu) h
        exact ⟨_,hf,(ite_eq_left hh).trans (flip_back A)⟩
    · exact ⟨A,hf,ite_eq_right (by simp [he])⟩
    · exact ⟨A,hf,ite_eq_right (by simp [hv])⟩
  · rintro ⟨X,hx,he⟩
    by_cases h : (¬ Has X u ∧ Has X v) ∧ ¬ F (exchange u v X)
    · rw [ite_eq_left h] at he
      rw [← he]
      exact Or.inr (Or.inl ⟨(exchange_has_left X).mpr h.1.2,
        fun hh => h.1.1 ((exchange_has_right huv X).mp hh),
        Or.inr (by simpa only [flip_back] using hx)⟩)
    · rw [ite_eq_right h] at he
      subst A
      unfold ordinaryShift
      by_cases hu : Has X u <;> by_cases hv : Has X v
      · exact Or.inl ⟨hu,hv,hx⟩
      · exact Or.inr (Or.inl ⟨hu,hv,Or.inl hx⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hu,hv,hx,Classical.byContradiction
          (fun hh => h ⟨⟨hu,hv⟩,hh⟩)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hu,hv,hx⟩))

#print axioms ordinaryShift_eq_runShift

end General.Strict
