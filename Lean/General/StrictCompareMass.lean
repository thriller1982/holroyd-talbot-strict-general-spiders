module

/- SPDX-License-Identifier: MIT -/
public import General.StrictCompareUniform

@[expose] public section

namespace General.Strict.Transfer

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

def Compatible (I O X : Finset α) : Prop := I ⊆ X ∧ Disjoint O X

noncomputable def eventMass (B : Finset α) (w : Finset α → ℚ) (I O : Finset α)
    (E : Finset α → Prop) : ℚ := by
  classical
  exact ∑ X ∈ B.powerset, if Compatible I O X ∧ E X then w X else 0

noncomputable def totalMass (B : Finset α) (w : Finset α → ℚ) (I O : Finset α) : ℚ :=
  eventMass B w I O (fun _ => True)

theorem eventMass_split (B : Finset α) (w : Finset α → ℚ) (I O : Finset α)
    (E : Finset α → Prop) (i : α) :
    eventMass B w I O E = eventMass B w (insert i I) O E + eventMass B w I (insert i O) E := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  simp only [Compatible,Finset.insert_subset_iff,Finset.disjoint_insert_left]
  by_cases hi : i ∈ X <;> by_cases hI : I ⊆ X <;> by_cases hO : Disjoint O X <;>
    by_cases hE : E X <;> simp [hi,hI,hO,hE]

theorem totalMass_split (B : Finset α) (w : Finset α → ℚ) (I O : Finset α) (i : α) :
    totalMass B w I O = totalMass B w (insert i I) O + totalMass B w I (insert i O) :=
  eventMass_split B w I O _ i

omit [DecidableEq α] in
theorem totalMass_nonneg (B : Finset α) (w : Finset α → ℚ)
    (hn : ∀ X ⊆ B, 0 ≤ w X) (I O : Finset α) : 0 ≤ totalMass B w I O := by
  classical
  apply Finset.sum_nonneg
  intro X hx
  split_ifs
  · exact hn X (Finset.mem_powerset.mp hx)
  · exact le_rfl

omit [DecidableEq α] in
theorem eventMass_le_total (B : Finset α) (w : Finset α → ℚ)
    (hn : ∀ X ⊆ B, 0 ≤ w X) (I O : Finset α) (E : Finset α → Prop) :
    eventMass B w I O E ≤ totalMass B w I O := by
  classical
  unfold eventMass totalMass eventMass
  apply Finset.sum_le_sum
  intro X hx
  have hh := hn X (Finset.mem_powerset.mp hx)
  by_cases h : Compatible I O X <;> by_cases he : E X <;> simp [h,he,hh]

def residualEvent (I B : Finset α) (E : Finset α → Prop) (Y : Finset α) : Prop :=
  E (I ∪ (Y ∩ B))

omit [DecidableEq α] in
theorem eventProb_of_constant {U : Finset α} {s : ℕ} {E : Finset α → Prop}
    (hs : s ≤ U.card) (p : Prop)
    (he : ∀ Y ∈ U.powersetCard s, E Y ↔ p) :
    eventProb U s E = @ite ℚ p (Classical.propDecidable p) 1 0 := by
  classical
  by_cases h : p
  · have hh : eventLayer U s E = U.powersetCard s := by
      ext Y
      simp only [eventLayer,Finset.mem_filter]
      exact ⟨And.left,fun hy => ⟨hy,(he Y hy).mpr h⟩⟩
    rw [eventProb,hh,Finset.card_powersetCard,ite_eq_left h]
    exact div_self (by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hs))
  · have hh : eventLayer U s E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Y hy
      obtain ⟨hY,hE⟩ := Finset.mem_filter.mp hy
      exact h ((he Y hY).mp hE)
    simp [eventProb,hh,h]

theorem comparison_base {U B I O T : Finset α} {r s : ℕ}
    {w : Finset α → ℚ} {E : Finset α → Prop}
    (hn : ∀ X ⊆ B, 0 ≤ w X) (hSupp : ∀ X ⊆ B, r < X.card → w X = 0)
    (hInc : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ B → E X → E Y)
    (hTB : T ⊆ B) (hs : s ≤ U.card)
    (hUniform : ∀ Y ∈ U.powersetCard s, I ∪ (Y ∩ B) = T)
    (hDominated : ∀ X ⊆ B, Compatible I O X → X.card ≤ r → X ⊆ T) :
    eventMass B w I O E ≤ eventProb U s (residualEvent I B E) * totalMass B w I O := by
  classical
  have hVal : ∀ Y ∈ U.powersetCard s, residualEvent I B E Y ↔ E T := by
    intro Y hY
    rw [residualEvent,hUniform Y hY]
  rw [eventProb_of_constant hs (E T) hVal]
  by_cases h : E T
  · rw [ite_eq_left h,one_mul]
    exact eventMass_le_total B w hn I O E
  · rw [ite_eq_right h,zero_mul]
    unfold eventMass
    apply Finset.sum_nonpos
    intro X hX
    by_cases hXE : Compatible I O X ∧ E X
    · rw [ite_eq_left hXE]
      by_cases hXr : X.card ≤ r
      · exact (h (hInc (hDominated X (Finset.mem_powerset.mp hX) hXE.1 hXr) hTB hXE.2)).elim
      · rw [hSupp X (Finset.mem_powerset.mp hX) (by omega)]
    · rw [ite_eq_right hXE]

/-- Mixture comparison with unnormalized nonnegative weights and a
    nonnegative split direction on the uniform side. -/
theorem split_mass_domination {M M₁ M₀ q q₁ q₀ u u₁ u₀ t : ℚ}
    (hM : M = M₁+M₀) (hq : q = q₁+q₀)
    (hu : u = t*u₁+(1-t)*u₀) (hc : M₁ ≤ t*M)
    (h1 : q₁ ≤ u₁*M₁) (h0 : q₀ ≤ u₀*M₀) (hd : u₀ ≤ u₁) : q ≤ u*M := by
  rw [hq,hu]
  have hh := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd)
  have he := congrArg (fun z : ℚ => u₀*z) hM
  nlinarith only [hh,he,h1,h0]

#print axioms eventMass_split
#print axioms comparison_base
#print axioms split_mass_domination

end General.Strict.Transfer
