module

/- SPDX-License-Identifier: MIT -/
public import General.StrictLexBlocks
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

namespace General.Strict.Shadow

open Finset
open scoped FinsetFamily

variable {n : ℕ}

noncomputable def restrictedShadow (A : Family n) (k : ℕ) (E : Ground n) : Family n :=
  (upShadow^[k] A).filter (Disjoint E ·)

@[simp] theorem mem_restrictedShadow {A : Family n} {k : ℕ} {E X : Ground n} :
    X ∈ restrictedShadow A k E ↔
      (∃ Y ∈ A, Y ⊆ X ∧ X.card = Y.card+k) ∧ Disjoint E X := by
  simp [restrictedShadow, Finset.mem_upShadow_iterate_iff_exists_mem_card_add]

theorem restrictedShadow_subpattern {A : Family n} {I E : Ground n} {r k : ℕ}
    (hA : A ⊆ patternFamily r I E) :
    restrictedShadow A k E ⊆ patternFamily (r+k) I E := by
  intro X hx
  obtain ⟨⟨Y,hY,hYX,hcard⟩,hE⟩ := mem_restrictedShadow.mp hx
  obtain ⟨hYr,hYI,_⟩ := mem_patternFamily.mp (hA hY)
  exact mem_patternFamily.mpr ⟨by omega,hYI.trans hYX,hE⟩

/-- Count nested pairs inside a required/forbidden pattern. The same proof
    works for any finite pattern family, not only lex initial segments. -/
theorem pattern_extension_edge_bound {A : Family n} {I E : Ground n} {r k : ℕ}
    (hA : A ⊆ patternFamily r I E) (hI : I.card ≤ r) :
    A.card * (n-E.card-r).choose k ≤ (restrictedShadow A k E).card *
      (r+k-I.card).choose (r-I.card) := by
  classical
  apply Finset.card_mul_le_card_mul (· ⊆ ·)
  · intro Y hY
    obtain ⟨hYr,_,hEY⟩ := mem_patternFamily.mp (hA hY)
    have he : (restrictedShadow A k E).bipartiteAbove (· ⊆ ·) Y =
        patternFamily (r+k) Y E := by
      ext X
      rw [Finset.mem_bipartiteAbove, mem_patternFamily]
      constructor
      · rintro ⟨hx,hYX⟩
        obtain ⟨hX,_,hXE⟩ := mem_patternFamily.mp (restrictedShadow_subpattern hA hx)
        exact ⟨hX,hYX,hXE⟩
      · rintro ⟨hX,hYX,hEX⟩
        exact ⟨mem_restrictedShadow.mpr ⟨⟨Y,hY,hYX,by omega⟩,hEX⟩,hYX⟩
    rw [he, patternFamily_card (by omega) hEY, hYr, Nat.add_sub_cancel_left]
  · intro X hX
    obtain ⟨hXr,hIX,_⟩ := mem_patternFamily.mp (restrictedShadow_subpattern hA hX)
    have hs : A.bipartiteBelow (· ⊆ ·) X ⊆ (X.powersetCard r).filter (I ⊆ ·) := by
      intro Y hy
      obtain ⟨hY,hYX⟩ := Finset.mem_filter.mp hy
      obtain ⟨hYr,hIY,_⟩ := mem_patternFamily.mp (hA hY)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hYX,hYr⟩,hIY⟩
    have hc := Finset.card_le_card hs
    rwa [Finset.card_filter_powersetCard_subset I X r hIX hI, hXr] at hc

/-- Normalized density inside a pattern cannot decrease as the rank grows. -/
theorem pattern_density_mono {A : Family n} {I E : Ground n} {r k : ℕ}
    (hA : A ⊆ patternFamily r I E) (hI : I.card ≤ r)
    (hcap : r+k ≤ n-E.card) :
    (A.card : ℚ) / ((n-E.card-I.card).choose (r-I.card) : ℚ) ≤
      ((restrictedShadow A k E).card : ℚ) / ((n-E.card-I.card).choose (r+k-I.card) : ℚ) := by
  let M := n-E.card-I.card
  let a := r-I.card
  let b := r+k-I.card
  let X := (restrictedShadow A k E).card
  let out := (n-E.card-r).choose k
  let inn := b.choose a
  change (A.card : ℚ) / (M.choose a : ℚ) ≤ (X : ℚ) / (M.choose b : ℚ)
  have hp : 0 < out := Nat.choose_pos (by omega)
  have hpa : 0 < M.choose a := Nat.choose_pos (by dsimp [M,a]; omega)
  have hpb : 0 < M.choose b := Nat.choose_pos (by dsimp [M,b]; omega)
  have h := pattern_extension_edge_bound (k:=k) hA hI
  change A.card*out ≤ X*inn at h
  have he : M.choose b * inn = M.choose a * out := by
    unfold inn
    rw [Nat.choose_mul (by dsimp [a,b]; omega : a ≤ b)]
    rw [show M-a = n-E.card-r by dsimp [M,a]; omega,
      show b-a = k by dsimp [a,b]; omega]
  have hc : (A.card*M.choose b)*out ≤ (X*M.choose a)*out := by
    calc
      _ = (A.card*out)*M.choose b := by ac_rfl
      _ ≤ (X*inn)*M.choose b := Nat.mul_le_mul_right _ h
      _ = X*(M.choose b*inn) := by ac_rfl
      _ = _ := by rw [he, Nat.mul_assoc]
  apply (div_le_div_iff₀ (by exact_mod_cast hpa) (by exact_mod_cast hpb)).mpr
  exact_mod_cast (Nat.le_of_mul_le_mul_right hc hp)

#print axioms pattern_density_mono

end General.Strict.Shadow
