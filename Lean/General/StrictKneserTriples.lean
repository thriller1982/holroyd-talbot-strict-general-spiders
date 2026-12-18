module

/- SPDX-License-Identifier: MIT -/
public import General.StrictKneserEnergy

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

theorem mem_disjointLayer {A B : VertSet m} {r : ℕ} :
    B ∈ disjointLayer A r ↔ B.card = r ∧ Disjoint A B := by
  simp [disjointLayer, Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left, and_comm]

theorem thirdLayer_eq_filter (A B : VertSet m) (r : ℕ) :
    (disjointLayer A r).filter (Disjoint B ·) = disjointLayer (A ∪ B) r := by
  ext C
  simp only [Finset.mem_filter, mem_disjointLayer, Finset.disjoint_union_left, and_assoc]

/-- Every ordered disjoint pair of r-sets has precisely the same number
    of completions to an ordered disjoint triple. -/
theorem thirdLayer_card {A B : VertSet m} {r : ℕ}
    (hA : A.card = r) (hB : B ∈ disjointLayer A r) :
    ((disjointLayer A r).filter (Disjoint B ·)).card = (m-2*r).choose r := by
  obtain ⟨hb,hd⟩ := mem_disjointLayer.mp hB
  rw [thirdLayer_eq_filter,disjointLayer_card,Finset.card_union_of_disjoint hd,hA,hb,two_mul]

/-- The second and third positions of the disjoint triple sample have the
    same offset in the sum: the disjoint graph on the neighbors is regular. -/
theorem sum_third_marginal {A : VertSet m} {r : ℕ} (hA : A.card = r) (f : Vec m) :
    (∑ B ∈ disjointLayer A r, ∑ C ∈ (disjointLayer A r).filter (Disjoint B ·), f C) =
      (∑ B ∈ disjointLayer A r, f B) * ((m-2*r).choose r : ℚ) := by
  classical
  let D := disjointLayer A r
  let k : ℚ := (m-2*r).choose r
  calc
    _ = ∑ B ∈ D, ∑ C ∈ D, if Disjoint B C then f C else 0 := by
      simp only [D, Finset.sum_filter]
    _ = ∑ C ∈ D, ∑ B ∈ D, if Disjoint B C then f C else 0 := Finset.sum_comm
    _ = ∑ C ∈ D, f C * k := by
      apply Finset.sum_congr rfl
      intro C hC
      have he : (∑ B ∈ D, if Disjoint B C then f C else 0) =
          ∑ B ∈ D, if Disjoint C B then f C else 0 := by
        apply Finset.sum_congr rfl
        intro B _
        by_cases hb : Disjoint B C
        · simp [hb, hb.symm]
        · have hh : ¬ Disjoint C B := fun hh => hb hh.symm
          simp [hb, hh]
      rw [he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        thirdLayer_card hA hC]
      exact mul_comm _ _
    _ = _ := by simp only [k, D, Finset.sum_mul]

/-- Conditioning on the first member A of a uniform ordered disjoint triple,
    an inequality for the sum across the three members gives
    f(A) + 2 Tf(A) ≤ 1 pointwise on the uniform layer. -/
theorem triple_pointwise {r : ℕ} {A : VertSet m} (hr : 3*r ≤ m) (hA : A.card = r)
    (f : Vec m)
    (hTri : ∀ B ∈ disjointLayer A r, ∀ C ∈ (disjointLayer A r).filter (Disjoint B ·),
      f A + f B + f C ≤ 1) :
    f A + 2 * average r f A ≤ 1 := by
  classical
  let D := disjointLayer A r
  let k : ℚ := (m-2*r).choose r
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast (Nat.choose_pos (show r ≤ m-2*r by omega))
  have hD : 0 < (D.card : ℚ) := by
    have hh : 0 < D.card := by
      change 0 < (disjointLayer A r).card
      rw [disjointLayer_card, hA]
      exact Nat.choose_pos (by omega)
    exact_mod_cast hh
  have hstep (B : VertSet m) (hB : B ∈ D) :
      k * (f A + f B) + ∑ C ∈ D.filter (Disjoint B ·), f C ≤ k := by
    have hcard : (D.filter (Disjoint B ·)).card = (m-2*r).choose r := thirdLayer_card hA hB
    calc
      _ = ∑ C ∈ D.filter (Disjoint B ·), (f A + f B + f C) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ _C ∈ D.filter (Disjoint B ·), (1 : ℚ) :=
        Finset.sum_le_sum (hTri B hB)
      _ = k := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  have hs := Finset.sum_le_sum (fun B hB => hstep B hB)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul] at hs
  have hthird :
      (∑ B ∈ D, ∑ C ∈ D.filter (Disjoint B ·), f C) = (∑ B ∈ D, f B) * k :=
    sum_third_marginal hA f
  rw [hthird] at hs
  have ht : (D.card : ℚ) * f A + 2 * (∑ B ∈ D, f B) ≤ (D.card : ℚ) := by
    apply Rat.le_of_mul_le_mul_right _ hk
    grind
  unfold average
  change f A + 2 * ((∑ B ∈ D, f B) / (D.card : ℚ)) ≤ 1
  apply Rat.le_of_mul_le_mul_right _ hD
  rw [add_mul, mul_assoc 2, Rat.div_mul_cancel (ne_of_gt hD), one_mul]
  simpa only [mul_comm (f A) (D.card : ℚ)] using ht

theorem layerFamilyVec_triple_sum_le {A B C : VertSet m} {r : ℕ}
    (F : Finset (VertSet m))
    (hF : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y)
    (hA : A.card = r) (hB : B.card = r) (hC : C.card = r)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    layerFamilyVec r F A + layerFamilyVec r F B + layerFamilyVec r F C ≤ 1 := by
  classical
  by_cases ha : A ∈ F <;> by_cases hb : B ∈ F <;> by_cases hc : C ∈ F
  all_goals first
    | exact False.elim (hF A ha B hb hab)
    | exact False.elim (hF A ha C hc hac)
    | exact False.elim (hF B hb C hc hbc)
    | simp [layerFamilyVec, familyIndicator, hA,hB,hC,ha,hb,hc]

theorem intersecting_avg_triple_pointwise {r : ℕ} {A : VertSet m} (hr : 3*r ≤ m)
    (hA : A.card = r) (F : Finset (VertSet m))
    (hF : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y) :
    layerFamilyVec r F A + 2 * operator m r (layerFamilyVec r F) A ≤ 1 := by
  rw [operator_apply, ite_eq_left hA]
  apply triple_pointwise hr hA
  intro B hB C hC
  obtain ⟨hb,hab⟩ := mem_disjointLayer.mp hB
  obtain ⟨hc,hbc⟩ := Finset.mem_filter.mp hC
  obtain ⟨hc',hac⟩ := mem_disjointLayer.mp hc
  exact layerFamilyVec_triple_sum_le F hF hA hb hc' hab hac hbc

/-- The three-disjoint-sets estimate for any nonnegative test function.
    Use Q = L² to recover the paper's mixed-moment inequality. -/
theorem intersecting_triple_mixed_moment {r : ℕ} (hr : 3*r ≤ m) (F : Finset (VertSet m))
    (hF : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y)
    (Q : Vec m) (hQ : ∀ A ∈ uniformLayer m r, 0 ≤ Q A) :
    inner r (layerFamilyVec r F) Q +
      2 * inner r (layerFamilyVec r F) (operator m r Q) ≤ inner r (unitVec m r) Q := by
  rw [← operator_selfAdjoint, ← inner_smul_left, ← inner_add_left]
  unfold inner
  have h := Finset.sum_le_sum (s := uniformLayer m r) (fun A hA => by
    have hp := intersecting_avg_triple_pointwise hr (mem_uniformLayer.mp hA) F hF
    rw [← unitVec_apply_of_mem hA] at hp
    exact mul_le_mul_of_nonneg_right hp (hQ A hA))
  have hn : 0 ≤ ((uniformLayer m r).card : ℚ) := Nat.cast_nonneg _
  have hmul := Rat.mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hn)
  simpa only [div_eq_mul_inv, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hmul

#print axioms intersecting_triple_mixed_moment

end General.Strict.Kneser
