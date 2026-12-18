module

/- SPDX-License-Identifier: MIT -/
public import General.StrictBetaGap

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

def starCount (F : Finset (VertSet m)) (i : Fin m) : ℕ := (F.filter (i ∈ ·)).card
def antiStarCount (F : Finset (VertSet m)) (i : Fin m) : ℕ := (F.filter (i ∉ ·)).card
def starDensity (r : ℕ) (F : Finset (VertSet m)) (i : Fin m) : ℚ :=
  (starCount F i : ℚ) / ((m-1).choose (r-1) : ℚ)
def antiStarDensity (r : ℕ) (F : Finset (VertSet m)) (i : Fin m) : ℚ :=
  (antiStarCount F i : ℚ) / ((m-1).choose r : ℚ)

theorem density_card_of_sized {r : ℕ} {F : Finset (VertSet m)}
    (hF : ∀ X ∈ F, X.card = r) :
    density r F = (F.card : ℚ)/(m.choose r : ℚ) := by
  have hu : F ⊆ uniformLayer m r := fun X hX => mem_uniformLayer.mpr (hF X hX)
  unfold density inner
  rw [show (uniformLayer m r).card = m.choose r by simp [uniformLayer]]
  congr 1
  calc
    _ = ∑ A ∈ uniformLayer m r, (if A ∈ F then 1 else 0 : ℚ) := by
      apply Finset.sum_congr rfl
      intro A hA
      simp [layerFamilyVec, mem_uniformLayer.mp hA, familyIndicator]
    _ = (F.card : ℚ) := by
      rw [Finset.sum_boole]
      congr 1
      exact congrArg Finset.card (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hu))

theorem inner_starCount {r : ℕ} {F : Finset (VertSet m)} (hF : ∀ X ∈ F, X.card = r)
    (i : Fin m) :
    inner r (layerFamilyVec r F) (coordVec r i) = (starCount F i : ℚ)/(m.choose r : ℚ) := by
  unfold inner
  rw [show (uniformLayer m r).card = m.choose r by simp [uniformLayer]]
  congr 1
  calc
    _ = ∑ A ∈ uniformLayer m r, (if A ∈ F ∧ i ∈ A then 1 else 0 : ℚ) := by
      apply Finset.sum_congr rfl
      intro A hA
      by_cases hAF : A ∈ F <;> by_cases hi : i ∈ A <;>
        simp [layerFamilyVec, mem_uniformLayer.mp hA, familyIndicator, coordVec, layerMono,
          monomial, hAF, hi]
    _ = (starCount F i : ℚ) := by
      rw [Finset.sum_boole]
      apply congrArg (fun A : Finset (VertSet m) => (A.card : ℚ))
      ext X
      simp only [Finset.mem_filter, mem_uniformLayer]
      constructor
      · tauto
      · exact fun ⟨hX,hi⟩ => ⟨hF X hX,hX,hi⟩

theorem inner_starDensity {r : ℕ} {F : Finset (VertSet m)}
    (h0 : 0 < r) (hr : r ≤ m) (hF : ∀ X ∈ F, X.card = r) (i : Fin m) :
    inner r (layerFamilyVec r F) (coordVec r i) = ((r : ℚ)/m)*starDensity r F i := by
  rw [inner_starCount hF, starDensity]
  have he := (choose_quotient_eq_falling (N:=m) (r:=r) (j:=1) h0 hr)
  change _ = fallingRatio m r 1 at he
  rw [fallingRatio_one] at he
  have hc : ((m-1).choose (r-1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show r-1 ≤ m-1 by omega))
  rw [← he]
  field_simp

theorem antiStar_quotient {r : ℕ} (h0 : 0 < m) (hr : r < m) :
    ((m-1).choose r : ℚ) / (m.choose r : ℚ) = ((m : ℚ)-r)/m := by
  have hh := Nat.choose_mul_succ_eq (m-1) r
  rw [show m-1+1 = m by omega] at hh
  have hh' : ((m-1).choose r : ℚ)*(m : ℚ) = (m.choose r : ℚ)*((m : ℚ)-r) := by
    have hc := congrArg (fun x : ℕ => (x : ℚ)) hh
    simpa only [Nat.cast_mul, Nat.cast_sub hr.le] using hc
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h0
  have hmr : (m.choose r : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hr.le)
  exact (div_eq_div_iff hmr hm).mpr (by simpa only [mul_comm ((m.choose r : ℚ))] using hh')

theorem density_partition {r : ℕ} {F : Finset (VertSet m)}
    (h0 : 0 < r) (hr : r < m) (hF : ∀ X ∈ F, X.card = r) (i : Fin m) :
    density r F = ((r : ℚ)/m)*starDensity r F i + (((m : ℚ)-r)/m)*antiStarDensity r F i := by
  rw [density_card_of_sized hF]
  have he : starCount F i + antiStarCount F i = F.card :=
    Finset.card_filter_add_card_filter_not (s:=F) (fun X => i ∈ X)
  have hins := inner_starDensity h0 hr.le hF i
  rw [inner_starCount hF] at hins
  rw [← he, Nat.cast_add, add_div, hins, ← antiStar_quotient (by omega) hr, antiStarDensity]
  have hc : ((m-1).choose r : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show r ≤ m-1 by omega))
  field_simp

theorem projectionWeights_eq_starDensity {r : ℕ} {F : Finset (VertSet m)}
    (h0 : 0 < r) (hr : r < m) (hF : ∀ X ∈ F, X.card = r) (i : Fin m) :
    projectionWeights r (layerFamilyVec r F) i =
      (((m : ℚ)-1)/((m : ℚ)-r))*(starDensity r F i-density r F) := by
  rw [projectionWeights, inner_starDensity h0 hr.le hF, fallingRatio_one,
    coordVariance_cast (by omega) h0]
  have meanF : uniformMean r (layerFamilyVec r F) = density r F := inner_swap r _ _
  rw [meanF]
  have hr' : (0 : ℚ) < r := by exact_mod_cast h0
  have hm' : (1 : ℚ) < m := by exact_mod_cast (show 1 < m by omega)
  have hrl : (r : ℚ) < m := by exact_mod_cast hr
  have hR : (r : ℚ) ≠ 0 := hr'.ne'
  have hm0 : (m : ℚ) ≠ 0 := by linarith
  have hm1 : (m : ℚ)-1 ≠ 0 := by linarith
  have hmR : (m : ℚ)-r ≠ 0 := by linarith
  field_simp

theorem starDensity_average {r : ℕ} {F : Finset (VertSet m)}
    (h0 : 0 < r) (hr : r < m) (hF : ∀ X ∈ F, X.card = r) :
    (∑ i : Fin m, starDensity r F i) = (m : ℚ) * density r F := by
  have hs := projectionWeights_sum_zero (r:=r) (by omega : 0 < m) (layerFamilyVec r F)
  simp_rw [projectionWeights_eq_starDensity h0 hr hF] at hs
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at hs
  have hm' : (1 : ℚ) < m := by exact_mod_cast (show 1 < m by omega)
  have hrl : (r : ℚ) < m := by exact_mod_cast hr
  have hh : (((m : ℚ)-1)/((m : ℚ)-r)) ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hh)

theorem density_le_maxStarDensity {r : ℕ} {F : Finset (VertSet m)}
    (h0 : 0 < r) (hr : r < m) (hF : ∀ X ∈ F, X.card = r) (i : Fin m)
    (hmax : ∀ j, starDensity r F j ≤ starDensity r F i) :
    density r F ≤ starDensity r F i := by
  have hh : (∑ j, starDensity r F j) ≤ ∑ _j : Fin m, starDensity r F i :=
    Finset.sum_le_sum fun j _ => hmax j
  rw [starDensity_average h0 hr hF, Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast (show 0 < m by omega))

#print axioms density_partition
#print axioms projectionWeights_eq_starDensity
#print axioms density_le_maxStarDensity

end General.Strict.Kneser
