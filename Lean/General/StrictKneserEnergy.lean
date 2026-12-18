module

/- SPDX-License-Identifier: MIT -/
public import General.StrictKneserSpectrum

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

def fallingRatio (N r j : ℕ) : ℚ := (r.descFactorial j : ℚ) / (N.descFactorial j : ℚ)

theorem fallingRatio_nonneg (N r j : ℕ) : 0 ≤ fallingRatio N r j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fallingRatio_succ_le {N r j : ℕ} (hj : j < r) (hr : r ≤ N) :
    fallingRatio N r (j+1) ≤ fallingRatio N r j := by
  have hn : (0 : ℚ) < (↑(N-j) : ℚ) := by
    exact_mod_cast (show 0 < N-j by omega)
  have hc : (↑(r-j) : ℚ) / (↑(N-j) : ℚ) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hn
    rw [Rat.div_mul_cancel (ne_of_gt hn), one_mul]
    exact_mod_cast (show r-j ≤ N-j by omega)
  unfold fallingRatio
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
    ← div_mul_div_comm]
  exact mul_le_of_le_one_left (fallingRatio_nonneg _ _ _) hc

theorem fallingRatio_antitone {N r i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) (hr : r ≤ N) :
    fallingRatio N r j ≤ fallingRatio N r i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    exact (fallingRatio_succ_le (by omega) hr).trans (ih (by omega))

theorem eigenvalue_tail_bound {j r : ℕ} (hj : 3 ≤ j) (hjr : j ≤ r) (hr : r ≤ m-r) :
    -fallingRatio (m-r) r 3 ≤ eigenvalue m r j := by
  have ha := fallingRatio_antitone hj hjr hr
  have hz := fallingRatio_nonneg (m-r) r j
  change _ ≤ (-1 : ℚ)^j * fallingRatio (m-r) r j
  rcases neg_one_pow_eq_or ℚ j with h | h <;> rw [h] <;> grind

theorem inner_self_nonneg (r : ℕ) (f : Vec m) : 0 ≤ inner r f f := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem inner_sum_left {I : Type} (r : ℕ) (s : Finset I) (f : I → Vec m) (g : Vec m) :
    inner r (∑ i ∈ s, f i) g = ∑ i ∈ s, inner r (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner]
  | insert i s hi ih => rw [Finset.sum_insert hi, inner_add_left, ih, Finset.sum_insert hi]

theorem inner_sum_right {I : Type} (r : ℕ) (s : Finset I) (f : Vec m) (g : I → Vec m) :
    inner r f (∑ i ∈ s, g i) = ∑ i ∈ s, inner r f (g i) := by
  rw [inner_swap, inner_sum_left]
  exact Finset.sum_congr rfl (fun _ _ => inner_swap r _ _)

theorem inner_smul_right (r : ℕ) (c : ℚ) (f g : Vec m) :
    inner r f (c • g) = c * inner r f g := by
  rw [inner_swap, inner_smul_left, inner_swap r g f]

/-- Diagonalization of the quadratic form for any orthogonal system. -/
theorem inner_orthogonal_sum (r : ℕ) {s : Finset ℕ} {w : ℕ → Vec m} (c : ℕ → ℚ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i < j → inner r (w j) (w i) = 0) :
    inner r (∑ i ∈ s, w i) (∑ j ∈ s, c j • w j) =
      ∑ i ∈ s, c i * inner r (w i) (w i) := by
  classical
  rw [inner_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum_right, Finset.sum_eq_single_of_mem i hi]
  · exact inner_smul_right r _ _ _
  · intro j hj hji
    rw [inner_smul_right]
    obtain hij | hji' := lt_or_gt_of_ne hji
    · rw [horth j hj i hi hij, mul_zero]
    · rw [inner_swap, horth i hi j hj hji', mul_zero]

theorem inner_operator_spectral_sum {r : ℕ} {f : Vec m} {w : ℕ → Vec m}
    (hs : (∑ j ∈ range (r+1), w j) = f)
    (he : ∀ j ≤ r, operator m r (w j) = eigenvalue m r j • w j)
    (horth : ∀ i j, i < j → j ≤ r → inner r (w j) (w i) = 0) :
    inner r f (operator m r f) =
      ∑ j ∈ range (r+1), eigenvalue m r j * inner r (w j) (w j) := by
  rw [← hs, map_sum]
  have hmap : (∑ j ∈ range (r+1), operator m r (w j)) =
      ∑ j ∈ range (r+1), eigenvalue m r j • w j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact he j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [hmap]
  exact inner_orthogonal_sum r _ (fun i _ j hj hij =>
    horth i j hij (Nat.lt_succ_iff.mp (mem_range.mp hj)))

theorem inner_self_spectral_sum {r : ℕ} {f : Vec m} {w : ℕ → Vec m}
    (hs : (∑ j ∈ range (r+1), w j) = f)
    (horth : ∀ i j, i < j → j ≤ r → inner r (w j) (w i) = 0) :
    inner r f f = ∑ j ∈ range (r+1), inner r (w j) (w j) := by
  rw [← hs]
  simpa only [one_smul, one_mul] using
    inner_orthogonal_sum (m:=m) r (s:=range (r+1)) (w:=w) (fun _ => 1)
      (fun i _ j hj hij => horth i j hij (Nat.lt_succ_iff.mp (mem_range.mp hj)))

/-- The nonpositive disjoint quadratic form for an intersecting family,
    with all spectral mass of degree at least three bounded below by -λ₃.
    This is the spectral budget before identifying the degree-zero mass
    with the square of the family's uniform density. -/
theorem intersecting_spectral_budget {r : ℕ} {f : Vec m} {w : ℕ → Vec m}
    (hr3 : 3 ≤ r) (hr : r ≤ m-r)
    (hz : inner r f (operator m r f) = 0)
    (hs : (∑ j ∈ range (r+1), w j) = f)
    (he : ∀ j ≤ r, operator m r (w j) = eigenvalue m r j • w j)
    (horth : ∀ i j, i < j → j ≤ r → inner r (w j) (w i) = 0) :
    (∑ j ∈ range 3, eigenvalue m r j * inner r (w j) (w j)) -
      fallingRatio (m-r) r 3 *
        (inner r f f - ∑ j ∈ range 3, inner r (w j) (w j)) ≤ 0 := by
  classical
  let base := range 3
  let all := range (r+1)
  have hsub : base ⊆ all := by
    intro j hj
    exact mem_range.mpr (by have := mem_range.mp hj; omega)
  let rest := all \ base
  have hsplit (g : ℕ → ℚ) :
      (∑ j ∈ base, g j) + ∑ j ∈ rest, g j = ∑ j ∈ all, g j := by
    rw [add_comm]
    exact Finset.sum_sdiff hsub
  have htail :
      (∑ j ∈ rest, -fallingRatio (m-r) r 3 * inner r (w j) (w j)) ≤
        ∑ j ∈ rest, eigenvalue m r j * inner r (w j) (w j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hc := Finset.mem_sdiff.mp hj
    have h3 : 3 ≤ j := Nat.le_of_not_gt (fun h => hc.2 (mem_range.mpr h))
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hc.1)
    exact mul_le_mul_of_nonneg_right (eigenvalue_tail_bound h3 hjr hr) (inner_self_nonneg _ _)
  have hmass := (hsplit (fun j => inner r (w j) (w j))).trans (inner_self_spectral_sum hs horth).symm
  have hq := (hsplit (fun j => eigenvalue m r j * inner r (w j) (w j))).trans
    ((inner_operator_spectral_sum hs he horth).symm.trans hz)
  rw [← Finset.mul_sum] at htail
  change (∑ j ∈ base, eigenvalue m r j * inner r (w j) (w j)) -
    fallingRatio (m-r) r 3 * (inner r f f - ∑ j ∈ base, inner r (w j) (w j)) ≤ 0
  have hm :=
    congrArg (fun q : ℚ => fallingRatio (m-r) r 3 * q) hmass
  grind


def unitVec (m r : ℕ) : Vec m := layerMono r ∅

theorem degreeBelow_one (m r : ℕ) : degreeBelow m r 1 = Submodule.span ℚ {unitVec m r} := by
  unfold degreeBelow
  congr 1
  ext f
  constructor
  · rintro ⟨S,hS,rfl⟩
    have hs : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hs]
    exact Set.mem_singleton (unitVec m r)
  · intro hf
    exact ⟨∅, by simp, hf⟩

@[simp] theorem unitVec_apply_of_mem {r : ℕ} {A : VertSet m} (hA : A ∈ uniformLayer m r) :
    unitVec m r A = 1 := by
  simp [unitVec,layerMono,mem_uniformLayer.mp hA,monomial]

theorem inner_unit_self {r : ℕ} (hr : r ≤ m) : inner r (unitVec m r) (unitVec m r) = 1 := by
  have hn : (uniformLayer m r).card ≠ 0 := by
    simp [uniformLayer,Finset.card_powersetCard,Nat.ne_of_gt (Nat.choose_pos hr)]
  have hc : ((uniformLayer m r).card : ℚ) ≠ 0 := by exact_mod_cast hn
  unfold inner
  have he : (∑ A ∈ uniformLayer m r, unitVec m r A * unitVec m r A) =
      ∑ _A ∈ uniformLayer m r, (1 : ℚ) := by
    apply Finset.sum_congr rfl
    intro A hA
    simp [unitVec_apply_of_mem hA]
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact div_self hc

/-- The order-zero spectral component is the mean times the constant vector. -/
theorem degree_zero_eq_mean {r : ℕ} {f : Vec m} {w : ℕ → Vec m} (hr : r ≤ m)
    (hs : (∑ j ∈ range (r+1), w j) = f)
    (h0 : w 0 ∈ degreeBelow m r 1)
    (horth : ∀ j ≤ r, ∀ g ∈ degreeBelow m r j, inner r (w j) g = 0) :
    w 0 = inner r f (unitVec m r) • unitVec m r := by
  classical
  rw [degreeBelow_one, Submodule.mem_span_singleton] at h0
  obtain ⟨c,hc⟩ := h0
  have hmean : inner r f (unitVec m r) = c := by
    rw [← hs,inner_sum_left,Finset.sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [← hc,inner_smul_left,inner_unit_self hr,mul_one]
    · intro j hj hn
      have hu : unitVec m r ∈ degreeBelow m r j := by
        apply layerMono_mem_degreeBelow (S := ∅)
        simp only [Finset.card_empty]
        omega
      exact horth j (Nat.lt_succ_iff.mp (mem_range.mp hj)) _ hu
  rw [hmean,hc]

def layerFamilyVec (r : ℕ) (F : Finset (VertSet m)) : Vec m :=
  fun A => if A.card = r then familyIndicator F A else 0

def density (r : ℕ) (F : Finset (VertSet m)) : ℚ :=
  inner r (layerFamilyVec r F) (unitVec m r)

theorem layerFamilyVec_mem (r : ℕ) (F : Finset (VertSet m)) :
    layerFamilyVec r F ∈ supportedOnLayer m r := by
  intro A hA
  simp [layerFamilyVec,hA]

theorem layerFamilyVec_square (r : ℕ) (F : Finset (VertSet m)) :
    inner r (layerFamilyVec r F) (layerFamilyVec r F) = density r F := by
  unfold density inner
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  by_cases h : A ∈ F <;>
    simp [layerFamilyVec,familyIndicator,mem_uniformLayer.mp hA,h]

theorem layerFamilyVec_inner_operator_zero (r : ℕ) (F : Finset (VertSet m))
    (hF : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) :
    inner r (layerFamilyVec r F) (operator m r (layerFamilyVec r F)) = 0 := by
  rw [inner_operator_right]
  have ha : average r (layerFamilyVec r F) = average r (familyIndicator F) := by
    funext A
    unfold average
    congr 1
    apply Finset.sum_congr rfl
    intro B hB
    simp [layerFamilyVec,(Finset.mem_powersetCard.mp hB).2]
  rw [ha]
  have he : inner r (layerFamilyVec r F) (average r (familyIndicator F)) =
      inner r (familyIndicator F) (average r (familyIndicator F)) := by
    unfold inner
    congr 1
    apply Finset.sum_congr rfl
    intro A hA
    simp [layerFamilyVec,mem_uniformLayer.mp hA]
  rw [he]
  exact intersecting_inner_average_zero r F hF

/-- The manuscript's spectral inequality in terms of the squared norms W
    and W₂ of the first and second degree components. -/
theorem intersecting_uniform_spectral_inequality {r : ℕ} (F : Finset (VertSet m))
    (hr3 : 3 ≤ r) (hr : r ≤ m-r)
    (hF : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) :
    ∃ w : ℕ → Vec m,
      (∀ j ≤ r, w j ∈ degreeBelow m r (j+1) ∧
        operator m r (w j) = eigenvalue m r j • w j ∧
        (∀ g ∈ degreeBelow m r j, inner r (w j) g = 0)) ∧
      (∀ i j, i < j → j ≤ r → inner r (w j) (w i) = 0) ∧
      (∑ j ∈ range (r+1), w j) = layerFamilyVec r F ∧
      (let α := density r F
       let W := inner r (w 1) (w 1)
       let W₂ := inner r (w 2) (w 2)
       α^2 - fallingRatio (m-r) r 1 * W + fallingRatio (m-r) r 2 * W₂ -
        fallingRatio (m-r) r 3 * (α*(1-α)-W-W₂) ≤ 0) := by
  obtain ⟨w, hw, horth, hs⟩ := exists_uniform_spectral_decomposition hr (layerFamilyVec_mem r F)
  refine ⟨w,hw,horth,hs,?_⟩
  have hb := intersecting_spectral_budget hr3 hr (layerFamilyVec_inner_operator_zero r F hF) hs
    (fun j hj => (hw j hj).2.1) horth
  have hzero := degree_zero_eq_mean (by omega : r ≤ m) hs (hw 0 (by omega)).1
    (fun j hj => (hw j hj).2.2)
  have hc : inner r (w 0) (w 0) = density r F ^ 2 := by
    rw [hzero, inner_smul_left, inner_smul_right, inner_unit_self (by omega : r ≤ m)]
    change density r F * (density r F * 1) = _
    ring
  have he0 : eigenvalue m r 0 = 1 := by simp [eigenvalue]
  have he1 : eigenvalue m r 1 = -fallingRatio (m-r) r 1 := by
    simp [eigenvalue,fallingRatio]
  have he2 : eigenvalue m r 2 = fallingRatio (m-r) r 2 := by
    unfold eigenvalue fallingRatio
    rw [show (-1 : ℚ)^2 = 1 by decide,one_mul]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    he0,he1,he2,one_mul,hc,layerFamilyVec_square] at hb
  dsimp
  have hh : density r F * (1-density r F) = density r F - density r F ^ 2 := by ring
  rw [hh]
  simpa only [neg_mul, ← sub_eq_add_neg, sub_sub] using hb

#print axioms intersecting_spectral_budget
#print axioms intersecting_uniform_spectral_inequality

end General.Strict.Kneser
