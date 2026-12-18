module

/- SPDX-License-Identifier: MIT -/
public import General.StrictSecondEstimate

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

theorem rational_square_combination {A B C α β X Y : ℚ}
    (hα : 0 < α) (hB : 0 < B) (hY : 0 ≤ Y) (hFirst : A + B*Y/α ≤ X)
    (hSecond : X ≤ β ∨ (X-β)^2 ≤ 2*Y) (hThird : X ≤ C) :
    A ≤ C/3 + 2*β/3 + 2*α/(9*B) := by
  let q := B/α
  have hq : 0 < q := div_pos hB hα
  have hE : A + q*Y ≤ X := by
    change A + B/α*Y ≤ X
    rwa [div_mul_eq_mul_div]
  have hk : 2*α/(9*B) = 2/(9*q) := by dsimp [q]; field_simp
  rw [hk]
  have hfloor : 2*(X-β)/3 ≤ q*Y + 2/(9*q) := by
    rcases hSecond with h | h
    · have hpos : 0 ≤ q*Y + 2/(9*q) :=
        add_nonneg (mul_nonneg hq.le hY) (div_nonneg (by norm_num)
          (mul_nonneg (by norm_num) hq.le))
      linarith
    · let x := X-β
      have hh := mul_le_mul_of_nonneg_left h (sq_nonneg q)
      have hs := sq_nonneg (q*x-2/3)
      change 2*x/3 ≤ q*Y + 2/(9*q)
      have hden : 0 < 9*q := mul_pos (by norm_num) hq
      apply le_of_mul_le_mul_right _ hden
      rw [add_mul, Rat.div_mul_cancel hden.ne']
      change q^2*x^2 ≤ q^2*(2*Y) at hh
      nlinarith only [hh,hs]
  linarith only [hE,hfloor,hThird]

theorem degreeBelow_zero_inner_eq_zero {r j : ℕ} (hr : r ≤ m) {u v : Vec m}
    (hu : u ∈ degreeBelow m r j) (hv : v ∈ degreeBelow m r j)
    (h : ∀ g ∈ degreeBelow m r j, inner r u g = inner r v g) : u = v := by
  have he := h (u-v) (Submodule.sub_mem _ hu hv)
  have he' : inner r (u-v) (u-v) = 0 := by rw [inner_sub_left,he,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero hr (degreeBelow_supported (Submodule.sub_mem _ hu hv)) he')

/-- In a verified spectral decomposition, pairing against the jth pure
    subspace detects only the jth component. -/
theorem spectral_component_pair {r : ℕ} {f : Vec m} {v : ℕ → Vec m} {j : ℕ}
    (hj : j ≤ r)
    (hv : ∀ k ≤ r, v k ∈ degreeBelow m r (k+1) ∧
                  (∀ g ∈ degreeBelow m r k, inner r (v k) g = 0))
    (hSum : (∑ k ∈ range (r+1), v k) = f)
    {g : Vec m} (hg : g ∈ degreeBelow m r (j+1))
    (hog : ∀ a ∈ degreeBelow m r j, inner r g a = 0) :
    inner r f g = inner r (v j) g := by
  rw [← hSum, inner_sum_left, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  intro k hk hkj
  have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
  by_cases hh : k < j
  · rw [inner_swap r (v k) g]
    exact hog _ (degreeBelow_mono (by omega) (hv k hkr).1)
  · exact (hv k hkr).2 _ (degreeBelow_mono (by omega) hg)

/-- The three estimates use the same W, W₂ and β, by uniqueness of the
    corresponding degree-one and degree-two projections. -/
theorem uniform_combined_spectral {r : ℕ} (F : Finset (VertSet m))
    (hr : 3 ≤ r) (hm : 3*r ≤ m)
    (hF : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B)
    (hα : 0 < density r F)
    (hW : 0 < inner r (coordLinear r (projectionWeights r (layerFamilyVec r F)))
                       (coordLinear r (projectionWeights r (layerFamilyVec r F))))
    (hgap : fallingRatio (m-r) r 3 < fallingRatio (m-r) r 1)
    (h₂ : 0 < fallingRatio (m-r) r 2) :
    let f := layerFamilyVec r F
    let L := coordLinear r (projectionWeights r f)
    let W := inner r L L
    let α := density r F
    let β := inner r f (coordLinear r (projectionWeights r (L*L))) / W
    let s := fallingRatio (m-r) r 1
    let lam2 := fallingRatio (m-r) r 2
    let lam3 := fallingRatio (m-r) r 3
    let A := ((1-s+2*lam3)*α-lam3)/(s-lam3)
    let B := (lam2+lam3)/(s-lam3)
    let C := (1-3*α+2*(s+lam2)*β)/(1+2*lam2)
    A ≤ C/3+2*β/3+2*α/(9*B) := by
  intro f L W α β s l t A B C
  have hrm : r ≤ m := by omega
  obtain ⟨v,hv,_,hSum,hFirst⟩ :=
    intersecting_uniform_spectral_inequality F hr (by omega) hF
  have hv' : ∀ k ≤ r, v k ∈ degreeBelow m r (k+1) ∧
      (∀ g ∈ degreeBelow m r k, inner r (v k) g = 0) :=
    fun k hk => ⟨(hv k hk).1,(hv k hk).2.2⟩
  let Q := coordLinear r (projectionWeights r (L*L))
  obtain ⟨hL,hLo,hLres⟩ := degree_one_projection_spec (by omega : 0 < r) (by omega : r < m) f
  change L ∈ degreeBelow m r 2 at hL
  change ∀ g ∈ degreeBelow m r 1, inner r L g = 0 at hLo
  change ∀ g ∈ degreeBelow m r 2, inner r (f-uniformMean r f • unitVec m r-L) g = 0 at hLres
  have hLsame : v 1 = L := by
    let d := v 1-L
    have hmem : d ∈ degreeBelow m r 2 := Submodule.sub_mem _ (hv' 1 (by omega)).1 hL
    have horth : ∀ g ∈ degreeBelow m r 1, inner r d g = 0 := by
      intro g hg
      exact show inner r (v 1-L) g = 0 by rw [inner_sub_left,(hv' 1 (by omega)).2 g hg,hLo g hg,sub_zero]
    have h1 := spectral_component_pair (j:=1) (by omega) hv' hSum hmem horth
    have h2 := hLres d hmem
    have hdu := horth (unitVec m r) (layerMono_mem_degreeBelow (S:=∅) (by simp))
    rw [inner_sub_left,inner_sub_left,inner_smul_left, inner_swap r (unitVec m r) d,hdu,
      mul_zero,sub_zero,h1,← inner_sub_left] at h2
    exact sub_eq_zero.mp (inner_self_eq_zero hrm (degreeBelow_supported hmem) h2)
  obtain ⟨u,hu,huo,hup,hSecond⟩ := uniform_second_estimate F hr hm hα hW
  have hUsame : v 2 = u := by
    let d := v 2-u
    have hmem : d ∈ degreeBelow m r 3 := Submodule.sub_mem _ (hv' 2 (by omega)).1 hu
    have horth : ∀ g ∈ degreeBelow m r 2, inner r d g = 0 := by
      intro g hg
      exact show inner r (v 2-u) g = 0 by rw [inner_sub_left,(hv' 2 (by omega)).2 g hg,huo g hg,sub_zero]
    have h1 := spectral_component_pair (j:=2) (by omega) hv' hSum hmem horth
    have h2 := hup d hmem horth
    have hzero : inner r d d = 0 := by
      change inner r (v 2-u) d = 0
      rw [inner_sub_left, ← h1, h2, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero hrm (degreeBelow_supported hmem) hzero)
  obtain ⟨q,hq,_,hqo,hThird⟩ := uniform_third_estimate F hr hm hF hα hW
  obtain ⟨hQ,_,hQo⟩ := degree_one_projection_spec (by omega : 0 < r) (by omega : r < m) (L*L)
  have hwmean : uniformMean r (L*L) = W := inner_unit_sq r L
  rw [hwmean] at hQo
  have hQsame : q = Q := by
    apply degreeBelow_zero_inner_eq_zero hrm hq hQ
    intro g hg
    have h1 := hqo g hg
    have h2 := hQo g hg
    change inner r (L*L - W • unitVec m r - q) g = 0 at h1
    change inner r (L*L - W • unitVec m r - Q) g = 0 at h2
    rw [inner_sub_left] at h1 h2
    linarith only [h1,h2]
  rw [hQsame] at hThird
  let Y := inner r u u
  change W/α-α ≤ C at hThird
  change W/α-α ≤ β ∨ (W/α-α-β)^2 ≤ 2*Y at hSecond
  dsimp only at hFirst
  rw [hLsame,hUsame] at hFirst
  change α^2 - s*W + l*Y - t*(α*(1-α)-W-Y) ≤ 0 at hFirst
  have hgt : 0 < s-t := sub_pos.mpr hgap
  have hBl : 0 < B := div_pos (add_pos_of_pos_of_nonneg h₂ (fallingRatio_nonneg _ _ _)) hgt
  have hA : A + B*Y/α ≤ W/α-α := by
    have hd : 0 < (s-t)*α := mul_pos hgt hα
    have hne : s-t ≠ 0 := hgt.ne'
    have hαne : α ≠ 0 := ne_of_gt hα
    have heL : (A+B*Y/α)*((s-t)*α) =
        (((1-s+2*t)*α-t)*α+(l+t)*Y) := by
      dsimp [A,B]
      field_simp
    have heR : (W/α-α)*((s-t)*α) = (W-α^2)*(s-t) := by
      field_simp
    apply le_of_mul_le_mul_right _ hd
    rw [heL,heR]
    nlinarith only [hFirst]
  exact rational_square_combination hα hBl (inner_self_nonneg _ _) hA hSecond hThird

#print axioms rational_square_combination
#print axioms uniform_combined_spectral

end General.Strict.Kneser
