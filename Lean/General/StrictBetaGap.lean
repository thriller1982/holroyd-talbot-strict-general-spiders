module

/- SPDX-License-Identifier: MIT -/
public import General.StrictCombinedSpectrum

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

theorem projection_weight_cubic_gap {r : ℕ} (hr : 3 ≤ r) (hm : 3*r ≤ m)
    (f : Vec m) (cap : ℚ) (hc : 0 < cap)
    (hcap : ∀ i, projectionWeights r f i ≤ cap)
    (hW : 0 < inner r (coordLinear r (projectionWeights r f))
                      (coordLinear r (projectionWeights r f))) :
    let L := coordLinear r (projectionWeights r f)
    let W := inner r L L
    let β := inner r f (coordLinear r (projectionWeights r (L*L))) / W
    β ≤ (((m : ℚ)-2*r)/((m : ℚ)-2)) *
      (cap-W/((m : ℚ)*coordVariance m r*cap)) := by
  intro L W β
  let w := projectionWeights r f
  let S := ∑ i, w i^2
  let v := coordVariance m r
  let a := (((m : ℚ)-2*r)/((m : ℚ)-2))
  have hv : 0 < v := coordVariance_pos (by omega) (by omega)
  have hn : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hcapm : (0 : ℚ) < (m : ℚ)*cap := mul_pos hn hc
  have hM : (2 : ℚ) < m := by exact_mod_cast (show 2 < m by omega)
  have hmr : (2 : ℚ) * r ≤ m := by exact_mod_cast (show 2*r ≤ m by omega)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have hw := projectionWeights_sum_zero (r:=r) (by omega : 0 < m) f
  have hwv : W = v*S := inner_coordLinear_self (by omega) hw
  have hW' : 0 < W := hW
  rw [hwv] at hW'
  have hS : 0 < S := pos_of_mul_pos_right hW' hv.le
  have hgap := centered_cubic_gap (by omega) hw hc hcap
  change (∑ i, w i^3) ≤ cap*S-S^2/((m : ℚ)*cap) at hgap
  have hβ : β = a*((∑ i, w i^3)/S) := by
    have he := projected_square_mixed_cubic hr (by omega : r < m) f
    change inner r f (coordLinear r (projectionWeights r (L*L))) = v*a*(∑ i, w i^3) at he
    have hv' := hv.ne'
    have hS' := hS.ne'
    change inner r f (coordLinear r (projectionWeights r (L*L)))/W = _
    rw [he,hwv]
    field_simp
  have he : (cap-S/((m : ℚ)*cap))*S = cap*S-S^2/((m : ℚ)*cap) := by ring
  have hh := (div_le_iff₀ hS).mpr (he ▸ hgap)
  rw [hβ]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [hwv]
  have hh' : S/((m : ℚ)*cap) = (v*S)/((m : ℚ)*v*cap) := by
    have hv' := hv.ne'
    have hc' := hc.ne'
    have hn' := hn.ne'
    field_simp
  rwa [hh'] at hh

/-- Uniform positive slack persists if the variance is bounded below and
    the maximal weight is bounded above. -/
theorem scalar_beta_gap {a m v W W₀ cap capStar k D α β : ℚ}
    (ha : 0 ≤ a) (hm : 0 < m) (hv : 0 < v) (hc : 0 < cap)
    (hW : 0 < W₀) (hWW : W₀ ≤ W) (hCC : cap ≤ capStar)
    (hcD : cap = k*(D-α))
    (hβ : β ≤ a*(cap-W/(m*v*cap))) :
    β ≤ (a*k)*(D-α)-a*W₀/(m*v*capStar) := by
  have hpos : 0 < m*v*cap := mul_pos (mul_pos hm hv) hc
  have hpos' : 0 < m*v*capStar := mul_pos (mul_pos hm hv) (hc.trans_le hCC)
  have hle : W₀/(m*v*capStar) ≤ W/(m*v*cap) := by
    have hh : W₀/(m*v*capStar) ≤ W₀/(m*v*cap) :=
      div_le_div_of_nonneg_left hW.le hpos (mul_le_mul_of_nonneg_left hCC (mul_pos hm hv).le)
    exact hh.trans (div_le_div_of_nonneg_right hWW hpos.le)
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hle cap) ha
  have hf : a*(cap-W₀/(m*v*capStar)) = (a*k)*(D-α)-a*W₀/(m*v*capStar) := by
    rw [hcD]
    ring
  exact hβ.trans (hh.trans_eq hf)

#print axioms projection_weight_cubic_gap
#print axioms scalar_beta_gap


theorem projected_weight_energy_lower {r : ℕ} (F : Finset (VertSet m))
    (hr : 3 ≤ r) (hm : 3*r ≤ m) (hF : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B)
    (hgap : fallingRatio (m-r) r 3 < fallingRatio (m-r) r 1) :
    let α := density r F
    let w := projectionWeights r (layerFamilyVec r F)
    let L := coordLinear r w
    let W := inner r L L
    let s := fallingRatio (m-r) r 1
    let t := fallingRatio (m-r) r 3
    α*((1+t)*α-t)/(s-t) ≤ W := by
  intro α w L W s t
  let f := layerFamilyVec r F
  obtain ⟨v,hv,_,hSum,hFirst⟩ :=
    intersecting_uniform_spectral_inequality F hr (by omega) hF
  have hv' : ∀ k ≤ r, v k ∈ degreeBelow m r (k+1) ∧
      (∀ g ∈ degreeBelow m r k, inner r (v k) g = 0) :=
    fun k hk => ⟨(hv k hk).1,(hv k hk).2.2⟩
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
    rw [inner_sub_left,inner_sub_left,inner_smul_left,inner_swap r (unitVec m r) d,hdu,
      mul_zero,sub_zero,h1,← inner_sub_left] at h2
    exact sub_eq_zero.mp (inner_self_eq_zero (by omega) (degreeBelow_supported hmem) h2)
  dsimp only at hFirst
  rw [hLsame] at hFirst
  let Y := inner r (v 2) (v 2)
  let l := fallingRatio (m-r) r 2
  change α^2-s*W+l*Y-t*(α*(1-α)-W-Y) ≤ 0 at hFirst
  have hY : 0 ≤ Y := inner_self_nonneg _ _
  have hl : 0 ≤ l := fallingRatio_nonneg _ _ _
  have ht : 0 ≤ t := fallingRatio_nonneg _ _ _
  apply (div_le_iff₀ (sub_pos.mpr hgap)).mpr
  nlinarith only [hFirst,mul_nonneg hl hY,mul_nonneg ht hY]

theorem scalar_energy_bound_positive {α α₀ s t W : ℚ}
    (hα : 0 < α₀) (hα' : α₀ ≤ α)
    (hs : t < s) (ht : 0 ≤ t) (hpos : 0 < (1+t)*α₀-t)
    (hW : α*((1+t)*α-t)/(s-t) ≤ W) :
    let W₀ := α₀*((1+t)*α₀-t)/(s-t)
    0 < W₀ ∧ W₀ ≤ W := by
  intro W₀
  have hden := sub_pos.mpr hs
  refine ⟨div_pos (mul_pos hα hpos) hden,?_⟩
  apply le_trans _ hW
  apply div_le_div_of_nonneg_right _ hden.le
  have hh : (1+t)*α₀-t ≤ (1+t)*α-t := by nlinarith only [mul_le_mul_of_nonneg_left hα' ht,hα']
  exact mul_le_mul hα' hh hpos.le (hα.trans_le hα').le

#print axioms projected_weight_energy_lower
#print axioms scalar_energy_bound_positive

end General.Strict.Kneser
