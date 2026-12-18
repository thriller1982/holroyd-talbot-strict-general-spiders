module

/- SPDX-License-Identifier: MIT -/
public import General.StrictUniformCast

@[expose] public section

namespace General.Strict.Uniform

open Finset
open Kneser Constants
open scoped BigOperators

/-- Strict uniform-layer inequality for r ≥ 3 and a maximizing star.
    The D=1 case is handled separately by the full-star link lemma. -/
theorem rank_three_uniform_strict (r N : ℕ) (hr : 3 ≤ r) (hN : 2*r ≤ N)
    (F : Finset (VertSet ((r+N-1)+1))) (hF : ∀ X ∈ F, X.card = r)
    (hint : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y) (i : Fin ((r+N-1)+1))
    (hmax : ∀ j, starDensity r F j ≤ starDensity r F i)
    (hD : starDensity r F i < 1) :
    antiStarDensity r F i < (paperConstants r N).c*(1-starDensity r F i) := by
  let k := paperConstants r N
  let m₀ := (r+N-1)+1
  let D := starDensity r F i
  let G := antiStarDensity r F i
  let α := density r F
  let f := layerFamilyVec r F
  let w := projectionWeights r f
  let L := coordLinear r w
  let W := inner r L L
  let β := inner r f (coordLinear r (projectionWeights r (L*L)))/W
  let cap := w i
  have hrZ : (3 : Int) ≤ r := by exact_mod_cast hr
  have hNZ : 2*(r : Int) ≤ N := by exact_mod_cast hN
  have hrQ : (3 : ℚ) ≤ k.r := by dsimp [k,paperConstants]; exact_mod_cast hr
  have hnQ : 2*k.r ≤ k.N := by dsimp [k,paperConstants]; exact_mod_cast hN
  have hmQ : 8 < k.m := by unfold Constants.m; linarith
  have hmpos : 0 < k.m := by linarith
  have hNpos : 0 < k.N := by linarith
  have hN2 : 2 < k.N := by linarith
  have hrpos : 0 < k.r := by linarith
  have hU : 0 < k.U := by unfold U; split <;> linarith
  have hV : 0 < k.V := by unfold V; split <;> linarith
  have hJ : 0 < k.J := by unfold J; exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have he : 0 < k.e := by unfold e; exact mul_pos (by linarith) (by linarith)
  have hz : 0 < k.z := mul_pos hNpos (by linarith)
  have hf : 0 < k.f := by unfold Constants.f; exact add_pos hz (mul_pos (mul_pos (by norm_num) hrpos) (by linarith))
  have hg : 0 < k.g := by unfold g; linarith
  have hv : 0 < k.v := by unfold v; exact mul_pos (mul_pos hrpos hg) (by linarith)
  have hL₀ : 0 < k.L₀ := add_pos hU hV
  have hvarpos : 0 < k.variance := by
    unfold variance
    exact div_pos (mul_pos hrpos hNpos) (mul_pos hmpos (by linarith))
  obtain ⟨hs,hcs,hc,hsl⟩ := uniform_c_range (r:Int) N hrZ hNZ
  change 0 < k.s at hs
  change k.s^2 ≤ k.c at hcs
  change k.c < k.s at hc
  change k.s < 1 at hsl
  obtain ⟨hl2,ht0,htc,hts⟩ := uniform_lam_range (r:Int) N hrZ hNZ
  change 0 < k.lam2 at hl2
  change 0 ≤ k.lam3 at ht0
  change k.lam3 < k.c at htc
  change k.lam3 < k.s at hts
  have hcc : 0 < k.c := (sq_pos_of_pos hs).trans_le hcs
  have hmin : 0 < k.dMin := div_pos hU hL₀
  change G < k.c*(1-D)
  by_contra hb
  have hLarge : k.c*(1-D) ≤ G := le_of_not_gt hb
  have hD1 : D < 1 := hD
  have hGpos : 0 < G := (mul_pos hcc (sub_pos.mpr hD1)).trans_le hLarge
  have hLarge' : k.s^2*(1-D) ≤ G := (mul_le_mul_of_nonneg_right hcs (sub_pos.mpr hD1).le).trans hLarge
  have hDceiling := Shadow.deleted_cross_star_ceiling hr (by omega : r < N) (by omega : 4 ≤ N)
    hF hint i hGpos hLarge'
  rw [paperShadow_ratio r N hr hN] at hDceiling
  change D ≤ k.dMax at hDceiling
  have hmt : m₀ = r+N := by dsimp [m₀]; omega
  have hms : (m₀ : ℚ) = k.m := by rw [hmt]; simp [k,paperConstants,Constants.m,add_comm]
  have hrq : (r : ℚ) = k.r := by simp [k,paperConstants]
  have hnq : (N : ℚ) = k.N := by simp [k,paperConstants]
  have hNm : (m₀ : ℚ)-(r : ℚ) = k.N := by rw [hms,hrq]; unfold Constants.m; ring
  have hrlt : r < m₀ := by omega
  have h3m : 3*r ≤ m₀ := by omega
  have hdecomp := density_partition (by omega : 0 < r) hrlt hF i
  change α = ((r : ℚ)/m₀)*D+(((m₀ : ℚ)-r)/m₀)*G at hdecomp
  rw [hNm,hms,hrq] at hdecomp
  have haD : α ≤ D := density_le_maxStarDensity (by omega) hrlt hF i hmax
  have haLarge := affineDensity_of_large hmpos hNpos hV hdecomp hLarge
  obtain ⟨hDmin,hαmin⟩ := affineDensity_bounds hmpos hNpos hV hU hc haD haLarge
  have hαpos : 0 < α := hmin.trans_le hαmin
  obtain ⟨hfall1,hfall2,hfall3⟩ := paperSpectrum r N hr hN
  change fallingRatio N r 1 = k.s at hfall1
  change fallingRatio N r 2 = k.lam2 at hfall2
  change fallingRatio N r 3 = k.lam3 at hfall3
  have hNnat : m₀-r = N := by omega
  have hgap : fallingRatio (m₀-r) r 3 < fallingRatio (m₀-r) r 1 := by rw [hNnat,hfall1,hfall3]; exact hts
  have hfallpos : 0 < fallingRatio (m₀-r) r 2 := by rw [hNnat,hfall2]; exact hl2
  have hE := projected_weight_energy_lower F hr h3m hint hgap
  change α*((1+fallingRatio (m₀-r) r 3)*α-fallingRatio (m₀-r) r 3)/
    (fallingRatio (m₀-r) r 1-fallingRatio (m₀-r) r 3) ≤ W at hE
  rw [hNnat,hfall1,hfall3] at hE
  have hEpos : 0 < (1+k.lam3)*k.dMin-k.lam3 := by
    have hh : (1+k.lam3)*k.dMin-k.lam3 = (k.U-k.V*k.lam3)/k.L₀ := by
      have hLne := hL₀.ne'
      unfold dMin
      field_simp
      unfold L₀
      ring
    rw [hh]
    have ht := (lt_div_iff₀ hV).mp htc
    exact div_pos (by linarith only [ht]) hL₀
  have hEeq := W₀_eq_spectral k hL₀.ne' hv.ne' hNpos.ne' hz.ne' (sub_pos.mpr hN2).ne'
  obtain ⟨hW0,hWlo⟩ := scalar_energy_bound_positive hmin hαmin hts ht0 hEpos hE
  rw [← hEeq] at hW0 hWlo
  have hWpos : 0 < W := hW0.trans_le hWlo
  have hCap_eq (j : Fin m₀) : w j = ((k.m-1)/k.N)*(starDensity r F j-α) := by
    have hh := projectionWeights_eq_starDensity (by omega) hrlt hF j
    rw [hNm,hms] at hh
    exact hh
  have hCapMax (j : Fin m₀) : w j ≤ cap := by
    change w j ≤ w i
    rw [hCap_eq, hCap_eq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hmax j) _) (div_nonneg (by linarith) hNpos.le)
  have hCapPos : 0 < cap := positive_peak_of_energy f i hCapMax hWpos
  have hCapStar := cap_below_wStar (show 1 < k.m by linarith) hNpos hV hU hJ
    hDceiling haLarge (hCap_eq i)
  have hwStar : 0 < k.wStar := hCapPos.trans_le hCapStar
  have hZ : 0 < k.Z := by
    have hh := (lt_div_iff₀ (mul_pos (mul_pos hmpos hV) hJ)).mp hwStar
    rw [zero_mul] at hh
    exact pos_of_mul_pos_right hh (show 0 ≤ k.m-1 by linarith)
  have hvar := paper_coordVariance r N hr hN
  have hshape : (((m₀ : ℚ)-2*r)/((m₀ : ℚ)-2)) = k.g/(k.m-2) := by
    rw [hms,hrq,show k.m-2*k.r = k.g by unfold Constants.m g; ring]
  have hBeta := projection_weight_cubic_gap hr h3m f cap hCapPos hCapMax hWpos
  change β ≤ (((m₀ : ℚ)-2*r)/((m₀ : ℚ)-2))*(cap-W/((m₀ : ℚ)*coordVariance m₀ r*cap)) at hBeta
  rw [hshape,hvar,hms] at hBeta
  have hb' := scalar_beta_gap (div_nonneg hg.le (by linarith)) hmpos hvarpos hCapPos
    hW0 hWlo hCapStar (hCap_eq i) hBeta
  have hBdef : (k.g/(k.m-2))*((k.m-1)/k.N) = k.b := by
    have h1 := hNpos.ne'
    have h2 : k.m-2 ≠ 0 := by linarith
    unfold Constants.b
    field_simp
  rw [hBdef] at hb'
  have hε := eps_matches_polynomial k hmpos.ne' (show k.m-1 ≠ 0 by linarith)
    (show k.m-2 ≠ 0 by linarith) hV.ne' hJ.ne' hL₀.ne' hrpos.ne' hNpos.ne' hv.ne' hZ.ne'
  have hCombined := uniform_combined_spectral F hr h3m hint hαpos hWpos hgap hfallpos
  dsimp only at hCombined
  rw [hNnat,hfall1,hfall2,hfall3] at hCombined
  have hPoly := normalize_combined k hrpos he hf hv hN2 hCombined
  exact paper_endpoints_contradiction r N hrZ hNZ hDmin hDceiling hZ hε haLarge hb' hPoly

#print axioms rank_three_uniform_strict

end General.Strict.Uniform
