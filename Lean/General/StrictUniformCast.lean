module

/- SPDX-License-Identifier: MIT -/
public import General.StrictStarLink
public import General.StrictUniformRanges

@[expose] public section

namespace General.Strict.Uniform

open Constants

theorem paperSpectrum (r N : ℕ) (hr : 3 ≤ r) (hN : 2*r ≤ N) :
    let k := paperConstants r N
    Kneser.fallingRatio N r 1 = k.s ∧
    Kneser.fallingRatio N r 2 = k.lam2 ∧
    Kneser.fallingRatio N r 3 = k.lam3 := by
  intro k
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  refine ⟨?_,?_,?_⟩
  · rw [Kneser.fallingRatio_one]
    simp [k,paperConstants,s]
  · rw [Kneser.fallingRatio_two_cast hN1 hr1]
    simp [k,paperConstants,lam2,z]
  · unfold Kneser.fallingRatio
    rw [show (3 : ℕ) = 2+1 by decide,Nat.descFactorial_succ r 2,Nat.descFactorial_succ N 2]
    rw [show (2 : ℕ) = 1+1 by decide,Nat.descFactorial_succ r 1,Nat.descFactorial_succ N 1]
    simp only [Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub hr1,Nat.cast_sub hr2,
      Nat.cast_sub hN1,Nat.cast_sub hN2,Nat.cast_one,Nat.cast_ofNat,k,paperConstants,
      lam3,denom3,z,u,Int.cast_natCast]
    ring

theorem paperShadow_ratio (r N : ℕ) (hr : 3 ≤ r) (hN : 2*r ≤ N) :
    let k := paperConstants r N
    Shadow.blockShadowDensity (r+N-1) N = k.H/k.J := by
  intro k
  let n := r+N-1
  have h1 : 1 ≤ n := by dsimp [n]; omega
  have h2 : 2 ≤ n := by dsimp [n]; omega
  have h3 : 3 ≤ n := by dsimp [n]; omega
  have hm : (n : ℚ) = k.m-1 := by
    dsimp [n,k,paperConstants,m]
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Int.cast_natCast, Int.cast_natCast]
    ring
  change Shadow.blockShadowDensity n N = _
  unfold Shadow.blockShadowDensity
  rw [show (4 : ℕ) = 3+1 by decide, Nat.descFactorial_succ n 3]
  rw [show (3 : ℕ) = 2+1 by decide, Nat.descFactorial_succ n 2]
  rw [show (2 : ℕ) = 1+1 by decide, Nat.descFactorial_succ n 1]
  simp only [Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_sub h2,
    Nat.cast_sub h3,Nat.cast_one,Nat.cast_ofNat,hm,J,H,z]
  have hr' : k.r = (r : ℚ) := by simp [k,paperConstants]
  have hN' : k.N = (N : ℚ) := by simp [k,paperConstants]
  rw [← hN', show k.m-1-k.N = k.r-1 by unfold m; ring]
  congr 1 <;> ring

theorem paper_coordVariance (r N : ℕ) (hr : 3 ≤ r) (hN : 2*r ≤ N) :
    let k := paperConstants r N
    Kneser.coordVariance ((r+N-1)+1) r = k.variance := by
  intro k
  rw [Kneser.coordVariance_cast (by omega) (by omega), show r+N-1+1 = r+N by omega]
  simp only [variance,m,k,paperConstants, Int.cast_natCast, Nat.cast_add]
  ring

#print axioms paperSpectrum
#print axioms paperShadow_ratio
#print axioms paper_coordVariance


theorem cap_below_wStar {k : Constants} {D α cap : ℚ}
    (hm : 1 < k.m) (hN : 0 < k.N) (hV : 0 < k.V) (hU : 0 < k.U) (hJ : 0 < k.J)
    (hD : D ≤ k.dMax) (ha : k.affineDensity D ≤ α)
    (hc : cap = ((k.m-1)/k.N)*(D-α)) :
    cap ≤ k.wStar := by
  have hm0 : 0 < k.m := by linarith
  have hm1 : 0 ≤ k.m-1 := by linarith
  have hq : 0 ≤ (k.m-1)/k.N := div_nonneg hm1 hN.le
  have he (d : ℚ) : d-k.affineDensity d =
      (k.N*(k.V+k.U)*d-k.U*k.N)/(k.m*k.V) := by
    have hm' := hm0.ne'
    have hV' := hV.ne'
    unfold affineDensity
    field_simp
    unfold m
    ring
  have hmon : D-k.affineDensity D ≤ k.dMax-k.affineDensity k.dMax := by
    rw [he,he]
    apply div_le_div_of_nonneg_right _ (mul_pos hm0 hV).le
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hD (mul_nonneg hN.le (add_nonneg hV.le hU.le))) _
  have hw := (wStar_eq k hm0.ne' hV.ne' hJ.ne').resolve_right hN.ne'
  rw [hc,hw]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub_left ha D).trans hmon) hq

theorem positive_peak_of_energy {m r : ℕ} (f : Kneser.Vec m) (i : Fin m)
    (hmax : ∀ j, Kneser.projectionWeights r f j ≤ Kneser.projectionWeights r f i)
    (hW : 0 < Kneser.inner r
      (Kneser.coordLinear r (Kneser.projectionWeights r f))
      (Kneser.coordLinear r (Kneser.projectionWeights r f))) :
    0 < Kneser.projectionWeights r f i := by
  classical
  by_contra ht
  have hm : 0 < m := by have := i.isLt; omega
  have hsum := Kneser.projectionWeights_sum_zero (r:=r) hm f
  have hnon (j : Fin m) : Kneser.projectionWeights r f j ≤ 0 := (hmax j).trans (le_of_not_gt ht)
  have he (j : Fin m) : Kneser.projectionWeights r f j = 0 := by
    have hle : (∑ k : Fin m, Kneser.projectionWeights r f k) ≤ Kneser.projectionWeights r f j := by
      calc
        _ ≤ ∑ k : Fin m, (if k = j then Kneser.projectionWeights r f k else (0 : ℚ)) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases h : k = j
          · simp [h]
          · simpa [h] using hnon k
        _ = _ := by simp
    rw [hsum] at hle
    exact le_antisymm (hnon j) hle
  have hezero : Kneser.projectionWeights r f = fun _ => 0 := funext he
  rw [hezero] at hW
  simp [Kneser.coordLinear, Kneser.inner] at hW

#print axioms cap_below_wStar
#print axioms positive_peak_of_energy

end General.Strict.Uniform
