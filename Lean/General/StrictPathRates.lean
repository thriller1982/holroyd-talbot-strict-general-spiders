module

/- SPDX-License-Identifier: MIT -/
public import General.StrictEndpointArithmetic

@[expose] public section

namespace General.Strict.PathRates

def beta (l : ℕ) : ℕ := (l+1)/3
def delta (l : ℕ) : ℕ := l/2-beta l
def gain (l : ℕ) : ℚ := 3*((l : ℚ)-2*(beta l : ℚ))/5
def extra (L k : ℕ) : ℚ := (k : ℚ)*((k : ℚ)+1)/((L : ℚ)-k+1)

theorem delta_ge_sixth (l : ℕ) : l/6 ≤ delta l := by unfold delta beta; omega
theorem length_le_of_delta (l : ℕ) : l ≤ 6*delta l+5 := by unfold delta beta; omega

theorem gain_nonneg (l : ℕ) : 0 ≤ gain l := by
  have hh : 2*beta l ≤ l := by unfold beta; omega
  have hh' : 2*(beta l : ℚ) ≤ l := by exact_mod_cast hh
  unfold gain
  linarith

theorem gain_ge_lower (l : ℕ) : ((l : ℚ)-2)/5 ≤ gain l := by
  have hh : 3*beta l ≤ l+1 := by unfold beta; omega
  have hh' : 3*(beta l : ℚ) ≤ (l : ℚ)+1 := by exact_mod_cast hh
  unfold gain
  linarith

theorem extra_mono_length {L T k : ℕ} (hL : L ≤ T) (hk : 2*k ≤ L+1) :
    extra T k ≤ extra L k := by
  unfold extra
  have ha : (k : ℚ) ≤ k := le_rfl
  have hK : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have hl : (k : ℚ) < (L : ℚ)+1 := by
    exact_mod_cast (show k < L+1 by omega)
  have hL' : (L : ℚ) ≤ T := by exact_mod_cast hL
  exact div_le_div_of_nonneg_left (mul_nonneg hK (by linarith)) (by linarith) (by linarith)

theorem ordinary_gain_bound {l L k : ℕ} (hL : L ≤ l) (hk : 2*k ≤ L+1) :
    (k : ℚ) ≤ extra L k + gain l := by
  have hmon := extra_mono_length hL hk
  suffices h : (k : ℚ) ≤ extra l k+gain l by linarith only [hmon,h]
  have hk' : (k : ℚ) < (l : ℚ)+1 := by exact_mod_cast (show k < l+1 by omega)
  have hd : 0 < (l : ℚ)-k+1 := by linarith
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have hl0 : (0 : ℚ) ≤ l := Nat.cast_nonneg _
  by_cases hb : 3*beta l ≤ l
  · have hb' : 3*(beta l : ℚ) ≤ l := by exact_mod_cast hb
    have hG : (l : ℚ)/5 ≤ gain l := by unfold gain; linarith
    suffices h : (k : ℚ) ≤ extra l k+(l : ℚ)/5 by linarith only [h,hG]
    unfold extra
    apply le_of_mul_le_mul_right _ hd
    rw [add_mul,Rat.div_mul_cancel hd.ne']
    nlinarith only [sq_nonneg ((l : ℚ)-3*k),sq_nonneg (k : ℚ),hl0]
  · have hG := gain_ge_lower l
    suffices h : (k : ℚ) ≤ extra l k+((l : ℚ)-2)/5 by linarith only [h,hG]
    have hbad : (l : Int)-3*(k : Int) ≤ -1 ∨ 2 ≤ (l : Int)-3*(k : Int) := by
      unfold beta at hb
      omega
    have hkI : (k : Int) ≤ 0 ∨ 1 ≤ (k : Int) := by omega
    have hu : 2 ≤ ((l : ℚ)-3*k)*((l : ℚ)-3*k-1) := by
      rcases hbad with h | h
      · have h' : (l : ℚ)-3*k ≤ -1 := by exact_mod_cast h
        have hM := mul_nonneg (show 0 ≤ -((l : ℚ)-3*k+1) by linarith)
          (show 0 ≤ -((l : ℚ)-3*k-2) by linarith)
        nlinarith only [hM]
      · have h' : (2 : ℚ) ≤ (l : ℚ)-3*k := by exact_mod_cast h
        have hM := mul_nonneg (show 0 ≤ (l : ℚ)-3*k-2 by linarith)
          (show 0 ≤ (l : ℚ)-3*k+1 by linarith)
        nlinarith only [hM]
    have hK : 0 ≤ (k : ℚ)*((k : ℚ)-1) := by
      by_cases hkzero : k = 0
      · simp [hkzero]
      · exact mul_nonneg hk0 (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega)))
    unfold extra
    apply le_of_mul_le_mul_right _ hd
    rw [add_mul,Rat.div_mul_cancel hd.ne']
    nlinarith only [hu,hK]

theorem short_gain_bound {l L k : ℕ} (hL : L+1 ≤ l) (hk : 2*k ≤ L+1) :
    (21 : ℚ)*k/20 ≤ extra L k+gain l := by
  by_cases h0 : k = 0
  · simpa [extra,h0] using gain_nonneg l
  have hmon := extra_mono_length (T:=l-1) (by omega) hk
  have hG := gain_ge_lower l
  suffices h : (21 : ℚ)*k/20 ≤ extra (l-1) k + ((l : ℚ)-2)/5 by linarith only [h,hmon,hG]
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk' : (k : ℚ) < l := by exact_mod_cast (show k < l by omega)
  have hd : 0 < (l : ℚ)-k := sub_pos.mpr hk'
  unfold extra
  rw [Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one,show (l : ℚ)-1-k+1 = (l : ℚ)-k by ring]
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul,Rat.div_mul_cancel hd.ne']
  let u := (l : ℚ)-3*k-1
  have hS := sq_nonneg (8*u-(k : ℚ))
  have hK := mul_nonneg (show 0 ≤ (k : ℚ)-1 by linarith) (show 0 ≤ (k : ℚ)+1 by linarith)
  dsimp [u] at hS
  nlinarith only [hS,hK,hk1]

theorem extra_delta_bounds {l L k : ℕ} (hL : L ≤ l) (hk : 2*k ≤ L+1) :
    (2 : ℚ)*k/5 ≤ extra L k+delta l ∧
      (L+1 ≤ l → (k : ℚ)/2 ≤ extra L k+delta l) := by
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have hD0 : (0 : ℚ) ≤ delta l := Nat.cast_nonneg _
  have hk' : (k : ℚ) < (L : ℚ)+1 := by exact_mod_cast (show k < L+1 by omega)
  have hd : 0 < (L : ℚ)-k+1 := by linarith
  have hEn : 0 ≤ extra L k := div_nonneg (mul_nonneg hk0 (by linarith)) hd.le
  by_cases hD : k ≤ 2*delta l
  · have h' : (k : ℚ) ≤ 2*(delta l : ℚ) := by exact_mod_cast hD
    exact ⟨by linarith only [h',hk0,hEn],fun _ => by linarith only [h',hEn]⟩
  · have h' : 2*(delta l : ℚ)+1 ≤ k := by exact_mod_cast (show 2*delta l+1 ≤ k by omega)
    have h'': (l : ℚ) ≤ 6*(delta l : ℚ)+5 := by exact_mod_cast length_le_of_delta l
    have hA : (L : ℚ) ≤ l := by exact_mod_cast hL
    have hlow : (2 : ℚ)/5 ≤ ((k : ℚ)+1)/((L : ℚ)-k+1) := by
      apply (le_div_iff₀ hd).mpr
      linarith only [h',h'',hA,hD0]
    have hle := mul_le_mul_of_nonneg_left hlow hk0
    unfold extra
    rw [← mul_div_assoc (k : ℚ) ((k : ℚ)+1)] at hle
    refine ⟨by linarith only [hle,hD0,show (k : ℚ)*(2/5) = 2*k/5 by ring],?_⟩
    intro hshort
    have hsh : (L : ℚ)+1 ≤ l := by exact_mod_cast hshort
    have hlow' : (1 : ℚ)/2 ≤ ((k : ℚ)+1)/((L : ℚ)-k+1) := by
      apply (le_div_iff₀ hd).mpr
      linarith only [h',h'',hsh,hD0]
    have hle' := mul_le_mul_of_nonneg_left hlow' hk0
    rw [← mul_div_assoc (k : ℚ) ((k : ℚ)+1)] at hle'
    linarith only [hle',hD0,show (k : ℚ)*(1/2) = k/2 by ring]

#print axioms ordinary_gain_bound
#print axioms short_gain_bound
#print axioms extra_delta_bounds


def derivativeRatio (L k : ℕ) : ℚ :=
  ((L : ℚ)-2*k)*((L : ℚ)-2*k+1)/((L : ℚ)-k+1)

theorem derivativeRatio_eq (L k : ℕ) (hk : 2*k ≤ L+1) :
    derivativeRatio L k = (L : ℚ)-3*k + extra L k := by
  unfold derivativeRatio extra
  have hk' : (k : ℚ) < (L : ℚ)+1 := by exact_mod_cast (show k < L+1 by omega)
  have hn : (L : ℚ)-k+1 ≠ 0 := by linarith
  field_simp
  ring

theorem derivativeRatio_nonneg {L k : ℕ} (hk : 2*k ≤ L+1) :
    0 ≤ derivativeRatio L k := by
  have hk' : (k : ℚ) < (L : ℚ)+1 := by exact_mod_cast (show k < L+1 by omega)
  have h : 2*k = L+1 ∨ 2*k ≤ L := by omega
  rcases h with h | h
  · have hh : 2*(k : ℚ) = (L : ℚ)+1 := by exact_mod_cast h
    unfold derivativeRatio
    rw [show (L : ℚ)-2*k+1 = 0 by linarith, mul_zero, zero_div]
  · have hh : 2*(k : ℚ) ≤ L := by exact_mod_cast h
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem derivative_delta_lower {l L k : ℕ} (hL : L ≤ l) (hk : 2*k ≤ L+1) :
    ((L : ℚ)-2*k-delta l)/2 ≤ derivativeRatio L k := by
  let a := (L : ℚ)-2*k
  let d := (delta l : ℚ)
  change (a-d)/2 ≤ derivativeRatio L k
  have hk' : (k : ℚ) < (L : ℚ)+1 := by exact_mod_cast (show k < L+1 by omega)
  have hd : 0 < ((L : ℚ)-k+1) := by linarith
  by_cases ha : a ≤ d
  · exact (by linarith only [ha] : (a-d)/2 ≤ 0).trans (derivativeRatio_nonneg hk)
  have hδ : (0 : ℚ) ≤ d := Nat.cast_nonneg _
  have hlD : (L : ℚ) ≤ 6*d+5 := by
    dsimp [d]
    exact_mod_cast (hL.trans (length_le_of_delta l))
  have hInt : 2*k+delta l < L := by
    have h : (2 : ℚ)*k + (delta l : ℚ) < L := by dsimp [a,d] at ha; linarith
    exact_mod_cast h
  have hA : d+1 ≤ a := by
    have hp : (2 : ℚ)*k + (delta l : ℚ)+1 ≤ L := by exact_mod_cast (show 2*k+delta l+1 ≤ L by omega)
    dsimp [a,d]
    linarith
  have hpos : 0 ≤ a := by linarith
  have he : derivativeRatio L k = a*((a+1)/((L : ℚ)-k+1)) := by unfold derivativeRatio; dsimp [a]; ring
  by_cases hhalf : (L : ℚ)-k+1 ≤ 2*(a+1)
  · have hR : (1 : ℚ)/2 ≤ (a+1)/((L : ℚ)-k+1) := by
      apply (le_div_iff₀ hd).mpr
      linarith only [hhalf]
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hR hpos
    linarith only [hh,hδ,show a*(1/2) = a/2 by ring]
  · have hLa : 3*a < (L : ℚ)-2 := by dsimp [a] at *; linarith only [hhalf]
    have hInt' : 3*(L : Int)-6*(k : Int) < (L : Int)-2 := by
      have hh : 3*(L : ℚ)-6*(k : ℚ) < (L : ℚ)-2 := by dsimp [a] at hLa; linarith
      exact_mod_cast hh
    have hA2 : a ≤ 2*d := by
      have hNat : L ≤ 6*delta l+5 := hL.trans (length_le_of_delta l)
      have hh : (L : Int)-2*(k : Int) ≤ 2*(delta l : Int) := by omega
      dsimp [a,d]
      exact_mod_cast hh
    have hR : (1 : ℚ)/4 ≤ (a+1)/((L : ℚ)-k+1) := by
      apply (le_div_iff₀ hd).mpr
      have hEq : (L : ℚ)-k+1 = ((L : ℚ)+a+2)/2 := by dsimp [a]; ring
      linarith only [hlD,hA,hEq,hpos]
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hR hpos
    linarith only [hh,hA2,show a*(1/4) = a/4 by ring]

theorem derivative_quadratic_lower {L k : ℕ} (hL : 0 < L) (hk : 2*k ≤ L+1) :
    (max ((L : ℚ)-2*k) 0)^2/(L : ℚ) ≤ derivativeRatio L k := by
  let a := (L : ℚ)-2*k
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hk' : (k : ℚ) < (L : ℚ)+1 := by exact_mod_cast (show k < L+1 by omega)
  have hd : 0 < ((L : ℚ)-k+1) := by linarith
  change (max a 0)^2/(L : ℚ) ≤ a*(a+1)/((L : ℚ)-k+1)
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    apply (div_le_div_iff₀ hL' hd).mpr
    have he : a*(a+1)*(L : ℚ) - a^2*((L : ℚ)-k+1) = a*(2*k+a*k) := by dsimp [a]; ring
    have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
    have hh : 0 ≤ a*(2*k+a*k) := mul_nonneg ha (add_nonneg (mul_nonneg (by norm_num) hk0) (mul_nonneg ha hk0))
    linarith only [he,hh]
  · rw [max_eq_right (le_of_not_ge ha),zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
    exact derivativeRatio_nonneg hk

#print axioms derivative_delta_lower
#print axioms derivative_quadratic_lower

end General.Strict.PathRates
