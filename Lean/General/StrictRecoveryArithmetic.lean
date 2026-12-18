module

/- SPDX-License-Identifier: MIT -/
public import General.StrictPathRates

@[expose] public section

namespace General.Strict.PathRates

theorem two_pow_ge_neighbor_pairs (b : ℕ) (hb : 1 ≤ b) :
    b*(b+1)+1 ≤ 2^(b+1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h2 : 2 ≤ b
    · have hh := Nat.mul_le_mul_left 2 (ih (by omega))
      rw [← pow_succ'] at hh
      have hb2 := Nat.mul_le_mul_left (b+1) (show b+2 ≤ 2*b by omega)
      nlinarith only [hh,hb2]
    · have h : b=0 ∨ b=1 := by omega
      rcases h with rfl|rfl <;> decide

theorem recovery_B₂_power (t : ℕ) (ht : 6 ≤ t) :
    15*(t-5) ≤ 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht' : 6 ≤ t
    · rw [pow_succ']
      have he : t+1-5 ≤ 2*(t-5) := by omega
      exact (Nat.mul_le_mul_left 15 he).trans (by
        rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 2 (ih ht'))
    · obtain rfl : t = 5 := by omega
      decide

theorem recovery_quadratic (s t : ℚ) :
    (s-1)*(t-3-(s-2)/20) ≤ 5*(t-59/20)^2 := by
  nlinarith only [sq_nonneg ((s-1)-10*(t-59/20))]

private theorem recover_pow_from_eight (x : ℕ) :
    (((8+x : ℕ) : ℚ)-1)*(20*((8+x : ℕ) : ℚ)-59)^2 ≤ 80*(2 : ℚ)^(8+x+2) := by
  induction x with
  | zero => norm_num
  | succ x ih =>
    let y := (x : ℚ)
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have hG : 0 ≤ 400*y^3+5640*y^2+23601*y+25686 := by positivity
    have he : 2*(((8+x : ℕ) : ℚ)-1)*(20*((8+x : ℕ) : ℚ)-59)^2 -
        (((8+(x+1) : ℕ) : ℚ)-1)*(20*((8+(x+1) : ℕ) : ℚ)-59)^2 =
        400*y^3+5640*y^2+23601*y+25686 := by
      dsimp [y]
      push_cast
      ring
    have hp : (2 : ℚ)^(8+(x+1)+2) = (2 : ℚ)^(8+x+2)*2 := calc
      _ = (2 : ℚ)^((8+x+2)+1) := congrArg (fun v : ℕ => (2 : ℚ)^v) (by omega)
      _ = _ := pow_succ _ _
    rw [hp]
    linarith only [hG,he,ih]

theorem recovery_exponential (t : ℕ) (ht : 4 ≤ t) :
    5*((t : ℚ)-59/20)^2 ≤ (2 : ℚ)^(t+2)/((t : ℚ)-1) := by
  have hT : (4 : ℚ) ≤ t := by exact_mod_cast ht
  have hden : 0 < (t : ℚ)-1 := by linarith
  apply (le_div_iff₀ hden).mpr
  have hg : ((t : ℚ)-1)*(20*(t : ℚ)-59)^2 ≤ 80*(2 : ℚ)^(t+2) := by
    by_cases h : 8 ≤ t
    · obtain ⟨x,rfl⟩ : ∃ x, t = 8+x := ⟨t-8,by omega⟩
      exact recover_pow_from_eight x
    · have ht' : t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
      rcases ht' with rfl|rfl|rfl|rfl <;> norm_num
  nlinarith only [hg]

/-- Combine the two counting charges in the endpoint recovery argument.
    The combinatorial injections establishing the charges are separate. -/
theorem recovery_merge {X Y₀ Y₁ s : ℚ} {t : ℕ}
    (ht : 4 ≤ t) (hs : 2 ≤ s) (hX : 0 ≤ X) (hY₀ : 0 ≤ Y₀) (hY₁ : 0 ≤ Y₁)
    (h0 : ((t : ℚ)-1)*Y₀ ≤ X)
    (h1 : (2 : ℚ)^(t+1)*Y₁ ≤ (s-1)*X) :
    ((t : ℚ)-3-(s-2)/20)*(Y₀+Y₁) ≤ X := by
  let a := (t : ℚ)-3-(s-2)/20
  have ht' : (4 : ℚ) ≤ t := by exact_mod_cast ht
  have hT : 0 < (t : ℚ)-1 := by linarith
  by_cases ha : a ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (add_nonneg hY₀ hY₁)).trans hX
  have ha' : 0 < a := lt_of_not_ge ha
  have hA : (s-1)*a ≤ (2 : ℚ)^(t+2)/((t : ℚ)-1) :=
    (recovery_quadratic s t).trans (recovery_exponential t ht)
  have hpow : (0 : ℚ) < (2 : ℚ)^(t+1) := pow_pos (by norm_num) _
  have h₁ : a*Y₁ ≤ 2*X/((t : ℚ)-1) := by
    apply (le_div_iff₀ hT).mpr
    apply le_of_mul_le_mul_right _ hpow
    have hAy := mul_le_mul_of_nonneg_right ((le_div_iff₀ hT).mp hA) hX
    rw [show (t+2) = (t+1)+1 by omega,pow_succ] at hAy
    have hB := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha'.le hT.le)
    nlinarith only [hAy,hB]
  have h₀ : a*Y₀ ≤ (a/((t : ℚ)-1))*X := by
    have hb := (le_div_iff₀ hT).mpr (show Y₀*((t : ℚ)-1) ≤ X by simpa only [mul_comm] using h0)
    have hh := mul_le_mul_of_nonneg_left hb ha'.le
    rw [← mul_div_assoc,mul_comm a X,mul_div_assoc] at hh
    simpa only [mul_comm] using hh
  have hLast : a*Y₀+a*Y₁ ≤ ((a+2)/((t : ℚ)-1))*X := by
    have he : a/((t : ℚ)-1)*X + 2*X/((t : ℚ)-1) =
        ((a+2)/((t : ℚ)-1))*X := by ring
    rw [← he]
    exact add_le_add h₀ h₁
  have hE : (a+2)/((t : ℚ)-1) ≤ 1 := by
    apply (div_le_iff₀ hT).mpr
    dsimp [a]
    linarith only [hs]
  calc
    _ = a*Y₀+a*Y₁ := mul_add _ _ _
    _ ≤ _ := hLast
    _ ≤ X := by simpa using mul_le_mul_of_nonneg_right hE hX

#print axioms recovery_merge

end General.Strict.PathRates
