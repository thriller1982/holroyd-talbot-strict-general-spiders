module

/- SPDX-License-Identifier: MIT -/
public import General.StrictPathRates

@[expose] public section

namespace General.Strict.PathRates

def pathCoeff (L k : ℕ) : ℕ := (L+1-k).choose k

@[simp] theorem pathCoeff_zero (L : ℕ) : pathCoeff L 0 = 1 := by simp [pathCoeff]

theorem pathCoeff_pos_iff (L k : ℕ) : 0 < pathCoeff L k ↔ 2*k ≤ L+1 := by
  constructor
  · intro h
    have hn : k ≤ L+1-k := by
      by_contra hc
      simp [pathCoeff, Nat.choose_eq_zero_of_lt (lt_of_not_ge hc)] at h
    omega
  · intro h
    exact Nat.choose_pos (by omega)

theorem pathCoeff_succ_succ (L k : ℕ) :
    pathCoeff (L+2) (k+1) = pathCoeff (L+1) (k+1) + pathCoeff L k := by
  by_cases h : k ≤ L+1
  · unfold pathCoeff
    rw [show L+2+1-(k+1) = (L+1-k)+1 by omega,
        Nat.choose_succ_succ,
        show L+1+1-(k+1) = L+1-k by omega]
    exact Nat.add_comm _ _
  · have h0 : pathCoeff L k = 0 := Nat.eq_zero_of_not_pos
      (fun hh => h (by have := (pathCoeff_pos_iff L k).mp hh; omega))
    have h1 : pathCoeff (L+1) (k+1) = 0 := Nat.eq_zero_of_not_pos
      (fun hh => h (by have := (pathCoeff_pos_iff (L+1) (k+1)).mp hh; omega))
    have h2 : pathCoeff (L+2) (k+1) = 0 := Nat.eq_zero_of_not_pos
      (fun hh => h (by have := (pathCoeff_pos_iff (L+2) (k+1)).mp hh; omega))
    rw [h0,h1,h2]

/-- The derivative coefficient equals the path coefficient times the
    manuscript's derivative ratio on the entire support, including its edge. -/
theorem pathCoeff_derivative (L k : ℕ) (hk : 2*k ≤ L+1) :
    ((k : ℚ)+1)*(pathCoeff L (k+1) : ℚ) =
      (pathCoeff L k : ℚ)*derivativeRatio L k := by
  by_cases h : 2*k ≤ L
  · have h1 := Nat.choose_succ_right_eq (L-k) k
    have h2 := Nat.choose_mul_succ_eq (L-k) k
    have h1' : ((L-k).choose (k+1) : ℚ)*((k : ℚ)+1) =
        ((L-k).choose k : ℚ)*((L : ℚ)-2*k) := by
      have hh := congrArg (fun n : ℕ => (n : ℚ)) h1
      rw [show L-k-k = L-2*k by omega] at hh
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h,Nat.cast_one,Nat.cast_ofNat] using hh
    have h2' : ((L-k).choose k : ℚ)*((L : ℚ)-k+1) =
        (pathCoeff L k : ℚ)*((L : ℚ)-2*k+1) := by
      have hh := congrArg (fun n : ℕ => (n : ℚ)) h2
      rw [show L-k+1 = L+1-k by omega, show L+1-k-k = L+1-2*k by omega] at hh
      have hLk : k ≤ L := by omega
      have hLk' : k ≤ L+1 := by omega
      simp only [Nat.cast_mul,Nat.cast_sub hLk',Nat.cast_sub hk,Nat.cast_add,
        Nat.cast_one,Nat.cast_ofNat] at hh
      unfold pathCoeff
      convert hh using 1 <;> ring
    have hd : 0 < (L : ℚ)-k+1 := by
      have hh : (k : ℚ) ≤ L := by exact_mod_cast (show k ≤ L by omega)
      linarith
    have hp : pathCoeff L (k+1) = (L-k).choose (k+1) := by
      unfold pathCoeff
      rw [show L+1-(k+1) = L-k by omega]
    apply mul_right_cancel₀ hd.ne'
    rw [hp,mul_comm ((k : ℚ)+1),h1',derivativeRatio]
    have hh : (pathCoeff L k : ℚ)*(((L : ℚ)-2*k)*((L : ℚ)-2*k+1)/((L : ℚ)-k+1))*((L : ℚ)-k+1) =
        ((pathCoeff L k : ℚ)*((L : ℚ)-2*k+1))*((L : ℚ)-2*k) := by
      have hz := hd.ne'
      field_simp
    rw [hh,← h2']
    ring
  · have h0 : pathCoeff L (k+1) = 0 := Nat.eq_zero_of_not_pos
      (fun hh => h (by have := (pathCoeff_pos_iff L (k+1)).mp hh; omega))
    have he : 2*(k : ℚ) = (L : ℚ)+1 := by exact_mod_cast (show 2*k = L+1 by omega)
    rw [h0,Nat.cast_zero,mul_zero,derivativeRatio,show (L : ℚ)-2*k+1 = 0 by linarith,
      mul_zero,zero_div,mul_zero]

theorem pathCoeff_derivative_with_next (L k : ℕ) (hk : 2*k ≤ L+1) :
    ((k : ℚ)+1)*(pathCoeff L (k+1) : ℚ)+(k : ℚ)*(pathCoeff L k : ℚ) =
      (pathCoeff L k : ℚ)*((L : ℚ)-2*k+extra L k) := by
  rw [pathCoeff_derivative L k hk,derivativeRatio_eq L k hk]
  ring

#print axioms pathCoeff_succ_succ
#print axioms pathCoeff_derivative_with_next

end General.Strict.PathRates
