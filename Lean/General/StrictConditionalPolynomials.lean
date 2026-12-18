module

/- SPDX-License-Identifier: MIT -/
public import General.StrictPathCoefficients

@[expose] public section

namespace General.Strict.PathRates

def signedPathCoeff (L : ℤ) (k : ℕ) : ℕ :=
  if L < -1 then 0 else pathCoeff L.toNat k

def shiftN (a : ℕ → ℕ) (k : ℕ) : ℕ := match k with
  | 0 => 0
  | k+1 => a k

theorem signedPathCoeff_of_nat (L k : ℕ) : signedPathCoeff (L : ℤ) k = pathCoeff L k := by
  simp [signedPathCoeff,show ¬ (L : ℤ) < -1 by omega]

theorem signedPathCoeff_neg_one (k : ℕ) : signedPathCoeff (-1) k = pathCoeff 0 k := by
  simp [signedPathCoeff]

theorem signedPathCoeff_neg_two (k : ℕ) : signedPathCoeff (-2) k = 0 := by simp [signedPathCoeff]

theorem signedPathCoeff_recurrence {L : ℤ} (hL : 0 ≤ L) (k : ℕ) :
    signedPathCoeff L k =
      signedPathCoeff (L-1) k + shiftN (signedPathCoeff (L-2)) k := by
  by_cases h0 : L=0
  · subst L
    cases k <;> simp [shiftN,signedPathCoeff]
  · by_cases h1 : L=1
    · subst L
      cases k with
      | zero => simp [signedPathCoeff,shiftN,pathCoeff]
      | succ k =>
        simp only [show (1 : ℤ)-1 = 0 by decide,show (1 : ℤ)-2 = -1 by decide,
          signedPathCoeff_neg_one,shiftN]
        norm_num [signedPathCoeff,pathCoeff]
        cases k with
        | zero => decide
        | succ k => simp
    · have hL2 : 2 ≤ L := by omega
      let q := (L-2).toNat
      have hq : (q : ℤ) = L-2 := Int.toNat_of_nonneg (by omega)
      have he0 : L = (q+2 : ℕ) := by push_cast; omega
      have he1 : L-1 = (q+1 : ℕ) := by push_cast; omega
      rw [he0]
      rw [show ((q+2 : ℕ) : ℤ)-1 = (q+1 : ℕ) by omega,
        show ((q+2 : ℕ) : ℤ)-2 = (q : ℤ) by omega]
      cases k with
      | zero => simp [signedPathCoeff,shiftN,show ¬ (q : ℤ)+2 < -1 by omega,show ¬ (q : ℤ)+1 < -1 by omega]
      | succ k => simpa only [signedPathCoeff_of_nat,shiftN] using pathCoeff_succ_succ q k

/-- Sum the factors for the possible choices of u unspecified selected
    positions. A present position lowers the path index by one and shifts
    the degree by one. -/
def sumOptional : ℕ → ℤ → ℕ → ℕ
  | 0,v => signedPathCoeff v
  | u+1,v => fun k => sumOptional u v k + shiftN (sumOptional u (v-1)) k

/-- Summing unspecified positions adds one to the path index per position.
    A terminal index of -2 is allowed; it denotes a zero contribution. -/
theorem sumOptional_eq (u : ℕ) (v : ℤ) (h : -2 ≤ v-(u : ℤ)) (k : ℕ) :
    sumOptional u v k = signedPathCoeff (v+(u : ℤ)) k := by
  induction u generalizing v k with
  | zero => simp [sumOptional]
  | succ u ih =>
    have h₀ : -2 ≤ v-(u : ℤ) := by omega
    have h₁ : -2 ≤ v-1-(u : ℤ) := by omega
    have h' : 0 ≤ v+((u+1 : ℕ) : ℤ) := by omega
    rw [signedPathCoeff_recurrence h']
    have he (k : ℕ) : sumOptional u (v-1) k = signedPathCoeff (v-1+(u : ℤ)) k := ih _ h₁ _
    rw [sumOptional]
    dsimp only
    rw [ih v h₀ k,
      show v+((u+1 : ℕ) : ℤ)-1 = v+(u : ℤ) by omega,
      show v+((u+1 : ℕ) : ℤ)-2 = v-1+(u : ℤ) by omega,
      funext he]

/-- First-factor indices in the spider counting argument. -/
theorem conditional_index {l a b h e : ℕ}
    (hab : l=a+b) (hhe : h+e ≤ a) :
    (b : ℤ)-h+((a-h-e : ℕ) : ℤ) = (l : ℤ)-2*h-e := by omega

#print axioms signedPathCoeff_recurrence
#print axioms sumOptional_eq
#print axioms conditional_index

end General.Strict.PathRates
