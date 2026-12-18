module

/- SPDX-License-Identifier: MIT -/
public import General.StrictFullTransfer

@[expose] public section

namespace General.Strict.Transfer

/-- Integer floor of the ambient parameter M from the coefficient-rate
    argument, expressed directly by natural arithmetic. -/
def comparisonAmbient (n A r : ℕ) : ℕ :=
  max ((2*n+7*r)/5) (max (n-2*r) (A+(2*r)/5))

theorem comparisonAmbient_bounds {n A r : ℕ} (h : 4*r ≤ n) :
    let m := comparisonAmbient n A r
    3*r ≤ m ∧ A ≤ m ∧ 2*n+7*r ≤ 5*m+4 ∧ n-2*r ≤ m := by
  intro m
  have h1 : (2*n+7*r)/5 ≤ m := le_max_left _ _
  have h2 : n-2*r ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : A+(2*r)/5 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨by omega,by omega,by omega,h2⟩

theorem ambient_transfer_threshold {n A r : ℕ} (hr : 0 < r) (h : 4*r ≤ n)
    {best : ℚ} (hBest : 0 ≤ best) (hMarg : (r : ℚ)/((n : ℚ)+1) ≤ best) :
    let m := comparisonAmbient n A r
    let N := m-r
    (1-best) * (max (2*(r : ℚ)/(5*N-4*r+6)) ((r : ℚ)/(N+2*r+1))) ≤ best := by
  intro m N
  obtain ⟨hm,_,hm1,hm2⟩ := comparisonAmbient_bounds (A:=A) h
  change 3*r ≤ m at hm
  change 2*n+7*r ≤ 5*m+4 at hm1
  change n-2*r ≤ m at hm2
  have hmr : (r : ℚ) < (n : ℚ)+1 := by exact_mod_cast (show r < n+1 by omega)
  have hmr1 : 2*(n : ℚ)+7*r-4 ≤ 5*(m : ℚ) := by
    have hh : 2*(n : ℚ)+7*r ≤ 5*(m : ℚ)+4 := by exact_mod_cast hm1
    linarith
  have hmr2 : (n : ℚ)-2*r ≤ m := by
    have hh : n ≤ m+2*r := by omega
    have hh' : (n : ℚ) ≤ (m : ℚ)+2*r := by exact_mod_cast hh
    linarith
  obtain ⟨h1,h2⟩ := General.Strict.marginal_thresholds (by exact_mod_cast hr) hmr hmr1 hmr2 hBest hMarg
  have hN : (N : ℚ) = (m : ℚ)-r := by dsimp [N]; exact Nat.cast_sub (by omega)
  rw [hN]
  rcases le_total (2*(r : ℚ)/(5*((m : ℚ)-r)-4*r+6)) ((r : ℚ)/(((m : ℚ)-r)+2*r+1)) with ha | ha
  · rwa [max_eq_right ha]
  · rwa [max_eq_left ha]

#print axioms comparisonAmbient_bounds
#print axioms ambient_transfer_threshold

end General.Strict.Transfer
