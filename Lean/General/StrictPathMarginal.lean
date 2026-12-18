module

/- SPDX-License-Identifier: MIT -/
public import General.StrictLegBudget

@[expose] public section

namespace General.Strict.PathRates

open PairSeat Finset

def hubLength {m : ℕ} (l h e tau : Fin m → ℕ) (j : Fin m) : ℤ :=
  leftLength l h e j - (tau j : ℤ)

def hubProduct {m : ℕ} (K : Fin m → ℤ) (enabled : Bool) : QSeries :=
  if enabled then signedForest K else fun _ => 0

theorem seriesShift_nonneg {f : QSeries} (h : ∀ q, 0 ≤ f q) (q : ℕ) :
    0 ≤ seriesShift f q := by cases q <;> simp [seriesShift,h]

theorem seriesShift_mono {f g : QSeries} (h : ∀ q, f q ≤ g q) (q : ℕ) :
    seriesShift f q ≤ seriesShift g q := by cases q <;> simp [seriesShift,h]

theorem seriesShift_distributes (a b : QSeries) (q : ℕ) :
    seriesShift (seriesAdd a b) q = seriesShift a q + seriesShift b q := by
  cases q <;> simp [seriesShift,seriesAdd]

theorem effective_hub_width {m : ℕ} {l h e tau : Fin m → ℕ} (i j : Fin m)
    (hl : ∀ j, 0 < l j) (ht : ∀ j, h j=0 → e j=0 → tau j=1) :
    shorterWidth (hubLength l h e tau) i j+1 ≤ l j := by
  dsimp [shorterWidth]
  have hh : shorten (hubLength l h e tau) i 1 j +1 ≤ (l j : ℤ) := by
    by_cases hj : j=i
    · subst j
      simp only [shorten,ite_true,hubLength,leftLength]
      omega
    · simp only [shorten,ite_eq_right hj,hubLength,leftLength]
      by_cases h0 : h j=0
      · by_cases e0 : e j=0
        · have h1 := ht j h0 e0
          omega
        · omega
      · omega
  have h1 := hl j
  omega

theorem effective_endpoint_set {m : ℕ} (l h e tau : Fin m → ℕ) (i : Fin m)
    (htau : ∀ j, tau j ≤ 1) :
    ∃ T : Finset (Fin m), ∀ j,
      shorterWidth (leftLength l h e) i j =
        shorterWidth (hubLength l h e tau) i j + if j ∈ T then 1 else 0 := by
  let w := shorterWidth (leftLength l h e) i
  let v := shorterWidth (hubLength l h e tau) i
  let T := univ.filter (fun j => v j < w j)
  refine ⟨T,?_⟩
  intro j
  have he : shorten (hubLength l h e tau) i 1 j =
      shorten (leftLength l h e) i 1 j - (tau j : ℤ) := by
    by_cases hj : j=i
    · subst j
      simp only [shorten,ite_true,hubLength]
      ring
    · simp [shorten,hubLength,hj]
  have hLE : v j ≤ w j := by
    dsimp [v,w,shorterWidth]
    rw [he]
    omega
  have hLE' : w j ≤ v j+1 := by
    dsimp [v,w,shorterWidth]
    rw [he]
    have := htau j
    omega
  have ht : j ∈ T ↔ v j < w j := by simp [T]
  rw [show shorterWidth (leftLength l h e) i j = w j from rfl,
    show shorterWidth (hubLength l h e tau) i j = v j from rfl]
  split <;> rename_i hx
  · have hh := ht.mp hx
    omega
  · have hh : ¬ v j < w j := fun h => hx (ht.mpr h)
    exact Nat.le_antisymm (Nat.le_of_not_gt hh) hLE

/-- Quantitative coefficient bound for the conditional trace inclusion rate
    (Section 3). This includes impossible hub terms, enabled or disabled
    shortened hub terms, and the rank-one remainder. -/
theorem path_marginal_rate {m r s : ℕ} (l h e tau : Fin m → ℕ) (i : Fin m)
    (hl : ∀ j, 0 < l j)
    (hRank : (2 : ℚ)*r ≤ betaSum l)
    (hhe : ∀ j, h j+e j ≤ General.Strict.selectedWidth (l j))
    (hi : h i+e i < General.Strict.selectedWidth (l i))
    (htau : ∀ j, tau j ≤ 1) (ht : ∀ j, h j=0 → e j=0 → tau j=1)
    (hs0 : 0 < s) (hs : (s : ℚ) = (r : ℚ)-forestWidth h)
    (enabled enabledPlus : Bool) (hen : enabledPlus = true → enabled = true)
    (hD : 0 < (signedForest (leftLength l h e) s +
      seriesShift (hubProduct (hubLength l h e tau) enabled) s)) :
    let D := signedForest (leftLength l h e) s + seriesShift (hubProduct (hubLength l h e tau) enabled) s
    let num := signedForest (shorten (leftLength l h e) i 2) (s-1) +
      seriesShift (hubProduct (shorten (hubLength l h e tau) i 2) enabledPlus) (s-1)
    num/D ≤ (s : ℚ)/targetBound (forestWidth l) (selectedSum l) r (forestWidth h) (forestWidth e) := by
  intro D num
  let L := leftLength l h e
  let K := hubLength l h e tau
  let w := shorterWidth L i
  let v := shorterWidth K i
  let Lp := signedForest (shorten L i 2)
  let Kp := hubProduct (shorten K i 2) enabledPlus
  let X := forestCoeff w
  let Y := forestCoeff v
  have hBudget := ordinary_budget_for_lengths l h e i hRank hhe hi hs hs0
  have hH : signedForest (shorten L i 1) = X :=
    signedForest_normalize _ (shorten_left_nonzero hhe hi)
  have hL : 0 ≤ L i := by have hh := leftLength_pivot hi; dsimp [L]; omega
  have hF := congrFun (signedForest_recurrence L i hL) s
  rw [hH] at hF
  have hX : Lp (s-1) ≤ X (s-1) := by
    have hh := signedForest_shorten_step L i 1 (s-1)
    rwa [hH] at hh
  have hn : 0 ≤ num := add_nonneg (signedForest_nonneg _ _)
    (seriesShift_nonneg (by intro k; unfold hubProduct; split; exact signedForest_nonneg _ _; exact le_rfl) _)
  have hshift (U : QSeries) : seriesShift U s = U (s-1) := by cases s <;> simp_all [seriesShift]
  change signedForest L s = X s+seriesShift Lp s at hF
  rw [hshift] at hF
  by_cases hk : seriesShift Kp (s-1) = 0
  · have hn0 : num = Lp (s-1) := by
      change Lp (s-1)+seriesShift Kp (s-1) = _
      rw [hk,add_zero]
    have hHub : 0 ≤ seriesShift (hubProduct K enabled) s :=
      seriesShift_nonneg (by intro k; unfold hubProduct; split; exact signedForest_nonneg _ _; exact le_rfl) _
    have hDD : num+X s ≤ D := by
      change num+X s ≤ signedForest L s+seriesShift (hubProduct K enabled) s
      rw [hn0,hF]
      linarith only [hHub]
    exact principal_rate hBudget hD hn (hn0.symm ▸ hX) hDD
  · have hPlus : enabledPlus = true := by
      cases e : enabledPlus
      · exfalso
        apply hk
        dsimp [Kp,hubProduct]
        rw [e]
        cases (s-1) <;> simp [seriesShift]
      · rfl
    have hEn := hen hPlus
    have hKp : Kp = signedForest (shorten K i 2) := by simp [Kp,hubProduct,hPlus]
    have hpLen (j : Fin m) : -1 ≤ shorten K i 2 j := by
      by_contra hh
      have he := signedForest_zero_of_impossible _ j (lt_of_not_ge hh)
      apply hk
      rw [hKp,he]
      cases (s-1) <;> simp [seriesShift]
    have hpiv : 0 ≤ K i := by
      have hh := hpLen i
      simp only [shorten,ite_true] at hh
      omega
    have hJ : signedForest (shorten K i 1) = Y := by
      apply signedForest_normalize
      intro j
      have hh := hpLen j
      by_cases hj : j=i <;> simp [shorten,hj] at * <;> omega
    have hDel := signedForest_recurrence K i hpiv
    rw [hJ,← hKp] at hDel
    have hHubEq : seriesShift (hubProduct K enabled) s =
        seriesShift Y s+seriesShift Kp (s-1) := by
      rw [hubProduct,ite_eq_left hEn,hDel,seriesShift_distributes]
      rw [hshift (seriesShift Kp)]
    have hDD : num+X s+seriesShift Y s ≤ D := by
      change Lp (s-1)+seriesShift Kp (s-1)+X s+seriesShift Y s ≤
        signedForest L s+seriesShift (hubProduct K enabled) s
      rw [hF,hHubEq]
      ring_nf
      exact le_rfl
    have hY : seriesShift Kp (s-1) ≤ seriesShift Y (s-1) := by
      apply seriesShift_mono
      intro k
      have hh := signedForest_shorten_step K i 1 k
      change signedForest (shorten K i 2) k ≤ signedForest (shorten K i 1) k at hh
      simpa only [hJ,← hKp] using hh
    have hN : num ≤ X (s-1)+seriesShift Y (s-1) := add_le_add hX hY
    obtain ⟨T,hT⟩ := effective_endpoint_set l h e tau i htau
    exact mixed_rate hBudget hD (fun j => effective_hub_width i j hl ht) hT hn hN hDD

#print axioms path_marginal_rate

end General.Strict.PathRates
