module

/- SPDX-License-Identifier: MIT -/
public import General.StrictMarginalAssembly
public import General.StrictSpiderPairs

@[expose] public section

namespace General.Strict.PathRates

open PairSeat Finset

theorem sumQ_congr {α : Type*} (xs : List α) {f g : α → ℚ}
    (h : ∀ j ∈ xs, f j = g j) : sumQ xs f = sumQ xs g := by
  unfold sumQ
  rw [List.map_congr_left h]

theorem sumQ_add {α : Type*} (xs : List α) (f g : α → ℚ) :
    sumQ xs (fun j => f j+g j) = sumQ xs f+sumQ xs g := by
  induction xs with
  | nil => simp [sumQ]
  | cons j xs ih =>
    simp only [sumQ,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem sumQ_nonnegative {α : Type*} (xs : List α) {f : α → ℚ}
    (h : ∀ j ∈ xs, 0 ≤ f j) : 0 ≤ sumQ xs f := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    exact add_nonneg (h j List.mem_cons_self) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem sumQ_mono {α : Type*} (xs : List α) {f g : α → ℚ}
    (h : ∀ j ∈ xs, f j ≤ g j) : sumQ xs f ≤ sumQ xs g := by
  have he := sumQ_nonnegative xs (fun j hj => sub_nonneg.mpr (h j hj))
  rw [sumQ_sub] at he
  exact sub_nonneg.mp he

theorem sumQ_single_bound {α : Type*} (xs : List α) {f : α → ℚ}
    (hn : ∀ j ∈ xs, 0 ≤ f j) {i : α} (hi : i ∈ xs) : f i ≤ sumQ xs f := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_add_of_nonneg_right (sumQ_nonnegative xs (fun k hk => hn k (List.mem_cons_of_mem _ hk)))
    · exact (ih (fun k hk => hn k (List.mem_cons_of_mem _ hk)) hi).trans
        (le_add_of_nonneg_left (hn j List.mem_cons_self))

theorem sumQ_const_zero {α : Type*} (xs : List α) : sumQ xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons j xs ih => change 0+sumQ xs (fun _ => 0) = 0; simp [ih]

def selectedSum {m : ℕ} (l : Fin m → ℕ) : ℚ := forestWidth (fun i => General.Strict.selectedWidth (l i))
def pairedSum {m : ℕ} (l : Fin m → ℕ) : ℚ := forestWidth (fun i => l i/2)
def betaSum {m : ℕ} (l : Fin m → ℕ) : ℚ := forestWidth (fun i => beta (l i))

def leftLength {m : ℕ} (l h e : Fin m → ℕ) (j : Fin m) : ℤ := (l j : ℤ)-2*(h j : ℤ)-(e j : ℤ)

def shorterWidth {m : ℕ} (L : Fin m → ℤ) (i : Fin m) (j : Fin m) : ℕ :=
  (shorten L i 1 j).toNat

theorem selected_paired_sum {m : ℕ} (l : Fin m → ℕ) :
    selectedSum l+pairedSum l=forestWidth l := by
  unfold selectedSum pairedSum forestWidth
  rw [← sumQ_add]
  apply sumQ_congr
  intro j _
  exact_mod_cast (show General.Strict.selectedWidth (l j)+(l j)/2=l j by
    unfold General.Strict.selectedWidth
    omega)

theorem paired_beta_delta {m : ℕ} (l : Fin m → ℕ) : betaSum l+forestDelta l=pairedSum l := by
  unfold betaSum forestDelta pairedSum forestWidth
  rw [← sumQ_add]
  apply sumQ_congr
  intro j _
  exact_mod_cast (show beta (l j)+delta (l j)=l j/2 by
    have hb : beta (l j) ≤ l j/2 := by unfold beta; omega
    unfold delta
    omega)

theorem gainSum_identity {m : ℕ} (l : Fin m → ℕ) :
    forestGain l = (3*forestWidth l-6*betaSum l)/5 := by
  unfold forestGain betaSum forestWidth
  have he (j : Fin m) : gain (l j) = (3/5 : ℚ)*(l j)-(6/5 : ℚ)*(beta (l j)) := by
    unfold gain
    ring
  simp_rw [he,sumQ_sub,sumQ_mul]
  ring

theorem leftLength_floor {m : ℕ} {l h e : Fin m → ℕ}
    (hhe : ∀ j, h j+e j ≤ General.Strict.selectedWidth (l j)) (j : Fin m) :
    -1 ≤ leftLength l h e j := by
  have hj := hhe j
  unfold General.Strict.selectedWidth at hj
  unfold leftLength
  omega

theorem leftLength_pivot {m : ℕ} {l h e : Fin m → ℕ} {i : Fin m}
    (hi : h i+e i < General.Strict.selectedWidth (l i)) :
    1 ≤ leftLength l h e i := by
  unfold General.Strict.selectedWidth at hi
  unfold leftLength
  omega

theorem shorten_left_nonzero {m : ℕ} {l h e : Fin m → ℕ} {i : Fin m}
    (hhe : ∀ j, h j+e j ≤ General.Strict.selectedWidth (l j))
    (hi : h i+e i < General.Strict.selectedWidth (l i)) (j : Fin m) :
    -1 ≤ shorten (leftLength l h e) i 1 j := by
  by_cases hj : j=i
  · subst j
    have hp := leftLength_pivot hi
    simp only [shorten,ite_true]
    omega
  · simpa [shorten,hj] using leftLength_floor hhe j

theorem ordinary_budget_for_lengths {m r s : ℕ} (l h e : Fin m → ℕ) (i : Fin m)
    (hRank : (2 : ℚ)*r ≤ betaSum l)
    (hhe : ∀ j, h j+e j ≤ General.Strict.selectedWidth (l j))
    (hi : h i+e i < General.Strict.selectedWidth (l i))
    (hs : (s : ℚ) = (r : ℚ)-forestWidth h) (hs0 : 0 < s) :
    RateBudget (shorterWidth (leftLength l h e) i) l s
      (forestWidth l) (selectedSum l) (r : ℚ) (forestWidth h) (forestWidth e) := by
  let w := shorterWidth (leftLength l h e) i
  have hEq (j : Fin m) :
      ((shorten (leftLength l h e) i 1 j : ℤ) : ℚ) =
      (l j : ℚ)-2*h j-e j-(if j=i then 1 else 0) := by
    by_cases hji : j=i <;> simp [shorten,leftLength,hji]
  have hW : forestWidth l-2*forestWidth h-forestWidth e-1 ≤ forestWidth w := by
    have he (j : Fin m) : (l j : ℚ)-2*h j-e j-(if j=i then 1 else 0) ≤ w j := by
      rw [← hEq j]
      dsimp [w,shorterWidth]
      let x := shorten (leftLength l h e) i 1 j
      have hh : x ≤ (x.toNat : ℤ) := by
        by_cases h0 : 0 ≤ x
        · rw [Int.toNat_of_nonneg h0]
        · exact le_trans (by omega : x ≤ 0) (by omega)
      exact_mod_cast hh
    have hx := sumQ_mono (indices m) (fun j _ => he j)
    have hOne : sumQ (indices m) (fun j => if j=i then 1 else 0) = 1 := by
      have he (xs : List (Fin m)) (hx : xs.Nodup) :
          sumQ xs (fun j => if j=i then 1 else 0) = if i ∈ xs then 1 else 0 := by
        induction xs with
        | nil => simp [sumQ]
        | cons j xs ih =>
          obtain ⟨hjn,hx⟩ := List.nodup_cons.mp hx
          change (if j=i then (1:ℚ) else 0)+sumQ xs (fun j => if j=i then 1 else 0) = _
          rw [ih hx]
          by_cases hji : j=i
          · subst j; simp [hjn]
          · simp [List.mem_cons,hji,Ne.symm hji]
      rw [he _ (nodup_indices _),ite_eq_left (mem_indices i)]
    rw [sumQ_sub,sumQ_sub,sumQ_sub,sumQ_mul,hOne] at hx
    exact hx
  have hA1 : 1 ≤ selectedSum l-forestWidth h-forestWidth e := by
    have hp (j : Fin m) : (h j : ℚ)+e j ≤ General.Strict.selectedWidth (l j) := by exact_mod_cast hhe j
    have h1 : (h i : ℚ)+e i+1 ≤ General.Strict.selectedWidth (l i) := by
      exact_mod_cast (show h i+e i+1 ≤ General.Strict.selectedWidth (l i) by omega)
    have hh := sumQ_single_bound (indices m) (fun j _ => sub_nonneg.mpr (hp j)) (mem_indices i)
    rw [sumQ_sub,sumQ_add] at hh
    unfold selectedSum forestWidth
    linarith only [hh,h1]
  have hb := selected_paired_sum l
  have hd := paired_beta_delta l
  have hh : 0 ≤ forestWidth h := sumQ_nonnegative _ (fun _ _ => Nat.cast_nonneg _)
  have hr : (0 : ℚ) ≤ r := Nat.cast_nonneg _
  have hwidth : ∀ j, w j ≤ l j := by
    intro j
    dsimp [w,shorterWidth]
    have he : shorten (leftLength l h e) i 1 j ≤ (l j : ℤ) := by
      by_cases hj : j=i <;> simp [shorten,leftLength,hj] <;> omega
    omega
  have heB2 (hB : bound3 (selectedSum l) r (forestWidth h) (forestWidth e) ≤
      bound2 (forestWidth l) r (forestWidth h) (forestWidth e)) :
      (12 : ℚ)*s/5 ≤ forestWidth w := by
    unfold bound2 bound3 at hB
    linarith only [hB,hb,hW,hA1,hs,hh]
  refine ⟨hs0,hh,hs,hwidth,hW,?_,?_,heB2,?_,?_⟩
  · change _ ≤ forestWidth w
    linarith only [hb,hd,hW,hRank]
  · change _ ≤ forestWidth w
    linarith only [hb,hd,hW,hA1,hRank,hs,hh]
  · rw [gainSum_identity]
    linarith only [hRank]
  · unfold targetBound bound3
    have hp : 0 < selectedSum l+2*(r : ℚ)/5-forestWidth h-forestWidth e := by linarith only [hA1,hr]
    exact hp.trans_le ((le_max_right _ _).trans (le_max_right _ _))

#print axioms ordinary_budget_for_lengths

end General.Strict.PathRates
