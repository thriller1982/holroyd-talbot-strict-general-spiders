module

/- SPDX-License-Identifier: MIT -/
public import General.StrictForestRateAssembly
public import General.StrictConditionalPolynomials

@[expose] public section

namespace General.Strict.PathRates

open Finset PairSeat
open scoped BigOperators

def seriesShift (a : QSeries) : QSeries
  | 0 => 0
  | k+1 => a k

def seriesAdd (a b : QSeries) : QSeries := fun k => a k+b k

theorem convolution_add_left (a b c : QSeries) :
    convolution (seriesAdd a b) c = seriesAdd (convolution a c) (convolution b c) := by
  funext k
  simp [convolution,seriesAdd,add_mul,Finset.sum_add_distrib]

theorem convolution_add_right (a b c : QSeries) :
    convolution a (seriesAdd b c) = seriesAdd (convolution a b) (convolution a c) := by
  funext k
  simp [convolution,seriesAdd,mul_add,Finset.sum_add_distrib]

theorem convolution_shift_left (a b : QSeries) :
    convolution (seriesShift a) b = seriesShift (convolution a b) := by
  funext k
  cases k with
  | zero => simp [convolution,seriesShift]
  | succ k =>
    rw [convolution,Finset.sum_range_succ']
    simp only [seriesShift,zero_mul,add_zero]
    unfold convolution
    apply Finset.sum_congr rfl
    intro i _
    rw [show k+1-(i+1)=k-i by omega]

theorem convolution_shift_right (a b : QSeries) :
    convolution a (seriesShift b) = seriesShift (convolution a b) := by
  funext k
  cases k with
  | zero => simp [convolution,seriesShift]
  | succ k =>
    rw [convolution,Finset.sum_range_succ]
    simp only [Nat.sub_self,seriesShift,mul_zero,add_zero]
    unfold convolution
    apply Finset.sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show k+1-i = (k-i)+1 by omega]

theorem convolution_left_zero (a : QSeries) : convolution (fun _ => 0) a = fun _ => 0 := by
  funext k
  simp [convolution]

theorem convolution_right_zero (a : QSeries) : convolution a (fun _ => 0) = fun _ => 0 := by
  funext k
  simp [convolution]

theorem convolution_mono {a b c d : QSeries} (ha : ∀ k, 0 ≤ a k) (hc : ∀ k, 0 ≤ c k)
    (hab : ∀ k, a k ≤ b k) (hcd : ∀ k, c k ≤ d k) (q : ℕ) :
    convolution a c q ≤ convolution b d q := by
  apply sum_le_sum
  intro j _
  exact mul_le_mul (hab j) (hcd _) (hc _) ((ha _).trans (hab _))

def atIndex {ι : Type*} [DecidableEq ι] (f : ι → QSeries) (i : ι) (a : QSeries) (j : ι) : QSeries :=
  if j=i then a else f j

theorem product_atIndex_add {ι : Type*} [DecidableEq ι] (xs : List ι)
    (hN : xs.Nodup) (f : ι → QSeries) {i : ι} (hi : i ∈ xs) (a b : QSeries) :
    product (xs.map (atIndex f i (seriesAdd a b))) =
      seriesAdd (product (xs.map (atIndex f i a))) (product (xs.map (atIndex f i b))) := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨hn,hns⟩ := List.nodup_cons.mp hN
    by_cases h : j=i
    · subst j
      have he (c : QSeries) : xs.map (atIndex f i c) = xs.map f := by
        apply List.map_congr_left
        intro j hj
        rw [atIndex,ite_eq_right (show j ≠ i from fun hef => hn (hef ▸ hj))]
      simp only [List.map_cons,product,atIndex,ite_true]
      simp only [he]
      exact convolution_add_left _ _ _
    · have hmem : i ∈ xs := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      simp only [List.map_cons,product,show atIndex f i (seriesAdd a b) j = f j from ite_eq_right h,
        show atIndex f i a j = f j from ite_eq_right h,show atIndex f i b j = f j from ite_eq_right h]
      rw [ih hns hmem,convolution_add_right]

theorem product_atIndex_shift {ι : Type*} [DecidableEq ι] (xs : List ι)
    (hN : xs.Nodup) (f : ι → QSeries) {i : ι} (hi : i ∈ xs) (a : QSeries) :
    product (xs.map (atIndex f i (seriesShift a))) =
      seriesShift (product (xs.map (atIndex f i a))) := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨hn,hns⟩ := List.nodup_cons.mp hN
    by_cases h : j=i
    · subst j
      have he (c : QSeries) : xs.map (atIndex f i c) = xs.map f := by
        apply List.map_congr_left
        intro j hj
        rw [atIndex,ite_eq_right (show j ≠ i from fun hef => hn (hef ▸ hj))]
      simp only [List.map_cons,product,atIndex,ite_true]
      simp only [he]
      exact convolution_shift_left _ _
    · have hmem : i ∈ xs := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      simp only [List.map_cons,product,show atIndex f i (seriesShift a) j = f j from ite_eq_right h,
        show atIndex f i a j = f j from ite_eq_right h]
      rw [ih hns hmem,convolution_shift_right]

theorem product_monotone {ι : Type*} (xs : List ι) {f g : ι → QSeries}
    (hf : ∀ j ∈ xs, ∀ k, 0 ≤ f j k) (hfg : ∀ j ∈ xs, ∀ k, f j k ≤ g j k) :
    ∀ q, product (xs.map f) q ≤ product (xs.map g) q := by
  induction xs with
  | nil => intro q; rfl
  | cons j rest ih =>
    have hrest (a : ι) (ha : a ∈ rest) := hf a (List.mem_cons_of_mem _ ha)
    have hrest' (a : ι) (ha : a ∈ rest) := hfg a (List.mem_cons_of_mem _ ha)
    intro q
    apply convolution_mono (hf j List.mem_cons_self) ?_ (hfg j List.mem_cons_self) (ih hrest hrest') q
    intro k
    apply qseries_product_nonneg
    intro a ha u
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact hrest i hi u

def signedSeries (L : ℤ) : QSeries := fun q => signedPathCoeff L q

theorem signedSeries_recurrence {L : ℤ} (hL : 0 ≤ L) :
    signedSeries L = seriesAdd (signedSeries (L-1)) (seriesShift (signedSeries (L-2))) := by
  funext q
  have h := congrArg (fun z : ℕ => (z : ℚ)) (signedPathCoeff_recurrence hL q)
  cases q <;> simpa [signedSeries,seriesAdd,seriesShift,shiftN,Nat.cast_add] using h

def signedForest {m : ℕ} (L : Fin m → ℤ) : QSeries :=
  product ((indices m).map (fun j => signedSeries (L j)))

def shorten {m : ℕ} (L : Fin m → ℤ) (i : Fin m) (d : ℤ) (j : Fin m) : ℤ :=
  if j=i then L j-d else L j

theorem signedForest_recurrence {m : ℕ} (L : Fin m → ℤ) (i : Fin m) (h : 0 ≤ L i) :
    signedForest L = seriesAdd (signedForest (shorten L i 1)) (seriesShift (signedForest (shorten L i 2))) := by
  let f := fun j => signedSeries (L j)
  have he (d : ℤ) : (fun j => signedSeries (shorten L i d j)) = atIndex f i (signedSeries (L i-d)) := by
    funext j
    by_cases hji : j=i
    · subst j; simp [shorten,atIndex]
    · simp [shorten,atIndex,f,hji]
  have hf : f = atIndex f i (signedSeries (L i)) := by funext j; by_cases hj : j=i <;> simp [f,atIndex,hj]
  unfold signedForest
  rw [show (fun j => signedSeries (L j)) = atIndex f i (signedSeries (L i)) from hf,
    signedSeries_recurrence h,he,he,product_atIndex_add _ (nodup_indices _) _ (mem_indices _),
    product_atIndex_shift _ (nodup_indices _) _ (mem_indices _)]

theorem signedForest_normalize {m : ℕ} (L : Fin m → ℤ) (h : ∀ i, -1 ≤ L i) :
    signedForest L = forestCoeff (fun i => (L i).toNat) := by
  funext q
  rw [show forestCoeff (fun i => (L i).toNat) q = (General.GraphCounts.forestCard (fun i => (L i).toNat) q : ℚ) from rfl,
    forestCard_eq_pathProduct _ (fun _ => 0)]
  unfold signedForest pathProduct
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro j _
  funext k
  simp [signedSeries,signedPathCoeff,not_lt_of_ge (h j)]

#print axioms signedForest_recurrence
#print axioms signedForest_normalize


theorem signedSeries_step_le (L : ℤ) (k : ℕ) :
    signedSeries (L-1) k ≤ signedSeries L k := by
  by_cases h : 0 ≤ L
  · have hh := congrFun (signedSeries_recurrence h) k
    rw [hh]
    unfold seriesAdd
    apply le_add_of_nonneg_right
    cases k <;> simp [seriesShift,signedSeries]
  · have he : L-1 < -1 := by omega
    simp only [signedSeries,signedPathCoeff,ite_eq_left he,Nat.cast_zero,Nat.cast_nonneg]

theorem signedForest_nonneg {m : ℕ} (L : Fin m → ℤ) (k : ℕ) :
    0 ≤ signedForest L k := by
  apply qseries_product_nonneg
  intro f hf q
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
  exact Nat.cast_nonneg _

theorem signedForest_shorten_step {m : ℕ} (L : Fin m → ℤ) (i : Fin m) (d : ℤ) (k : ℕ) :
    signedForest (shorten L i (d+1)) k ≤ signedForest (shorten L i d) k := by
  apply product_monotone _ (fun _ _ _ => Nat.cast_nonneg _) _ k
  intro j _ q
  by_cases he : j=i
  · subst j
    simp only [shorten,ite_true]
    rw [show L i-(d+1)=L i-d-1 by ring]
    exact signedSeries_step_le _ _
  · simp [shorten,he,signedSeries]

theorem signedForest_zero_of_impossible {m : ℕ} (L : Fin m → ℤ) (i : Fin m) (h : L i < -1) :
    signedForest L = fun _ => 0 := by
  have he : signedSeries (L i) = fun _ => 0 := by
    funext q
    simp [signedSeries,signedPathCoeff,h]
  unfold signedForest
  have hh := mem_indices i
  generalize indices m = xs at hh ⊢
  induction xs with
  | nil => simp at hh
  | cons j xs ih =>
    rcases List.mem_cons.mp hh with rfl | hj
    · simp [product,he,convolution_left_zero]
    · simp [product,ih hj,convolution_right_zero]

theorem signedForest_width_zero_coeff {m : ℕ} (L : Fin m → ℤ) (h : ∀ i, -1 ≤ L i) :
    signedForest L 0 = 1 := by
  unfold signedForest
  generalize indices m = xs
  induction xs with
  | nil => simp [product,coeffOne]
  | cons j xs ih =>
    have h1 : signedSeries (L j) 0 = 1 := by simp [signedSeries,signedPathCoeff,not_lt_of_ge (h j)]
    simp [product,convolution,ih,h1]

#print axioms signedForest_shorten_step
#print axioms signedForest_zero_of_impossible

end General.Strict.PathRates
