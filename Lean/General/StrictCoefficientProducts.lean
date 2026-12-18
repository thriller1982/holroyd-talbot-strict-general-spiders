module

/- SPDX-License-Identifier: MIT -/
public import General.StrictPathCoefficients

@[expose] public section

namespace General.Strict.PathRates

open Finset
open scoped BigOperators

abbrev QSeries := ℕ → ℚ

def convolution (a b : QSeries) (k : ℕ) : ℚ :=
  ∑ i ∈ range (k+1), a i * b (k-i)

def deriv (a : QSeries) (k : ℕ) : ℚ :=
  ((k : ℚ)+1)*a (k+1)

def enrichedDeriv (a : QSeries) (k : ℕ) : ℚ :=
  deriv a k+(k : ℚ)*a k

def coeffOne : QSeries := fun k => if k = 0 then 1 else 0

def product : List QSeries → QSeries
  | [] => coeffOne
  | a::as => convolution a (product as)

theorem convolution_nonneg {a b : QSeries} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (k : ℕ) :
    0 ≤ convolution a b k := Finset.sum_nonneg (fun _ _ => mul_nonneg (ha _) (hb _))

theorem deriv_convolution (a b : QSeries) (k : ℕ) :
    deriv (convolution a b) k = convolution (deriv a) b k + convolution a (deriv b) k := by
  let P := fun i : ℕ => (i : ℚ)*a i*b (k+1-i)
  let Q := fun i : ℕ => ((k+1-i : ℕ) : ℚ)*a i*b (k+1-i)
  have hsplit (i : ℕ) (hi : i ∈ range (k+2)) :
      ((k : ℚ)+1)*(a i*b (k+1-i)) = P i+Q i := by
    have hi' : i ≤ k+1 := by have := Finset.mem_range.mp hi; omega
    dsimp [P,Q]
    rw [Nat.cast_sub hi',Nat.cast_add,Nat.cast_one]
    ring
  have hP : (∑ i ∈ range (k+2), P i) = convolution (deriv a) b k := by
    rw [Finset.sum_range_succ']
    have hz : P 0 = 0 := by simp [P]
    rw [hz,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [P,deriv]
    rw [show k+1-(i+1) = k-i by omega,Nat.cast_add,Nat.cast_one]
  have hQ : (∑ i ∈ range (k+2), Q i) = convolution a (deriv b) k := by
    rw [Finset.sum_range_succ]
    have hz : Q (k+1) = 0 := by simp [Q]
    rw [hz,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
    dsimp [Q,deriv]
    rw [show k+1-i = k-i+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  unfold deriv convolution
  rw [Finset.mul_sum]
  change (∑ i ∈ range (k+2), ((k : ℚ)+1)*(a i*b (k+1-i))) = _
  calc
    _ = ∑ i ∈ range (k+2), (P i+Q i) := Finset.sum_congr rfl hsplit
    _ = _ := by rw [Finset.sum_add_distrib,hP,hQ]; rfl

theorem enrichedDeriv_convolution (a b : QSeries) (k : ℕ) :
    enrichedDeriv (convolution a b) k =
      convolution (enrichedDeriv a) b k + convolution a (enrichedDeriv b) k := by
  unfold enrichedDeriv
  rw [deriv_convolution]
  unfold convolution
  simp only [add_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have he : (∑ i ∈ range (k+1), (k : ℚ)*(a i*b (k-i))) =
      (∑ i ∈ range (k+1), (i : ℚ)*a i*b (k-i)) +
      ∑ i ∈ range (k+1), a i*((((k-i : ℕ) : ℚ))*b (k-i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
    rw [Nat.cast_sub hi']
    ring
  rw [he]
  ring

def RateBound (F : QSeries → QSeries) (a : QSeries) (A B : ℚ) : Prop :=
  ∀ k : ℕ, (A-B*(k : ℚ))*a k ≤ F a k

theorem convolution_rate {F : QSeries → QSeries} {a b : QSeries} {A C B : ℚ}
    (hD : ∀ x y k, F (convolution x y) k = convolution (F x) y k + convolution x (F y) k)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hra : RateBound F a A B) (hrb : RateBound F b C B) :
    RateBound F (convolution a b) (A+C) B := by
  intro k
  rw [hD]
  unfold convolution
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
  have h1 := mul_le_mul_of_nonneg_right (hra i) (hb (k-i))
  have h2 := mul_le_mul_of_nonneg_left (hrb (k-i)) (ha i)
  have he : (A+C-B*(k : ℚ))*(a i*b (k-i)) =
      ((A-B*(i : ℚ))*a i)*b (k-i)+a i*((C-B*((k-i : ℕ) : ℚ))*b (k-i)) := by
    rw [Nat.cast_sub hi']
    ring
  rw [he]
  exact add_le_add h1 h2

theorem product_nonneg (xs : List ℕ) (k : ℕ) :
    0 ≤ product (xs.map (fun L i => (pathCoeff L i : ℚ))) k := by
  induction xs generalizing k with
  | nil => by_cases h : k=0 <;> simp [product,coeffOne,h]
  | cons L Ls ih => exact convolution_nonneg (fun _ => Nat.cast_nonneg _) ih k

theorem enriched_path_rate (L : ℕ) {A B : ℚ}
    (h : ∀ k, 2*k ≤ L+1 → A-B*(k : ℚ) ≤ (L : ℚ)-2*k+extra L k) :
    RateBound enrichedDeriv (fun k => (pathCoeff L k : ℚ)) A B := by
  intro k
  by_cases hk : 2*k ≤ L+1
  · rw [enrichedDeriv,deriv,pathCoeff_derivative_with_next L k hk,mul_comm (pathCoeff L k : ℚ)]
    exact mul_le_mul_of_nonneg_right (h k hk) (Nat.cast_nonneg _)
  · have he : pathCoeff L k = 0 := Nat.eq_zero_of_not_pos (fun h' => hk ((pathCoeff_pos_iff L k).mp h'))
    have he' : pathCoeff L (k+1) = 0 := Nat.eq_zero_of_not_pos
      (fun h' => hk (by have := (pathCoeff_pos_iff L (k+1)).mp h'; omega))
    simp [enrichedDeriv,deriv,he,he']

theorem ordinary_rates (l L : ℕ) (hL : L ≤ l) :
    RateBound enrichedDeriv (fun k => (pathCoeff L k : ℚ)) ((L : ℚ)-gain l) 1 ∧
    RateBound enrichedDeriv (fun k => (pathCoeff L k : ℚ)) ((L : ℚ)-delta l) (8/5) ∧
    RateBound enrichedDeriv (fun k => (pathCoeff L k : ℚ)) (L : ℚ) 2 := by
  refine ⟨enriched_path_rate L ?_,enriched_path_rate L ?_,enriched_path_rate L ?_⟩
  · intro k hk
    linarith only [ordinary_gain_bound hL hk]
  · intro k hk
    linarith only [(extra_delta_bounds hL hk).1]
  · intro k hk
    have hk₀ : (0 : ℚ) ≤ k := Nat.cast_nonneg _
    have hk' : (k : ℚ) < (L : ℚ)+1 := by exact_mod_cast (show k < L+1 by omega)
    have he : 0 ≤ extra L k := div_nonneg (mul_nonneg hk₀ (by linarith)) (by linarith)
    linarith only [he]

theorem short_rates (l L : ℕ) (hL : L+1 ≤ l) :
    RateBound enrichedDeriv (fun k => (pathCoeff L k : ℚ)) ((L : ℚ)-gain l) (19/20) ∧
    RateBound enrichedDeriv (fun k => (pathCoeff L k : ℚ)) ((L : ℚ)-delta l) (3/2) := by
  refine ⟨enriched_path_rate L ?_,enriched_path_rate L ?_⟩
  · intro k hk
    linarith only [short_gain_bound hL hk]
  · intro k hk
    linarith only [(extra_delta_bounds (by omega : L ≤ l) hk).2 hL]

#print axioms enrichedDeriv_convolution
#print axioms convolution_rate
#print axioms short_rates


theorem qseries_product_nonneg (xs : List QSeries) (h : ∀ f ∈ xs, ∀ k, 0 ≤ f k) (k : ℕ) :
    0 ≤ product xs k := by
  induction xs generalizing k with
  | nil => by_cases h : k=0 <;> simp [product,coeffOne,h]
  | cons a as ih =>
    exact convolution_nonneg (h a (List.mem_cons_self ..))
      (ih (fun f hf => h f (List.mem_cons_of_mem _ hf))) k

theorem product_rate {ι : Type*} (F : QSeries → QSeries) (v : ι → QSeries)
    (a : ι → ℚ) (B : ℚ) (xs : List ι)
    (hD : ∀ x y k, F (convolution x y) k = convolution (F x) y k + convolution x (F y) k)
    (hUnit : RateBound F coeffOne 0 B)
    (hNon : ∀ i ∈ xs, ∀ k, 0 ≤ v i k) (hRate : ∀ i ∈ xs, RateBound F (v i) (a i) B) :
    RateBound F (product (xs.map v)) (xs.map a).sum B := by
  induction xs with
  | nil => exact hUnit
  | cons i is ih =>
    change RateBound F (convolution (v i) (product (is.map v))) (a i+(is.map a).sum) B
    have hNon' (j : ι) (hj : j ∈ is) := hNon j (List.mem_cons_of_mem _ hj)
    exact convolution_rate hD (hNon i (List.mem_cons_self ..))
      (qseries_product_nonneg _ (fun f hf => by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
        exact hNon' j hj)) (hRate i (List.mem_cons_self ..))
      (ih hNon' (fun j hj => hRate j (List.mem_cons_of_mem _ hj)))

theorem coeffOne_enriched_rate (B : ℚ) : RateBound enrichedDeriv coeffOne 0 B := by
  intro k
  by_cases hk : k=0
  · subst k
    simp [coeffOne,enrichedDeriv,deriv]
  · simp [coeffOne,enrichedDeriv,deriv,hk]

theorem coeffOne_deriv_rate (B : ℚ) : RateBound deriv coeffOne 0 B := by
  intro k
  by_cases hk : k=0
  · subst k
    simp [coeffOne,deriv]
  · simp [coeffOne,deriv,hk]

def pathProduct (xs : List (ℕ × ℕ)) : QSeries :=
  product (xs.map (fun p k => (pathCoeff p.2 k : ℚ)))

theorem ordinary_product_rates (xs : List (ℕ × ℕ)) (h : ∀ p ∈ xs, p.2 ≤ p.1) :
    RateBound enrichedDeriv (pathProduct xs) (xs.map (fun p => (p.2 : ℚ)-gain p.1)).sum 1 ∧
    RateBound enrichedDeriv (pathProduct xs) (xs.map (fun p => (p.2 : ℚ)-delta p.1)).sum (8/5) ∧
    RateBound enrichedDeriv (pathProduct xs) (xs.map (fun p => (p.2 : ℚ))).sum 2 := by
  refine ⟨product_rate _ _ _ _ xs enrichedDeriv_convolution (coeffOne_enriched_rate _)
    (fun _ _ _ => Nat.cast_nonneg _) (fun p hp => (ordinary_rates p.1 p.2 (h p hp)).1),
    product_rate _ _ _ _ xs enrichedDeriv_convolution (coeffOne_enriched_rate _)
    (fun _ _ _ => Nat.cast_nonneg _) (fun p hp => (ordinary_rates p.1 p.2 (h p hp)).2.1),
    product_rate _ _ _ _ xs enrichedDeriv_convolution (coeffOne_enriched_rate _)
    (fun _ _ _ => Nat.cast_nonneg _) (fun p hp => (ordinary_rates p.1 p.2 (h p hp)).2.2)⟩

theorem short_product_rates (xs : List (ℕ × ℕ)) (h : ∀ p ∈ xs, p.2+1 ≤ p.1) :
    RateBound enrichedDeriv (pathProduct xs) (xs.map (fun p => (p.2 : ℚ)-gain p.1)).sum (19/20) ∧
    RateBound enrichedDeriv (pathProduct xs) (xs.map (fun p => (p.2 : ℚ)-delta p.1)).sum (3/2) := by
  refine ⟨product_rate _ _ _ _ xs enrichedDeriv_convolution (coeffOne_enriched_rate _)
    (fun _ _ _ => Nat.cast_nonneg _) (fun p hp => (short_rates p.1 p.2 (h p hp)).1),
    product_rate _ _ _ _ xs enrichedDeriv_convolution (coeffOne_enriched_rate _)
    (fun _ _ _ => Nat.cast_nonneg _) (fun p hp => (short_rates p.1 p.2 (h p hp)).2)⟩

theorem derivative_path_rate (L : ℕ) {A B : ℚ}
    (h : ∀ k, 2*k ≤ L+1 → A-B*(k : ℚ) ≤ derivativeRatio L k) :
    RateBound deriv (fun k => (pathCoeff L k : ℚ)) A B := by
  intro k
  by_cases hk : 2*k ≤ L+1
  · rw [deriv,pathCoeff_derivative L k hk,mul_comm (pathCoeff L k : ℚ)]
    exact mul_le_mul_of_nonneg_right (h k hk) (Nat.cast_nonneg _)
  · have he : pathCoeff L k = 0 := Nat.eq_zero_of_not_pos (fun h' => hk ((pathCoeff_pos_iff L k).mp h'))
    have he' : pathCoeff L (k+1) = 0 := Nat.eq_zero_of_not_pos
      (fun h' => hk (by have := (pathCoeff_pos_iff L (k+1)).mp h'; omega))
    simp [deriv,he,he']

theorem derivative_product_delta (xs : List (ℕ × ℕ)) (h : ∀ p ∈ xs, p.2 ≤ p.1) :
    RateBound deriv (pathProduct xs) (xs.map (fun p => ((p.2 : ℚ)-delta p.1)/2)).sum 1 := by
  apply product_rate _ _ _ _ xs deriv_convolution (coeffOne_deriv_rate _) (fun _ _ _ => Nat.cast_nonneg _)
  intro p hp
  apply derivative_path_rate
  intro k hk
  linarith only [derivative_delta_lower (h p hp) hk]

theorem derivative_ratio_tangent {L k : ℕ} (hk : 2*k ≤ L+1) {t : ℚ} (ht : 0 ≤ t) :
    2*t*((L : ℚ)-2*k)-t^2*L ≤ derivativeRatio L k := by
  by_cases hL : L = 0
  · have hk0 : k=0 := by omega
    simp [hL,hk0,derivativeRatio]
  have hL' : 0 < L := Nat.pos_of_ne_zero hL
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL'
  apply le_trans _ (derivative_quadratic_lower hL' hk)
  apply (le_div_iff₀ hLq).mpr
  let z := max ((L : ℚ)-2*k) 0
  have hz : (L : ℚ)-2*k ≤ z := le_max_left _ _
  have hsq := sq_nonneg (z-t*(L : ℚ))
  have hprod := mul_nonneg (sub_nonneg.mpr hz) (mul_nonneg ht hLq.le)
  change (2*t*((L : ℚ)-2*k)-t^2*L)*(L : ℚ) ≤ z^2
  nlinarith only [hsq,hprod]

theorem derivative_product_tangent (xs : List (ℕ × ℕ)) {t : ℚ} (ht : 0 ≤ t) :
    RateBound deriv (pathProduct xs) (xs.map (fun p => (2*t-t^2)*p.2)).sum (4*t) := by
  apply product_rate _ _ _ _ xs deriv_convolution (coeffOne_deriv_rate _) (fun _ _ _ => Nat.cast_nonneg _)
  intro p _
  apply derivative_path_rate
  intro k hk
  linarith only [derivative_ratio_tangent hk ht,
    show (2*t-t^2)*p.2-4*t*k = 2*t*((p.2 : ℚ)-2*k)-t^2*p.2 by ring]

#print axioms ordinary_product_rates
#print axioms short_product_rates
#print axioms derivative_product_delta
#print axioms derivative_product_tangent

end General.Strict.PathRates
