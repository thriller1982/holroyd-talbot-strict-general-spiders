module

/- SPDX-License-Identifier: MIT -/
public import General.StrictRankProductBridge

@[expose] public section

namespace General.Strict.PathRates

open scoped BigOperators

noncomputable def delaySeries (n : ℕ) (f : QSeries) (q : ℕ) : ℚ :=
  if n ≤ q then f (q-n) else 0

@[simp] theorem delaySeries_zero (f : QSeries) : delaySeries 0 f = f := by
  funext q
  simp [delaySeries]

theorem delaySeries_succ (n : ℕ) (f : QSeries) :
    delaySeries (n+1) f = seriesShift (delaySeries n f) := by
  funext q
  cases q with
  | zero => simp [delaySeries,seriesShift]
  | succ q =>
    simp [delaySeries,seriesShift,Nat.succ_sub_succ_eq_sub]

theorem delaySeries_add (n : ℕ) (f g : QSeries) :
    delaySeries n (seriesAdd f g) = seriesAdd (delaySeries n f) (delaySeries n g) := by
  funext q
  unfold delaySeries seriesAdd
  by_cases h : n ≤ q <;> simp [h]

noncomputable def optionalTraceSeries {α : Type*} (T : Finset α) (v : ℤ) (q : ℕ) : ℚ :=
  ∑ R ∈ T.powerset, delaySeries R.card (signedSeries (v - R.card)) q

/-- Summing the actual subsets of optional positions, not just a
    formal recurrence, increases the path index by the number optional. -/
theorem optionalTraceSeries_eq {α : Type*} (T : Finset α) (v : ℤ)
    (h : -2 ≤ v - (T.card : ℤ)) :
    optionalTraceSeries T v = signedSeries (v + T.card) := by
  classical
  induction T using Finset.induction_on generalizing v with
  | empty => funext q; simp [optionalTraceSeries]
  | @insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h ⊢
    have h₀ : -2 ≤ v - (T.card : ℤ) := by omega
    have h₁ : -2 ≤ v - 1 - (T.card : ℤ) := by omega
    have h₂ : 0 ≤ v + ((T.card+1 : ℕ) : ℤ) := by omega
    have hd : Disjoint T.powerset (T.powerset.image (insert a)) := by
      apply Finset.disjoint_left.mpr
      intro R hR hI
      obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hI
      exact ha (Finset.mem_powerset.mp hR (Finset.mem_insert_self _ _))
    have hj : Set.InjOn (insert a) (T.powerset : Set (Finset α)) := by
      intro U hU R hR he
      have hUa := Finset.notMem_of_mem_powerset_of_notMem (Finset.mem_coe.mp hU) ha
      have hRa := Finset.notMem_of_mem_powerset_of_notMem (Finset.mem_coe.mp hR) ha
      have hh := congrArg (Finset.erase · a) he
      simpa only [Finset.erase_insert hUa,Finset.erase_insert hRa] using hh
    have hh : optionalTraceSeries (insert a T) v =
        seriesAdd (optionalTraceSeries T v) (seriesShift (optionalTraceSeries T (v-1))) := by
      funext q
      unfold optionalTraceSeries
      rw [Finset.powerset_insert,Finset.sum_union hd,Finset.sum_image hj]
      unfold seriesAdd
      rw [add_right_inj]
      cases q with
      | zero =>
        apply Finset.sum_eq_zero
        intro R hR
        rw [Finset.card_insert_of_notMem (Finset.notMem_of_mem_powerset_of_notMem hR ha)]
        simp [delaySeries]
      | succ q =>
        apply Finset.sum_congr rfl
        intro R hR
        rw [Finset.card_insert_of_notMem (Finset.notMem_of_mem_powerset_of_notMem hR ha),
          delaySeries_succ]
        rw [show v-((R.card+1 : ℕ) : ℤ) = v-1-R.card by omega]
        rfl
    rw [hh,ih v h₀,ih (v-1) h₁,signedSeries_recurrence h₂]
    have e1 : v + ((T.card+1 : ℕ) : ℤ) - 1 = v + T.card := by omega
    have e2 : v + ((T.card+1 : ℕ) : ℤ) - 2 = v - 1 + T.card := by omega
    rw [e1,e2]

theorem convolution_sum_left {ι : Type*} (U : Finset ι) (f : ι → QSeries)
    (g : QSeries) (q : ℕ) :
    convolution (fun k => ∑ i ∈ U, f i k) g q =
      ∑ i ∈ U, convolution (f i) g q := by
  unfold convolution
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem convolution_sum_right {ι : Type*} (U : Finset ι) (f : ι → QSeries)
    (g : QSeries) (q : ℕ) :
    convolution g (fun k => ∑ i ∈ U, f i k) q =
      ∑ i ∈ U, convolution g (f i) q := by
  unfold convolution
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Finite independent choices on the arms distribute through the
    convolution product of their individual counts. -/
theorem sum_choices_product {m : ℕ} (X : Fin m → Type*) [∀ i, Fintype (X i)]
    (f : ∀ i, X i → QSeries) (q : ℕ) :
    (∑ x : (i : Fin m) → X i, product ((PairSeat.indices m).map (fun i => f i (x i))) q) =
      product ((PairSeat.indices m).map (fun i k => ∑ x : X i, f i x k)) q := by
  classical
  induction m generalizing q with
  | zero =>
    simp [PairSeat.indices,product]
  | succ m ih =>
    rw [← (Fin.consEquiv X).sum_comp,Fintype.sum_prod_type]
    simp only [PairSeat.indices,List.map_cons,List.map_map,product,Fin.consEquiv_apply]
    rw [convolution_sum_left]
    apply Finset.sum_congr rfl
    intro x _
    have hTail :
        (fun k => ∑ tail : (i : Fin m) → X i.succ,
          product ((PairSeat.indices m).map (fun i => f i.succ (tail i))) k) =
        product ((PairSeat.indices m).map (fun i k => ∑ t : X i.succ, f i.succ t k)) :=
      funext (fun k => ih (fun i => X i.succ) (fun i => f i.succ) k)
    change (∑ tail : (i : Fin m) → X i.succ, convolution (f 0 x)
      (product ((PairSeat.indices m).map (fun i => f i.succ (tail i)))) q) =
      convolution (f 0 x)
        (product ((PairSeat.indices m).map (fun i k => ∑ t : X i.succ, f i.succ t k))) q
    rw [← convolution_sum_right, hTail]

theorem convolution_delay_left (n : ℕ) (f g : QSeries) :
    convolution (delaySeries n f) g = delaySeries n (convolution f g) := by
  induction n with
  | zero => simp
  | succ n ih => rw [delaySeries_succ,convolution_shift_left,ih,delaySeries_succ]

theorem convolution_delay_right (n : ℕ) (f g : QSeries) :
    convolution f (delaySeries n g) = delaySeries n (convolution f g) := by
  induction n with
  | zero => simp
  | succ n ih => rw [delaySeries_succ,convolution_shift_right,ih,delaySeries_succ]

theorem delaySeries_comp (a b : ℕ) (f : QSeries) :
    delaySeries a (delaySeries b f) = delaySeries (a+b) f := by
  funext q
  unfold delaySeries
  by_cases h : a+b ≤ q
  · rw [ite_eq_left h,ite_eq_left (show a ≤ q by omega),
      ite_eq_left (show b ≤ q-a by omega),show q-a-b=q-(a+b) by omega]
  · rw [ite_eq_right h]
    by_cases h' : a ≤ q
    · rw [ite_eq_left h',ite_eq_right (show ¬ b ≤ q-a by omega)]
    · rw [ite_eq_right h']

theorem product_delays {ι : Type*} (I : List ι) (n : ι → ℕ) (f : ι → QSeries) :
    product (I.map (fun i => delaySeries (n i) (f i))) =
      delaySeries ((I.map n).sum) (product (I.map f)) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons,List.sum_cons,product,ih]
    rw [convolution_delay_left,convolution_delay_right,delaySeries_comp]

theorem indices_sum_eq_finset_sum {m : ℕ} (a : Fin m → ℕ) :
    ((PairSeat.indices m).map a).sum = ∑ i, a i := by
  induction m with
  | zero => simp [PairSeat.indices]
  | succ m ih =>
    rw [PairSeat.indices,List.map_cons,List.sum_cons,List.map_map,Fin.sum_univ_succ]
    exact congrArg (a 0 + ·) (ih (a ∘ Fin.succ))

/-- The selected positions that were not prescribed can be summed in
    the actual powerset on each leg. This is the product-level conditional
    coefficient calculation, valid even with a signed terminal index -2. -/
theorem sum_optional_signedForest {m : ℕ} {α : Fin m → Type*}
    (T : (i : Fin m) → Finset (α i)) (v : Fin m → ℤ)
    (h : ∀ i, -2 ≤ v i - ((T i).card : ℤ)) (q : ℕ) :
    (∑ R : (i : Fin m) → ↥((T i).powerset),
      delaySeries (∑ i, (R i).val.card)
        (signedForest (fun i => v i - (R i).val.card)) q) =
      signedForest (fun i => v i + (T i).card) q := by
  classical
  have hh (i : Fin m) :
      (fun k => ∑ R : ↥((T i).powerset), delaySeries R.val.card
        (signedSeries (v i - R.val.card)) k) = signedSeries (v i + (T i).card) := by
    funext k
    rw [Finset.sum_coe_sort ((T i).powerset) (fun R : Finset (α i) =>
      delaySeries R.card (signedSeries (v i - R.card)) k)]
    exact congrFun (optionalTraceSeries_eq (T i) (v i) (h i)) k
  have hC := sum_choices_product (fun i => ↥((T i).powerset))
    (fun i R => delaySeries R.val.card (signedSeries (v i - R.val.card))) q
  convert hC using 1
  · apply Finset.sum_congr rfl
    intro R _
    rw [product_delays,indices_sum_eq_finset_sum]
    rfl
  · unfold signedForest
    congr 2
    funext i
    exact (hh i).symm

#print axioms optionalTraceSeries_eq
#print axioms sum_optional_signedForest

end General.Strict.PathRates
