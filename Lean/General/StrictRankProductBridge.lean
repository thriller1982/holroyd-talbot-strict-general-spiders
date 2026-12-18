module

/- SPDX-License-Identifier: MIT -/
public import General.StrictFlaggedTraceCounts
public import General.StrictOddTraceFlags
public import General.StrictSeriesForest

@[expose] public section

namespace General.Strict.PathRates

open PairSeat
open scoped BigOperators

noncomputable def profileSum {m : ℕ} (b : Fin m → ℕ) (f : Fin m → QSeries) (q : ℕ) : ℚ := by
  classical
  exact ∑ k : (i : Fin m) → Fin (b i + 1),
    if (∑ i, (k i).val) = q then ∏ i, f i (k i).val else 0

theorem profileSum_succ {m : ℕ} (b : Fin (m+1) → ℕ) (f : Fin (m+1) → QSeries) (q : ℕ) :
    profileSum b f q =
      ∑ a : Fin (b 0+1), if a.val ≤ q then
        f 0 a.val * profileSum (fun i => b i.succ) (fun i => f i.succ) (q-a.val) else 0 := by
  classical
  unfold profileSum
  rw [← (Fin.consEquiv (fun i => Fin (b i+1))).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  by_cases h : a.val ≤ q
  · rw [ite_eq_left h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hEq : a.val + (∑ i, (k i).val) = q ↔ (∑ i, (k i).val) = q-a.val := by omega
    by_cases h1 : (∑ i, (k i).val) = q-a.val
    · rw [ite_eq_left (hEq.mpr h1),ite_eq_left h1]
    · rw [ite_eq_right (h1 ∘ hEq.mp),ite_eq_right h1,mul_zero]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    rw [ite_eq_right (by omega)]

theorem profileSum_eq_product {m : ℕ} (b : Fin m → ℕ) (f : Fin m → QSeries)
    (h : ∀ i k, b i < k → f i k = 0) (q : ℕ) :
    profileSum b f q = product ((indices m).map f) q := by
  induction m generalizing q with
  | zero =>
    classical
    simp [profileSum,indices,product,coeffOne,eq_comm]
  | succ m ih =>
    rw [profileSum_succ,indices,List.map_cons,List.map_map,product,convolution]
    have hTail (t : ℕ) : profileSum (fun i => b i.succ) (fun i => f i.succ) t =
        product ((indices m).map (fun i => f i.succ)) t :=
      ih _ _ (fun i k hk => h i.succ k hk) t
    simp only [hTail,Finset.sum_fin_eq_sum_range]
    let g : ℕ → ℚ := fun a => f 0 a * product ((indices m).map (fun i => f i.succ)) (q-a)
    trans (∑ a ∈ Finset.range (b 0+1), if a ≤ q then g a else 0)
    · apply Finset.sum_congr rfl
      intro a ha
      rw [dite_eq_left (Finset.mem_range.mp ha)]
    change (∑ a ∈ Finset.range (b 0+1), if a ≤ q then g a else 0) =
      ∑ a ∈ Finset.range (q+1), g a
    by_cases hle : b 0 ≤ q
    · have hsmall : Finset.range (b 0+1) ⊆ Finset.range (q+1) :=
        Finset.range_mono (Nat.succ_le_succ hle)
      rw [← Finset.sum_subset hsmall]
      · apply Finset.sum_congr rfl
        intro a ha
        have ha' := Finset.mem_range.mp ha
        rw [ite_eq_left (by omega)]
      · intro a _ ha
        have hh : b 0 < a := by
          have : ¬ a < b 0+1 := fun hh => ha (Finset.mem_range.mpr hh)
          omega
        simp [g,h 0 a hh]
    · have hsmall : Finset.range (q+1) ⊆ Finset.range (b 0+1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsmall (f := fun a => if a ≤ q then g a else 0)]
      · apply Finset.sum_congr rfl
        intro a ha
        have ha' := Finset.mem_range.mp ha
        rw [ite_eq_left (by omega)]
      · intro a _ ha
        have ha' : ¬ a ≤ q := fun hh => ha (Finset.mem_range.mpr (by omega))
        rw [ite_eq_right ha']

end General.Strict.PathRates

namespace General.Strict

open PairSeat PathRates
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "VS" => VertexSet ell

noncomputable def traceOffset (S : VS) (L : ArmTraces ell) : ℕ :=
  (∑ i, (L i).card) + (loneSet S).card

theorem weighted_rank_profile_as_product (S : VS) (L : ArmTraces ell) (r : ℕ)
    (f : Fin m → ℕ → ℕ) (hSup : ∀ i k, ell i/2 < k → f i k = 0)
    (hr : traceOffset S L ≤ r) :
    (↑(∑ k ∈ eligibleRankVectors S L r, ∏ i, f i (k i).val) : ℚ) =
      product ((indices m).map fun i k => (f i k : ℚ)) (r - traceOffset S L) := by
  classical
  rw [← profileSum_eq_product (fun i => ell i/2) (fun i k => (f i k : ℚ)) (by
    intro i k hk
    simp [hSup i k hk])]
  simp only [Nat.cast_sum,eligibleRankVectors,Finset.sum_filter,profileSum]
  apply Finset.sum_congr rfl
  intro k _
  have hx : (∑ i, (L i).card) + (∑ i, (k i).val) + (loneSet S).card = r ↔
      (∑ i, (k i).val) = r - traceOffset S L := by
    unfold traceOffset at hr ⊢
    omega
  by_cases hh : (∑ i, (k i).val) = r - traceOffset S L
  · rw [ite_eq_left (hx.mpr hh),ite_eq_left hh,Nat.cast_prod]
  · rw [ite_eq_right (hh ∘ hx.mp),ite_eq_right hh,Nat.cast_zero]

theorem pathCoeff_support {n k : ℕ} (h : n < k) : pathCoeff n k = 0 := by
  unfold pathCoeff
  apply Nat.choose_eq_zero_of_lt
  omega

theorem flaggedArmLayer_support (L : ArmTraces ell) (bans : Fin m → Prop) (i : Fin m) (k : ℕ)
    (hk : ell i/2 < k) : (flaggedArmLayer L bans i k).card = 0 := by
  classical
  rw [flaggedArmLayer_card]
  split <;> apply pathCoeff_support <;> omega

theorem flagged_rank_as_product (S : VS) (L : ArmTraces ell) (bans : Fin m → Prop) (r : ℕ)
    (hr : traceOffset S L ≤ r) :
    ((flaggedTraceRank S L bans r).card : ℚ) =
      product ((indices m).map fun i k => ((flaggedArmLayer L bans i k).card : ℚ))
        (r - traceOffset S L) := by
  rw [flaggedTraceRank_card]
  exact weighted_rank_profile_as_product S L r _ (flaggedArmLayer_support L bans) hr

theorem flagged_rank_below_offset (S : VS) (L : ArmTraces ell) (bans : Fin m → Prop) (r : ℕ)
    (hr : r < traceOffset S L) : (flaggedTraceRank S L bans r).card = 0 := by
  classical
  rw [flaggedTraceRank_card]
  apply Finset.sum_eq_zero
  intro k hk
  have hh := (Finset.mem_filter.mp hk).2
  unfold traceOffset at hr
  omega

noncomputable def boundaryLength (L : ArmTraces ell) (bans : Fin m → Prop) (i : Fin m) : ℤ := by
  classical
  exact ((ell i / 2 : ℕ) : ℤ) - (L i).card - (if bans i then 1 else 0)

theorem flaggedArmLayer_as_signedSeries (L : ArmTraces ell) (bans : Fin m → Prop) (i : Fin m) :
    (fun k => ((flaggedArmLayer L bans i k).card : ℚ)) = signedSeries (boundaryLength L bans i) := by
  classical
  funext k
  unfold boundaryLength signedSeries
  rw [flaggedArmLayer_card]
  have hL : (L i).card ≤ ell i / 2 := by simpa using (Finset.card_le_univ (s := L i))
  have hM : ((ell i / 2 : ℕ) : ℤ) - (L i).card = ((ell i / 2 - (L i).card : ℕ) : ℤ) := by omega
  by_cases hh : bans i
  · rw [ite_eq_left hh,ite_eq_left hh,signed_path_of_nat_sub_one hL]
  · rw [ite_eq_right hh,ite_eq_right hh,sub_zero,hM,signedPathCoeff_of_nat]

theorem flagged_rank_as_signedForest (S : VS) (L : ArmTraces ell) (bans : Fin m → Prop) (r : ℕ)
    (hr : traceOffset S L ≤ r) :
    ((flaggedTraceRank S L bans r).card : ℚ) = signedForest (boundaryLength L bans) (r - traceOffset S L) := by
  rw [flagged_rank_as_product _ _ _ _ hr,signedForest]
  have h : (fun i k => ((flaggedArmLayer L bans i k).card : ℚ)) =
      fun i => signedSeries (boundaryLength L bans i) := funext (flaggedArmLayer_as_signedSeries L bans)
  rw [h]

theorem movedMarkedFactor_support (T : VS) (L : ArmTraces ell) (j i : Fin m) (k : ℕ)
    (hk : ell i / 2 < k) : movedMarkedFactor T L j i k = 0 := by
  classical
  unfold movedMarkedFactor
  by_cases hh : i = j
  · rw [ite_eq_left hh]
    cases k with
    | zero => rfl
    | succ k =>
      change signedPathCoeff (((ell i / 2 : ℕ) : ℤ) - (L i).card - 2) k = 0
      unfold signedPathCoeff
      split
      · rfl
      · apply pathCoeff_support
        rename_i hLen
        omega
  · rw [ite_eq_right hh]
    exact flaggedArmLayer_support L (ArmBoundary T) i k hk

theorem movedMarkedFactor_as_series (T : VS) (L : ArmTraces ell) (j : Fin m) :
    (fun i k => (movedMarkedFactor T L j i k : ℚ)) =
      atIndex (fun i => signedSeries (boundaryLength L (ArmBoundary T) i)) j
        (seriesShift (signedSeries (((ell j / 2 : ℕ) : ℤ) - (L j).card - 2))) := by
  classical
  funext i k
  unfold movedMarkedFactor atIndex
  by_cases hh : i = j
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    cases k <;> rfl
  · rw [ite_eq_right hh,ite_eq_right hh]
    exact congrFun (flaggedArmLayer_as_signedSeries L (ArmBoundary T) i) k

noncomputable def movedBoundaryLength (T : VS) (L : ArmTraces ell) (j i : Fin m) : ℤ :=
  if i = j then ((ell i / 2 : ℕ) : ℤ) - (L i).card - 2 else boundaryLength L (ArmBoundary T) i

theorem movedMarked_product_series (T : VS) (L : ArmTraces ell) (j : Fin m) :
    product ((indices m).map fun i k => (movedMarkedFactor T L j i k : ℚ)) =
      seriesShift (signedForest (movedBoundaryLength T L j)) := by
  rw [movedMarkedFactor_as_series,product_atIndex_shift _ (nodup_indices _) _ (mem_indices j)]
  unfold signedForest
  congr 2
  apply List.map_congr_left
  intro i _
  classical
  by_cases hi : i = j
  · subst i
    rw [movedBoundaryLength,atIndex,ite_eq_left rfl,ite_eq_left rfl]
  · rw [movedBoundaryLength,atIndex,ite_eq_right hi,ite_eq_right hi]

theorem oddShift_markFibre_as_signedForest (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hOff : traceOffset S L ≤ r)
    (hs : LoneCompatible S) (ht : LoneCompatible (exchange (terminalSingle j hj) .centre S))
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    ((afterOddTraceRank j hj S L r).card : ℚ) =
      signedForest (boundaryLength L (ArmBoundary S)) (r - traceOffset S L) +
      seriesShift (signedForest (movedBoundaryLength
        (exchange (terminalSingle j hj) .centre S) L j)) (r - traceOffset S L) := by
  rw [oddShift_markFibre_exact_coefficient j hj S L r hs ht hy hc,Nat.cast_add,
    ← flaggedTraceRank_eq_fixed S L r hs,flagged_rank_as_signedForest _ _ _ _ hOff,
    weighted_rank_profile_as_product _ _ _ _ (movedMarkedFactor_support _ _ _) hOff,
    movedMarked_product_series]

theorem oddShift_hubFibre_as_signedForest (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hOff : traceOffset S L ≤ r)
    (hs : LoneCompatible S) (ht : LoneCompatible (exchange (terminalSingle j hj) .centre S))
    (hy : ¬ Has S (terminalSingle j hj)) (hc : Has S .centre) :
    ((afterOddTraceRank j hj S L r).card : ℚ) =
      signedForest (boundaryLength L (fun i => ArmBoundary S i ∨
        ArmBoundary (exchange (terminalSingle j hj) .centre S) i)) (r - traceOffset S L) := by
  rw [oddShift_hubFibre_eq j hj S L r hs ht hy hc,flagged_rank_as_signedForest _ _ _ _ hOff]

theorem oddShift_neither_as_signedForest (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hOff : traceOffset S L ≤ r)
    (hs : LoneCompatible S) (hy : ¬ Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    ((afterOddTraceRank j hj S L r).card : ℚ) =
      signedForest (boundaryLength L (ArmBoundary S)) (r - traceOffset S L) := by
  rw [oddShift_neitherFibre_eq j hj S L r hs hy hc,
    ← flaggedTraceRank_eq_fixed S L r hs,flagged_rank_as_signedForest _ _ _ _ hOff]

theorem oddShift_noOpposite_as_signedForest (j : Fin m) (hj : ell j % 2 = 1)
    (S : VS) (L : ArmTraces ell) (r : ℕ) (hOff : traceOffset S L ≤ r)
    (hs : LoneCompatible S) (ht : ¬ LoneCompatible (exchange (terminalSingle j hj) .centre S))
    (hy : Has S (terminalSingle j hj)) (hc : ¬ Has S .centre) :
    ((afterOddTraceRank j hj S L r).card : ℚ) =
      signedForest (boundaryLength L (ArmBoundary S)) (r - traceOffset S L) := by
  rw [oddShift_markFibre_incompatible_opposite j hj S L r hs ht hy hc,
    ← flaggedTraceRank_eq_fixed S L r hs,flagged_rank_as_signedForest _ _ _ _ hOff]

#print axioms profileSum_eq_product
#print axioms flagged_rank_as_signedForest
#print axioms oddShift_markFibre_as_signedForest
#print axioms oddShift_hubFibre_as_signedForest

end General.Strict
