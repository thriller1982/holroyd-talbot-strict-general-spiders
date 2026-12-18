module

/- SPDX-License-Identifier: MIT -/
public import General.StrictTraceCount
public import General.StrictCoefficientProducts

@[expose] public section

namespace General.Strict.PathRates

open Finset PairSeat General.ForestRecurrence General.GraphCounts
open scoped BigOperators

theorem total_finset_sum {α ι : Type*} (xs : List α) (s : Finset ι) (f : α → ι → ℕ) :
    total xs (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, total xs (fun x => f x i) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    rw [total_cons,ih]
    simp only [total_cons,Finset.sum_add_distrib]

theorem pathMoment_bounded (L q : ℕ) (f : ℕ → ℕ) (hz : ∀ k, q < k → f k = 0) :
    pathMoment L f = ∑ k ∈ range (q+1), pathCoeff L k * f k := by
  classical
  have he (n : ℕ) : f n = ∑ k ∈ range (q+1), indicator (n=k)*f k := by
    by_cases hn : n ≤ q
    · symm
      rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
      · simp [indicator]
      · intro k _ hkn
        simp [indicator,Ne.symm hkn]
    · rw [hz n (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hkn : n ≠ k := by have := mem_range.mp hk; omega
      simp [indicator,hkn]
  unfold pathMoment
  conv => lhs; arg 2; intro P; rw [he]
  rw [total_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [total_scale]
  congr 1
  exact General.Strict.RunWords.pathMoment_rank L k

theorem forestCard_convolution {m : ℕ} (w : Fin (m+1) → ℕ) (q : ℕ) :
    forestCard w q =
      ∑ k ∈ range (q+1), pathCoeff (w 0) k * forestCard (fun i : Fin m => w i.succ) (q-k) := by
  classical
  let W := fun i : Fin m => w i.succ
  let f := fun k => forestMoment W (fun e => indicator (k+e=q))
  rw [forestCard_eq_moment,forestMoment_succ]
  change pathMoment (w 0) f = _
  have hz (k : ℕ) (hk : q<k) : f k=0 := by
    have he : (fun e : ℕ => indicator (k+e=q)) = fun _ => 0 := by
      funext e
      simp [indicator,show k+e ≠ q by omega]
    unfold f
    rw [he]
    simp [forestMoment,total_const]
  rw [pathMoment_bounded _ _ _ hz]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  unfold f
  rw [forestCard_eq_moment]
  have h : k ≤ q := by have := mem_range.mp hk; omega
  congr 1
  funext e
  exact indicator_congr (by omega)

theorem forestCard_eq_pathProduct {m : ℕ} (w : Fin m → ℕ) (l : Fin m → ℕ) (q : ℕ) :
    (forestCard w q : ℚ) = pathProduct ((indices m).map (fun i => (l i,w i))) q := by
  induction m generalizing q with
  | zero =>
    rw [forestCard_eq_moment,forestMoment_zero]
    simp [pathProduct,indices,product,coeffOne,indicator,eq_comm]
  | succ m ih =>
    rw [forestCard_convolution,Nat.cast_sum]
    simp only [pathProduct,indices,List.map_cons,List.map_map,product]
    unfold convolution
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_mul]
    congr 1
    simpa only [pathProduct,List.map_map,Function.comp_def] using
      ih (fun i : Fin m => w i.succ) (fun i : Fin m => l i.succ) (q-k)

#print axioms forestCard_eq_pathProduct

end General.Strict.PathRates
