module

/- SPDX-License-Identifier: MIT -/
public import General.StrictForestGeometry

@[expose] public section

namespace General.Strict.PathRates

open Finset PairSeat General.GraphCounts

def sumQ {α : Type*} (xs : List α) (f : α → ℚ) : ℚ := (xs.map f).sum

theorem sumQ_sub {α : Type*} (xs : List α) (f g : α → ℚ) :
    sumQ xs (fun x => f x-g x) = sumQ xs f - sumQ xs g := by
  induction xs with
  | nil => simp [sumQ]
  | cons x xs ih =>
    simp only [sumQ,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem sumQ_mul {α : Type*} (xs : List α) (a : ℚ) (f : α → ℚ) :
    sumQ xs (fun x => a*f x) = a*sumQ xs f := by
  induction xs with
  | nil => simp [sumQ]
  | cons x xs ih =>
    simp only [sumQ,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add]

def forestWidth {m : ℕ} (w : Fin m → ℕ) : ℚ := sumQ (indices m) (fun j => (w j : ℚ))
def forestDelta {m : ℕ} (l : Fin m → ℕ) : ℚ := sumQ (indices m) (fun j => (delta (l j) : ℚ))
def forestGain {m : ℕ} (l : Fin m → ℕ) : ℚ := sumQ (indices m) (fun j => gain (l j))

theorem forest_derivative_delta {m : ℕ} (w l : Fin m → ℕ) (hw : ∀ j, w j ≤ l j) (q : ℕ) :
    ((forestWidth w-forestDelta l)/2-(q : ℚ))*(forestCard w q : ℚ) ≤
      ((q : ℚ)+1)*(forestCard w (q+1) : ℚ) := by
  let L := (indices m).map (fun j => (l j,w j))
  have hL : ∀ p ∈ L, p.2 ≤ p.1 := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact hw j
  have h := derivative_product_delta L hL q
  have hQ : (L.map (fun p => ((p.2 : ℚ)-delta p.1)/2)).sum = (forestWidth w-forestDelta l)/2 := by
    simp only [L,List.map_map,Function.comp_def]
    change sumQ (indices m) (fun j => ((w j : ℚ)-delta (l j))/2) = _
    simp only [div_eq_mul_inv,mul_comm (_-_) _]
    rw [sumQ_mul,sumQ_sub]
    rfl
  rw [hQ] at h
  simp only [one_mul] at h
  rw [forestCard_eq_pathProduct w l q,forestCard_eq_pathProduct w l (q+1)]
  exact h

theorem forest_derivative_tangent {m : ℕ} (w l : Fin m → ℕ) (q : ℕ) {t : ℚ} (ht : 0 ≤ t) :
    ((2*t-t^2)*forestWidth w-4*t*(q : ℚ))*(forestCard w q : ℚ) ≤
      ((q : ℚ)+1)*(forestCard w (q+1) : ℚ) := by
  let L := (indices m).map (fun j => (l j,w j))
  have h := derivative_product_tangent L ht q
  have hQ : (L.map (fun p => (2*t-t^2)*p.2)).sum = (2*t-t^2)*forestWidth w := by
    simp only [L,List.map_map,Function.comp_def]
    change sumQ (indices m) (fun j => (2*t-t^2)*(w j : ℚ)) = _
    rw [sumQ_mul]
    rfl
  rw [hQ] at h
  rw [forestCard_eq_pathProduct w l q,forestCard_eq_pathProduct w l (q+1)]
  exact h

theorem forest_growth_B13 {m : ℕ} (w l : Fin m → ℕ) (hw : ∀ j, w j ≤ l j) (q : ℕ)
    (hW : 2*((q : ℚ)+2)+forestDelta l ≤ forestWidth w) :
    2*(forestCard w q : ℚ) ≤ ((q : ℚ)+1)*(forestCard w (q+1) : ℚ) := by
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ (forestWidth w-forestDelta l)/2-(q : ℚ) by linarith)
    (Nat.cast_nonneg _)).trans (forest_derivative_delta w l hw q)

theorem forest_growth_B2 {m : ℕ} (w l : Fin m → ℕ) (q : ℕ)
    (hW : 12*((q : ℚ)+2)/5 ≤ forestWidth w) :
    (forestCard w q : ℚ)/15 ≤ forestCard w (q+1) := by
  let s := (q : ℚ)+2
  let W := forestWidth w
  let t := (W-2*s)/W
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  have hs : 0 < s := by dsimp [s]; linarith
  have hW0 : 0 < W := by change 12*s/5 ≤ W at hW; linarith
  have ht : 0 ≤ t := by
    change 12*s/5 ≤ W at hW
    exact div_nonneg (by linarith) hW0.le
  have h1 := forest_derivative_tangent w l q ht
  change ((2*t-t^2)*W-4*t*(q : ℚ))*(forestCard w q : ℚ) ≤ _ at h1
  have hs2 : (W-2*s)^2/W ≤ (2*t-t^2)*W-4*t*(q : ℚ) := by
    have he : (2*t-t^2)*W-4*t*s = (W-2*s)^2/W := by
      have hne := hW0.ne'
      dsimp [t]
      field_simp
      ring
    rw [← he]
    have hh := mul_nonneg (show 0 ≤ 4*t by positivity) (show 0 ≤ s-(q : ℚ) by dsimp [s]; linarith)
    linarith only [hh]
  have hprod := mul_le_mul_of_nonneg_right
    ((derivative_L2_global hs hW).trans hs2) (show 0 ≤ (forestCard w q : ℚ) from Nat.cast_nonneg _)
  have hX : 0 ≤ (forestCard w (q+1) : ℚ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right (show (q : ℚ)+1 ≤ s by dsimp [s]; linarith) hX
  apply le_of_mul_le_mul_left _ hs
  have hh := (hprod.trans h1).trans hmul
  linarith only [hh,show s*((forestCard w q : ℚ)/15) = s/15*(forestCard w q : ℚ) by ring]

theorem forest_endpoint_recovery_B13 {m : ℕ} {v w l : Fin m → ℕ} {T : Finset (Fin m)} {q : ℕ}
    (h : ∀ i, w i = v i + if i ∈ T then 1 else 0)
    (hw : ∀ j, w j ≤ l j) (ht : 4 ≤ T.card)
    (hW : 2*((q : ℚ)+2)+forestDelta l ≤ forestWidth w) :
    ((T.card : ℚ)-3-(q : ℚ)/20)*(forestCard v q : ℚ) ≤ forestCard w (q+1) := by
  have hg := forest_growth_B13 w l hw q hW
  rw [← actualForestLayer_card,← actualForestLayer_card,
    ← actualForestLayer_extension v w T h q,← actualForestLayer_extension v w T h (q+1)] at hg
  have hr := configuration_recovery_B13 (fun {_ _} h => forestInd_hereditary h) (endNeighbor_distinct v)
    (B:=forestSites v) ht hg
  rw [actualForestLayer_extension v w T h (q+1), actualForestLayer_card] at hr
  change _*((actualForestLayer v q).card : ℚ) ≤ _ at hr
  simpa only [actualForestLayer_card] using hr

theorem forest_endpoint_recovery_B2 {m : ℕ} {v w l : Fin m → ℕ} {T : Finset (Fin m)} {q : ℕ}
    (h : ∀ i, w i = v i + if i ∈ T then 1 else 0) (ht : 6 ≤ T.card)
    (hW : 12*((q : ℚ)+2)/5 ≤ forestWidth w) :
    ((T.card : ℚ)-5)*(forestCard v q : ℚ) ≤ 2*(forestCard w (q+1) : ℚ) := by
  have hg := forest_growth_B2 w l q hW
  rw [← actualForestLayer_card,← actualForestLayer_card,
    ← actualForestLayer_extension v w T h q,← actualForestLayer_extension v w T h (q+1)] at hg
  have hr := configuration_recovery_B2 (fun {_ _} h => forestInd_hereditary h) (endNeighbor_distinct v)
    (B:=forestSites v) ht hg
  rw [actualForestLayer_extension v w T h (q+1),actualForestLayer_card] at hr
  change _*((actualForestLayer v q).card : ℚ) ≤ _ at hr
  simpa only [actualForestLayer_card] using hr

#print axioms forest_endpoint_recovery_B13
#print axioms forest_endpoint_recovery_B2

end General.Strict.PathRates
