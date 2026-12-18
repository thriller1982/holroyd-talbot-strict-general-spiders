module

/- SPDX-License-Identifier: MIT -/
public import General.StrictForestRecovery

@[expose] public section

namespace General.Strict.PathRates

open Finset PairSeat General.GraphCounts

noncomputable def forestCoeff {m : ℕ} (w : Fin m → ℕ) (q : ℕ) : ℚ := forestCard w q

theorem forestCoeff_nonneg {m : ℕ} (w : Fin m → ℕ) (q : ℕ) : 0 ≤ forestCoeff w q :=
  Nat.cast_nonneg _

theorem ordinary_forest_bounds {m : ℕ} (w l : Fin m → ℕ) (hw : ∀ j, w j ≤ l j) :
    RateBound enrichedDeriv (forestCoeff w) (forestWidth w-forestGain l) 1 ∧
    RateBound enrichedDeriv (forestCoeff w) (forestWidth w-forestDelta l) (8/5) ∧
    RateBound enrichedDeriv (forestCoeff w) (forestWidth w) 2 := by
  have hEq : forestCoeff w = pathProduct ((indices m).map (fun j => (l j,w j))) :=
    funext (forestCard_eq_pathProduct w l)
  rw [hEq]
  have hd := ordinary_product_rates ((indices m).map (fun j => (l j,w j))) (by
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact hw j)
  simp only [List.map_map,Function.comp_def] at hd
  unfold forestWidth forestGain forestDelta
  rw [← sumQ_sub,← sumQ_sub]
  exact hd

theorem short_forest_bounds {m : ℕ} (w l : Fin m → ℕ) (hw : ∀ j, w j+1 ≤ l j) :
    RateBound enrichedDeriv (forestCoeff w) (forestWidth w-forestGain l) (19/20) ∧
    RateBound enrichedDeriv (forestCoeff w) (forestWidth w-forestDelta l) (3/2) := by
  have hEq : forestCoeff w = pathProduct ((indices m).map (fun j => (l j,w j))) :=
    funext (forestCard_eq_pathProduct w l)
  rw [hEq]
  have hd := short_product_rates ((indices m).map (fun j => (l j,w j))) (by
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact hw j)
  simp only [List.map_map,Function.comp_def] at hd
  unfold forestWidth forestGain forestDelta
  rw [← sumQ_sub,← sumQ_sub]
  exact hd

theorem forestWidth_add_ends {m : ℕ} (w v : Fin m → ℕ) (T : Finset (Fin m))
    (h : ∀ j, w j = v j + if j ∈ T then 1 else 0) :
    forestWidth v = forestWidth w - T.card := by
  classical
  have he (j : Fin m) : ((w j : ℕ) : ℚ) - (v j : ℚ) = if j ∈ T then 1 else 0 := by
    rw [h j,Nat.cast_add]
    by_cases hj : j ∈ T <;> simp [hj]
  have hh : sumQ (indices m) (fun j => (w j : ℚ)-(v j : ℚ)) = (T.card : ℚ) := by
    simp only [he,sumQ]
    classical
    have hf : ((indices m).filter (fun j => decide (j ∈ T))).toFinset = T := by
      ext j
      simp [mem_indices]
    have hl : ((indices m).map (fun j => (if j ∈ T then (1 : ℚ) else 0))).sum =
        (((indices m).filter (fun j => decide (j ∈ T))).length : ℚ) := by
      generalize indices m = xs
      induction xs with
      | nil => simp
      | cons j xs ih =>
        by_cases hj : j∈T
        · simp [hj,ih,Nat.cast_add,add_comm]
        · simp [hj,ih]
    rw [hl,← List.toFinset_card_of_nodup ((nodup_indices _).filter _),hf]
  rw [sumQ_sub] at hh
  unfold forestWidth
  linarith only [hh]

def bound1 (n r h e : ℚ) := (2*n+7*r)/5-h-e
def bound2 (n r h e : ℚ) := n-2*r-h-e
def bound3 (A r h e : ℚ) := A+2*r/5-h-e
def targetBound (n A r h e : ℚ) := max (bound1 n r h e) (max (bound2 n r h e) (bound3 A r h e))

theorem H_numerator {m s : ℕ} {w l : Fin m → ℕ} {n h e r A : ℚ}
    (hs0 : 0 < s) (hh : 0 ≤ h) (hs : (s : ℚ) = r-h)
    (hw : ∀ j, w j ≤ l j)
    (hW : n-2*h-e-1 ≤ forestWidth w)
    (hW' : A+2*r+forestDelta l-2*h-e-1 ≤ forestWidth w)
    (hg : forestGain l ≤ (3*n-12*r)/5) :
    let X := forestCoeff w (s-1)
    let H := (s : ℚ)*(X+forestCoeff w s)
    X*(bound1 n r h e+1) ≤ H ∧ X*(bound2 n r h e+2) ≤ H ∧
      X*(bound3 A r h e+8/5) ≤ H := by
  intro X H
  have hk : ((s-1 : ℕ) : ℚ) = (s : ℚ)-1 := by rw [Nat.cast_sub hs0,Nat.cast_one]
  have hD : X+enrichedDeriv (forestCoeff w) (s-1) = H := by
    dsimp [H]
    unfold enrichedDeriv deriv
    rw [hk,show s-1+1=s by omega]
    change X+(((s : ℚ)-1+1)*forestCoeff w s+((s : ℚ)-1)*X) = _
    ring
  obtain ⟨h1,h2,h3⟩ := ordinary_forest_bounds w l hw
  specialize h1 (s-1)
  specialize h2 (s-1)
  specialize h3 (s-1)
  rw [hk] at h1 h2 h3
  change (forestWidth w-forestGain l-1*((s : ℚ)-1))*X ≤ _ at h1
  change (forestWidth w-forestDelta l-(8/5)*((s : ℚ)-1))*X ≤ _ at h2
  change (forestWidth w-2*((s : ℚ)-1))*X ≤ _ at h3
  exact initial_numerator_bounds (H:=H) (forestCoeff_nonneg w _) hh hs hW hW' hg
    (by nlinarith only [h1,hD]) (by nlinarith only [h3,hD]) (by nlinarith only [h2,hD])

theorem J_numerator {m q : ℕ} {v l : Fin m → ℕ} {n h e r A t : ℚ}
    (hh : 0 ≤ h) (hs : (q : ℚ)+2 = r-h)
    (hv : ∀ j, v j+1 ≤ l j)
    (hW : n-2*h-e-1-t ≤ forestWidth v)
    (hW' : A+2*r+forestDelta l-2*h-e-1-t ≤ forestWidth v)
    (hg : forestGain l ≤ (3*n-12*r)/5) :
    let Y := forestCoeff v q
    let J := ((q : ℚ)+2)*(Y+forestCoeff v (q+1))
    Y*(bound1 n r h e+3-t+(q : ℚ)/20) ≤ J ∧
      Y*(bound2 n r h e+5-t) ≤ J ∧
      Y*(bound3 A r h e+4-t+((q : ℚ)+2)/10) ≤ J := by
  intro Y J
  have hD : 2*Y+enrichedDeriv (forestCoeff v) q+forestCoeff v (q+1) = J := by
    unfold enrichedDeriv deriv
    dsimp [Y,J]
    ring
  obtain ⟨h1,h2⟩ := short_forest_bounds v l hv
  obtain ⟨_,_,h3⟩ := ordinary_forest_bounds v l (fun j => by have := hv j; omega)
  specialize h1 q
  specialize h2 q
  specialize h3 q
  change (forestWidth v-forestGain l-(19/20)*(q : ℚ))*Y ≤ _ at h1
  change (forestWidth v-forestDelta l-(3/2)*(q : ℚ))*Y ≤ _ at h2
  change (forestWidth v-2*(q : ℚ))*Y ≤ _ at h3
  have hX : 0 ≤ forestCoeff v (q+1) := forestCoeff_nonneg _ _
  have hex : (q : ℚ)+2-2 = q := by ring
  have h := shortened_numerator_bounds (J:=J) (forestCoeff_nonneg v q) hh hs hW hW' hg
    (by rw [hex]; nlinarith only [h1,hD,hX])
    (by rw [hex]; nlinarith only [h3,hD,hX])
    (by rw [hex]; nlinarith only [h2,hD,hX])
  simpa only [hex,bound1,bound2,bound3] using h

#print axioms forestWidth_add_ends
#print axioms H_numerator
#print axioms J_numerator


/-- Denominator estimate for the two nonzero products after first
    shortening the marked path by one. The shorter forest is obtained
    by deleting one endpoint in each of the paths indexed by T. -/
theorem forest_mixed_rate_bound {m q : ℕ} {w v l : Fin m → ℕ} {T : Finset (Fin m)}
    {n h e r A : ℚ} (hh : 0 ≤ h) (hs : (q : ℚ)+2 = r-h)
    (hw : ∀ j, w j ≤ l j) (hv : ∀ j, v j+1 ≤ l j)
    (hEnds : ∀ j, w j = v j + if j ∈ T then 1 else 0)
    (hW : n-2*h-e-1 ≤ forestWidth w)
    (hW' : A+2*r+forestDelta l-2*h-e-1 ≤ forestWidth w)
    (hW'' : 2*((q : ℚ)+2)+forestDelta l ≤ forestWidth w)
    (hB2W : bound3 A r h e ≤ bound2 n r h e → 12*((q : ℚ)+2)/5 ≤ forestWidth w)
    (hg : forestGain l ≤ (3*n-12*r)/5) :
    let X := forestCoeff w (q+1)
    let Y := forestCoeff v q
    let Z := forestCoeff w (q+2)+forestCoeff v (q+1)
    targetBound n A r h e*(X+Y) ≤ ((q : ℚ)+2)*(X+Y+Z) := by
  intro X Y Z
  let t := (T.card : ℚ)
  let H := ((q : ℚ)+2)*(X+forestCoeff w (q+2))
  let J := ((q : ℚ)+2)*(Y+forestCoeff v (q+1))
  have hwv := forestWidth_add_ends w v T hEnds
  change forestWidth v = forestWidth w-t at hwv
  have Hs := H_numerator (s:=q+2) (by omega) hh (by push_cast; exact hs) hw hW hW' hg
  have hq : q+2-1=q+1 := by omega
  simp only [hq,Nat.cast_add,Nat.cast_ofNat] at Hs
  obtain ⟨hH1,hH2,hH3⟩ := Hs
  obtain ⟨hJ1,hJ2,hJ3⟩ := J_numerator (q:=q) (n:=n) (e:=e) (A:=A) (t:=t) hh hs hv
    (by rw [hwv]; linarith only [hW]) (by rw [hwv]; linarith only [hW']) hg
  have hX : 0 ≤ X := forestCoeff_nonneg _ _
  have hY : 0 ≤ Y := forestCoeff_nonneg _ _
  have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  have hR1 : (t-3-(((q : ℚ)+2)-2)/20)*Y ≤ X := by
    rw [show (q : ℚ)+2-2=q by ring]
    by_cases ht : 4 ≤ T.card
    · exact forest_endpoint_recovery_B13 hEnds hw ht hW''
    · have htt : t ≤ 3 := by dsimp [t]; exact_mod_cast (show T.card ≤ 3 by omega)
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [htt,hq0]) hY).trans hX
  have hR2 (hM : bound3 A r h e ≤ bound2 n r h e) : (t-5)*Y ≤ 2*X := by
    by_cases ht : 6 ≤ T.card
    · exact forest_endpoint_recovery_B2 (l:=l) hEnds ht (hB2W hM)
    · have htt : t ≤ 5 := by dsimp [t]; exact_mod_cast (show T.card ≤ 5 by omega)
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [htt]) hY).trans (by positivity)
  have h := merge_denominator_rates (H:=H) (J:=J) (s:=(q : ℚ)+2) (t:=t) hX hY (by linarith)
    hH1 hH2 hH3 (by simpa only [add_sub_cancel_right] using hJ1) hJ2 hJ3 hR1 hR2
  have he : H+J = ((q : ℚ)+2)*(X+Y+Z) := by dsimp [H,J,Z]; ring
  rw [he] at h
  unfold targetBound
  simpa only [mul_comm] using h

theorem forest_single_rate_bound {m s : ℕ} {w l : Fin m → ℕ} {n h e r A : ℚ}
    (hs0 : 0 < s) (hh : 0 ≤ h) (hs : (s : ℚ)=r-h) (hw : ∀ j, w j ≤ l j)
    (hW : n-2*h-e-1 ≤ forestWidth w)
    (hW' : A+2*r+forestDelta l-2*h-e-1 ≤ forestWidth w)
    (hg : forestGain l ≤ (3*n-12*r)/5) :
    let X := forestCoeff w (s-1)
    let H := (s : ℚ)*(X+forestCoeff w s)
    targetBound n A r h e * X ≤ H := by
  intro X H
  obtain ⟨h1,h2,h3⟩ := H_numerator hs0 hh hs hw hW hW' hg
  have hX : 0 ≤ X := forestCoeff_nonneg _ _
  have h1' : bound1 n r h e * X ≤ H := by nlinarith only [h1,hX]
  have h2' : bound2 n r h e * X ≤ H := by nlinarith only [h2,hX]
  have h3' : bound3 A r h e * X ≤ H := by nlinarith only [h3,hX]
  unfold targetBound
  rcases le_total (bound2 n r h e) (bound3 A r h e) with ht|ht
  · rw [max_eq_right ht]
    rcases le_total (bound1 n r h e) (bound3 A r h e) with hh'|hh'
    · rwa [max_eq_right hh']
    · rwa [max_eq_left hh']
  · rw [max_eq_left ht]
    rcases le_total (bound1 n r h e) (bound2 n r h e) with hh'|hh'
    · rwa [max_eq_right hh']
    · rwa [max_eq_left hh']

#print axioms forest_mixed_rate_bound
#print axioms forest_single_rate_bound

end General.Strict.PathRates
