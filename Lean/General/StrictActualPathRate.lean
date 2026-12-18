module

/- SPDX-License-Identifier: MIT -/
public import General.StrictOddConditionalCount

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

inductive TraceBranch (ell : Fin m → ℕ)
  | even (h : ∀ i, ell i % 2 = 0)
  | odd (j : Fin m) (hj : ell j % 2 = 1)

def TraceBranch.ambient (b : TraceBranch ell) (r : ℕ) : VS → Prop :=
  let F := ordinaryShiftSequence (fun X => Independent X ∧ card X = r) (spiderPairs ell)
  match b with
  | .even _ => F
  | .odd j hj => ordinaryShift F (terminalSingle j hj) .centre

noncomputable def TraceBranch.tau (b : TraceBranch ell) (E : Finset V) (i : Fin m) : ℕ :=
  match b with
  | .even _ => 1
  | .odd j _ => oddTau j E i

noncomputable def TraceBranch.enabled (b : TraceBranch ell) (H : Finset V) : Bool := by
  classical
  exact match b with
  | .even _ => true
  | .odd j _ => decide (Disjoint (forbiddenSingles j) H)

theorem TraceBranch.tau_le (b : TraceBranch ell) (E : Finset V) (i : Fin m) :
    b.tau E i ≤ 1 := by
  cases b with
  | even => exact Nat.le_refl 1
  | odd j => exact oddTau_le_one j E i

theorem TraceBranch.tau_untouched (b : TraceBranch ell) (E : Finset V) (i : Fin m)
    (h : (traceOnArm E i).card = 0) : b.tau E i = 1 := by
  cases b with
  | even => rfl
  | odd j => exact oddTau_untouched j E i h

theorem TraceBranch.enabled_mono (b : TraceBranch ell) {H H' : Finset V}
    (h : H ⊆ H') (hh : b.enabled H' = true) : b.enabled H = true := by
  classical
  cases b with
  | even => rfl
  | odd j =>
    change decide (Disjoint (forbiddenSingles j) H') = true at hh
    exact decide_eq_true (Finset.disjoint_of_subset_right h (of_decide_eq_true hh))

noncomputable def traceArmCard (T : Finset V) (i : Fin m) : ℕ := (traceOnArm T i).card

theorem branch_conditional_coefficient (b : TraceBranch ell) (r : ℕ) (H E : Finset V)
    (hh : H.card ≤ r) (hH : H ⊆ selectedFinset ell) (hE : E ⊆ selectedFinset ell)
    (hd : Disjoint H E) :
    ((conditionalFamilyFinset (b.ambient r) H E).card : ℚ) =
      signedForest (leftLength ell (traceArmCard H) (traceArmCard E)) (r - H.card) +
        seriesShift (hubProduct (hubLength ell (traceArmCard H) (traceArmCard E) (b.tau E))
          (b.enabled H)) (r - H.card) := by
  classical
  cases b with
  | even he =>
    rw [TraceBranch.ambient,even_conditional_as_signedForest he r H E hH hE hd,
      delaySeries,ite_eq_left hh]
    rfl
  | odd j hj =>
    rw [TraceBranch.ambient,odd_conditional_as_signedForest j hj r H E hH hE hd,
      delaySeries,ite_eq_left hh]
    by_cases h : Disjoint (forbiddenSingles j) H
    · have hEn : (TraceBranch.odd (ell:=ell) j hj).enabled H = true := decide_eq_true h
      rw [ite_eq_left h,hEn,hubProduct,ite_eq_left (by decide),
        oddConditionalLength_eq_hubLength j H E hH hE hd h]
      rfl
    · have hEn : (TraceBranch.odd (ell:=ell) j hj).enabled H = false := decide_eq_false h
      rw [ite_eq_right h,hEn,hubProduct,ite_eq_right (by decide)]
      unfold seriesAdd
      cases (r-H.card) <;> simp only [seriesShift,add_zero] <;> rfl

theorem traceArmCard_sum {T : Finset V} (hT : T ⊆ selectedFinset ell) :
    (T.card : ℚ) = forestWidth (traceArmCard T) := by
  rw [traceOnArm_card_sum hT,forestWidth,sumQ]
  have h (a : Fin m → ℕ) : (((PairSeat.indices m).map a).sum : ℚ) =
      ((PairSeat.indices m).map fun i => (a i : ℚ)).sum := by
    generalize PairSeat.indices m = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [← h,indices_sum_eq_finset_sum]
  rfl

theorem traceArmCard_disjoint_width {H E : Finset V} (hH : H ⊆ selectedFinset ell)
    (hE : E ⊆ selectedFinset ell) (hd : Disjoint H E) (i : Fin m) :
    traceArmCard H i + traceArmCard E i ≤ selectedWidth (ell i) := by
  rw [traceArmCard,traceArmCard,← traceOnArm_union_card hd,← selectedArm_finset_card (ell:=ell) i]
  exact Finset.card_le_card (traceOnArm_mono (Finset.union_subset hH hE) i)

theorem traceArmCard_insert (H : Finset V) (x : V) {i : Fin m}
    (hx : x ∉ H) (hi : armTag x = some i) (j : Fin m) :
    traceArmCard (insert x H) j = traceArmCard H j + if j=i then 1 else 0 := by
  classical
  unfold traceArmCard traceOnArm
  by_cases hj : j=i
  · subst j
    rw [Finset.filter_insert,ite_eq_left hi,Finset.card_insert_of_notMem
      (fun hh => hx (Finset.mem_filter.mp hh).1)]
    simp
  · have hN : armTag x ≠ some j := fun he => hj (Option.some.inj (he.symm.trans hi))
    rw [Finset.filter_insert,ite_eq_right hN,ite_eq_right hj,Nat.add_zero]

theorem selected_has_arm {x : V} (hx : x ∈ selectedVertices ell) : ∃ i, armTag x = some i := by
  cases x with
  | centre => exact (((selectedVertices_iff _).mp hx).2 rfl).elim
  | arm i k => exact ⟨i,rfl⟩

theorem betaSum_strictRange {r : ℕ} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InStrictRange ell r) : (2 : ℚ)*r ≤ betaSum ell := by
  have hb := strict_rank_leg_budget hm hl hr
  have hc : ((total (indices m) (fun i => beta (ell i)) : ℕ) : ℚ) = betaSum ell := by
    unfold betaSum forestWidth sumQ
    generalize indices m = xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [total_cons,ih]
  exact_mod_cast (show (2 : ℚ)*r ≤
      ((total (indices m) (fun i => beta (ell i)) : ℕ) : ℚ) by exact_mod_cast hb) |>.trans_eq hc

/-- Section 5's actual conditional inclusion rate, using the rank counts
    for either parity and applying the Section 3 coefficient theorem. -/
theorem actual_conditional_rate (b : TraceBranch ell) (r : ℕ) (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InStrictRange ell r)
    (H E : Finset V) (x : V)
    (hH : H ⊆ selectedFinset ell) (hE : E ⊆ selectedFinset ell) (hd : Disjoint H E)
    (hx : x ∈ selectedFinset ell) (hxH : x ∉ H) (hxE : x ∉ E)
    (hHR : H.card < r) (hD : 0 < (conditionalFamilyFinset (b.ambient r) H E).card) :
    ((conditionalFamilyFinset (b.ambient r) (insert x H) E).card : ℚ) /
      ((conditionalFamilyFinset (b.ambient r) H E).card : ℚ) ≤
        ((r-H.card : ℕ) : ℚ) /
          targetBound (forestWidth ell) (selectedSum ell) r H.card E.card := by
  classical
  obtain ⟨i,hi⟩ := selected_has_arm ((mem_selectedFinset x).mp hx)
  let h := traceArmCard H
  let e := traceArmCard E
  let tau := b.tau E
  let s := r-H.card
  have hC : (insert x H).card = H.card+1 := Finset.card_insert_of_notMem hxH
  have hH' : insert x H ⊆ selectedFinset ell := Finset.insert_subset_iff.mpr ⟨hx,hH⟩
  have hd' : Disjoint (insert x H) E := by
    apply Finset.disjoint_left.mpr
    intro y hy hyE
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hxE hyE
    · exact Finset.disjoint_left.mp hd hy hyE
  have hhe (j : Fin m) : h j + e j ≤ selectedWidth (ell j) :=
    traceArmCard_disjoint_width hH hE hd j
  have hInc (j : Fin m) : traceArmCard (insert x H) j = h j + if j=i then 1 else 0 :=
    traceArmCard_insert H x hxH hi j
  have hAvail : h i + e i < selectedWidth (ell i) := by
    have hh := traceArmCard_disjoint_width hH' hE hd' i
    rw [hInc,ite_eq_left rfl] at hh
    change h i + 1 + e i ≤ _ at hh
    omega
  have hL : leftLength ell (traceArmCard (insert x H)) e =
      shorten (leftLength ell h e) i 2 := by
    funext j
    unfold leftLength shorten
    rw [hInc]
    by_cases hj : j=i
    · rw [ite_eq_left hj,ite_eq_left hj]
      push_cast
      ring
    · rw [ite_eq_right hj,ite_eq_right hj,Nat.add_zero]
  have hK : hubLength ell (traceArmCard (insert x H)) e tau =
      shorten (hubLength ell h e tau) i 2 := by
    funext j
    unfold hubLength shorten
    rw [congrFun hL j]
    unfold shorten
    by_cases hj : j=i
    · simp [hj]; ring
    · simp [hj]
  have hs : (s : ℚ) = (r : ℚ)-forestWidth h := by
    rw [← traceArmCard_sum hH]
    exact Nat.cast_sub (Nat.le_of_lt hHR)
  have hSp : r - (insert x H).card = s-1 := by rw [hC]; dsimp [s]; omega
  have hh' : (insert x H).card ≤ r := by omega
  have hD' : 0 < ((conditionalFamilyFinset (b.ambient r) H E).card : ℚ) := by exact_mod_cast hD
  rw [branch_conditional_coefficient b r H E (Nat.le_of_lt hHR) hH hE hd] at hD'
  have hRate := path_marginal_rate ell h e tau i hl (betaSum_strictRange hm hl hr) hhe hAvail
    (b.tau_le E) (fun j _ he => b.tau_untouched E j he)
    (Nat.sub_pos_of_lt hHR) hs (b.enabled H) (b.enabled (insert x H))
    (b.enabled_mono (fun _ hy => Finset.mem_insert_of_mem hy)) hD'
  rw [branch_conditional_coefficient b r (insert x H) E hh' hH' hE hd',
    branch_conditional_coefficient b r H E (Nat.le_of_lt hHR) hH hE hd,hSp]
  rw [traceArmCard_sum hH,traceArmCard_sum hE]
  change ((signedForest (leftLength ell (traceArmCard (insert x H)) e) (s-1) +
    seriesShift (hubProduct (hubLength ell (traceArmCard (insert x H)) e tau) (b.enabled (insert x H))) (s-1)) /
      _) ≤ _
  rw [hL,hK]
  exact hRate

#print axioms actual_conditional_rate

end General.Strict
