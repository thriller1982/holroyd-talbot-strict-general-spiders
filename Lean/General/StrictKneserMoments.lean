module

/- SPDX-License-Identifier: MIT -/
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

abbrev VertSet (m : ℕ) := Finset (Fin m)

/-- The disjoint r-layer at A. -/
def disjointLayer (A : VertSet m) (r : ℕ) : Finset (VertSet m) :=
  Aᶜ.powersetCard r

/-- Average a function over r-sets disjoint from A. For the uniform-layer
    argument r ≤ m - A.card, so the averaging denominator is nonzero. -/
def average (r : ℕ) (f : VertSet m → ℚ) (A : VertSet m) : ℚ :=
  (∑ B ∈ disjointLayer A r, f B) / (disjointLayer A r).card

def monomial (S B : VertSet m) : ℚ := if S ⊆ B then 1 else 0

def coord (i : Fin m) (B : VertSet m) : ℚ := if i ∈ B then 1 else 0

@[simp] theorem disjointLayer_card (A : VertSet m) (r : ℕ) :
    (disjointLayer A r).card = (m-A.card).choose r := by
  simp [disjointLayer, Finset.card_powersetCard, Finset.card_compl]

theorem disjointLayer_nonzero {A : VertSet m} {r : ℕ} (h : r ≤ m-A.card) :
    (disjointLayer A r).card ≠ 0 := by
  rw [disjointLayer_card]
  exact Nat.ne_of_gt (Nat.choose_pos h)

theorem card_disjoint_containing {A S : VertSet m} {r : ℕ} (h : S.card ≤ r) :
    ((disjointLayer A r).filter (S ⊆ ·)).card =
      if Disjoint A S then (m-A.card-S.card).choose (r-S.card) else 0 := by
  classical
  by_cases hd : Disjoint A S
  · have hs : S ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_left.mpr hd
    simpa [disjointLayer, hd, Finset.card_compl] using
      Finset.card_filter_powersetCard_subset S Aᶜ r hs h
  · have he : (disjointLayer A r).filter (S ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨hb, hsb⟩ := Finset.mem_filter.mp hB
      exact hd <| Finset.subset_compl_iff_disjoint_left.mp
        (hsb.trans (Finset.mem_powersetCard.mp hb).1)
    simp [hd, he]

theorem prod_coord (S A : VertSet m) :
    (∏ i ∈ S, coord i A) = monomial S A := by
  classical
  by_cases h : S ⊆ A
  · rw [monomial, ite_eq_left h]
    exact Finset.prod_eq_one (fun i hi => by simp [coord, h hi])
  · rw [monomial, ite_eq_right h]
    obtain ⟨i,hi,hia⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (by simp [coord, hia])

theorem prod_one_sub_coord (S A : VertSet m) :
    (∏ i ∈ S, (1 - coord i A)) = if Disjoint A S then 1 else 0 := by
  classical
  by_cases h : Disjoint A S
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun i hi => by
      have hh := Finset.disjoint_left.mp h
      have hia : i ∉ A := fun ha => hh ha hi
      simp [coord, hia])
  · rw [ite_eq_right h]
    have hn : ¬ S ⊆ Aᶜ := fun hsub => h (Finset.subset_compl_iff_disjoint_left.mp hsub)
    obtain ⟨i,hi,hic⟩ := Finset.not_subset.mp hn
    have ha : i ∈ A := Finset.notMem_compl.mp hic
    exact Finset.prod_eq_zero hi (by simp [coord, ha])

/-- Exact averaging on a coordinate monomial, expressed with binomial
    coefficients, without a probability independence assumption. -/
theorem average_monomial_choose {A S : VertSet m} {r : ℕ} (h : S.card ≤ r) :
    average r (monomial S) A =
      ((m-A.card-S.card).choose (r-S.card) : ℚ) / ((m-A.card).choose r : ℚ) *
        ∏ i ∈ S, (1 - coord i A) := by
  classical
  unfold average monomial
  rw [Finset.sum_boole, card_disjoint_containing h, disjointLayer_card, prod_one_sub_coord]
  by_cases hd : Disjoint A S <;> simp [hd]

/-- The binomial quotient in the moment formula is the falling-factorial
    ratio used as λ_j in the manuscript. -/
theorem choose_quotient_eq_falling {N r j : ℕ} (hjr : j ≤ r) (hrN : r ≤ N) :
    ((N-j).choose (r-j) : ℚ) / (N.choose r : ℚ) =
      (r.descFactorial j : ℚ) / (N.descFactorial j : ℚ) := by
  have hjN : j ≤ N := hjr.trans hrN
  have hc : (N.choose r : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hrN)
  have hc' : (N.descFactorial j : ℚ) ≠ 0 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j)
      (by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hjN))
  apply (div_eq_div_iff hc hc').mpr
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul]
  have hm := Nat.choose_mul (n:=N) (k:=r) (s:=j) hjr
  have hm' : (N.choose r : ℚ) * (r.choose j : ℚ) =
      (N.choose j : ℚ) * ((N-j).choose (r-j) : ℚ) := by exact_mod_cast hm
  calc
    _ = (j.factorial : ℚ) * ((N.choose j : ℚ) * ((N-j).choose (r-j) : ℚ)) := by ring
    _ = _ := by rw [← hm']; ring

theorem average_monomial_falling {A S : VertSet m} {r : ℕ} (hj : S.card ≤ r)
    (hr : r ≤ m-A.card) :
    average r (monomial S) A =
      (r.descFactorial S.card : ℚ) / ((m-A.card).descFactorial S.card : ℚ) *
        ∏ i ∈ S, (1 - coord i A) := by
  rw [average_monomial_choose hj, choose_quotient_eq_falling hj hr]

/-- The ordinary Boolean expansion which separates the degree-|S| term
    from the proper-subset terms of the disjoint-averaging formula. -/
theorem complement_monomial_expansion (S A : VertSet m) :
    (∏ i ∈ S, (1 - coord i A)) =
      ∑ T ∈ S.powerset, (-1 : ℚ)^T.card * monomial T A := by
  rw [Finset.prod_sub (fun _ => (1 : ℚ)) (fun i => coord i A)]
  apply Finset.sum_congr rfl
  intro T _
  rw [prod_coord]
  simp

/-- Explicit triangular action on a monomial: its highest-degree term
    has eigenvalue (-1)^j times the falling-factorial ratio, before passing
    to the orthogonal quotient. -/
theorem average_monomial_triangular {A S : VertSet m} {r : ℕ} (hj : S.card ≤ r)
    (hr : r ≤ m-A.card) :
    average r (monomial S) A =
      let lam : ℚ := (r.descFactorial S.card : ℚ) / ((m-A.card).descFactorial S.card : ℚ)
      ((-1 : ℚ)^S.card * lam) * monomial S A +
      lam * ∑ T ∈ S.powerset.erase S, (-1 : ℚ)^T.card * monomial T A := by
  classical
  rw [average_monomial_falling hj hr, complement_monomial_expansion]
  have hm : S ∈ S.powerset := Finset.mem_powerset.mpr (by rfl)
  rw [← Finset.sum_erase_add _ _ hm]
  dsimp
  ring


def uniformLayer (m r : ℕ) : Finset (VertSet m) := (univ : VertSet m).powersetCard r

@[simp] theorem mem_uniformLayer {r : ℕ} {A : VertSet m} :
    A ∈ uniformLayer m r ↔ A.card = r := by
  simp [uniformLayer]

theorem disjointLayer_eq_filter (A : VertSet m) (r : ℕ) :
    disjointLayer A r = (uniformLayer m r).filter (Disjoint A ·) := by
  ext B
  simp only [disjointLayer, Finset.mem_powersetCard, Finset.mem_filter,
    mem_uniformLayer, Finset.subset_compl_iff_disjoint_left, and_comm]

/-- Unnormalized finite sum over the ordered pairs of disjoint r-sets. -/
def pairSum (r : ℕ) (f g : VertSet m → ℚ) : ℚ :=
  ∑ A ∈ uniformLayer m r, ∑ B ∈ uniformLayer m r,
    if Disjoint A B then f A * g B else 0

def inner (r : ℕ) (f g : VertSet m → ℚ) : ℚ :=
  (∑ A ∈ uniformLayer m r, f A * g A) / (uniformLayer m r).card

theorem pairSum_swap (r : ℕ) (f g : VertSet m → ℚ) :
    pairSum r f g = pairSum r g f := by
  classical
  unfold pairSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : Disjoint A B
  · simp [h, h.symm, mul_comm]
  · have hh : ¬ Disjoint B A := fun hn => h hn.symm
    simp [h, hh]

theorem inner_average_eq_pairSum (r : ℕ) (f g : VertSet m → ℚ) :
    inner r f (average r g) =
      (pairSum r f g / ((m-r).choose r : ℚ)) / ((uniformLayer m r).card : ℚ) := by
  classical
  unfold inner
  congr 1
  calc
    _ = ∑ A ∈ uniformLayer m r,
        (∑ B ∈ uniformLayer m r, if Disjoint A B then f A * g B else 0) /
          ((m-r).choose r : ℚ) := by
      apply Finset.sum_congr rfl
      intro A hA
      unfold average
      rw [disjointLayer_card, mem_uniformLayer.mp hA, disjointLayer_eq_filter,
        div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, Finset.sum_filter]
    _ = _ := by simp only [pairSum, div_eq_mul_inv, Finset.sum_mul]

/-- Self-adjointness, via symmetry of the disjoint incidence relation
    and a common denominator throughout the uniform layer. -/
theorem inner_average_selfAdjoint (r : ℕ) (f g : VertSet m → ℚ) :
    inner r f (average r g) = inner r (average r f) g := by
  rw [inner_average_eq_pairSum, pairSum_swap]
  calc
    _ = inner r g (average r f) := (inner_average_eq_pairSum r g f).symm
    _ = _ := by simp only [inner, mul_comm]

def familyIndicator (F : Finset (VertSet m)) (A : VertSet m) : ℚ :=
  if A ∈ F then 1 else 0

/-- A genuinely intersecting family contributes no disjoint pair, so its
    indicator has zero disjoint quadratic form. -/
theorem intersecting_inner_average_zero (r : ℕ) (F : Finset (VertSet m))
    (hF : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) :
    inner r (familyIndicator F) (average r (familyIndicator F)) = 0 := by
  classical
  rw [inner_average_eq_pairSum]
  have hzero : pairSum r (familyIndicator F) (familyIndicator F) = 0 := by
    unfold pairSum
    apply Finset.sum_eq_zero
    intro A _
    apply Finset.sum_eq_zero
    intro B _
    by_cases ha : A ∈ F <;> by_cases hb : B ∈ F
    · simp [hF A ha B hb]
    · simp [familyIndicator, ha, hb]
    · simp [familyIndicator, ha, hb]
    · simp [familyIndicator, ha, hb]
  simp [hzero]

#print axioms average_monomial_triangular
#print axioms inner_average_selfAdjoint
#print axioms intersecting_inner_average_zero

end General.Strict.Kneser
