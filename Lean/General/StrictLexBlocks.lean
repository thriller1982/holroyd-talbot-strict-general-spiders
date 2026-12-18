module

/- SPDX-License-Identifier: MIT -/
public import General.StrictUpperShadow
public import General.StrictArrayBound

@[expose] public section

namespace General.Strict.Shadow

open Finset
open scoped FinsetFamily

variable {n : ℕ}

noncomputable def patternFamily (r : ℕ) (I E : Ground n) : Family n :=
  (rankLayer n r).filter (fun X => I ⊆ X ∧ Disjoint E X)

@[simp] theorem mem_patternFamily {r : ℕ} {I E X : Ground n} :
    X ∈ patternFamily r I E ↔ X.card = r ∧ I ⊆ X ∧ Disjoint E X := by
  simp [patternFamily]

theorem patternFamily_card {r : ℕ} {I E : Ground n} (h : I.card ≤ r)
    (hIE : Disjoint E I) :
    (patternFamily r I E).card = (n-E.card-I.card).choose (r-I.card) := by
  have he : patternFamily r I E = (Kneser.disjointLayer E r).filter (I ⊆ ·) := by
    ext X
    simp [Kneser.disjointLayer, Finset.subset_compl_iff_disjoint_left, and_assoc, and_left_comm, and_comm]
  rw [he, Kneser.card_disjoint_containing h, ite_eq_left hIE]

/-- Every larger member of a fixed pattern extends a smaller one of
    the same pattern, as long as the input rank can hold the required points. -/
theorem patternFamily_up_shadow {r k : ℕ} {I E : Ground n}
    (hI : I.card ≤ r) :
    (upShadow^[k] (patternFamily r I E)).filter (Disjoint E ·) =
       patternFamily (r+k) I E := by
  ext X
  rw [Finset.mem_filter, Finset.mem_upShadow_iterate_iff_exists_mem_card_add, mem_patternFamily]
  constructor
  · rintro ⟨⟨Y,hY,hYX,hcard⟩,hE⟩
    obtain ⟨hYr,hYI,_⟩ := mem_patternFamily.mp hY
    exact ⟨by omega, hYI.trans hYX, hE⟩
  · rintro ⟨hX,hIX,hEX⟩
    have hc : r-I.card ≤ (X \ I).card := by
      rw [Finset.card_sdiff_of_subset hIX]
      omega
    obtain ⟨Z,hZ,hcZ⟩ := Finset.exists_subset_card_eq hc
    let Y := I ∪ Z
    have hYX : Y ⊆ X := Finset.union_subset hIX (hZ.trans Finset.sdiff_subset)
    have hYZ : Disjoint I Z := Finset.disjoint_left.mpr
      fun t ht htz => (Finset.mem_sdiff.mp (hZ htz)).2 ht
    have hY : Y.card = r := by
      rw [Finset.card_union_of_disjoint hYZ, hcZ]
      omega
    exact ⟨⟨Y, mem_patternFamily.mpr ⟨hY, Finset.subset_union_left, hEX.mono_right hYX⟩,
      hYX, by omega⟩, hEX⟩

def prefixPoint (hn : 4 ≤ n) (i : Fin 4) : Fin n := ⟨i.val, by omega⟩

noncomputable def firstBlock (hn : 4 ≤ n) (r : ℕ) : Family n :=
  patternFamily r {prefixPoint hn 0, prefixPoint hn 1} ∅

noncomputable def secondBlock (hn : 4 ≤ n) (r : ℕ) : Family n :=
  patternFamily r {prefixPoint hn 0, prefixPoint hn 2, prefixPoint hn 3} {prefixPoint hn 1}

noncomputable def twoBlocks (hn : 4 ≤ n) (r : ℕ) : Family n :=
  firstBlock hn r ∪ secondBlock hn r

@[simp] theorem mem_firstBlock {hn : 4 ≤ n} {r : ℕ} {X : Ground n} :
    X ∈ firstBlock hn r ↔ X.card = r ∧ prefixPoint hn 0 ∈ X ∧ prefixPoint hn 1 ∈ X := by
  simp [firstBlock, Finset.insert_subset_iff]

@[simp] theorem mem_secondBlock {hn : 4 ≤ n} {r : ℕ} {X : Ground n} :
    X ∈ secondBlock hn r ↔ X.card = r ∧ prefixPoint hn 0 ∈ X ∧ prefixPoint hn 2 ∈ X ∧
      prefixPoint hn 3 ∈ X ∧ prefixPoint hn 1 ∉ X := by
  simp [secondBlock, Finset.insert_subset_iff, and_assoc]

theorem mem_twoBlocks {hn : 4 ≤ n} {r : ℕ} {X : Ground n} :
    X ∈ twoBlocks hn r ↔ X.card = r ∧ prefixPoint hn 0 ∈ X ∧
      (prefixPoint hn 1 ∈ X ∨ (prefixPoint hn 2 ∈ X ∧ prefixPoint hn 3 ∈ X)) := by
  simp only [twoBlocks, Finset.mem_union, mem_firstBlock, mem_secondBlock]
  tauto

theorem twoBlocks_disjoint (hn : 4 ≤ n) (r : ℕ) :
    Disjoint (firstBlock hn r) (secondBlock hn r) := by
  simp only [Finset.disjoint_left, mem_firstBlock, mem_secondBlock]
  tauto

/-- If a marked point is present only in S, a lex-earlier T must possess
    an even smaller point present only in T. -/
theorem missing_prefix_forces_earlier {S T : Ground n} (hts : LexBefore T S)
    {z : Fin n} (hzS : z ∈ S) (hzT : z ∉ T) :
    ∃ a ∈ T, a ∉ S ∧ a < z := by
  obtain ⟨a,ha,haS,h⟩ := hts
  exact ⟨a,ha,haS,h z hzS hzT⟩

theorem prefixPoint_lt_cases (hn : 4 ≤ n) {i : Fin 4} {a : Fin n}
    (h : a < prefixPoint hn i) : ∃ j : Fin 4, j < i ∧ a = prefixPoint hn j := by
  have hv : a.val < i.val := h
  exact ⟨⟨a.val, by omega⟩, hv, rfl⟩

/-- This is the actual initial segment used by the paper. -/
theorem twoBlocks_isLex (hn : 4 ≤ n) (r : ℕ) : IsLexSegment (twoBlocks hn r) r := by
  refine ⟨fun _ h => (mem_twoBlocks.mp h).1, ?_⟩
  intro S T hS ht hT
  obtain ⟨_,hs0,hs⟩ := mem_twoBlocks.mp hS
  have ht0 : prefixPoint hn 0 ∈ T := by
    by_contra h
    obtain ⟨a,_,_,ha⟩ := missing_prefix_forces_earlier ht hs0 h
    have he : a.val < 0 := ha
    omega
  apply mem_twoBlocks.mpr
  refine ⟨hT,ht0,?_⟩
  by_cases ht1 : prefixPoint hn 1 ∈ T
  · exact Or.inl ht1
  · right
    have hs1 : prefixPoint hn 1 ∉ S := by
      intro h
      obtain ⟨a,_,haS,ha⟩ := missing_prefix_forces_earlier ht h ht1
      have ha' : a.val < 1 := ha
      have hEq : a = prefixPoint hn 0 := Fin.ext (by change a.val = 0; omega)
      exact haS (hEq.symm ▸ hs0)
    obtain ⟨hs2,hs3⟩ := hs.resolve_left hs1
    have ht2 : prefixPoint hn 2 ∈ T := by
      by_contra h
      obtain ⟨a,haT,haS,ha⟩ := missing_prefix_forces_earlier ht hs2 h
      have ha' : a.val < 2 := ha
      have hEq : a = prefixPoint hn 0 ∨ a = prefixPoint hn 1 := by
        have h01 : a.val = 0 ∨ a.val = 1 := by omega
        exact h01.imp Fin.ext Fin.ext
      rcases hEq with rfl | rfl
      · exact haS hs0
      · exact ht1 haT
    refine ⟨ht2,?_⟩
    by_contra h
    obtain ⟨a,haT,haS,ha⟩ := missing_prefix_forces_earlier ht hs3 h
    have ha' : a.val < 3 := ha
    have h012 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · exact haS ((Fin.ext h0 : a = prefixPoint hn 0).symm ▸ hs0)
    · exact ht1 ((Fin.ext h1 : a = prefixPoint hn 1) ▸ haT)
    · exact haS ((Fin.ext h2 : a = prefixPoint hn 2).symm ▸ hs2)

theorem prefixPoint_ne {hn : 4 ≤ n} {i j : Fin 4} (h : i ≠ j) :
    prefixPoint hn i ≠ prefixPoint hn j := fun he => h (Fin.ext (congrArg (fun x : Fin n => x.val) he))

theorem first_required_card (hn : 4 ≤ n) :
    ({prefixPoint hn 0, prefixPoint hn 1} : Ground n).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simpa using prefixPoint_ne (by decide : (0 : Fin 4) ≠ 1))]
  simp

theorem second_required_card (hn : 4 ≤ n) :
    ({prefixPoint hn 0, prefixPoint hn 2, prefixPoint hn 3} : Ground n).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [prefixPoint_ne (by decide : (0 : Fin 4) ≠ 2),
    prefixPoint_ne (by decide : (0 : Fin 4) ≠ 3)]),
    Finset.card_insert_of_notMem (by simpa using prefixPoint_ne (by decide : (2 : Fin 4) ≠ 3))]
  simp

theorem firstBlock_card (hn : 4 ≤ n) {r : ℕ} (hr : 2 ≤ r) :
    (firstBlock hn r).card = (n-2).choose (r-2) := by
  unfold firstBlock
  have he := first_required_card hn
  have hI : ({prefixPoint hn 0, prefixPoint hn 1} : Ground n).card ≤ r := he.trans_le hr
  rw [patternFamily_card hI (by simp), he]
  simp

theorem secondBlock_card (hn : 4 ≤ n) {r : ℕ} (hr : 3 ≤ r) :
    (secondBlock hn r).card = (n-4).choose (r-3) := by
  unfold secondBlock
  have hD : Disjoint ({prefixPoint hn 1} : Ground n) {prefixPoint hn 0, prefixPoint hn 2, prefixPoint hn 3} := by
    simp [prefixPoint_ne (by decide : (1 : Fin 4) ≠ 0),
      prefixPoint_ne (by decide : (1 : Fin 4) ≠ 2), prefixPoint_ne (by decide : (1 : Fin 4) ≠ 3)]
  have he := second_required_card hn
  have hI : ({prefixPoint hn 0, prefixPoint hn 2, prefixPoint hn 3} : Ground n).card ≤ r := he.trans_le hr
  rw [patternFamily_card hI hD, he, Finset.card_singleton, show n-1-3 = n-4 by omega]

/-- A second-block set extended across the omitted point joins the first
    block; otherwise it stays in the second block. -/
theorem twoBlocks_up_shadow (hn : 4 ≤ n) {r k : ℕ} (hr : 3 ≤ r) :
    upShadow^[k] (twoBlocks hn r) = twoBlocks hn (r+k) := by
  have hfirst : upShadow^[k] (firstBlock hn r) = firstBlock hn (r+k) := by
    simpa [firstBlock, Finset.filter_true_of_mem] using
      (patternFamily_up_shadow (k:=k) (E:=∅) ((first_required_card hn).trans_le (by omega : 2 ≤ r)))
  have hsecond : (upShadow^[k] (secondBlock hn r)).filter (Disjoint ({prefixPoint hn 1} : Ground n) ·) =
      secondBlock hn (r+k) := by
    exact patternFamily_up_shadow ((second_required_card hn).trans_le hr)
  ext X
  constructor
  · intro h
    obtain ⟨Y,hY,hYX,hcard⟩ := Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mp h
    obtain ⟨hYr,hY0,hYb⟩ := mem_twoBlocks.mp hY
    apply mem_twoBlocks.mpr
    exact ⟨by omega,hYX hY0,hYb.imp (fun h => hYX h) (fun h => ⟨hYX h.1,hYX h.2⟩)⟩
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rw [← hfirst] at h
      obtain ⟨Y,hY,hYX,hcard⟩ := Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mp h
      exact Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mpr
        ⟨Y,Finset.mem_union_left _ hY,hYX,hcard⟩
    · rw [← hsecond, Finset.mem_filter] at h
      obtain ⟨Y,hY,hYX,hcard⟩ := Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mp h.1
      exact Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mpr
        ⟨Y,Finset.mem_union_right _ hY,hYX,hcard⟩

theorem twoBlocks_shadow_card (hn : 4 ≤ n) {r k : ℕ} (hr : 3 ≤ r) :
    (upShadow^[k] (twoBlocks hn r)).card =
      (n-2).choose (r+k-2) + (n-4).choose (r+k-3) := by
  rw [twoBlocks_up_shadow hn hr, twoBlocks, Finset.card_union_of_disjoint (twoBlocks_disjoint hn _),
    firstBlock_card hn (by omega), secondBlock_card hn (by omega)]

#print axioms twoBlocks_isLex
#print axioms twoBlocks_shadow_card

theorem lex_segments_nested {r : ℕ} {A B : Family n}
    (hA : IsLexSegment A r) (hB : IsLexSegment B r) : A ⊆ B ∨ B ⊆ A := by
  by_contra h
  rw [not_or, Finset.not_subset, Finset.not_subset] at h
  obtain ⟨⟨a,ha,haB⟩,⟨b,hb,hbA⟩⟩ := h
  rcases lt_trichotomy (toColex (flip a)) (toColex (flip b)) with hab | hab | hba
  · exact haB (hB.2 hb (lexBefore_iff_colex_flip.mpr hab) (hA.1 ha))
  · have hh : flip a = flip b := by simpa using hab
    obtain rfl := (Function.Involutive.injective flip_flip) hh
    exact haB hb
  · exact hbA (hA.2 ha (lexBefore_iff_colex_flip.mpr hba) (hB.1 hb))

def blockShadowDensity (n l : ℕ) : ℚ :=
  (l : ℚ)*((l : ℚ)-1)*(((n : ℚ)-2)*((n : ℚ)-3)+((n : ℚ)-l)*((l : ℚ)-2)) /
    (n.descFactorial 4 : ℚ)

theorem second_block_binomial_difference {n l : ℕ} (hl : 4 ≤ l) (hn : 4 ≤ n) :
    (n-3).choose (l-3) = (n-4).choose (l-4) + (n-4).choose (l-3) := by
  rw [show n-3 = n-4+1 by omega, show l-3 = l-4+1 by omega, Nat.choose_succ_succ]

theorem blocks_density_formula {n l : ℕ} (hl : 4 ≤ l) (hn : l ≤ n) :
    (((n-2).choose (l-2) : ℕ) : ℚ) / (n.choose l : ℚ) +
      (((n-4).choose (l-3) : ℕ) : ℚ) / (n.choose l : ℚ) =
      blockShadowDensity n l := by
  have he := second_block_binomial_difference hl (show 4 ≤ n by omega)
  have he' : ((n-4).choose (l-3) : ℚ) = (n-3).choose (l-3) - ((n-4).choose (l-4) : ℚ) := by
    exact (eq_sub_of_add_eq' (by exact_mod_cast he.symm))
  rw [he', sub_div,
    Kneser.choose_quotient_eq_falling (by omega : 2 ≤ l) hn,
    Kneser.choose_quotient_eq_falling (by omega : 3 ≤ l) hn,
    Kneser.choose_quotient_eq_falling hl hn]
  unfold blockShadowDensity
  have hl1 : 1 ≤ l := by omega
  have hl2 : 2 ≤ l := by omega
  have hl3 : 3 ≤ l := by omega
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rw [show (4 : ℕ) = 3+1 by decide, Nat.descFactorial_succ l 3, Nat.descFactorial_succ n 3]
  rw [show (3 : ℕ) = 2+1 by decide, Nat.descFactorial_succ l 2, Nat.descFactorial_succ n 2]
  rw [show (2 : ℕ) = 1+1 by decide, Nat.descFactorial_succ l 1, Nat.descFactorial_succ n 1]
  simp only [Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hl1, Nat.cast_sub hl2,
    Nat.cast_sub hl3, Nat.cast_sub hn1, Nat.cast_sub hn2, Nat.cast_sub hn3,
    Nat.cast_one, Nat.cast_ofNat]
  have h : (3 : ℚ) < n := by exact_mod_cast (show 3 < n by omega)
  have h0 : (n : ℚ) ≠ 0 := by linarith
  have h1 : (n : ℚ)-1 ≠ 0 := by linarith
  have h2 : (n : ℚ)-2 ≠ 0 := by linarith
  have h3 : (n : ℚ)-3 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact H/J in the paper, with n=m-1 and l=N. -/
theorem twoBlocks_shadow_density (hn : 4 ≤ n) {r k : ℕ}
    (hr : 3 ≤ r) (hl : 4 ≤ r+k) (hnl : r+k ≤ n) :
    ((upShadow^[k] (twoBlocks hn r)).card : ℚ) / (n.choose (r+k) : ℚ) =
      blockShadowDensity n (r+k) := by
  rw [twoBlocks_shadow_card hn hr, Nat.cast_add, add_div, blocks_density_formula hl hnl]

#print axioms twoBlocks_shadow_density

end General.Strict.Shadow
