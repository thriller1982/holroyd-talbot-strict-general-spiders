module

/- SPDX-License-Identifier: MIT -/
public import General.StrictPatternExpansion

@[expose] public section

namespace General.Strict.Shadow

open Finset
open scoped FinsetFamily

variable {n : ℕ}

def firstRatio (n r : ℕ) : ℚ := ((n-2).choose (r-2) : ℚ) / (n.choose r : ℚ)
def secondRatio (n r : ℕ) : ℚ := ((n-4).choose (r-3) : ℚ) / (n.choose r : ℚ)

theorem firstRatio_cast {n r : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) :
    firstRatio n r = (r : ℚ)*((r : ℚ)-1)/((n : ℚ)*((n : ℚ)-1)) := by
  rw [firstRatio, Kneser.choose_quotient_eq_falling hr hn]
  exact Kneser.fallingRatio_two_cast (by omega) (by omega)

theorem secondRatio_cast {n r : ℕ} (hr : 3 ≤ r) (hn : r ≤ n) (hn4 : 4 ≤ n) :
    secondRatio n r =
      (r : ℚ)*((r : ℚ)-1)*((r : ℚ)-2)*((n : ℚ)-r)/(n.descFactorial 4 : ℚ) := by
  by_cases h3 : r = 3
  · subst r
    simp only [secondRatio, Nat.reduceSub, Nat.choose_zero_right, Nat.cast_one, Nat.cast_ofNat]
    have hn' : (n : ℚ) > 3 := by exact_mod_cast (show 3 < n by omega)
    have hchoose := Kneser.choose_quotient_eq_falling (r:=3) (N:=n) (j:=3) (by decide) hn
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one] at hchoose
    rw [hchoose, show (4 : ℕ) = 3+1 by decide, Nat.descFactorial_succ n 3, Nat.cast_mul,
      Nat.cast_sub hn, Nat.cast_ofNat]
    have hpos : (0 : ℚ) < n.descFactorial 3 := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 3 ≤ n)
    have hnon : (n : ℚ)-3 ≠ 0 := by linarith
    field_simp
    norm_num
  · have hr4 : 4 ≤ r := by omega
    have he := second_block_binomial_difference hr4 hn4
    have he' : ((n-4).choose (r-3) : ℚ) = (n-3).choose (r-3) - ((n-4).choose (r-4) : ℚ) := by
      exact eq_sub_of_add_eq' (by exact_mod_cast he.symm)
    rw [secondRatio, he', sub_div, Kneser.choose_quotient_eq_falling hr hn,
      Kneser.choose_quotient_eq_falling hr4 hn]
    rw [show (4 : ℕ) = 3+1 by decide, Nat.descFactorial_succ r 3, Nat.descFactorial_succ n 3,
      Nat.cast_mul, Nat.cast_mul]
    have hpos : (0 : ℚ) < n.descFactorial 3 := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 3 ≤ n)
    have hnon : (↑(n-3) : ℚ) ≠ 0 := by exact_mod_cast (show n-3 ≠ 0 by omega)
    have hr1 : 1 ≤ r := by omega
    have hr2 : 2 ≤ r := by omega
    rw [show (3 : ℕ) = 2+1 by decide, Nat.descFactorial_succ r 2,
      show (2 : ℕ) = 1+1 by decide, Nat.descFactorial_succ r 1]
    simp only [Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_sub hr2,
      Nat.cast_sub hr, Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_one, Nat.cast_ofNat] at *
    field_simp
    ring

theorem firstRatio_lt {n r l : ℕ} (hr : 3 ≤ r) (hrl : r < l) (hln : l ≤ n) :
    firstRatio n r < ((r : ℚ)/l)^2 * firstRatio n l := by
  rw [firstRatio_cast (by omega) (by omega), firstRatio_cast (by omega) hln]
  have hR : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hl : (r : ℚ) < l := by exact_mod_cast hrl
  have hn : (1 : ℚ) < n := by exact_mod_cast (show 1 < n by omega)
  let d := (n : ℚ)*((n : ℚ)-1)
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  change (r : ℚ)*((r : ℚ)-1)/d < ((r : ℚ)/l)^2 * ((l : ℚ)*((l : ℚ)-1)/d)
  rw [← mul_div_assoc]
  apply (div_lt_div_iff_of_pos_right hd).mpr
  rw [div_pow, div_mul_eq_mul_div]
  apply (lt_div_iff₀ (show 0 < (l : ℚ)^2 from sq_pos_of_pos (by linarith))).mpr
  have hh := mul_pos (mul_pos hR (show (0 : ℚ) < l by linarith)) (sub_pos.mpr hl)
  nlinarith only [hh]

theorem secondRatio_lt {r l : ℕ} (hr : 3 ≤ r) (hrl : r < l) :
    secondRatio (r+l-1) r < ((r : ℚ)/l)^2 * secondRatio (r+l-1) l := by
  let n := r+l-1
  have hn4 : 4 ≤ n := by dsimp [n]; omega
  rw [secondRatio_cast hr (by dsimp [n]; omega) hn4,
    secondRatio_cast (by omega) (by dsimp [n]; omega) hn4]
  have hR : (2 : ℚ) < r := by exact_mod_cast (show 2 < r by omega)
  have hl : (r : ℚ) < l := by exact_mod_cast hrl
  have hn : (n : ℚ) = (r : ℚ)+l-1 := by
    dsimp [n]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  let d := (n.descFactorial 4 : ℚ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Nat.descFactorial_pos.mpr hn4
  change (r : ℚ)*((r : ℚ)-1)*((r : ℚ)-2)*((n : ℚ)-r)/d <
    ((r : ℚ)/l)^2 * ((l : ℚ)*((l : ℚ)-1)*((l : ℚ)-2)*((n : ℚ)-l)/d)
  rw [← mul_div_assoc]
  apply (div_lt_div_iff_of_pos_right hd).mpr
  rw [div_pow, div_mul_eq_mul_div]
  apply (lt_div_iff₀ (show 0 < (l : ℚ)^2 from sq_pos_of_pos (by linarith))).mpr
  have hh := mul_pos (mul_pos (mul_pos (show (0 : ℚ) < r by linarith)
    (show (0 : ℚ) < l by linarith)) (show (0 : ℚ) < (r : ℚ)-1 by linarith))
    (mul_pos (show (0 : ℚ) < (l : ℚ)-1 by linarith) (sub_pos.mpr hl))
  rw [hn]
  nlinarith only [hh]

#print axioms firstRatio_lt
#print axioms secondRatio_lt

def rankDensity (r : ℕ) (A : Family n) : ℚ := (A.card : ℚ) / (n.choose r : ℚ)

theorem rankDensity_nonneg (r : ℕ) (A : Family n) : 0 ≤ rankDensity r A :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rankDensity_mono (r : ℕ) {A B : Family n} (h : A ⊆ B) :
    rankDensity r A ≤ rankDensity r B :=
  div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (Nat.cast_nonneg _)

theorem rankDensity_union {r : ℕ} {A B : Family n} (h : Disjoint A B) :
    rankDensity r (A ∪ B) = rankDensity r A + rankDensity r B := by
  rw [rankDensity, Finset.card_union_of_disjoint h, Nat.cast_add, add_div]
  rfl

theorem pattern_density_scaling {A : Family n} {I E : Ground n} {r k : ℕ} {s : ℚ}
    (hA : A ⊆ patternFamily r I E) (hI : I.card ≤ r) (hcap : r+k ≤ n-E.card)
    (hs : ((n-E.card-I.card).choose (r-I.card) : ℚ)/(n.choose r : ℚ) <
      s * (((n-E.card-I.card).choose (r+k-I.card) : ℚ)/(n.choose (r+k) : ℚ))) :
    rankDensity r A ≤ s*rankDensity (r+k) (restrictedShadow A k E) ∧
      (A.Nonempty → rankDensity r A < s*rankDensity (r+k) (restrictedShadow A k E)) := by
  let L := ((n-E.card-I.card).choose (r-I.card) : ℚ)
  let U := ((n-E.card-I.card).choose (r+k-I.card) : ℚ)
  let T := restrictedShadow A k E
  let a := (A.card : ℚ) / L
  let b := (T.card : ℚ) / U
  have ha : 0 < L := by
    dsimp [L]
    exact_mod_cast Nat.choose_pos (show r-I.card ≤ n-E.card-I.card by omega)
  have hb : 0 < U := by
    dsimp [U]
    exact_mod_cast Nat.choose_pos (show r+k-I.card ≤ n-E.card-I.card by omega)
  have hnon : 0 ≤ L/(n.choose r : ℚ) := div_nonneg ha.le (Nat.cast_nonneg _)
  have hab : a ≤ b := pattern_density_mono hA hI hcap
  have hbn : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hb.le
  have hleft : rankDensity r A = a*(L/(n.choose r : ℚ)) := by
    unfold rankDensity a
    rw [← mul_div_assoc, Rat.div_mul_cancel ha.ne']
  have hright : s*rankDensity (r+k) T = b*(s*(U/(n.choose (r+k) : ℚ))) := by
    unfold rankDensity
    have hh : b*U = (T.card : ℚ) := Rat.div_mul_cancel hb.ne'
    rw [← hh]
    ring
  change L/(n.choose r : ℚ) < s*(U/(n.choose (r+k) : ℚ)) at hs
  rw [hleft, hright]
  have hle := mul_le_mul_of_nonneg_right hab hnon
  refine ⟨hle.trans (mul_le_mul_of_nonneg_left hs.le hbn), ?_⟩
  intro hne
  have ha' : 0 < a := div_pos (by exact_mod_cast Finset.card_pos.mpr hne) ha
  exact hle.trans_lt (mul_lt_mul_of_pos_left hs (ha'.trans_le hab))

/-- If the lex family stays in the two blocks, it expands by strictly more
    than the factor required by the uniform argument (when nonempty). -/
theorem twoBlocks_partial_expands {r l : ℕ} (hr : 3 ≤ r) (hrl : r < l)
    (hn : 4 ≤ r+l-1) {C : Family (r+l-1)} (hC : C ⊆ twoBlocks hn r)
    (hCne : C.Nonempty) :
    rankDensity r C < ((r : ℚ)/l)^2 * rankDensity l (upShadow^[l-r] C) := by
  let n := r+l-1
  let k := l-r
  let s := ((r : ℚ)/l)^2
  let E : Ground n := {prefixPoint hn 1}
  let C₁ := C ∩ firstBlock hn r
  let C₂ := C ∩ secondBlock hn r
  let T₁ := restrictedShadow C₁ k ∅
  let T₂ := restrictedShadow C₂ k E
  have hkl : r+k = l := by dsimp [k]; omega
  have hln : l ≤ n := by dsimp [n]; omega
  have hcap : r+k ≤ n-E.card := by dsimp [n,E]; simp only [Finset.card_singleton]; omega
  have hc₁ : C₁ ⊆ firstBlock hn r := Finset.inter_subset_right
  have hc₂ : C₂ ⊆ secondBlock hn r := Finset.inter_subset_right
  have hc1C : C₁ ⊆ C := Finset.inter_subset_left
  have hc2C : C₂ ⊆ C := Finset.inter_subset_left
  have hUnion : C₁ ∪ C₂ = C := by
    change (C ∩ firstBlock hn r) ∪ (C ∩ secondBlock hn r) = C
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr hC
  have hDis : Disjoint C₁ C₂ := (twoBlocks_disjoint hn r).mono hc₁ hc₂
  have hTdis : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro X hX₁ hX₂
    obtain ⟨⟨Y,hY,hYX,_⟩,_⟩ := mem_restrictedShadow.mp hX₁
    have h1 := (mem_firstBlock.mp (hc₁ hY)).2.2
    exact Finset.disjoint_left.mp (mem_restrictedShadow.mp hX₂).2 (Finset.mem_singleton_self _) (hYX h1)
  have hTS : T₁ ∪ T₂ ⊆ upShadow^[k] C := by
    intro X hX
    rcases Finset.mem_union.mp hX with hX | hX
    · obtain ⟨⟨Y,hY,hYX,hcard⟩,_⟩ := mem_restrictedShadow.mp hX
      exact Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mpr ⟨Y,hc1C hY,hYX,hcard⟩
    · obtain ⟨⟨Y,hY,hYX,hcard⟩,_⟩ := mem_restrictedShadow.mp hX
      exact Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mpr ⟨Y,hc2C hY,hYX,hcard⟩
  have h1 := pattern_density_scaling (k:=k) (s:=s) hc₁
    ((first_required_card hn).trans_le (by omega)) (by rw [Finset.card_empty,Nat.sub_zero,hkl]; exact hln) (by
      simp only [Finset.card_empty, Nat.sub_zero, first_required_card, hkl]
      exact firstRatio_lt hr hrl hln)
  have h2 := pattern_density_scaling (k:=k) (s:=s) hc₂
    ((second_required_card hn).trans_le hr) hcap (by
      simp only [Finset.card_singleton, second_required_card, hkl]
      exact secondRatio_lt hr hrl)
  change rankDensity r C₁ ≤ s*rankDensity (r+k) T₁ ∧ _ at h1
  change rankDensity r C₂ ≤ s*rankDensity (r+k) T₂ ∧ _ at h2
  have hne : C₁.Nonempty ∨ C₂.Nonempty := by
    rwa [← hUnion, Finset.union_nonempty] at hCne
  have hstrict : rankDensity r C₁ + rankDensity r C₂ <
      s*rankDensity (r+k) T₁ + s*rankDensity (r+k) T₂ := by
    rcases hne with h | h
    · exact add_lt_add_of_lt_of_le (h1.2 h) h2.1
    · exact add_lt_add_of_le_of_lt h1.1 (h2.2 h)
  rw [← rankDensity_union hDis, hUnion, ← mul_add, ← rankDensity_union hTdis] at hstrict
  rw [hkl] at hstrict
  exact hstrict.trans_le (mul_le_mul_of_nonneg_left (rankDensity_mono l hTS) (sq_nonneg _))

#print axioms twoBlocks_partial_expands

theorem upShadow_iterate_subset {A B : Family n} (h : A ⊆ B) (k : ℕ) :
    upShadow^[k] A ⊆ upShadow^[k] B := by
  intro X hx
  obtain ⟨Y,hY,hYX,hcard⟩ := Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mp hx
  exact Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mpr ⟨Y,h hY,hYX,hcard⟩

/-- Under the large-outside-density alternative, the star can occupy at
    most 1 - H/J of its available link, as in the uniform-layer argument. -/
theorem cross_star_density_ceiling {r l : ℕ} (hr : 3 ≤ r) (hrl : r < l) (hl : 4 ≤ l)
    {Outside Link : Family (r+l-1)}
    (hOutside : (Outside : Set (Ground (r+l-1))).Sized r)
    (hLink : (Link : Set (Ground (r+l-1))).Sized (r-1))
    (hCross : CrossMeets Outside Link)
    (hG : 0 < rankDensity r Outside)
    (hlarge : ((r : ℚ)/l)^2*(1-rankDensity (r-1) Link) ≤ rankDensity r Outside) :
    rankDensity (r-1) Link ≤ 1 - blockShadowDensity (r+l-1) l := by
  let n := r+l-1
  let k := l-r
  let s := ((r : ℚ)/l)^2
  let D := rankDensity (r-1) Link
  let G := rankDensity r Outside
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hkl : r+k = l := by dsimp [k]; omega
  have hln : l ≤ n := by dsimp [n]; omega
  obtain ⟨C,hcard,hC,hbudget⟩ := exists_lex_cross_shadow_card_bound
    (k:=k) hOutside hLink (by dsimp [k]; omega) hCross
  let T := upShadow^[k] C
  have hG' : rankDensity r C = G := by unfold G rankDensity; rw [hcard]
  have hCne : C.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hG'
    have hz : rankDensity r (∅ : Family n) = 0 := by simp [rankDensity]
    rw [hz] at hG'
    exact (ne_of_gt hG) hG'.symm
  have hD : D = rankDensity l Link := by
    dsimp [D, rankDensity]
    rw [← Nat.choose_symm hln]
    rw [show n-l = r-1 by dsimp [n]; omega]
  have hT : rankDensity l T ≤ 1-D := by
    change T.card + Link.card ≤ n.choose (r+k) at hbudget
    rw [hkl] at hbudget
    have hc : (0 : ℚ) < n.choose l := by exact_mod_cast Nat.choose_pos hln
    have hb : (T.card : ℚ) + (Link.card : ℚ) ≤ n.choose l := by exact_mod_cast hbudget
    have hd := div_le_div_of_nonneg_right hb hc.le
    rw [add_div, div_self hc.ne'] at hd
    rw [hD]
    change (T.card : ℚ)/(n.choose l : ℚ) ≤ 1-(Link.card : ℚ)/(n.choose l : ℚ)
    linarith only [hd]
  have hContain : twoBlocks hn r ⊆ C := by
    rcases lex_segments_nested hC (twoBlocks_isLex hn r) with h | h
    · have hsmall := twoBlocks_partial_expands hr hrl hn h hCne
      change rankDensity r C < s*rankDensity l T at hsmall
      rw [hG'] at hsmall
      exact False.elim ((not_lt_of_ge hlarge)
        (hsmall.trans_le (mul_le_mul_of_nonneg_left hT (sq_nonneg _))))
    · exact h
  have hB := rankDensity_mono l (upShadow_iterate_subset hContain k)
  have he := twoBlocks_shadow_density hn (k:=k) hr (by omega) (by omega)
  rw [hkl] at he
  change ((upShadow^[k] (twoBlocks hn r)).card : ℚ)/(n.choose l : ℚ) = _ at he
  change ((upShadow^[k] (twoBlocks hn r)).card : ℚ)/(n.choose l : ℚ) ≤ rankDensity l T at hB
  rw [he] at hB
  change D ≤ 1 - blockShadowDensity n l
  linarith only [hB,hT]

#print axioms cross_star_density_ceiling

end General.Strict.Shadow
