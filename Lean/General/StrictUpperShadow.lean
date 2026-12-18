module

/- SPDX-License-Identifier: MIT -/
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Data.Fin.Rev

@[expose] public section

namespace General.Strict.Shadow

open Finset
open scoped FinsetFamily

variable {n : ℕ}

abbrev Ground (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Ground n)

/-- An earlier set in ordinary lex order contains the smallest differing
point: equivalently, it has a point outside the other set below every
point belonging only to the other set. -/
def LexBefore (s t : Ground n) : Prop :=
  ∃ a ∈ s, a ∉ t ∧ ∀ b ∈ t, b ∉ s → a < b

def IsLexSegment (A : Family n) (r : ℕ) : Prop :=
  (A : Set (Ground n)).Sized r ∧
  ∀ ⦃s t⦄, s ∈ A → LexBefore t s → t.card = r → t ∈ A

/-- Complement and reverse the ground coordinates. -/
def flip (s : Ground n) : Ground n := sᶜ.map Fin.revPerm.toEmbedding

@[simp] theorem mem_flip {s : Ground n} {a : Fin n} :
    a ∈ flip s ↔ a.rev ∉ s := by
  rw [flip,Finset.mem_map_equiv,Finset.mem_compl]
  rfl

@[simp] theorem flip_flip (s : Ground n) : flip (flip s) = s := by
  ext a
  simp

@[simp] theorem card_flip (s : Ground n) : (flip s).card = n - s.card := by
  simp [flip, Finset.card_compl]

theorem flip_subset_flip {s t : Ground n} : flip s ⊆ flip t ↔ t ⊆ s := by
  simp [flip]

def flipFamily (A : Family n) : Family n := A.map ⟨flip, (Function.Involutive.injective flip_flip)⟩

@[simp] theorem mem_flipFamily {A : Family n} {s : Ground n} :
    s ∈ flipFamily A ↔ flip s ∈ A := by
  constructor
  · intro hs
    obtain ⟨t,ht,he⟩ := Finset.mem_map.mp hs
    change flip t = s at he
    rw [← he, flip_flip]
    exact ht
  · intro hs
    exact Finset.mem_map.mpr ⟨flip s,hs,flip_flip s⟩

@[simp] theorem card_flipFamily (A : Family n) : (flipFamily A).card = A.card := by
  simp [flipFamily]

@[simp] theorem flipFamily_flipFamily (A : Family n) : flipFamily (flipFamily A) = A := by
  ext x
  simp

theorem flip_sized {A : Family n} {r : ℕ} (h : (A : Set (Ground n)).Sized r) :
    (flipFamily A : Set (Ground n)).Sized (n-r) := by
  intro s hs
  have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
  have hh : (flip s).card = r := h <| mem_flipFamily.mp hs
  rw [card_flip] at hh
  omega

/-- Literal lex-to-colex conversion used in the manuscript. -/
theorem lexBefore_iff_colex_flip {s t : Ground n} :
    LexBefore s t ↔ toColex (flip s) < toColex (flip t) := by
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  simp only [mem_flip, not_not, LexBefore]
  constructor
  · rintro ⟨a, ha, hat, h⟩
    refine ⟨a.rev, by simpa, by simpa, ?_⟩
    intro b hbs hbt
    have hh := h b.rev hbt hbs
    simpa using (Fin.rev_lt_rev.mpr hh)
  · rintro ⟨a, hat, ha, h⟩
    refine ⟨a.rev, ha, hat, ?_⟩
    intro b hbt hbs
    have hh := h b.rev (by simpa) (by simpa)
    simpa using (Fin.rev_lt_rev.mpr hh)

/-- Reversing coordinates and complementing sends every iterated upper shadow
    to the corresponding iterated lower shadow. -/
theorem shadow_flipFamily (A : Family n) (k : ℕ) :
    shadow^[k] (flipFamily A) = flipFamily (upShadow^[k] A) := by
  ext s
  rw [mem_flipFamily, Finset.mem_shadow_iterate_iff_exists_mem_card_add,
    Finset.mem_upShadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨t,ht,hst,hcard⟩
    refine ⟨flip t, mem_flipFamily.mp ht, flip_subset_flip.mpr hst, ?_⟩
    have hc : t.card ≤ n := by simpa using Finset.card_le_univ t
    rw [card_flip, card_flip]
    omega
  · rintro ⟨t,ht,hts,hcard⟩
    refine ⟨flip t, by simpa, ?_, ?_⟩
    · have h := flip_subset_flip.mpr hts
      rwa [flip_flip] at h
    · have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
      rw [card_flip] at hcard ⊢
      omega

theorem lex_segment_flip {C : Family n} {r : ℕ} (hc : IsLexSegment C r) :
    Finset.Colex.IsInitSeg (flipFamily C) (n-r) := by
  refine ⟨flip_sized hc.1, ?_⟩
  intro s t hs h
  have hr : r ≤ n := by
    have hh := hh_int (n:=n) (s := flip s)
    have hcard : (flip s).card = r := hc.1 <| mem_flipFamily.mp hs
    omega
  apply mem_flipFamily.mpr
  apply hc.2 (mem_flipFamily.mp hs)
  · apply lexBefore_iff_colex_flip.mpr
    simpa only [flip_flip] using h.1
  · simp only [card_flip, h.2]
    omega
where
  hh_int {n : ℕ} (s : Ground n) : s.card ≤ n := by simpa using Finset.card_le_univ s

/-- At fixed input rank and size, a lex initial segment minimizes the
    size of each higher-rank upper shadow. -/
theorem upper_shadow_lex_min {A C : Family n} {r k : ℕ}
    (hA : (A : Set (Ground n)).Sized r) (hcard : C.card ≤ A.card)
    (hC : IsLexSegment C r) :
    (upShadow^[k] C).card ≤ (upShadow^[k] A).card := by
  have h := Finset.iterated_kk (k:=k) (flip_sized hA) (by simpa using hcard)
    (lex_segment_flip hC)
  simpa only [shadow_flipFamily, card_flipFamily] using h


noncomputable def rankLayer (n r : ℕ) : Family n := (univ : Ground n).powersetCard r

@[simp] theorem mem_rankLayer {r : ℕ} {a : Ground n} :
    a ∈ rankLayer n r ↔ a.card = r := by
  simp [rankLayer]

/-- Every possible size occurs for an initial segment in a uniform colex
    layer. Grow an initial segment by the least omitted point. -/
theorem exists_colex_segment_card {r q : ℕ} (hq : q ≤ (rankLayer n r).card) :
    ∃ C : Family n, C.card = q ∧ Finset.Colex.IsInitSeg C r := by
  classical
  induction q with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨C,hcard,hC⟩ := ih (by omega)
    have hmiss : (SDiff.sdiff (rankLayer n r) C).Nonempty := Finset.sdiff_nonempty.mpr
      (fun h => by have := Finset.card_le_card h; omega)
    let e : Ground n ↪ Colex (Ground n) := ⟨toColex, fun _ _ h => by simpa using h⟩
    let omitted := (SDiff.sdiff (rankLayer n r) C).map e
    have hone : omitted.Nonempty := hmiss.map
    let a := omitted.min' hone
    obtain ⟨s,hs,he⟩ := Finset.mem_map.mp (show a ∈ omitted from Finset.min'_mem _ _)
    change toColex s = a at he
    have hsr : s.card = r := mem_rankLayer.mp (Finset.mem_sdiff.mp hs).1
    have hsc : s ∉ C := (Finset.mem_sdiff.mp hs).2
    refine ⟨insert s C, by rw [Finset.card_insert_of_notMem hsc,hcard], ?_⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hsr
      · exact hC.1 ht
    · intro u t hu htu
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp hu with rfl | hu
      · by_contra ht
        have hmin : a ≤ toColex t :=
          Finset.min'_le omitted _ (Finset.mem_map.mpr
            ⟨t,Finset.mem_sdiff.mpr ⟨mem_rankLayer.mpr htu.2,ht⟩,rfl⟩)
        rw [← he] at hmin
        exact (not_lt_of_ge hmin) htu.1
      · exact hC.2 hu htu

/-- The order conversion works in the converse direction on the same rank layer. -/
theorem colex_segment_unflip {C : Family n} {r : ℕ} (hr : r ≤ n)
    (hc : Finset.Colex.IsInitSeg C (n-r)) : IsLexSegment (flipFamily C) r := by
  refine ⟨?_, ?_⟩
  · have h := flip_sized hc.1
    rw [show n-(n-r) = r by omega] at h
    exact h
  · intro s t hs hst ht
    apply mem_flipFamily.mpr
    exact hc.2 (mem_flipFamily.mp hs)
      ⟨lexBefore_iff_colex_flip.mp hst, by rw [card_flip,ht]⟩

/-- The upper-shadow minimizer actually exists with the original input size.
    The same lex family works for all upward iterates. -/
theorem exists_lex_upper_shadow_min {A : Family n} {r : ℕ}
    (hA : (A : Set (Ground n)).Sized r) :
    ∃ C : Family n, C.card = A.card ∧ IsLexSegment C r ∧
      ∀ k, (upShadow^[k] C).card ≤ (upShadow^[k] A).card := by
  classical
  by_cases h : r ≤ n
  · have hcard : A.card ≤ (rankLayer n (n-r)).card := by
      rw [← card_flipFamily A]
      apply Finset.card_le_card
      intro t ht
      exact mem_rankLayer.mpr (flip_sized hA ht)
    obtain ⟨D,hD,hDC⟩ := exists_colex_segment_card hcard
    have hC := colex_segment_unflip h hDC
    refine ⟨flipFamily D, by simpa using hD, hC, fun k => ?_⟩
    exact upper_shadow_lex_min hA (by simp [hD]) hC
  · have hzero : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      have hh := hA hs
      have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
      omega
    subst A
    refine ⟨∅, rfl, ⟨?_, ?_⟩, fun _ => le_rfl⟩
    · intro _ h
      simp at h
    · intro _ _ hs
      simp at hs


/-- Two families cross-intersect when every member of either meets every
    member of the other. The point removed in a star-link calculation is
    already absent from this ground set. -/
def CrossMeets (Outside Link : Family n) : Prop :=
  ∀ s ∈ Outside, ∀ t ∈ Link, ¬ Disjoint s t

/-- The upper shadow of the outside family cannot contain the complement of
    a link member. This is the counting input behind the bound by 1 - D. -/
theorem disjoint_shadow_complement_of_cross {Outside Link : Family n} {k : ℕ}
    (hCross : CrossMeets Outside Link) :
    Disjoint (upShadow^[k] Outside) Linkᶜˢ := by
  rw [Finset.disjoint_left]
  intro u hu hcomp
  obtain ⟨s,hs,hsu,_⟩ := Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mp hu
  have hh : uᶜ ∈ Link := Finset.mem_compls.mp hcomp
  exact hCross s hs uᶜ hh (disjoint_of_subset_left hsu disjoint_compl_right)

/-- The outside upper shadow plus the star link fit in complementary parts
    of a single uniform layer. -/
theorem cross_shadow_card_bound {Outside Link : Family n} {r j k : ℕ}
    (hOutside : (Outside : Set (Ground n)).Sized r)
    (hLink : (Link : Set (Ground n)).Sized j)
    (hrank : r+k+j = n)
    (hCross : CrossMeets Outside Link) :
    (upShadow^[k] Outside).card + Link.card ≤ n.choose (r+k) := by
  classical
  have hdis := disjoint_shadow_complement_of_cross (k:=k) hCross
  have hsub : (upShadow^[k] Outside) ∪ Linkᶜˢ ⊆ rankLayer n (r+k) := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨s,hs,_,hcard⟩ := Finset.mem_upShadow_iterate_iff_exists_mem_card_add.mp ht
      exact mem_rankLayer.mpr (hcard.trans (congrArg (· + k) (hOutside hs)))
    · have hhc : (tᶜ : Ground n).card = j := hLink (Finset.mem_compls.mp ht)
      have htc : t.card ≤ n := by simpa using Finset.card_le_univ t
      simp only [Finset.card_compl, Fintype.card_fin] at hhc
      exact mem_rankLayer.mpr (by omega)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_compls] at hc
  simpa [rankLayer, Finset.card_powersetCard] using hc

/-- The same shadow budget remains valid after replacing the outside
    family by a lex initial segment of the same size, even though a
    replaced family need not be cross-intersecting with the link. -/
theorem exists_lex_cross_shadow_card_bound {Outside Link : Family n} {r j k : ℕ}
    (hOutside : (Outside : Set (Ground n)).Sized r)
    (hLink : (Link : Set (Ground n)).Sized j)
    (hrank : r+k+j = n) (hCross : CrossMeets Outside Link) :
    ∃ C : Family n, C.card = Outside.card ∧ IsLexSegment C r ∧
      (upShadow^[k] C).card + Link.card ≤ n.choose (r+k) := by
  obtain ⟨C,hcard,hC,hmin⟩ := exists_lex_upper_shadow_min hOutside
  refine ⟨C,hcard,hC,?_⟩
  exact (Nat.add_le_add_right (hmin k) _).trans (cross_shadow_card_bound hOutside hLink hrank hCross)

#print axioms upper_shadow_lex_min
#print axioms cross_shadow_card_bound
#print axioms exists_lex_cross_shadow_card_bound
#print axioms exists_lex_upper_shadow_min

end General.Strict.Shadow
