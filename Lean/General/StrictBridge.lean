module

/- SPDX-License-Identifier: MIT -/
public import General.Theorem

@[expose] public section

namespace General.Strict

open PairSeat
variable {m : Nat} {ell : Fin m → Nat}

/-- Strict Holroyd–Talbot range, with maximal independent sets of the actual graph. -/
def InStrictRange (ell : Fin m → Nat) (r : Nat) : Prop :=
  1 ≤ r ∧ ∀ A : VertexSet ell, MaximalIndependent A → 2 * r < card A

theorem inStrictRange_iff {r q : Nat} (hq : MinimumMaximalSize ell q) :
    InStrictRange ell r ↔ 1 ≤ r ∧ 2 * r < q := by
  constructor
  · intro ⟨hr, h⟩
    obtain ⟨A, hA, rfl⟩ := hq.1
    exact ⟨hr, h A hA⟩
  · intro ⟨hr, h⟩
    exact ⟨hr, fun A hA => Nat.lt_of_lt_of_le h (hq.2 A hA)⟩

theorem InStrictRange.toInRange {r : Nat} (hr : InStrictRange ell r) :
    General.InRange ell r :=
  ⟨hr.1, fun A hA => Nat.le_of_lt (hr.2 A hA)⟩

/-- The manuscript only requires distinct members to meet; positive rank
allows the equivalent convention of also testing each member against itself. -/
theorem intersecting_iff_distinct {r : Nat} {F : VertexSet ell → Prop}
    (hr : 1 ≤ r) (hRank : ∀ A, F A → RankIndependent r A) :
    Intersecting F ↔ ∀ ⦃A B⦄, F A → F B → A ≠ B → Intersect A B := by
  constructor
  · intro hm A B hA hB _
    exact hm hA hB
  · intro hm A B hA hB
    by_cases h : A = B
    · subst B
      have hlen : ((vertices ell).items.filter A).length = r := (hRank A hA).2
      cases he : (vertices ell).items.filter A with
      | nil =>
        rw [he] at hlen
        simp at hlen
        omega
      | cons v vs =>
        have hv : v ∈ (vertices ell).items.filter A := by rw [he]; simp
        have hmem : Has A v := (List.mem_filter.mp hv).2
        exact ⟨v, hmem, hmem⟩
    · exact hm hA hB h

/-- A proper subfamily of a full star has strictly fewer members. -/
theorem eq_star_of_subset_of_card_ge {F : VertexSet ell → Prop} {r : Nat} {v : Vertex ell}
    (hsub : ∀ A, F A → starPredicate r v A)
    (hcard : (vertexStar r v).items.length ≤ familyCard F) :
    F = starPredicate r v := by
  classical
  funext A
  apply propext
  refine ⟨hsub A, ?_⟩
  intro hA
  apply Classical.byContradiction
  intro hn
  have contra : familyCard F < familyCard (starPredicate r v) := by
    unfold familyCard count
    apply total_lt
    · intro B _
      by_cases hB : F B
      · simp [indicator, hB, hsub B hB]
      · simp [indicator, hB]
    · exact ⟨A, (vertexSets ell).full A, by simp [indicator, hn, hA]⟩
  rw [vertexStar_card] at contra
  exact Nat.not_lt_of_ge hcard contra

/-- At the old upper bound, it remains only to prove that a common vertex exists. -/
theorem equality_iff_common_vertex {r : Nat} (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : General.InRange ell r) {i : Fin m}
    (hi : PreferredArm ell i) {F : VertexSet ell → Prop}
    (hRank : ∀ A, F A → RankIndependent r A)
    (heq : familyCard F = (vertexStar r (leaf i (hl i))).items.length) :
    (∃ v : Vertex ell, ∀ A, F A → Has A v) ↔
      (∃ v : Vertex ell, F = starPredicate r v ∧
        (vertexStar r v).items.length = (vertexStar r (leaf i (hl i))).items.length) := by
  constructor
  · rintro ⟨v, h⟩
    have hstar := (graph_leaf_star_attains hm hl hr hi).2.2 v
    have hf := eq_star_of_subset_of_card_ge (fun A hA => ⟨hRank A hA, h A hA⟩)
      (by rw [heq]; exact hstar)
    refine ⟨v, hf, ?_⟩
    calc
      (vertexStar r v).items.length = familyCard (starPredicate r v) := (vertexStar_card r v).symm
      _ = familyCard F := congrArg familyCard hf.symm
      _ = _ := heq
  · rintro ⟨v, h, _⟩
    exact ⟨v, fun A hA => (h ▸ hA).2⟩

/-- The rank-one equality case is unconditional once the family has maximum size. -/
theorem rank_one_equality {F : VertexSet ell → Prop}
    (hRank : ∀ A, F A → RankIndependent 1 A) (hMeet : Intersecting F)
    (heq : familyCard F = 1) : ∃ v : Vertex ell, F = starPredicate 1 v := by
  classical
  have hn : ∃ A, F A := by
    apply Classical.byContradiction
    intro h
    have hz : familyCard F = 0 := count_zero (fun A _ hA => h ⟨A, hA⟩)
    omega
  obtain ⟨A, hA⟩ := hn
  obtain ⟨v, hv⟩ := rank_one_singleton (hRank A hA)
  refine ⟨v, eq_star_of_subset_of_card_ge (fun B hB => ⟨hRank B hB, ?_⟩) ?_⟩
  · obtain ⟨u, hu, hb⟩ := hMeet hA hB
    rw [hv, singletonSet_has] at hu
    exact hu ▸ hb
  · exact (by rw [rank_one_star_card, heq]; exact Nat.le_refl 1)

#print axioms inStrictRange_iff
#print axioms equality_iff_common_vertex
#print axioms rank_one_equality

end General.Strict
