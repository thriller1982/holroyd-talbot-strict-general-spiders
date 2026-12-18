module

/- SPDX-License-Identifier: MIT -/
public import General.StrictReverseShift
public import General.StrictBridge

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : Nat} {ell : Fin m → Nat}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

/-- Adjoining a point to a singleton, using the same actual vertex model. -/
noncomputable def vertexPair (u v : V) : VS := adjoin u [v]

@[simp] theorem vertexPair_has (u v x : V) : Has (vertexPair u v) x ↔ x = u ∨ x = v := by
  simp [vertexPair]

theorem vertexPair_card {u v : V} (hne : u ≠ v) : card (vertexPair u v) = 2 := by
  exact card_adjoin (by simp) (by simpa using hne)

theorem eq_vertexPair_of_has2 {A : VS} {u v : V} (hu : Has A u) (hv : Has A v)
    (hne : u ≠ v) (hc : card A = 2) : A = vertexPair u v := by
  classical
  have hs : Subset (vertexPair u v) A := by
    intro x hx
    rcases (vertexPair_has _ _ _).mp hx with rfl | rfl
    · exact hu
    · exact hv
  apply Classical.byContradiction
  intro hn
  have hlt := card_lt_of_ssubset hs (Ne.symm hn)
  rw [hc, vertexPair_card hne] at hlt
  exact Nat.lt_irrefl _ hlt

theorem exists_vertices_of_card2 {A : VS} (hc : card A = 2) :
    ∃ u v, u ≠ v ∧ Has A u ∧ Has A v := by
  let L := (vertices ell).items.filter A
  have hl : L.length = 2 := hc
  obtain ⟨u, v, h⟩ : ∃ u v, L = [u,v] := by
    exact ⟨L[0]'(by omega), L[1]'(by omega), L.eq_getElem_of_length_eq_two hl⟩
  have hn : L.Nodup := (List.filter_sublist).nodup (vertices ell).nodup
  have hm (x : V) (hx : x ∈ L) : Has A x := (List.mem_filter.mp hx).2
  exact ⟨u, v, by simpa [h] using hn, hm u (by simp [h]), hm v (by simp [h])⟩

/-- An intersecting family of two-element sets with no common point
    is contained in the three edges of a triangle. -/
theorem rank_two_triangle {F : VS → Prop}
    (hRank : ∀ A, F A → card A = 2) (hMeet : Intersecting F)
    (hA : ∃ A, F A) (hn : ¬ ∃ x : V, ∀ A, F A → Has A x) :
    ∃ u v w : V, ∀ D, F D → D = vertexPair u v ∨ D = vertexPair v w ∨
      D = vertexPair u w := by
  classical
  obtain ⟨A, hA⟩ := hA
  obtain ⟨u,v,huv,hu,hv⟩ := exists_vertices_of_card2 (hRank _ hA)
  have heA := eq_vertexPair_of_has2 hu hv huv (hRank _ hA)
  have missing (x : V) : ∃ D, F D ∧ ¬ Has D x := by
    apply Classical.byContradiction
    intro h
    exact hn ⟨x, fun D hD => Classical.byContradiction (fun h' => h ⟨D,hD,h'⟩)⟩
  obtain ⟨B,hB,hBu⟩ := missing u
  obtain ⟨C,hC,hCv⟩ := missing v
  have hBv : Has B v := by
    obtain ⟨x,hx,hxB⟩ := hMeet hA hB
    rw [heA, vertexPair_has] at hx
    rcases hx with rfl | rfl
    · exact False.elim (hBu hxB)
    · exact hxB
  have hCu : Has C u := by
    obtain ⟨x,hx,hxC⟩ := hMeet hA hC
    rw [heA, vertexPair_has] at hx
    rcases hx with rfl | rfl
    · exact hxC
    · exact False.elim (hCv hxC)
  obtain ⟨w, hwB, hwC⟩ := hMeet hB hC
  have hvw : v ≠ w := fun h => hCv (h ▸ hwC)
  have huw : u ≠ w := fun h => hBu (h ▸ hwB)
  have heB := eq_vertexPair_of_has2 hBv hwB hvw (hRank _ hB)
  have heC := eq_vertexPair_of_has2 hCu hwC huw (hRank _ hC)
  refine ⟨u,v,w, fun D hD => ?_⟩
  by_cases hDu : Has D u
  · by_cases hDv : Has D v
    · exact Or.inl (eq_vertexPair_of_has2 hDu hDv huv (hRank _ hD))
    · obtain ⟨x,hx,hxD⟩ := hMeet hB hD
      rw [heB, vertexPair_has] at hx
      rcases hx with rfl | rfl
      · exact False.elim (hDv hxD)
      · exact Or.inr (Or.inr (eq_vertexPair_of_has2 hDu hxD huw (hRank _ hD)))
  · have hDv : Has D v := by
      obtain ⟨x,hx,hxD⟩ := hMeet hA hD
      rw [heA, vertexPair_has] at hx
      rcases hx with rfl | rfl
      · exact False.elim (hDu hxD)
      · exact hxD
    obtain ⟨x,hx,hxD⟩ := hMeet hC hD
    rw [heC, vertexPair_has] at hx
    rcases hx with rfl | rfl
    · exact False.elim (hDu hxD)
    · exact Or.inr (Or.inl (eq_vertexPair_of_has2 hDv hxD hvw (hRank _ hD)))

theorem common_of_rank_two_of_three_lt {F : VS → Prop}
    (hRank : ∀ A, F A → card A = 2) (hMeet : Intersecting F)
    (hsize : 3 < familyCard F) : ∃ x : V, ∀ A, F A → Has A x := by
  classical
  apply Classical.byContradiction
  intro hn
  have hF : ∃ A, F A := by
    apply Classical.byContradiction
    intro h
    have hz : familyCard F = 0 := count_zero (fun A _ hA => h ⟨A,hA⟩)
    omega
  obtain ⟨u,v,w,ht⟩ := rank_two_triangle hRank hMeet hF hn
  have hle : familyCard F ≤ 3 := by
    unfold familyCard
    rw [count_length]
    have h := length_le_of_subset (ys := [vertexPair u v, vertexPair v w, vertexPair u w])
      (nodup_select (vertexSets ell).nodup F) (fun A ha => by
        simpa using ht A (mem_select.mp ha).2)
    simpa using h
  omega

/-- Extend an independent set to an inclusion-maximal one in the same graph. -/
theorem exists_maximal_extending {A : VS} (hA : Independent A) :
    ∃ B, MaximalIndependent B ∧ Subset A B := by
  classical
  let L := (vertexSets ell).subtype (fun B => Independent B ∧ Subset A B)
  have hn : L.items ≠ [] := by
    intro he
    have h := L.full ⟨A, hA, fun _ x => x⟩
    simp [he] at h
  obtain ⟨B, _, hmax⟩ := exists_least_int L.items hn (fun C => -Int.ofNat (card C.val))
  refine ⟨B.val, ⟨B.property.1, ?_⟩, B.property.2⟩
  intro C hC hBC
  have hAC : Subset A C := fun x hx => hBC x (B.property.2 x hx)
  have h := hmax ⟨C, hC, hAC⟩ (L.full ⟨C, hC, hAC⟩)
  have hle : card C ≤ card B.val := by
    change -Int.ofNat (card B.val) ≤ -Int.ofNat (card C) at h
    exact Int.ofNat_le.mp (Int.neg_le_neg_iff.mp h)
  apply Classical.byContradiction
  intro hne
  exact Nat.not_lt_of_ge hle (card_lt_of_ssubset hBC hne)

theorem rank_two_star_ge_four {v : V} (hr : InStrictRange ell 2) :
    4 ≤ (vertexStar 2 v).items.length := by
  classical
  obtain ⟨B, hB, hsub⟩ := exists_maximal_extending (singletonSet_rank v).1
  have hvB : Has B v := hsub _ ((singletonSet_has _ _).mpr rfl)
  let L := (vertices ell).items.filter B
  have hn : L.Nodup := (List.filter_sublist).nodup (vertices ell).nodup
  have hvl : v ∈ L := List.mem_filter.mpr ⟨(vertices ell).full v, hvB⟩
  have hcard : 4 < L.length := hr.2 B hB
  let T := L.erase v
  have hlen : 4 ≤ T.length := by
    change 4 ≤ (L.erase v).length
    rw [List.length_erase_of_mem hvl]
    omega
  have hT (u : V) (hu : u ∈ T) : u ≠ v ∧ Has B u := by
    obtain ⟨hne, hil⟩ := hn.mem_erase_iff.mp hu
    exact ⟨hne, (List.mem_filter.mp hil).2⟩
  let mapped (u : V) : VS := vertexPair v u
  have inj : ∀ a ∈ T, ∀ b ∈ T, mapped a = mapped b → a = b := by
    intro a ha b _ e
    have h : Has (mapped a) a := (vertexPair_has _ _ _).mpr (Or.inr rfl)
    rw [e] at h
    exact ((vertexPair_has _ _ _).mp h).resolve_left (hT a ha).1
  have nd : (T.map mapped).Nodup := nodup_map_on _ (hn.erase v) inj
  have hs : ∀ A ∈ T.map mapped, A ∈ select (vertexSets ell).items (starPredicate 2 v) := by
    intro A hA
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hA
    have hh := hT _ hu
    apply mem_select.mpr
    refine ⟨(vertexSets ell).full _, ⟨⟨?_, vertexPair_card (Ne.symm hh.1)⟩, ?_⟩⟩
    · intro a b ha hb
      have hB' (x : V) (hx : Has (mapped u) x) : Has B x := by
        rcases (vertexPair_has _ _ _).mp hx with rfl | rfl
        · exact hvB
        · exact hh.2
      exact hB.1 (hB' a ha) (hB' b hb)
    · exact (vertexPair_has _ _ _).mpr (Or.inl rfl)
  have h := length_le_of_subset nd hs
  rw [List.length_map] at h
  rw [← vertexStar_card, familyCard, count_length]
  exact Nat.le_trans hlen h

/-- The strict rank-two equality classification, specialized to a
    preferred leaf for the size reference but arbitrary for the full star. -/
theorem rank_two_equality {F : VS → Prop} (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InStrictRange ell 2)
    {i : Fin m} (hi : PreferredArm ell i)
    (hRank : ∀ A, F A → RankIndependent 2 A) (hMeet : Intersecting F)
    (heq : familyCard F = (vertexStar 2 (leaf i (hl i))).items.length) :
    ∃ v : V, F = starPredicate 2 v ∧
      (vertexStar 2 v).items.length = (vertexStar 2 (leaf i (hl i))).items.length := by
  apply (equality_iff_common_vertex hm hl hr.toInRange hi hRank heq).mp
  apply common_of_rank_two_of_three_lt (fun A h => (hRank A h).2) hMeet
  exact Nat.lt_of_lt_of_le (by decide : 3 < 4) (heq ▸ rank_two_star_ge_four hr)

#print axioms rank_two_equality

end General.Strict
