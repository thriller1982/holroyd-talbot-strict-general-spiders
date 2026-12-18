module

/- SPDX-License-Identifier: MIT -/
public import General.StrictEvenTraceDomination
public import General.StrictOddTrace

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

noncomputable def familyFinset (F : VS → Prop) : Finset VS := by
  classical
  exact (select (vertexSets ell).items F).toFinset

@[simp] theorem mem_familyFinset {F : VS → Prop} {A : VS} :
    A ∈ familyFinset F ↔ F A := by
  classical
  simp [familyFinset,mem_select,(vertexSets ell).full]

theorem familyFinset_card (F : VS → Prop) :
    (familyFinset F).card = familyCard F := by
  classical
  unfold familyFinset familyCard
  rw [List.toFinset_card_of_nodup (nodup_select (vertexSets ell).nodup _),count_length]

noncomputable def marginalCount (F : VS → Prop) (x : V) : ℕ :=
  familyCard (fun A => F A ∧ Has A x)

theorem shift_marginal_off {F : VS → Prop} {u v x : V}
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) :
    marginalCount (ordinaryShift F u v) x = marginalCount F x := by
  have inv (A : VS) : Has (exchange u v A) x ↔ Has A x :=
    exchange_has_of_ne hxu hxv A
  have hc : ordinaryShift (fun A => F A ∧ Has A x) u v =
      (fun A => ordinaryShift F u v A ∧ Has A x) := by
    funext A
    exact propext (shift_commutes_with_invariant inv (A:=A))
  unfold marginalCount
  rw [← hc,ordinaryShift_preserves_size huv]

theorem shift_marginal_target_ge {F : VS → Prop} {u v : V} (huv : u ≠ v) :
    marginalCount (ordinaryShift F u v) v ≤ marginalCount (ordinaryShift F u v) u := by
  classical
  let G := ordinaryShift F u v
  let mv : VS → VS := fun A => if Has A u then A else exchange u v A
  unfold marginalCount
  rw [← familyFinset_card,← familyFinset_card]
  apply Finset.card_le_card_of_injOn mv
  · intro A hA
    obtain ⟨hg,hv⟩ := mem_familyFinset.mp hA
    apply mem_familyFinset.mpr
    by_cases hu : Has A u
    · simpa [mv,hu] using And.intro hg hu
    · have hF := shift_origin_right hg hu hv
      have hh := (exchange_has_left (u:=u) A).mpr hv
      have hh' : ¬ Has (exchange u v A) v := fun h => hu ((exchange_has_right huv A).mp h)
      have hs : G (exchange u v A) := Or.inr (Or.inl ⟨hh,hh',Or.inl hF.2⟩)
      simpa [mv,hu] using And.intro hs hh
  · intro A hA B hB he
    have hAv := (mem_familyFinset.mp hA).2
    have hBv := (mem_familyFinset.mp hB).2
    by_cases ha : Has A u <;> by_cases hb : Has B u
    · simpa [mv,ha,hb] using he
    · have e : A = exchange u v B := by simpa [mv,ha,hb] using he
      exact (hb ((exchange_has_right huv B).mp (e ▸ hAv))).elim
    · have e : exchange u v A = B := by simpa [mv,ha,hb] using he
      exact (ha ((exchange_has_right huv A).mp (e.symm ▸ hBv))).elim
    · have hh : exchange u v A = exchange u v B := by simpa [mv,ha,hb] using he
      have h := congrArg (exchange u v) hh
      simpa only [exchange_exchange huv] using h

theorem shiftSequence_marginal_off (xs : List (V × V)) {F : VS → Prop} (x : V)
    (h : ∀ p ∈ xs, p.1 ≠ p.2 ∧ x ≠ p.1 ∧ x ≠ p.2) :
    marginalCount (ordinaryShiftSequence F xs) x = marginalCount F x := by
  induction xs generalizing F with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    have hh := h _ List.mem_cons_self
    rw [ordinaryShiftSequence,ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    exact shift_marginal_off hh.1 hh.2.1 hh.2.2

theorem shiftSequence_marginal_pair (xs : List (V × V)) {F : VS → Prop}
    (hDis : xs.Pairwise ShiftEndpointsDisjoint) (hNe : ∀ p ∈ xs, p.1 ≠ p.2)
    (p : V × V) (hp : p ∈ xs) :
    marginalCount (ordinaryShiftSequence F xs) p.2 ≤
      marginalCount (ordinaryShiftSequence F xs) p.1 := by
  induction xs generalizing F with
  | nil => simp at hp
  | cons q xs ih =>
    obtain ⟨u,v⟩ := q
    obtain ⟨hO,hD⟩ := List.pairwise_cons.mp hDis
    have hNs : ∀ p ∈ xs, p.1 ≠ p.2 := fun p hh => hNe p (List.mem_cons_of_mem _ hh)
    rw [ordinaryShiftSequence]
    rcases List.mem_cons.mp hp with rfl|hp
    · have hU (p : V × V) (hh : p ∈ xs) : p.1 ≠ p.2 ∧ u ≠ p.1 ∧ u ≠ p.2 :=
        ⟨hNs p hh,(hO p hh).1,(hO p hh).2.1⟩
      have hV (p : V × V) (hh : p ∈ xs) : p.1 ≠ p.2 ∧ v ≠ p.1 ∧ v ≠ p.2 :=
        ⟨hNs p hh,(hO p hh).2.2.1,(hO p hh).2.2.2⟩
      rw [shiftSequence_marginal_off xs u hU,shiftSequence_marginal_off xs v hV]
      exact shift_marginal_target_ge (hNe _ List.mem_cons_self)
    · exact ih hD hNs hp

theorem spider_marginal_right_le_left (F : VS → Prop) (p : PairIndex ell) :
    marginalCount (ordinaryShiftSequence F (spiderPairs ell)) (pairRight p) ≤
      marginalCount (ordinaryShiftSequence F (spiderPairs ell)) (pairLeft p) := by
  exact shiftSequence_marginal_pair (spiderPairs ell) spiderPairs_pairwise
    (by intro a ha; obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha; exact pair_ne q)
    (pairCoordinates p) (List.mem_map.mpr ⟨p,pair_mem_indices p,rfl⟩)

theorem lone_marginal_after_pairs (F : VS → Prop) {x : V} (hx : loneCoordinate x) :
    marginalCount (ordinaryShiftSequence F (spiderPairs ell)) x = marginalCount F x := by
  apply shiftSequence_marginal_off
  intro z hz
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨pair_ne p,hx p⟩

theorem exchange_comm_of_disjoint {a b u v : V} (hab : a ≠ b) (huv : u ≠ v)
    (hd : ShiftEndpointsDisjoint (a,b) (u,v)) (A : VS) :
    exchange a b (exchange u v A) = exchange u v (exchange a b A) := by
  obtain ⟨hau,hav,hbu,hbv⟩ := hd
  apply vertexSet_ext
  intro x
  by_cases ha : x = a
  · subst x
    rw [exchange_has_left,exchange_has_of_ne hbu hbv,exchange_has_of_ne hau hav,exchange_has_left]
  by_cases hb : x = b
  · subst x
    rw [exchange_has_right hab,exchange_has_of_ne hau hav,exchange_has_of_ne hbu hbv,exchange_has_right hab]
  by_cases hu : x = u
  · subst x
    rw [exchange_has_of_ne hau.symm hbu.symm,exchange_has_left,
      exchange_has_left,exchange_has_of_ne hav.symm hbv.symm]
  by_cases hv : x = v
  · subst x
    rw [exchange_has_of_ne hav.symm hbv.symm,exchange_has_right huv,
      exchange_has_right huv,exchange_has_of_ne hau.symm hbu.symm]
  rw [exchange_has_of_ne ha hb,exchange_has_of_ne hu hv,exchange_has_of_ne hu hv,exchange_has_of_ne ha hb]

theorem stableAt_preserved_disjoint {F : VS → Prop} {a b u v : V} (hab : a ≠ b) (huv : u ≠ v)
    (hd : ShiftEndpointsDisjoint (a,b) (u,v)) (h : StableAt F u v) :
    StableAt (ordinaryShift F a b) u v := by
  intro A hA hV hU
  obtain ⟨hau,hav,hbu,hbv⟩ := hd
  have hc := exchange_comm_of_disjoint hab huv ⟨hau,hav,hbu,hbv⟩ A
  have h1 : F A → F (exchange u v A) := fun hA => h A hA hV hU
  have h2 : F (exchange a b A) → F (exchange a b (exchange u v A)) := by
    intro ht
    rw [hc]
    exact h _ ht ((exchange_has_of_ne hav.symm hbv.symm A).mpr hV)
      (fun hh => hU ((exchange_has_of_ne hau.symm hbu.symm A).mp hh))
  unfold ordinaryShift at hA ⊢
  rw [exchange_has_of_ne hau hav,exchange_has_of_ne hbu hbv]
  grind

theorem shift_eq_of_stableAt {F : VS → Prop} {u v : V} (huv : u ≠ v) (h : StableAt F u v) :
    ordinaryShift F u v = F := by
  rw [ordinaryShift_eq_runShift huv]
  classical
  funext A
  apply propext
  constructor
  · rintro ⟨B,hB,he⟩
    rw [ite_eq_right (fun hs => hs.2 (h B hB hs.1.2 hs.1.1))] at he
    exact he ▸ hB
  · intro hA
    exact ⟨A,hA,ite_eq_right (fun hs => hs.2 (h A hA hs.1.2 hs.1.1))⟩

theorem stableAt_leaf_neighbor (r : ℕ) {u v : V} (huv : u ≠ v)
    (hLeaf : ∀ t, Edge u t → t = v) :
    StableAt (fun A => Independent A ∧ card A = r) u v := by
  intro A hA hv hu
  refine ⟨?_,(exchange_card u v A).trans hA.2⟩
  have hn : ¬ Has (exchange u v A) v := fun h => hu ((exchange_has_right huv A).mp h)
  intro x y hx hy he
  by_cases hxu : x = u
  · subst x
    exact hn ((hLeaf y he) ▸ hy)
  by_cases hyu : y = u
  · subst y
    exact hn ((hLeaf x (edge_symm.mp he)) ▸ hx)
  have hxv : x ≠ v := fun h => hn (h ▸ hx)
  have hyv : y ≠ v := fun h => hn (h ▸ hy)
  exact hA.1 ((exchange_has_of_ne hxu hxv A).mp hx) ((exchange_has_of_ne hyu hyv A).mp hy) he

theorem shiftSequence_stable_marginal (xs : List (V × V)) {F : VS → Prop}
    (hDis : xs.Pairwise ShiftEndpointsDisjoint) (hNe : ∀ p ∈ xs, p.1 ≠ p.2)
    (p : V × V) (hp : p ∈ xs) (hS : StableAt F p.1 p.2) :
    marginalCount (ordinaryShiftSequence F xs) p.1 = marginalCount F p.1 := by
  induction xs generalizing F with
  | nil => simp at hp
  | cons q xs ih =>
    obtain ⟨u,v⟩ := q
    obtain ⟨hO,hD⟩ := List.pairwise_cons.mp hDis
    have hNs : ∀ p ∈ xs, p.1 ≠ p.2 := fun p hh => hNe p (List.mem_cons_of_mem _ hh)
    have hQ : u ≠ v := hNe _ List.mem_cons_self
    rw [ordinaryShiftSequence]
    rcases List.mem_cons.mp hp with rfl|hp
    · have hU (p : V × V) (hh : p ∈ xs) : p.1 ≠ p.2 ∧ u ≠ p.1 ∧ u ≠ p.2 :=
        ⟨hNs p hh,(hO p hh).1,(hO p hh).2.1⟩
      rw [shift_eq_of_stableAt hQ hS]
      exact shiftSequence_marginal_off xs u hU
    · have hHd := hO p hp
      rw [ih hD hNs hp (stableAt_preserved_disjoint hQ (hNs p hp) hHd hS)]
      exact shift_marginal_off hQ hHd.1.symm hHd.2.2.1.symm

theorem leaf_marginal_after_pairs (r : ℕ) (i : Fin m) (hi : 0 < ell i) :
    marginalCount (ordinaryShiftSequence (fun A => Independent A ∧ card A = r)
      (spiderPairs ell)) (leaf i hi) =
      marginalCount (fun A => Independent A ∧ card A = r) (leaf i hi) := by
  by_cases h : ell i / 2 = 0
  · have h1 : ell i = 1 := by omega
    have hOdd : ell i % 2 = 1 := by omega
    have he : leaf i hi = terminalSingle i hOdd := by
      unfold leaf terminalSingle
      exact congrArg (Vertex.arm i) (Fin.ext (by omega))
    rw [he]
    exact lone_marginal_after_pairs _ (terminalSingle_lone i hOdd)
  · let p : PairIndex ell := ⟨i,⟨0,by omega⟩⟩
    have he : leaf i hi = pairLeft p := by
      unfold leaf pairLeft
      exact congrArg (Vertex.arm i) (Fin.ext (by dsimp [p]))
    rw [he]
    refine shiftSequence_stable_marginal _ spiderPairs_pairwise ?_ (pairCoordinates p)
      (List.mem_map.mpr ⟨p,pair_mem_indices p,rfl⟩) ?_
    · intro a ha
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
      exact pair_ne q
    · apply stableAt_leaf_neighbor r (pair_ne p)
      obtain ⟨z,_,hz⟩ := leaf_isLeaf i hi
      rw [he] at hz
      intro t ht
      exact (hz t ht).trans (hz _ (pair_edge p)).symm

open scoped BigOperators

noncomputable def allVertices (ell : Fin m → ℕ) : Finset (Vertex ell) := by
  classical
  exact (vertices ell).items.toFinset

@[simp] theorem mem_allVertices (x : V) : x ∈ allVertices ell := by
  classical
  exact List.mem_toFinset.mpr ((vertices ell).full x)

theorem marginal_as_sum (F : VS → Prop) (x : V) :
    marginalCount F x = ∑ A ∈ familyFinset F, indicator (Has A x) := by
  classical
  unfold marginalCount
  rw [← familyFinset_card]
  have h : familyFinset (fun A => F A ∧ Has A x) = (familyFinset F).filter (Has · x) := by
    ext A
    simp
  rw [h,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hh : Has A x <;> simp [indicator,hh]

theorem card_as_sum (A : VS) :
    card A = ∑ x ∈ allVertices ell, indicator (Has A x) := by
  classical
  rw [← asFiniteSet_card]
  have h : asFiniteSet A = (allVertices ell).filter (Has A) := by
    ext x
    simp
  rw [h,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hh : Has A x <;> simp [indicator,hh]

theorem sum_marginal_counts {F : VS → Prop} (r : ℕ) (hR : ∀ A, F A → card A = r) :
    (∑ x ∈ allVertices ell, marginalCount F x) = familyCard F * r := by
  classical
  simp only [marginal_as_sum]
  rw [Finset.sum_comm]
  simp only [← card_as_sum]
  have hh : ∀ A ∈ familyFinset F, card A = r := fun A h => hR A (mem_familyFinset.mp h)
  rw [Finset.sum_congr rfl hh]
  simp [familyFinset_card]

/-- Pigeonhole bound for the largest selected marginal once every
    omitted coordinate is dominated by a selected one. -/
theorem marginal_max_lower {F : VS → Prop} (r M : ℕ) {B : V → Prop}
    (hR : ∀ A, F A → card A = r)
    (hBound : ∀ x, B x → marginalCount F x ≤ M)
    (hDom : ∀ x, ∃ y, B y ∧ marginalCount F x ≤ marginalCount F y) :
    familyCard F * r ≤ (allVertices ell).card * M := by
  rw [← sum_marginal_counts r hR]
  calc
    (∑ x ∈ allVertices ell, marginalCount F x) ≤ ∑ _x ∈ allVertices ell, M := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨y,hy,hxy⟩ := hDom x
      exact hxy.trans (hBound y hy)
    _ = _ := by simp

theorem terminalSingle_selected (j : Fin m) (hj : ell j % 2 = 1) :
    terminalSingle j hj ∈ selectedVertices ell := by
  apply (selectedVertices_iff _).mpr
  refine ⟨?_,?_⟩
  · change (ell j-1-0)%2 = 0
    omega
  · exact terminalSingle_ne_centre j hj

theorem odd_all_coord_dominated (F : VS → Prop) (j : Fin m) (hj : ell j % 2 = 1) (x : V) :
    let D := ordinaryShift (ordinaryShiftSequence F (spiderPairs ell))
      (terminalSingle j hj) .centre
    ∃ y ∈ selectedVertices ell, marginalCount D x ≤ marginalCount D y := by
  classical
  by_cases hx : x ∈ selectedVertices ell
  · exact ⟨x,hx,Nat.le_refl _⟩
  by_cases hc : x = .centre
  · subst x
    exact ⟨terminalSingle j hj,terminalSingle_selected j hj,
      shift_marginal_target_ge (terminalSingle_ne_centre j hj)⟩
  have hn : ¬ leftOrCentre x := fun h => hx ((selectedVertices_iff x).mpr ⟨h,hc⟩)
  obtain ⟨p,rfl⟩ := missing_retained_is_right hn
  refine ⟨pairLeft p,selected_pair_left p,?_⟩
  have hL : pairLeft p ≠ terminalSingle j hj := ((terminalSingle_lone j hj p).1).symm
  have hR : pairRight p ≠ terminalSingle j hj := ((terminalSingle_lone j hj p).2).symm
  have hRc : pairRight p ≠ (.centre : V) := by
    rcases p with ⟨i,a⟩
    intro h
    cases h
  change marginalCount (ordinaryShift _ (terminalSingle j hj) .centre) (pairRight p) ≤
    marginalCount (ordinaryShift _ (terminalSingle j hj) .centre) (pairLeft p)
  rw [shift_marginal_off (terminalSingle_ne_centre j hj) hR hRc,
    shift_marginal_off (terminalSingle_ne_centre j hj) hL (pairLeft_ne_centre p)]
  exact spider_marginal_right_le_left F p

theorem odd_marginal_max_lower (F : VS → Prop) (j : Fin m) (hj : ell j % 2 = 1)
    (r M : ℕ) (hR : ∀ A, F A → card A = r) :
    let D := ordinaryShift (ordinaryShiftSequence F (spiderPairs ell))
      (terminalSingle j hj) .centre
    (∀ x ∈ selectedVertices ell, marginalCount D x ≤ M) →
      familyCard D * r ≤ (allVertices ell).card * M := by
  dsimp only
  intro hB
  apply marginal_max_lower r M
  · intro A hA
    obtain ⟨X,hX,rfl⟩ := (movedSet_image (terminalSingle_ne_centre j hj)).mp hA
    rw [movedSet_card]
    refine shiftSequence_preserves_rank (spiderPairs ell) ?_ hR _ hX
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact pair_ne q
  · exact hB
  · exact odd_all_coord_dominated F j hj

#print axioms spider_marginal_right_le_left
#print axioms leaf_marginal_after_pairs
#print axioms odd_marginal_max_lower

end General.Strict
