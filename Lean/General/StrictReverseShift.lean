module

/- SPDX-License-Identifier: MIT -/
public import General.StrictTailConnectivity
public import General.Model

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : Nat} {ell : Fin m → Nat}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

/-- Interchange membership at u and v, leaving all other points alone. -/
noncomputable def exchange (u v : V) (A : VS) : VS := by
  classical
  exact ofPredicate fun x =>
    if x = u then Has A v else if x = v then Has A u else Has A x

/-- Ordinary family shift v → u, using union at u and intersection at v
    for each one-endpoint pair; double- and zero-endpoint sets are fixed. -/
def ordinaryShift (F : VS → Prop) (u v : V) (A : VS) : Prop :=
  (Has A u ∧ Has A v ∧ F A) ∨
  (Has A u ∧ ¬ Has A v ∧ (F A ∨ F (exchange u v A))) ∨
  (¬ Has A u ∧ Has A v ∧ F A ∧ F (exchange u v A)) ∨
  (¬ Has A u ∧ ¬ Has A v ∧ F A)

@[simp] theorem exchange_has_left {u v : V} (A : VS) :
    Has (exchange u v A) u ↔ Has A v := by
  simp [exchange, ofPredicate_has]

@[simp] theorem exchange_has_right {u v : V} (huv : u ≠ v) (A : VS) :
    Has (exchange u v A) v ↔ Has A u := by
  simp [exchange, ofPredicate_has, Ne.symm huv]

theorem exchange_has_of_ne {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) (A : VS) :
    Has (exchange u v A) x ↔ Has A x := by
  simp [exchange, ofPredicate_has, hxu, hxv]

theorem exchange_exchange {u v : V} (huv : u ≠ v) (A : VS) :
    exchange u v (exchange u v A) = A := by
  apply vertexSet_ext
  intro x
  by_cases hu : x = u
  · subst x
    rw [exchange_has_left, exchange_has_right huv]
  · by_cases hv : x = v
    · subst x
      rw [exchange_has_right huv, exchange_has_left]
    · rw [exchange_has_of_ne hu hv, exchange_has_of_ne hu hv]

/-- Every old set or its swapped copy is present after the shift. -/
theorem mem_shift_or_exchange {F : VS → Prop} {u v : V} (huv : u ≠ v)
    {A : VS} (hA : F A) :
    ordinaryShift F u v A ∨ ordinaryShift F u v (exchange u v A) := by
  classical
  by_cases hu : Has A u <;> by_cases hv : Has A v
  · exact Or.inl (Or.inl ⟨hu, hv, hA⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨hu, hv, Or.inl hA⟩))
  · exact Or.inr (Or.inr (Or.inl
      ⟨(exchange_has_left A).mpr hv, fun h => hu ((exchange_has_right huv A).mp h),
        Or.inr (by rwa [exchange_exchange huv])⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hu, hv, hA⟩)))

/-- Reversal never loses a common point other than the shift target. -/
theorem common_of_shift_not_target {F : VS → Prop} {u v x : V}
    (huv : u ≠ v) (hxu : x ≠ u)
    (h : ∀ A, ordinaryShift F u v A → Has A x) :
    ∀ A, F A → Has A x := by
  classical
  intro A hA
  by_cases hxv : x = v
  · subst x
    apply Classical.byContradiction
    intro hv
    by_cases hu : Has A u
    · exact hv (h A (Or.inr (Or.inl ⟨hu, hv, Or.inl hA⟩)))
    · exact hv (h A (Or.inr (Or.inr (Or.inr ⟨hu, hv, hA⟩))))
  · rcases mem_shift_or_exchange huv hA with hs | hs
    · exact h A hs
    · exact (exchange_has_of_ne hxu hxv A).mp (h _ hs)

noncomputable def adjoin (u : V) (S : List V) : VS :=
  ofPredicate fun x => x = u ∨ x ∈ S

@[simp] theorem adjoin_has (u : V) (S : List V) (x : V) :
    Has (adjoin u S) x ↔ x = u ∨ x ∈ S := ofPredicate_has _ _

private theorem exchange_left {u v : V} (huv : u ≠ v) {S : List V}
    (hu : u ∉ S) (hv : v ∉ S) :
    exchange u v (adjoin u S) = adjoin v S := by
  apply vertexSet_ext
  intro x
  unfold exchange
  rw [ofPredicate_has]
  by_cases hx : x = u
  · subst x
    simp [hu, hv, huv, Ne.symm huv]
  · by_cases hy : x = v
    · subst x
      simp [hu, hv, Ne.symm huv]
    · simp [hx, hy]

private theorem exchange_right {u v : V} (huv : u ≠ v) {S : List V}
    (hu : u ∉ S) (hv : v ∉ S) :
    exchange u v (adjoin v S) = adjoin u S := by
  apply vertexSet_ext
  intro x
  unfold exchange
  rw [ofPredicate_has]
  by_cases hx : x = u
  · subst x
    simp [hu, hv]
  · by_cases hy : x = v
    · subst x
      simp [hu, hv, huv, Ne.symm huv]
    · simp [hx, hy]

private theorem left_fiber (F : VS → Prop) {u v : V} (huv : u ≠ v)
    {S : List V} (hu : u ∉ S) (hv : v ∉ S) :
    ordinaryShift F u v (adjoin u S) ↔ F (adjoin u S) ∨ F (adjoin v S) := by
  simp [ordinaryShift, hu, hv, Ne.symm huv, exchange_left huv hu hv]

private theorem right_fiber (F : VS → Prop) {u v : V} (huv : u ≠ v)
    {S : List V} (hu : u ∉ S) (hv : v ∉ S) :
    ordinaryShift F u v (adjoin v S) ↔ F (adjoin u S) ∧ F (adjoin v S) := by
  simp [ordinaryShift, hu, hv, huv, exchange_right huv hu hv, and_comm]

theorem card_adjoin {u : V} {S : List V} (hn : S.Nodup) (hu : u ∉ S) :
    card (adjoin u S) = S.length + 1 := by
  rw [card_eq_count, count_length]
  have hp := perm_of_mem_iff (nodup_select (vertices ell).nodup (Has (adjoin u S)))
    (List.nodup_cons.mpr ⟨hu, hn⟩ : (u :: S).Nodup) (fun x => by
      simp only [mem_select, adjoin_has, List.mem_cons]
      exact ⟨And.right, fun h => ⟨(vertices ell).full x, h⟩⟩)
  simpa using hp.length_eq

private noncomputable def tailOf (u v : V) (A : VS) : List V :=
  select (vertices ell).items (fun x => x ≠ u ∧ x ≠ v ∧ Has A x)

private theorem mem_tailOf {u v x : V} {A : VS} :
    x ∈ tailOf u v A ↔ x ≠ u ∧ x ≠ v ∧ Has A x := by
  simp [tailOf, (vertices ell).full x]

private theorem tailOf_nodup (u v : V) (A : VS) : (tailOf u v A).Nodup :=
  nodup_select (vertices ell).nodup _

private theorem eq_adjoin_tailOf {u v : V} {A : VS} (hu : Has A u) (hv : ¬ Has A v) :
    A = adjoin u (tailOf u v A) := by
  apply vertexSet_ext
  intro x
  rw [adjoin_has, mem_tailOf]
  constructor
  · intro hx
    by_cases h : x = u
    · exact Or.inl h
    · exact Or.inr ⟨h, fun h' => hv (h' ▸ hx), hx⟩
  · rintro (rfl | ⟨_, _, h⟩)
    · exact hu
    · exact h

private theorem tailOf_comm (u v : V) (A : VS) : tailOf u v A = tailOf v u A := by
  unfold tailOf
  congr 1
  funext x
  apply propext
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₂, h₁, h₃⟩

/-- One reversal step on actual vertex sets. If the shifted family has common
    target u and contains all pure u-stars on a sufficiently large selected
    set U off the shifted pair, then the original family has a common point,
    either u or v. This does not assume the shifted sets are independent. -/
theorem reverse_bounded_shift_common {F : VS → Prop} {u v : V} {U : List V} {k : Nat}
    (huv : u ≠ v) (hU : U.Nodup) (huU : u ∉ U) (hvU : v ∉ U)
    (hSize : 2 * k + 1 ≤ U.length)
    (hRank : ∀ A, F A → card A ≤ k + 1)
    (hMeet : Intersecting F)
    (hCommon : ∀ A, ordinaryShift F u v A → Has A u)
    (hPure : ∀ S, PureTail U k S → ordinaryShift F u v (adjoin u S)) :
    (∀ A, F A → Has A u) ∨ ∀ A, F A → Has A v := by
  classical
  let active (S : List V) := S.Nodup ∧ u ∉ S ∧ v ∉ S ∧
    (F (adjoin u S) ∨ F (adjoin v S))
  let left (S : List V) := active S ∧ F (adjoin u S)
  let right (S : List V) := active S ∧ F (adjoin v S)
  have noNeither (A : VS) (hA : F A) (hnU : ¬ Has A u) (hnV : ¬ Has A v) : False :=
    hnU (hCommon A (Or.inr (Or.inr (Or.inr ⟨hnU, hnV, hA⟩))))
  have hPureActive (S : List V) (h : PureTail U k S) : active S := by
    have hu : u ∉ S := fun hn => huU (h.2.2 _ hn)
    have hv : v ∉ S := fun hn => hvU (h.2.2 _ hn)
    exact ⟨h.1, hu, hv, (left_fiber _ huv hu hv).mp (hPure _ h)⟩
  have hTailSize (S : List V) (h : active S) : S.length ≤ k := by
    obtain ⟨hn, hu, hv, hF⟩ := h
    rcases hF with hF | hF
    · have h' := hRank _ hF
      rw [card_adjoin hn hu] at h'
      omega
    · have h' := hRank _ hF
      rw [card_adjoin hn hv] at h'
      omega
  have hUnique (S : List V) (h : active S) :
      (left S ∨ right S) ∧ ¬ (left S ∧ right S) := by
    refine ⟨h.2.2.2.imp (fun hF => ⟨h, hF⟩) (fun hF => ⟨h, hF⟩), ?_⟩
    rintro ⟨hl, hr⟩
    have hs := (right_fiber F huv h.2.1 h.2.2.1).mpr ⟨hl.2, hr.2⟩
    simpa [huv, Ne.symm huv, h.2.1] using hCommon _ hs
  have hCross {S T : List V} (hS : active S) (hT : active T)
      (hd : TailDisjoint S T) (hl : F (adjoin u S)) (hr : F (adjoin v T)) : False := by
    obtain ⟨x, hx, hx'⟩ := hMeet hl hr
    rw [adjoin_has] at hx hx'
    rcases hx with rfl | hx
    · exact hx'.elim huv hT.2.1
    · rcases hx' with rfl | hx'
      · exact hS.2.2.1 hx
      · exact hd x hx hx'
  have one := one_side_of_tail_bound (oldLeft := left) (oldRight := right)
    hU hSize hPureActive hTailSize (fun _ h => h.1) (fun _ h => h.1) hUnique
    (fun {_ _} hs ht hd => ⟨fun h => hCross hs ht hd h.1.2 h.2.2,
      fun h => hCross ht hs hd.symm h.2.2 h.1.2⟩)
  rcases one with hLeft | hRight
  · right
    intro A hA
    apply Classical.byContradiction
    intro hn
    have hAu : Has A u := Classical.byContradiction (fun h => noNeither A hA h hn)
    let S := tailOf u v A
    have hf : F (adjoin u S) := eq_adjoin_tailOf hAu hn ▸ hA
    have hu : u ∉ S := fun h => (mem_tailOf.mp h).1 rfl
    have hv : v ∉ S := fun h => (mem_tailOf.mp h).2.1 rfl
    exact hLeft S ⟨⟨tailOf_nodup _ _ _, hu, hv, Or.inl hf⟩, hf⟩
  · left
    intro A hA
    apply Classical.byContradiction
    intro hn
    have hAv : Has A v := Classical.byContradiction (fun h => noNeither A hA hn h)
    let S := tailOf u v A
    have eq : A = adjoin v S := by
      rw [eq_adjoin_tailOf hAv hn, tailOf_comm v u]
    have hf : F (adjoin v S) := eq ▸ hA
    have hu : u ∉ S := fun h => (mem_tailOf.mp h).1 rfl
    have hv : v ∉ S := fun h => (mem_tailOf.mp h).2.1 rfl
    exact hRight S ⟨⟨tailOf_nodup _ _ _, hu, hv, Or.inr hf⟩, hf⟩

theorem reverse_ordinary_shift_common {F : VS → Prop} {u v : V} {U : List V} {k : Nat}
    (huv : u ≠ v) (hU : U.Nodup) (huU : u ∉ U) (hvU : v ∉ U)
    (hSize : 2*k+1 ≤ U.length)
    (hRank : ∀ A, F A → card A = k+1) (hMeet : Intersecting F)
    (hCommon : ∀ A, ordinaryShift F u v A → Has A u)
    (hPure : ∀ S, PureTail U k S → ordinaryShift F u v (adjoin u S)) :
    (∀ A, F A → Has A u) ∨ ∀ A, F A → Has A v :=
  reverse_bounded_shift_common huv hU huU hvU hSize (fun A hA => Nat.le_of_eq (hRank A hA))
    hMeet hCommon hPure

#print axioms reverse_bounded_shift_common
#print axioms reverse_ordinary_shift_common

end General.Strict
