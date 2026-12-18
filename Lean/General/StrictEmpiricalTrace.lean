module

/- SPDX-License-Identifier: MIT -/
public import General.StrictAmbientLaw

@[expose] public section

namespace General.Strict.Transfer

open scoped BigOperators

variable {α β γ : Type*}
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def empiricalWeight (D : Finset γ) (g : γ → Finset β) (X : Finset β) : ℚ := by
  classical
  exact ((D.filter (fun a => g a = X)).card : ℚ) / D.card

theorem empirical_eventMass (D : Finset γ) (g : γ → Finset β)
    (B I O : Finset β) (hB : ∀ a ∈ D, g a ⊆ B) (E : Finset β → Prop) :
    eventMass B (empiricalWeight D g) I O E =
      ((D.filter (fun a => Compatible I O (g a) ∧ E (g a))).card : ℚ) / D.card := by
  classical
  unfold eventMass empiricalWeight
  let C := B.powerset.filter (fun X => Compatible I O X ∧ E X)
  have he : C.biUnion (fun X => D.filter (fun a => g a = X)) =
      D.filter (fun a => Compatible I O (g a) ∧ E (g a)) := by
    ext a
    simp only [C,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨X,⟨_,hC⟩,hD,rfl⟩
      exact ⟨hD,hC⟩
    · rintro ⟨hD,hC⟩
      exact ⟨g a,⟨hB a hD,hC⟩,hD,rfl⟩
  have hd : (C : Set (Finset β)).PairwiseDisjoint (fun X => D.filter (fun a => g a = X)) := by
    intro X _ Y _ hxy
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hxy ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  rw [← he,Finset.card_biUnion hd,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  exact (Finset.sum_filter _ _).symm

theorem empirical_totalMass (D : Finset γ) (g : γ → Finset β)
    (B I O : Finset β) (hB : ∀ a ∈ D, g a ⊆ B) :
    totalMass B (empiricalWeight D g) I O =
      ((D.filter (fun a => Compatible I O (g a))).card : ℚ) / D.card := by
  unfold totalMass
  rw [empirical_eventMass D g B I O hB]
  simp

theorem empirical_normalized (D : Finset γ) (g : γ → Finset β) (B : Finset β)
    (hB : ∀ a ∈ D, g a ⊆ B) (hD : 0 < D.card) :
    totalMass B (empiricalWeight D g) ∅ ∅ = 1 := by
  classical
  have hZ : (D.card : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
  rw [empirical_totalMass D g B ∅ ∅ hB]
  simp [Compatible,hZ]

theorem empirical_support (D : Finset γ) (g : γ → Finset β) (r : ℕ)
    (hR : ∀ a ∈ D, (g a).card ≤ r) (X : Finset β) (hX : r < X.card) :
    empiricalWeight D g X = 0 := by
  classical
  have hE : D.filter (fun a => g a = X) = ∅ := by
    ext a
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    rintro ⟨ha,he⟩
    exact (not_lt_of_ge (he ▸ hR a ha)) hX
  simp [empiricalWeight,hE]

noncomputable def encodedGround (B : Finset α) (e : ↥B ↪ β) : Finset β := B.attach.map e

noncomputable def encodeTrace (B : Finset α) (e : ↥B ↪ β) (T : Finset α) : Finset β := by
  classical
  exact (B.attach.filter (fun x => x.val ∈ T)).map e

noncomputable def decodeTrace (B : Finset α) (e : ↥B ↪ β) (X : Finset β) : Finset α := by
  classical
  exact (B.attach.filter (fun x => e x ∈ X)).map ⟨Subtype.val,Subtype.val_injective⟩

theorem encodeTrace_subset (B : Finset α) (e : ↥B ↪ β) (T : Finset α) :
    encodeTrace B e T ⊆ encodedGround B e := by
  classical
  intro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map.mpr ⟨a,Finset.mem_attach _ _,rfl⟩

theorem decodeTrace_subset (B : Finset α) (e : ↥B ↪ β) (X : Finset β) :
    decodeTrace B e X ⊆ B := by
  classical
  intro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
  exact a.property

theorem mem_encodeTrace (B : Finset α) (e : ↥B ↪ β) (T : Finset α) (a : ↥B) :
    e a ∈ encodeTrace B e T ↔ a.val ∈ T := by
  classical
  rw [encodeTrace,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    exact (e.injective he) ▸ (Finset.mem_filter.mp hx).2
  · intro h
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,h⟩,rfl⟩

theorem mem_decodeTrace (B : Finset α) (e : ↥B ↪ β) (X : Finset β) (a : ↥B) :
    a.val ∈ decodeTrace B e X ↔ e a ∈ X := by
  classical
  rw [decodeTrace,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    exact (Subtype.ext he : x = a) ▸ (Finset.mem_filter.mp hx).2
  · intro h
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,h⟩,rfl⟩

theorem decode_encodeTrace (B : Finset α) (e : ↥B ↪ β) (T : Finset α) (hT : T ⊆ B) :
    decodeTrace B e (encodeTrace B e T) = T := by
  classical
  ext x
  by_cases hx : x ∈ B
  · exact (mem_decodeTrace B e _ ⟨x,hx⟩).trans (mem_encodeTrace B e T ⟨x,hx⟩)
  · exact ⟨fun h => (hx (decodeTrace_subset B e _ h)).elim,fun h => (hx (hT h)).elim⟩

theorem encode_decodeTrace (B : Finset α) (e : ↥B ↪ β) (X : Finset β)
    (hX : X ⊆ encodedGround B e) : encodeTrace B e (decodeTrace B e X) = X := by
  classical
  ext x
  by_cases hx : x ∈ encodedGround B e
  · obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact (mem_encodeTrace B e _ a).trans (mem_decodeTrace B e X a)
  · exact ⟨fun h => (hx (encodeTrace_subset B e _ h)).elim,fun h => (hx (hX h)).elim⟩

theorem encodeTrace_card (B : Finset α) (e : ↥B ↪ β) (T : Finset α) (hT : T ⊆ B) :
    (encodeTrace B e T).card = T.card := by
  classical
  rw [encodeTrace,Finset.card_map]
  let sub : ↥B ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (B.attach.filter (fun x => x.val ∈ T)).map sub = T := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (Finset.mem_filter.mp ha).2
    · intro hx
      exact ⟨⟨x,hT hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hx⟩,rfl⟩
  rw [← Finset.card_map sub,he]

theorem decodeTrace_card (B : Finset α) (e : ↥B ↪ β) (X : Finset β)
    (hX : X ⊆ encodedGround B e) :
    (decodeTrace B e X).card = X.card := by
  rw [← encodeTrace_card B e _ (decodeTrace_subset B e X),encode_decodeTrace B e X hX]

theorem encodeTrace_compatible (B : Finset α) (e : ↥B ↪ β) (I O : Finset β) (T : Finset α)
    (hI : I ⊆ encodedGround B e) (hO : O ⊆ encodedGround B e) :
    Compatible I O (encodeTrace B e T) ↔ Compatible (decodeTrace B e I) (decodeTrace B e O) T := by
  constructor
  · rintro ⟨hi,ho⟩
    constructor
    · intro x hx
      let a : ↥B := ⟨x,decodeTrace_subset B e _ hx⟩
      exact (mem_encodeTrace B e T a).mp (hi ((mem_decodeTrace B e I a).mp hx))
    · apply Finset.disjoint_left.mpr
      intro x hx ht
      let a : ↥B := ⟨x,decodeTrace_subset B e _ hx⟩
      exact Finset.disjoint_left.mp ho ((mem_decodeTrace B e O a).mp hx)
        ((mem_encodeTrace B e T a).mpr ht)
  · rintro ⟨hi,ho⟩
    constructor
    · intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp (hI hx)
      exact (mem_encodeTrace B e T a).mpr (hi ((mem_decodeTrace B e I a).mpr hx))
    · apply Finset.disjoint_left.mpr
      intro x hx ht
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp (hO hx)
      exact Finset.disjoint_left.mp ho ((mem_decodeTrace B e O a).mpr hx)
        ((mem_encodeTrace B e T a).mp ht)

theorem decodeTrace_insert (B : Finset α) (e : ↥B ↪ β) (I : Finset β) (a : ↥B) :
    decodeTrace B e (insert (e a) I) = insert a.val (decodeTrace B e I) := by
  classical
  ext x
  by_cases hx : x ∈ B
  · let z : ↥B := ⟨x,hx⟩
    rw [mem_decodeTrace B e _ z,Finset.mem_insert,Finset.mem_insert,mem_decodeTrace B e I z]
    exact or_congr_left (e.injective.eq_iff.trans Subtype.ext_iff)
  · have h1 : x ∉ decodeTrace B e (insert (e a) I) := fun h => hx (decodeTrace_subset B e _ h)
    have h2 : x ∉ decodeTrace B e I := fun h => hx (decodeTrace_subset B e _ h)
    have h3 : x ≠ a.val := fun h => hx (h.symm ▸ a.property)
    simp [h1,h2,h3]

#print axioms empirical_eventMass
#print axioms encode_decodeTrace
#print axioms encodeTrace_compatible

end General.Strict.Transfer
