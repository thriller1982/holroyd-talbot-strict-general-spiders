module

/- SPDX-License-Identifier: MIT -/
public import General.StrictEmpiricalTrace

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates Transfer
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

noncomputable def spiderComparisonSize (ell : Fin m → ℕ) (r : ℕ) : ℕ :=
  comparisonAmbient (∑ i, ell i) (selectedFinset ell).card r

theorem conditional_insert_subset (F : VS → Prop) (H E : Finset V) (x : V) :
    conditionalFamilyFinset F (insert x H) E ⊆ conditionalFamilyFinset F H E := by
  intro A hA
  rw [conditionalFamilyFinset,mem_familyFinset] at hA ⊢
  exact ⟨hA.1,fun y hy => hA.2.1 (Finset.mem_insert_of_mem hy),hA.2.2⟩

theorem conditional_count_above_rank (b : TraceBranch ell) (r : ℕ) (H E : Finset V)
    (h : r < H.card) : conditionalFamilyFinset (b.ambient r) H E = ∅ := by
  ext A
  simp only [conditionalFamilyFinset,mem_familyFinset,Finset.notMem_empty,iff_false]
  rintro ⟨hF,hH,_⟩
  have hh : selectTrace A ⊆ asFiniteSet A := fun x hx =>
    mem_asFiniteSet.mpr (selectTrace_mem A x |>.mp hx).2
  have hC := Finset.card_le_card (hH.trans hh)
  rw [asFiniteSet_card,b.ambient_rank r hF] at hC
  omega

theorem actual_conditional_cap (b : TraceBranch ell) (r : ℕ) (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InStrictRange ell r)
    (H E : Finset V) (x : V)
    (hH : H ⊆ selectedFinset ell) (hE : E ⊆ selectedFinset ell) (hd : Disjoint H E)
    (hx : x ∈ selectedFinset ell) (hxH : x ∉ H) (hxE : x ∉ E)
    (hHR : H.card ≤ r) (hM : H.card + E.card < spiderComparisonSize ell r) :
    ((conditionalFamilyFinset (b.ambient r) (insert x H) E).card : ℚ) ≤
      ((r-H.card : ℕ) : ℚ) / ((spiderComparisonSize ell r-H.card-E.card : ℕ) : ℚ) *
        ((conditionalFamilyFinset (b.ambient r) H E).card : ℚ) := by
  by_cases hh : H.card = r
  · have hC : r < (insert x H).card := by rw [Finset.card_insert_of_notMem hxH,hh]; omega
    rw [conditional_count_above_rank b r _ _ hC,Finset.card_empty,Nat.cast_zero,hh]
    simp
  by_cases hD : 0 < (conditionalFamilyFinset (b.ambient r) H E).card
  · have hP := actual_conditional_rate b r hm hl hr H E x hH hE hd hx hxH hxE (by omega) hD
    have hZ : 0 < ((conditionalFamilyFinset (b.ambient r) H E).card : ℚ) := by exact_mod_cast hD
    apply (div_le_iff₀ hZ).mp
    refine hP.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast
      (show 0 < spiderComparisonSize ell r - H.card - E.card by omega)) ?_)
    rw [Nat.cast_sub (show E.card ≤ spiderComparisonSize ell r-H.card by omega),
      Nat.cast_sub (show H.card ≤ spiderComparisonSize ell r by omega),forestWidth_cast_finsetSum,
      selectedSum,forestWidth_cast_finsetSum,← selectedFinset_card_formula]
    exact floor_le_targetBound _ _ _ _ _
  · have hZ : (conditionalFamilyFinset (b.ambient r) H E).card = 0 := by omega
    have hS := Finset.card_le_card (conditional_insert_subset (b.ambient r) H E x)
    rw [hZ] at hS
    rw [show (conditionalFamilyFinset (b.ambient r) (insert x H) E).card = 0 by omega,hZ]
    simp

theorem decodeTrace_disjoint {α β : Type*} (B : Finset α) (e : ↥B ↪ β)
    {I O : Finset β} (h : Disjoint I O) :
    Disjoint (decodeTrace B e I) (decodeTrace B e O) := by
  apply Finset.disjoint_left.mpr
  intro x hxI hxO
  let y : ↥B := ⟨x,decodeTrace_subset B e I hxI⟩
  exact Finset.disjoint_left.mp h ((mem_decodeTrace B e I y).mp hxI)
    ((mem_decodeTrace B e O y).mp hxO)

theorem encodedTrace_totalMass (b : TraceBranch ell) (r n : ℕ)
    (e : ↥(selectedFinset ell) ↪ Fin n) (I O : Finset (Fin n))
    (hI : I ⊆ encodedGround (selectedFinset ell) e) (hO : O ⊆ encodedGround (selectedFinset ell) e) :
    totalMass (encodedGround (selectedFinset ell) e)
      (empiricalWeight (familyFinset (b.ambient r)) (fun A => encodeTrace (selectedFinset ell) e (selectTrace A))) I O =
      ((conditionalFamilyFinset (b.ambient r) (decodeTrace (selectedFinset ell) e I)
        (decodeTrace (selectedFinset ell) e O)).card : ℚ) / familyCard (b.ambient r) := by
  classical
  rw [empirical_totalMass _ _ _ _ _ (fun A _ => encodeTrace_subset _ _ _),familyFinset_card]
  congr 2
  apply congrArg Finset.card
  ext A
  rw [Finset.mem_filter,mem_familyFinset,conditionalFamilyFinset,mem_familyFinset,
    encodeTrace_compatible _ _ _ _ _ hI hO]
  rfl

theorem encodedTrace_MarginalCap (b : TraceBranch ell) (r : ℕ) (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InStrictRange ell r)
    (e : ↥(selectedFinset ell) ↪ Fin (spiderComparisonSize ell r)) :
    MarginalCap Finset.univ (encodedGround (selectedFinset ell) e) r
      (empiricalWeight (familyFinset (b.ambient r))
        (fun A => encodeTrace (selectedFinset ell) e (selectTrace A))) := by
  classical
  intro I O hI hO hd hR hRem i hi
  obtain ⟨hiB,hiN⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hiB
  have hiI : e a ∉ I := fun h => hiN (Finset.mem_union_left _ h)
  have hiO : e a ∉ O := fun h => hiN (Finset.mem_union_right _ h)
  rw [encodedTrace_totalMass b r _ e (insert (e a) I) O (Finset.insert_subset_iff.mpr ⟨
    Finset.mem_map.mpr ⟨a,Finset.mem_attach _ _,rfl⟩,hI⟩) hO,
    encodedTrace_totalMass b r _ e I O hI hO]
  have hInsert :
      decodeTrace (selectedFinset ell) e (insert (e a) I) =
        insert a.val (decodeTrace (selectedFinset ell) e I) := by
    ext x
    by_cases hx : x ∈ selectedFinset ell
    · let z : ↥(selectedFinset ell) := ⟨x,hx⟩
      change z.val ∈ decodeTrace _ e (insert (e a) I) ↔ z.val ∈ insert a.val (decodeTrace _ e I)
      rw [mem_decodeTrace _ e _ z,Finset.mem_insert,Finset.mem_insert,mem_decodeTrace _ e I z]
      exact or_congr_left (e.injective.eq_iff.trans Subtype.ext_iff)
    · have h1 : x ∉ decodeTrace (selectedFinset ell) e (insert (e a) I) :=
        fun h => hx (decodeTrace_subset _ e _ h)
      have h2 : x ∉ decodeTrace (selectedFinset ell) e I :=
        fun h => hx (decodeTrace_subset _ e _ h)
      have h3 : x ≠ a.val := fun h => hx (h.symm ▸ a.property)
      simp [h1,h2,h3]
  rw [hInsert]
  let H := decodeTrace (selectedFinset ell) e I
  let E := decodeTrace (selectedFinset ell) e O
  have hHc : H.card = I.card := decodeTrace_card _ e I hI
  have hEc : E.card = O.card := decodeTrace_card _ e O hO
  have hU : (Finset.univ \ (I ∪ O)).card = spiderComparisonSize ell r - H.card - E.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint hd,
      Finset.card_univ,Fintype.card_fin,hHc,hEc]
    omega
  have hSize : H.card+E.card < spiderComparisonSize ell r := by
    rw [hU,← hHc] at hRem
    omega
  have h := actual_conditional_cap b r hm hl hr H E a.val
    (decodeTrace_subset _ _ _) (decodeTrace_subset _ _ _) (decodeTrace_disjoint _ e hd)
    a.property (fun h => hiI ((mem_decodeTrace _ e I a).mp h))
    (fun h => hiO ((mem_decodeTrace _ e O a).mp h)) (hHc.symm ▸ hR) hSize
  unfold hitChance
  rw [hU,← hHc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

#print axioms encodedTrace_MarginalCap

end General.Strict
