module

/- SPDX-License-Identifier: MIT -/
public import General.StrictActualCap

@[expose] public section

namespace General.Strict

open PairSeat
open PathRates Transfer
open scoped BigOperators

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell
noncomputable local instance : DecidableEq VS := Classical.decEq _

theorem encodedTrace_MarginalCap_at (b : TraceBranch ell) (r : ℕ) (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InStrictRange ell r) {n : ℕ} (hn : n = spiderComparisonSize ell r)
    (e : ↥(selectedFinset ell) ↪ Fin n) :
    MarginalCap Finset.univ (encodedGround (selectedFinset ell) e) r
      (empiricalWeight (familyFinset (b.ambient r))
        (fun A => encodeTrace (selectedFinset ell) e (selectTrace A))) := by
  subst n
  exact encodedTrace_MarginalCap b r hm hl hr e

theorem decodeTrace_mono {α β : Type*} (B : Finset α) (e : ↥B ↪ β) {X Y : Finset β}
    (h : X ⊆ Y) : decodeTrace B e X ⊆ decodeTrace B e Y := by
  intro x hx
  let a : ↥B := ⟨x,decodeTrace_subset B e X hx⟩
  exact (mem_decodeTrace B e Y a).mpr (h ((mem_decodeTrace B e X a).mp hx))

theorem empirical_marginal_point (b : TraceBranch ell) (r n : ℕ)
    (e : ↥(selectedFinset ell) ↪ Fin n) (x : ↥(selectedFinset ell)) :
    totalMass (encodedGround (selectedFinset ell) e)
      (empiricalWeight (familyFinset (b.ambient r)) (fun A => encodeTrace (selectedFinset ell) e (selectTrace A)))
      {e x} ∅ = (marginalCount (b.ambient r) x.val : ℚ) / familyCard (b.ambient r) := by
  classical
  rw [empirical_totalMass _ _ _ _ _ (fun A _ => encodeTrace_subset _ _ _),familyFinset_card,
    marginalCount,← familyFinset_card (fun A => b.ambient r A ∧ Has A x.val)]
  congr 2
  apply congrArg Finset.card
  ext A
  simp [Compatible,mem_encodeTrace,selectTrace_mem,(mem_selectedFinset x.val).mp x.property]

theorem selectedTrace_card_le (A : VS) : (selectTrace A).card ≤ card A := by
  have hh : selectTrace A ⊆ asFiniteSet A := fun _ hx =>
    mem_asFiniteSet.mpr (selectTrace_mem _ _ |>.mp hx).2
  rw [← asFiniteSet_card]
  exact Finset.card_le_card hh

noncomputable def ambientEventCount (b : TraceBranch ell) (r : ℕ) (E : Finset V → Prop) : ℕ :=
  familyCard (fun A => b.ambient r A ∧ E (selectTrace A))

theorem actual_strict_transfer (b : TraceBranch ell) (r : ℕ) (hr3 : 3 ≤ r)
    (hm : 0 < m) (hl : ∀ i, 0 < ell i) (hr : InStrictRange ell r)
    (E : Finset V → Prop)
    (hInc : ∀ ⦃X Y : Finset V⦄, X ⊆ Y → Y ⊆ selectedFinset ell → E X → E Y)
    (hInt : ∀ X ⊆ selectedFinset ell, ∀ Y ⊆ selectedFinset ell, E X → E Y → ¬ Disjoint X Y) :
    ambientEventCount b r E ≤ bestMarginalCount b r ∧
      (ambientEventCount b r E = bestMarginalCount b r →
        ∃ x ∈ selectedVertices ell, ∀ T ⊆ selectedFinset ell, T.card ≤ r → E T → x ∈ T) := by
  classical
  let B := selectedFinset ell
  let n := ∑ i, ell i
  let M := spiderComparisonSize ell r
  let N := M-r
  let m₀ := (r+N-1)+1
  let D := familyFinset (b.ambient r)
  let Z := familyCard (b.ambient r)
  let p := (bestMarginalCount b r : ℚ) / Z
  have h4 : 4*r ≤ n := n_ge_four_rank hm hl hr
  obtain ⟨hM,hBM,_,_⟩ := comparisonAmbient_bounds (A:=B.card) h4
  change 3*r ≤ M at hM
  change B.card ≤ M at hBM
  have hN : 2*r ≤ N := by dsimp [N]; omega
  have hm₀ : m₀ = M := by dsimp [m₀,N]; omega
  have hEM : Fintype.card ↥B ≤ Fintype.card (Fin m₀) := by simpa [hm₀] using hBM
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hEM
  let B₀ := encodedGround B e
  let g := fun A => encodeTrace B e (selectTrace A)
  let w := empiricalWeight D g
  let E₀ : Finset (Fin m₀) → Prop := fun X => E (decodeTrace B e X)
  have hB := selectedFinset_nonempty hm hl hr (by omega)
  have hB₀ : B₀.Nonempty := by
    obtain ⟨x,hx⟩ := hB
    exact ⟨e ⟨x,hx⟩, Finset.mem_map.mpr ⟨_,Finset.mem_attach _ _,rfl⟩⟩
  have hInc₀ : IncreasingOn B₀ E₀ := by
    intro X Y hXY hY hX
    exact hInc (decodeTrace_mono B e hXY) (decodeTrace_subset B e Y) hX
  have hInt₀ : ∀ X ⊆ B₀, ∀ Y ⊆ B₀, E₀ X → E₀ Y → ¬ Disjoint X Y := by
    intro X hX Y hY ex ey hd
    exact hInt _ (decodeTrace_subset _ _ _) _ (decodeTrace_subset _ _ _) ex ey
      (decodeTrace_disjoint B e hd)
  have hZpos : 0 < Z := Nat.zero_lt_of_lt (bestMarginalCount_lt b r hm hl hr (by omega))
  have hZ : 0 < (Z : ℚ) := by exact_mod_cast hZpos
  have hn : ∀ X ⊆ B₀, 0 ≤ w X := fun X _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSupp : ∀ X ⊆ B₀, r < X.card → w X = 0 := by
    intro X _ hX
    apply empirical_support D g r _ X hX
    intro A hA
    rw [show (g A).card = (selectTrace A).card from encodeTrace_card _ e _ (selectTrace_sub A)]
    exact (selectedTrace_card_le A).trans_eq (b.ambient_rank r (mem_familyFinset.mp hA))
  have hNorm : totalMass B₀ w ∅ ∅ = 1 :=
    empirical_normalized D g B₀ (fun A _ => encodeTrace_subset B e _)
      ((familyFinset_card (b.ambient r)).symm ▸ hZpos)
  have hCap : MarginalCap Finset.univ B₀ r w := encodedTrace_MarginalCap_at b r hm hl hr hm₀ e
  have hp : p < 1 := by
    apply (div_lt_iff₀ hZ).mpr
    rw [one_mul]
    exact_mod_cast bestMarginalCount_lt b r hm hl hr (by omega)
  have hmax : ∀ i ∈ B₀, totalMass B₀ w {i} ∅ ≤ p := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    rw [show totalMass B₀ w {e x} ∅ = _ from empirical_marginal_point b r m₀ e x]
    have hMx := bestMarginalCount_bounds b r x.val ((mem_selectedFinset _).mp x.property)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hMx) hZ.le
  have hMarg : (r : ℚ)/((n : ℚ)+1) ≤ p := by
    have hh := bestMarginalCount_lower b r hm hl
    rw [allVertices_card_formula] at hh
    have hQ : (Z : ℚ) * r ≤ ((n : ℚ)+1) * (bestMarginalCount b r : ℚ) := by
      exact_mod_cast hh
    unfold p
    have hP : (0 : ℚ) < (n : ℚ)+1 := by positivity
    apply (div_le_div_iff₀ hP hZ).mpr
    simpa [mul_comm] using hQ
  have heta := ambient_transfer_threshold (A:=B.card) (show 0 < r by omega) h4
    (div_nonneg (Nat.cast_nonneg _) hZ.le : 0 ≤ p) hMarg
  have hTransfer := strict_transfer r N hr3 hN B₀ hB₀ E₀ hInc₀ hInt₀ w p hn hSupp hNorm hCap hp hmax heta
  have hEvent : eventMass B₀ w ∅ ∅ E₀ = (ambientEventCount b r E : ℚ) / Z := by
    rw [empirical_eventMass D g B₀ ∅ ∅ (fun A _ => encodeTrace_subset B e _)]
    change (↑(D.filter (fun a => Compatible ∅ ∅ (g a) ∧ E₀ (g a))).card : ℚ) / D.card = _
    rw [show D.card = Z from familyFinset_card _]
    unfold ambientEventCount
    rw [← familyFinset_card]
    congr 2
    apply congrArg Finset.card
    ext A
    simp only [D,Finset.mem_filter,mem_familyFinset,Compatible,Finset.empty_subset,Finset.disjoint_empty_left,
      true_and,E₀,g,decode_encodeTrace B e (selectTrace A) (selectTrace_sub A)]
  change eventMass B₀ w ∅ ∅ E₀ ≤ p ∧ _ at hTransfer
  refine ⟨?_,?_⟩
  · have hh := hTransfer.1
    rw [hEvent] at hh
    exact_mod_cast (div_le_div_iff_of_pos_right hZ).mp hh
  · intro he
    have hEq : eventMass B₀ w ∅ ∅ E₀ = p := by rw [hEvent,he]
    obtain ⟨i,hi,hAll⟩ := hTransfer.2 hEq
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    refine ⟨x.val,(mem_selectedFinset _).mp x.property,fun T hT hTr hE => ?_⟩
    have hDec : E₀ (encodeTrace B e T) := by
      change E (decodeTrace B e (encodeTrace B e T))
      rw [decode_encodeTrace B e T hT]
      exact hE
    have hIn := hAll (encodeTrace B e T) (encodeTrace_subset B e T)
      ((encodeTrace_card B e T hT).trans_le hTr) hDec
    exact (mem_encodeTrace B e T x).mp hIn

#print axioms actual_strict_transfer

end General.Strict
