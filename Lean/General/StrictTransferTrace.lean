module

/- SPDX-License-Identifier: MIT -/
public import General.StrictUniformLemma
public import General.StrictTransferArithmetic

@[expose] public section

namespace General.Strict.Transfer

open Finset
open Kneser

variable {m : ℕ}

def IncreasingOn (B : VertSet m) (E : VertSet m → Prop) : Prop :=
  ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ B → E X → E Y

noncomputable def traceLayer (B : VertSet m) (E : VertSet m → Prop) (r : ℕ) :
    Finset (VertSet m) := by
  classical
  exact (uniformLayer m r).filter (fun X => E (X ∩ B))

@[simp] theorem mem_traceLayer {B : VertSet m} {E : VertSet m → Prop}
    {r : ℕ} {X : VertSet m} :
    X ∈ traceLayer B E r ↔ X.card = r ∧ E (X ∩ B) := by
  classical
  simp [traceLayer]

theorem traceLayer_intersects {B : VertSet m} {E : VertSet m → Prop} {r : ℕ}
    (h : ∀ X ⊆ B, ∀ Y ⊆ B, E X → E Y → ¬ Disjoint X Y) :
    ∀ X ∈ traceLayer B E r, ∀ Y ∈ traceLayer B E r, ¬ Disjoint X Y := by
  intro X hx Y hy hd
  exact h _ Finset.inter_subset_right _ Finset.inter_subset_right
    (mem_traceLayer.mp hx).2 (mem_traceLayer.mp hy).2
    (hd.mono Finset.inter_subset_left Finset.inter_subset_left)

/-- Swapping a selected dummy point for an actual coordinate never
    removes any element of B from the trace. -/
theorem trace_subset_swap_of_dummy {B X : VertSet m} {d i : Fin m}
    (hd : d ∉ B) (hdX : d ∈ X) :
    X ∩ B ⊆ X.map (Equiv.swap d i).toEmbedding ∩ B := by
  classical
  intro a ha
  obtain ⟨haX,haB⟩ := Finset.mem_inter.mp ha
  refine Finset.mem_inter.mpr ⟨?_,haB⟩
  have haD : a ≠ d := fun he => hd (he ▸ haB)
  by_cases haI : a = i
  · subst a
    exact Finset.mem_map.mpr ⟨d,hdX,Equiv.swap_apply_left _ _⟩
  · exact Finset.mem_map.mpr ⟨a,haX,Equiv.swap_apply_of_ne_of_ne haD haI⟩

theorem dummy_le_selected_count {B : VertSet m} {E : VertSet m → Prop} {r : ℕ}
    (hInc : IncreasingOn B E) {d i : Fin m} (hd : d ∉ B) :
    starCount (traceLayer B E r) d ≤ starCount (traceLayer B E r) i := by
  classical
  let V := traceLayer B E r
  let e := (Equiv.swap d i).toEmbedding
  let em := (Finset.mapEmbedding e).toEmbedding
  have h : (V.filter (d ∈ ·)).map em ⊆ V.filter (i ∈ ·) := by
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hXV,hdX⟩ := Finset.mem_filter.mp hx
    obtain ⟨hcard,hE⟩ := mem_traceLayer.mp hXV
    change X.map e ∈ V.filter (i ∈ ·)
    refine Finset.mem_filter.mpr ⟨mem_traceLayer.mpr ⟨by simpa using hcard, ?_⟩, ?_⟩
    · exact hInc (trace_subset_swap_of_dummy hd hdX) Finset.inter_subset_right hE
    · exact Finset.mem_map.mpr ⟨d,hdX,Equiv.swap_apply_left _ _⟩
  have hh := Finset.card_le_card h
  rw [Finset.card_map] at hh
  exact hh

theorem maximizing_trace_star {B : VertSet m} {E : VertSet m → Prop} {r : ℕ}
    (hB : B.Nonempty) (hInc : IncreasingOn B E) :
    ∃ i ∈ B, ∀ j, starDensity r (traceLayer B E r) j ≤ starDensity r (traceLayer B E r) i := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image B (starCount (traceLayer B E r)) hB
  refine ⟨i,hi,?_⟩
  intro j
  have h : starCount (traceLayer B E r) j ≤ starCount (traceLayer B E r) i := by
    by_cases hj : j ∈ B
    · exact hm j hj
    · exact dummy_le_selected_count (i:=i) hInc hj
  unfold starDensity
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- Every trace member of size at most r avoiding i would yield an r-set
    test member also avoiding i, by padding in the ambient complement. -/
theorem trace_common_of_zero_outside {B : VertSet m} {E : VertSet m → Prop} {r : ℕ}
    (hInc : IncreasingOn B E) (hr : r < m) (i : Fin m)
    (hG : antiStarDensity r (traceLayer B E r) i = 0) :
    ∀ X ⊆ B, X.card ≤ r → E X → i ∈ X := by
  classical
  have hden : ((m-1).choose r : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show r ≤ m-1 by omega))
  have hz : antiStarCount (traceLayer B E r) i = 0 := by
    unfold antiStarDensity at hG
    have := (div_eq_zero_iff.mp hG).resolve_right hden
    exact_mod_cast this
  intro X hXB hrX hEX
  by_contra hXi
  have hxc : r-X.card ≤ ((insert i X)ᶜ : VertSet m).card := by
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_insert_of_notMem hXi]
    omega
  obtain ⟨Y,hY,hYc⟩ := Finset.exists_subset_card_eq hxc
  have hd : Disjoint X Y := Finset.disjoint_left.mpr
    fun a ha hay => (Finset.mem_compl.mp (hY hay)) (Finset.mem_insert_of_mem ha)
  have hc : (X∪Y).card = r := by rw [Finset.card_union_of_disjoint hd,hYc]; omega
  have hi : i ∉ X ∪ Y := by
    simp only [Finset.mem_union,not_or]
    exact ⟨hXi,fun hy => (Finset.mem_compl.mp (hY hy)) (Finset.mem_insert_self _ _)⟩
  have hE : E ((X∪Y) ∩ B) :=
    hInc (fun _ hx => Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx,hXB hx⟩) Finset.inter_subset_right hEX
  have hp : 0 < antiStarCount (traceLayer B E r) i := by
    apply Finset.card_pos.mpr
    exact ⟨X∪Y, Finset.mem_filter.mpr ⟨mem_traceLayer.mpr ⟨hc,hE⟩,hi⟩⟩
  omega

#print axioms maximizing_trace_star
#print axioms trace_common_of_zero_outside


/-- Transfer's qualitative equality conclusion, using the two conditional
    comparisons as input. The stochastic comparison itself is separate. -/
theorem transfer_from_conditional_comparison (r N : ℕ) (hr : 2 ≤ r) (hN : 2*r ≤ N)
    (B : VertSet ((r+N-1)+1)) (hB : B.Nonempty)
    (E : VertSet ((r+N-1)+1) → Prop) (hInc : IncreasingOn B E)
    (hInt : ∀ X ⊆ B, ∀ Y ⊆ B, E X → E Y → ¬ Disjoint X Y)
    (p : Fin ((r+N-1)+1) → ℚ) (q best : ℚ)
    (hbest : best < 1) (hmax : ∀ j ∈ B, p j ≤ best)
    (heta : (1-best)*max (2*(r : ℚ)/(5*N-4*r+6)) ((r : ℚ)/(N+2*r+1)) ≤ best)
    (hCompare : ∀ j ∈ B,
      q ≤ p j*starDensity r (traceLayer B E r) j+(1-p j)*antiStarDensity r (traceLayer B E r) j) :
    q ≤ best ∧ (q = best → ∃ j ∈ B, ∀ X ⊆ B, X.card ≤ r → E X → j ∈ X) := by
  let F := traceLayer B E r
  let m₀ := (r+N-1)+1
  obtain ⟨i,hi,hMax⟩ := maximizing_trace_star (r:=r) hB hInc
  let D := starDensity r F i
  let G := antiStarDensity r F i
  let η := max (2*(r : ℚ)/(5*N-4*r+6)) ((r : ℚ)/(N+2*r+1))
  have hrlt : r < m₀ := by dsimp [m₀]; omega
  have hF : ∀ X ∈ F, X.card = r := fun X hX => (mem_traceLayer.mp hX).1
  have hInt' : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y := traceLayer_intersects hInt
  have hD : D ≤ 1 := Uniform.starDensity_le_one F hF i (by omega)
  have h0 : 0 < r := by omega
  have hOverall : density r F ≤ D := density_le_maxStarDensity h0 hrlt hF i hMax
  have hPartition := density_partition h0 hrlt hF i
  change density r F = ((r : ℚ)/m₀)*D+(((m₀ : ℚ)-r)/m₀)*G at hPartition
  have hDG : G ≤ D := by
    let a := (r : ℚ)/m₀
    let b := ((m₀ : ℚ)-r)/m₀
    have hm : (m₀ : ℚ) ≠ 0 := by exact_mod_cast (show m₀ ≠ 0 by omega)
    have hmr : (r : ℚ) < m₀ := by exact_mod_cast hrlt
    have hb : 0 < b := div_pos (by linarith) (by linarith)
    have hsum : a+b = 1 := by dsimp [a,b]; field_simp; ring
    change density r F = a*D+b*G at hPartition
    rw [hPartition] at hOverall
    apply le_of_mul_le_mul_left _ hb
    nlinarith only [hOverall,show a*D+b*D = D by rw [← add_mul,hsum,one_mul]]
  obtain ⟨hU,hUs⟩ := Uniform.strict_uniform_layer r N hr hN F hF hInt' i hMax
  obtain ⟨hq,hqeq⟩ := General.Strict.transfer_scalar (hmax i hi) hbest hDG hD
    (hCompare i hi) hU hUs heta
  refine ⟨hq, fun h => ⟨i,hi,?_⟩⟩
  have hG0 : G = 0 := General.Strict.outside_zero_of_full (hqeq h)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hU
  exact trace_common_of_zero_outside hInc hrlt i hG0

#print axioms transfer_from_conditional_comparison

end General.Strict.Transfer
