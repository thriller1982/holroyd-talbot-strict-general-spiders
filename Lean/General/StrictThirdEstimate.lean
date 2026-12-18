module

/- SPDX-License-Identifier: MIT -/
public import General.StrictKneserTriples
public import General.StrictUniformCoordinates

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

theorem layerMono_mul (r : ℕ) (S T : VertSet m) :
    layerMono r S * layerMono r T = layerMono r (S ∪ T) := by
  funext A
  by_cases h : A.card = r
  · by_cases hs : S ⊆ A <;> by_cases ht : T ⊆ A <;>
      simp [Pi.mul_apply, layerMono, monomial, h, Finset.union_subset_iff, hs, ht]
  · simp [Pi.mul_apply, layerMono, h]

/-- Degrees add under pointwise multiplication of the layer polynomials. -/
theorem degreeBelow_mul {r a b : ℕ} {f g : Vec m}
    (hf : f ∈ degreeBelow m r (a+1)) (hg : g ∈ degreeBelow m r (b+1)) :
    f * g ∈ degreeBelow m r (a+b+1) := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨S,hs,rfl⟩ := hx
    obtain ⟨T,ht,rfl⟩ := hy
    rw [layerMono_mul]
    exact layerMono_mem_degreeBelow <| by
      have hh := Finset.card_union_le (s:=S) (t:=T)
      omega
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ h1 h2 =>
    rw [add_mul]
    exact Submodule.add_mem _ h1 h2
  | add_right x y z _ _ _ h1 h2 =>
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  | smul_left c x y _ _ h =>
    have he : (c • x) * y = c • (x*y) := by
      ext A
      simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [he]
    exact Submodule.smul_mem _ _ h
  | smul_right c x y _ _ h =>
    have he : x * (c • y) = c • (x*y) := by
      ext A
      simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ h

theorem inner_unit_sq (r : ℕ) (L : Vec m) :
    inner r (unitVec m r) (L * L) = inner r L L := by
  unfold inner
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  simp [Pi.mul_apply, unitVec_apply_of_mem hA]

theorem layerFamilyVec_nonneg (r : ℕ) (F : Finset (VertSet m)) (A : VertSet m) :
    0 ≤ layerFamilyVec r F A := by
  by_cases h : A.card = r <;> by_cases hm : A ∈ F <;>
    simp [layerFamilyVec, familyIndicator, h, hm]

/-- Exact weighted Cauchy–Schwarz instance, proved by averaging a square. -/
theorem family_weighted_square_bound {r : ℕ} (F : Finset (VertSet m)) (L : Vec m)
    (hα : 0 < density r F) :
    (inner r (layerFamilyVec r F) L)^2 / density r F ≤
      inner r (layerFamilyVec r F) (L*L) := by
  let f := layerFamilyVec r F
  let q := inner r f L / density r F
  have hnon : 0 ≤ inner r f ((L - q • unitVec m r) * (L - q • unitVec m r)) := by
    unfold inner
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro A _
    exact mul_nonneg (layerFamilyVec_nonneg _ _ _)
      (mul_self_nonneg ((L - q • unitVec m r) A))
  have he : inner r f ((L - q • unitVec m r) * (L - q • unitVec m r)) =
      inner r f (L*L) - (2*q)*inner r f L + q*q*density r F := by
    unfold density inner
    calc
      _ = (∑ A ∈ uniformLayer m r,
          (f A * (L A * L A) - (2*q) * (f A * L A) + q*q*(f A * unitVec m r A))) /
            (uniformLayer m r).card := by
        congr 1
        apply Finset.sum_congr rfl
        intro A hA
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          unitVec_apply_of_mem hA]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, add_div, sub_div, mul_div_assoc, mul_div_assoc]
        rfl
  have hq : q * density r F = inner r f L :=
    Rat.div_mul_cancel (ne_of_gt hα)
  have heq : q * inner r f L = (inner r f L)^2 / density r F := by
    unfold q
    ring
  rw [he] at hnon
  change _ ≤ inner r f (L*L)
  have hq' := congrArg (q * ·) hq
  grind

/-- For the verified degree-one projection, the mixed first moment is its
    squared norm. -/
theorem projected_first_moment {r : ℕ} (h0 : 0 < r) (hr : r < m) (f : Vec m) :
    let L := coordLinear r (projectionWeights r f)
    inner r f L = inner r L L := by
  let L := coordLinear r (projectionWeights r f)
  have spec := degree_one_projection_spec h0 hr f
  change inner r f L = inner r L L
  have hres := spec.2.2 L spec.1
  have horth := spec.2.1 (unitVec m r)
    (layerMono_mem_degreeBelow (S := ∅) (by simp))
  rw [inner_sub_left,inner_sub_left,inner_smul_left,
    inner_swap r (unitVec m r) L,horth,mul_zero,sub_zero] at hres
  exact sub_eq_zero.mp hres

/-- Solve the scalar inequality obtained by the nonnegative triple test
    and the weighted square bound. -/
theorem solve_third_scalar {α W E b s l : ℚ}
    (hW : 0 < W) (hl : 0 ≤ l)
    (hCS : W^2/α ≤ E)
    (hTri : E + 2*(α*W-s*b*W+l*(E-α*W-b*W)) ≤ W) :
    W/α-α ≤ (1-3*α+2*(s+l)*b)/(1+2*l) := by
  have hp : 0 < 1+2*l := by grind
  have hc := mul_le_mul_of_nonneg_left hCS hp.le
  have hin : (1+2*l)*(W/α-α)*W ≤ (1-3*α+2*(s+l)*b)*W := by
    have hh : W^2/α = W/α*W := by ring
    rw [hh] at hc
    grind
  have hh := Rat.le_of_mul_le_mul_right hin hW
  apply Rat.le_of_mul_le_mul_left _ hp
  rw [mul_comm (1+2*l) (_ / _), Rat.div_mul_cancel (ne_of_gt hp)]
  exact hh

/-- The actual third uniform-layer estimate. The scalar β is linked to
    the degree-one component of the projected square and W to the
    verified degree-one component of the family indicator. -/
theorem uniform_third_estimate {r : ℕ} (F : Finset (VertSet m))
    (hr3 : 3 ≤ r) (hm : 3*r ≤ m)
    (hF : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B)
    (hα : 0 < density r F)
    (hW : 0 < inner r (coordLinear r (projectionWeights r (layerFamilyVec r F)))
      (coordLinear r (projectionWeights r (layerFamilyVec r F)))) :
    let f := layerFamilyVec r F
    let L := coordLinear r (projectionWeights r f)
    let W := inner r L L
    let α := density r F
    ∃ Q₁ : Vec m,
      Q₁ ∈ degreeBelow m r 2 ∧
      (∀ g ∈ degreeBelow m r 1, inner r Q₁ g = 0) ∧
      (∀ g ∈ degreeBelow m r 2, inner r ((L*L) - W • unitVec m r - Q₁) g = 0) ∧
      W/α-α ≤ (1-3*α+2*(fallingRatio (m-r) r 1+fallingRatio (m-r) r 2) *
        (inner r f Q₁ / W))/(1+2*fallingRatio (m-r) r 2) := by
  classical
  let f := layerFamilyVec r F
  let L := coordLinear r (projectionWeights r f)
  let W := inner r L L
  let α := density r F
  let Q := L * L
  let s := fallingRatio (m-r) r 1
  let l := fallingRatio (m-r) r 2
  have hr : r ≤ m-r := by omega
  have hQ : Q ∈ degreeBelow m r 3 := degreeBelow_mul (a:=1) (b:=1)
    (coordLinear_mem _) (coordLinear_mem _)
  obtain ⟨w, hw, _, hsum⟩ := exists_degree_components (r:=r) hr (d:=3) (by omega) hQ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  have hunit1 : unitVec m r ∈ degreeBelow m r 1 :=
    layerMono_mem_degreeBelow (S:=∅) (by simp)
  have h0 : w 0 = W • unitVec m r := by
    have hh := (hw 0 (by decide)).1
    rw [degreeBelow_one,Submodule.mem_span_singleton] at hh
    obtain ⟨c,hc⟩ := hh
    have hmean : inner r Q (unitVec m r) = c := by
      rw [← hsum, inner_add_left, inner_add_left,
        (hw 1 (by decide)).2.2 _ hunit1,
        (hw 2 (by decide)).2.2 _ (degreeBelow_mono (by decide : 1 ≤ 2) hunit1),
        ← hc,inner_smul_left,inner_unit_self (by omega : r ≤ m)]
      ring
    have he : inner r Q (unitVec m r) = W :=
      (inner_swap _ _ _).trans (inner_unit_sq r L)
    rw [← he, hmean, hc]
  have hsQ : Q - W • unitVec m r - w 1 = w 2 := by
    rw [← hsum, h0]
    abel
  have horth2 : ∀ g ∈ degreeBelow m r 2, inner r (Q - W • unitVec m r - w 1) g = 0 := by
    rw [hsQ]
    exact (hw 2 (by decide)).2.2
  refine ⟨w 1, (hw 1 (by decide)).1, (hw 1 (by decide)).2.2,horth2,?_⟩
  let E := inner r f Q
  let b := inner r f (w 1)/W
  have hbW : b*W = inner r f (w 1) := Rat.div_mul_cancel (ne_of_gt hW)
  have hmeanf : inner r f (unitVec m r) = α := rfl
  have hadd (x y : Vec m) : inner r f (x+y) = inner r f x + inner r f y := by
    rw [inner_swap r f (x+y),inner_add_left,inner_swap r x f,inner_swap r y f]
  have hE : E = α*W + b*W + inner r f (w 2) := by
    change inner r f Q = _
    rw [← hsum, hadd, hadd, h0, inner_smul_right, hmeanf, ← hbW]
    ring
  have he0 : eigenvalue m r 0 = 1 := by simp [eigenvalue]
  have he1 : eigenvalue m r 1 = -s := by simp [s,eigenvalue,fallingRatio]
  have he2 : eigenvalue m r 2 = l := by
    unfold l eigenvalue fallingRatio
    rw [show (-1 : ℚ)^2 = 1 by decide,one_mul]
  have hT : inner r f (operator m r Q) = α*W-s*b*W+l*(E-α*W-b*W) := by
    have hop : operator m r Q = (1:ℚ) • w 0 + (-s) • w 1 + l • w 2 := by
      rw [← hsum, map_add, map_add,
        (hw 0 (by decide)).2.1, (hw 1 (by decide)).2.1, (hw 2 (by decide)).2.1, he0,he1,he2]
    have h2 : inner r f (w 2) = E-α*W-b*W := by grind
    rw [hop, hadd, hadd, inner_smul_right, inner_smul_right, inner_smul_right,
      h0, inner_smul_right, hmeanf, ← hbW, h2]
    ring
  have hCS : W^2/α ≤ E := by
    have hh := family_weighted_square_bound F L hα
    change (inner r f L)^2 / α ≤ E at hh
    rw [show inner r f L = W from projected_first_moment (by omega) (by omega) f] at hh
    exact hh
  have hTri : E + 2*(α*W-s*b*W+l*(E-α*W-b*W)) ≤ W := by
    have hh := intersecting_triple_mixed_moment hm F hF Q
      (fun A _ => show 0 ≤ L A * L A from mul_self_nonneg _)
    change E + 2 * inner r f (operator m r Q) ≤ inner r (unitVec m r) Q at hh
    rw [hT, show inner r (unitVec m r) Q = W from inner_unit_sq r L] at hh
    exact hh
  exact solve_third_scalar hW (fallingRatio_nonneg _ _ _) hCS hTri

#print axioms intersecting_triple_mixed_moment
#print axioms uniform_third_estimate

end General.Strict.Kneser
