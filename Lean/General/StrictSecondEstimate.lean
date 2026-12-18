module

/- SPDX-License-Identifier: MIT -/
public import General.StrictArrayBound

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

theorem edgeMono_eq_product (r : ℕ) (i j : Fin m) :
    edgeMono r i j = coordVec r i * coordVec r j := by
  rw [edgeMono, coordVec, coordVec, layerMono_mul]
  congr 1

@[simp] theorem edgeMono_diag (r : ℕ) (i : Fin m) : edgeMono r i i = coordVec r i := by
  simp [edgeMono, coordVec]

theorem edgePoly_sub (r : ℕ) (A B : EdgeArray m) :
    edgePoly r (fun i j => A i j - B i j) = edgePoly r A - edgePoly r B := by
  unfold edgePoly
  simp only [sub_smul, Finset.sum_sub_distrib]

theorem square_edge_poly (r : ℕ) (w : Fin m → ℚ) :
    coordLinear r w * coordLinear r w =
      edgePoly r (squareArray w) + coordLinear r (fun i => (w i)^2) := by
  classical
  have he (i j : Fin m) :
      (w i*w j) • edgeMono r i j =
      (squareArray w i j) • edgeMono r i j + (if j = i then w i^2 • coordVec r i else 0) := by
    by_cases h : j = i
    · subst j
      simp [squareArray, pow_two]
    · simp [squareArray, h, Ne.symm h]
  rw [coordLinear_square_expand]
  simp_rw [← edgeMono_eq_product, he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem vertex_edge_poly (r : ℕ) (a : Fin m → ℚ) :
    edgePoly r (vertexArray a) = (2*((r : ℚ)-1)) • coordLinear r a := by
  classical
  have he (i j : Fin m) :
      vertexArray a i j • edgeMono r i j =
      a i • edgeMono r i j + a j • edgeMono r j i -
        (if j = i then (2*a i) • coordVec r i else 0) := by
    by_cases h : j = i
    · subst j
      rw [vertexArray, ite_eq_left rfl, edgeMono_diag, zero_smul]
      simp only [ite_true, ← add_smul]
      rw [two_mul, sub_self]
    · simp [vertexArray, h, Ne.symm h, add_smul, edgeMono_eq_product, mul_comm]
  unfold edgePoly
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a j • edgeMono r j i)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.smul_sum]
  have hrow (i : Fin m) : (∑ j, edgeMono r i j) = (r : ℚ) • coordVec r i := by
    simp_rw [edgeMono_eq_product]
    rw [← Finset.mul_sum, sum_coordVec]
    funext X
    by_cases h : X.card = r
    · simp [unitVec_apply_of_mem (mem_uniformLayer.mpr h), mul_comm]
    · simp [coordVec, layerMono, h]
  simp_rw [hrow, smul_comm (a _) (r : ℚ)]
  rw [← Finset.smul_sum]
  unfold coordLinear
  rw [show (2*((r : ℚ)-1)) = (r : ℚ) + r - 2 by ring, sub_smul, add_smul]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]

theorem second_square_projection_spec {r : ℕ} (hr : 3 ≤ r) (hm : 3*r ≤ m)
    (w : Fin m → ℚ) :
    let L := coordLinear r w
    let Q₂ := edgePoly r (centeredArray (squareArray w))
    Q₂ ∈ degreeBelow m r 3 ∧
    (∀ g ∈ degreeBelow m r 2, inner r Q₂ g = 0) ∧
    L*L-Q₂ ∈ degreeBelow m r 2 := by
  let A := squareArray w
  let B := centeredArray A
  let C := vertexArray (arrayCenterWeights A)
  change edgePoly r B ∈ degreeBelow m r 3 ∧
    (∀ g ∈ degreeBelow m r 2, inner r (edgePoly r B) g = 0) ∧
    coordLinear r w * coordLinear r w - edgePoly r B ∈ degreeBelow m r 2
  have hD (i : Fin m) : A i i = 0 := by simp [A, squareArray]
  refine ⟨edgePoly_degree _, edgePoly_orthogonal_below_two (by omega) (by omega)
    (centeredArray_symmetric (squareArray_symmetric w)) (centeredArray_diag hD)
    (centeredArray_row_zero A (by omega)), ?_⟩
  rw [square_edge_poly]
  have hb : edgePoly r B = edgePoly r A - edgePoly r C := edgePoly_sub r A C
  rw [hb]
  change edgePoly r A + coordLinear r (fun i => w i^2) - (edgePoly r A - edgePoly r C) ∈ _
  rw [show edgePoly r A + coordLinear r (fun i => w i^2) - (edgePoly r A - edgePoly r C) =
      coordLinear r (fun i => w i^2) + edgePoly r C by abel,
      show C = vertexArray (arrayCenterWeights A) from rfl, vertex_edge_poly]
  exact Submodule.add_mem _ (coordLinear_mem _) (Submodule.smul_mem _ _ (coordLinear_mem _))

#print axioms second_square_projection_spec

theorem inner_add_right (r : ℕ) (f g h : Vec m) :
    inner r f (g+h) = inner r f g + inner r f h := by
  rw [inner_swap r f (g+h), inner_add_left, inner_swap r g f, inner_swap r h f]

theorem inner_sub_right (r : ℕ) (f g h : Vec m) :
    inner r f (g-h) = inner r f g - inner r f h := by
  rw [inner_swap r f (g-h), inner_sub_left, inner_swap r g f, inner_swap r h f]

theorem uniform_inner_cauchy {r : ℕ} (hr : r ≤ m) (x y : Vec m)
    (hy : y ∈ supportedOnLayer m r) :
    (inner r x y)^2 ≤ inner r x x * inner r y y := by
  have hn := inner_self_nonneg r y
  by_cases hz : inner r y y = 0
  · have hY := inner_self_eq_zero hr hy hz
    subst y
    simp [inner]
  · have hpos : 0 < inner r y y := lt_of_le_of_ne hn (Ne.symm hz)
    let c := inner r x y / inner r y y
    have hc : c * inner r y y = inner r x y := Rat.div_mul_cancel hz
    have h := inner_self_nonneg r (x - c • y)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_swap r y x] at h
    have hs := mul_nonneg h hpos.le
    have he := congrArg (fun q : ℚ => q * inner r x y) hc
    have ht := congrArg (fun q : ℚ => q * (c * inner r y y)) hc
    nlinarith only [hs, he, ht]

/-- Rational form of the second uniform-layer spectral inequality.
    It avoids a real square root: either the difference is nonpositive
    or its square is bounded by twice the second-degree energy. -/
theorem uniform_second_estimate {r : ℕ} (F : Finset (VertSet m))
    (hr : 3 ≤ r) (hm : 3*r ≤ m) (hα : 0 < density r F)
    (hW : 0 < inner r (coordLinear r (projectionWeights r (layerFamilyVec r F)))
                       (coordLinear r (projectionWeights r (layerFamilyVec r F)))) :
    let f := layerFamilyVec r F
    let L := coordLinear r (projectionWeights r f)
    let W := inner r L L
    let α := density r F
    let Q₁ := coordLinear r (projectionWeights r (L*L))
    let β := inner r f Q₁ / W
    ∃ F₂ : Vec m, F₂ ∈ degreeBelow m r 3 ∧
      (∀ g ∈ degreeBelow m r 2, inner r F₂ g = 0) ∧
      (∀ g ∈ degreeBelow m r 3, (∀ a ∈ degreeBelow m r 2, inner r g a = 0) →
        inner r f g = inner r F₂ g) ∧
      (W/α-α ≤ β ∨ (W/α-α-β)^2 ≤ 2*inner r F₂ F₂) := by
  intro f L W α Q₁ β
  let w := projectionWeights r f
  let Q₂ := edgePoly r (centeredArray (squareArray w))
  have hrm : r ≤ m := by omega
  have hrlt : r < m := by omega
  obtain ⟨hQ₂, ho₂, hd₂⟩ := second_square_projection_spec hr hm w
  change Q₂ ∈ degreeBelow m r 3 at hQ₂
  change ∀ g ∈ degreeBelow m r 2, inner r Q₂ g = 0 at ho₂
  change L*L-Q₂ ∈ degreeBelow m r 2 at hd₂
  obtain ⟨hQ₁, _, ho₁⟩ := degree_one_projection_spec (by omega : 0 < r) hrlt (L*L)
  have hemean : uniformMean r (L*L) = W := inner_unit_sq r L
  rw [hemean] at ho₁
  change Q₁ ∈ degreeBelow m r 2 at hQ₁
  change ∀ g ∈ degreeBelow m r 2, inner r (L*L-W • unitVec m r-Q₁) g = 0 at ho₁
  have hu : unitVec m r ∈ degreeBelow m r 2 :=
    layerMono_mem_degreeBelow (S:=∅) (by simp)
  have hdecomp : L*L = W • unitVec m r + Q₁ + Q₂ := by
    let D := L*L-W • unitVec m r-Q₁-Q₂
    have hD : D ∈ degreeBelow m r 2 := by
      rw [show D = (L*L-Q₂)-W • unitVec m r-Q₁ by dsimp [D]; abel]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ hd₂ (Submodule.smul_mem _ _ hu)) hQ₁
    have hDD : inner r D D = 0 := by
      change inner r (L*L-W • unitVec m r-Q₁-Q₂) D = 0
      rw [inner_sub_left, ho₁ D hD, ho₂ D hD, sub_zero]
    have hz := inner_self_eq_zero hrm (degreeBelow_supported hD) hDD
    dsimp [D] at hz
    rw [sub_eq_zero] at hz
    have he : L*L - (W • unitVec m r+Q₁+Q₂) = 0 := by
      rw [show L*L-(W • unitVec m r+Q₁+Q₂) = L*L-W • unitVec m r-Q₁-Q₂ by abel, hz, sub_self]
    exact sub_eq_zero.mp he
  have hp := degreeBelow_compl_orthogonal (j:=3) hrm
  have hf : f ∈ degreeBelow m r 3 ⊔ (uniformForm m r).orthogonal (degreeBelow m r 3) := by
    rw [hp.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨V,hV,U,hU,hVU⟩ := Submodule.mem_sup.mp hf
  obtain ⟨V₁,F₂,hV₁,hF₂,hoF₂,hFE⟩ := degreeBelow_split_orthogonal hrm hV
  have hpair (g : Vec m) (hg : g ∈ degreeBelow m r 3)
      (horth : ∀ a ∈ degreeBelow m r 2, inner r g a = 0) :
      inner r f g = inner r F₂ g := by
    rw [← hVU, ← hFE, inner_add_left, inner_add_left]
    have hh : inner r U g = 0 := (inner_swap r U g).trans (hU g hg)
    rw [hh, inner_swap r V₁ g, horth V₁ hV₁, zero_add, add_zero]
  refine ⟨F₂,hF₂,hoF₂,hpair,?_⟩
  have hCS := family_weighted_square_bound F L hα
  change (inner r f L)^2 / α ≤ inner r f (L*L) at hCS
  rw [show inner r f L = W from projected_first_moment (by omega) hrlt f,
    hdecomp, inner_add_right, inner_add_right, inner_smul_right, hpair Q₂ hQ₂ ho₂] at hCS
  have hmean : inner r f (unitVec m r) = α := rfl
  have hβ : β*W = inner r f Q₁ := Rat.div_mul_cancel (ne_of_gt hW)
  rw [hmean, ← hβ] at hCS
  by_cases ht : W/α-α ≤ β
  · exact Or.inl ht
  · right
    let x := W/α-α-β
    have hx : 0 < x := by dsimp [x]; linarith
    have hwx : x*W ≤ inner r F₂ Q₂ := by
      rw [show x*W = W^2/α-W*α-β*W by dsimp [x]; ring]
      linarith
    have hc := uniform_inner_cauchy hrm F₂ Q₂ (degreeBelow_supported hQ₂)
    have hB : inner r Q₂ Q₂ ≤ 2*W^2 :=
      second_square_norm_bound hr hm (projectionWeights_sum_zero (by omega) f)
    have hM := mul_le_mul_of_nonneg_left hB (inner_self_nonneg r F₂)
    have hs := pow_le_pow_left₀ (mul_nonneg hx.le hW.le) hwx 2
    have hh := hs.trans (hc.trans hM)
    rw [mul_pow, show inner r F₂ F₂ * (2*W^2) = (2*inner r F₂ F₂)*W^2 by ring] at hh
    exact le_of_mul_le_mul_right hh (sq_pos_of_pos hW)

#print axioms uniform_second_estimate

end General.Strict.Kneser
