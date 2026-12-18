module

/- SPDX-License-Identifier: MIT -/
public import General.StrictKneserMoments
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace General.Strict.Kneser

open Finset
open scoped BigOperators

variable {m : ℕ}

abbrev Vec (m : ℕ) := VertSet m → ℚ

def layerMono (r : ℕ) (S : VertSet m) : Vec m :=
  fun A => if A.card = r then monomial S A else 0

def degreeBelow (m r d : ℕ) : Submodule ℚ (Vec m) :=
  Submodule.span ℚ {f | ∃ S : VertSet m, S.card < d ∧ f = layerMono r S}

theorem layerMono_mem_degreeBelow {r d : ℕ} {S : VertSet m} (h : S.card < d) :
    layerMono r S ∈ degreeBelow m r d :=
  Submodule.subset_span ⟨S,h,rfl⟩

theorem degreeBelow_mono {r d e : ℕ} (h : d ≤ e) :
    degreeBelow m r d ≤ degreeBelow m r e :=
  Submodule.span_mono (fun _ ⟨S,hs,he⟩ => ⟨S,hs.trans_le h,he⟩)

/-- The disjoint average as a linear operator on the fixed rank layer.
    Vectors are extended by zero off the layer. -/
def operator (m r : ℕ) : Vec m →ₗ[ℚ] Vec m where
  toFun f A := if A.card = r then average r f A else 0
  map_add' f g := by
    funext A
    by_cases h : A.card = r
    · simp [h, average, Finset.sum_add_distrib, add_div]
    · simp [h]
  map_smul' c f := by
    funext A
    by_cases h : A.card = r
    · simp [h, average, ← Finset.mul_sum, mul_div_assoc]
    · simp [h]

theorem operator_apply (r : ℕ) (f : Vec m) (A : VertSet m) :
    operator m r f A = if A.card = r then average r f A else 0 := rfl

theorem average_layerMono (r : ℕ) (S A : VertSet m) :
    average r (layerMono r S) A = average r (monomial S) A := by
  unfold average
  congr 1
  apply Finset.sum_congr rfl
  intro B hB
  have hb := (Finset.mem_powersetCard.mp hB).2
  simp [layerMono,hb]

def eigenvalue (m r j : ℕ) : ℚ :=
  (-1 : ℚ)^j * ((r.descFactorial j : ℚ) / ((m-r).descFactorial j : ℚ))

def lowerTerms (r : ℕ) (S : VertSet m) : Vec m :=
  ∑ U ∈ S.powerset.erase S, ((-1 : ℚ)^U.card) • layerMono r U

theorem lowerTerms_mem {r : ℕ} (S : VertSet m) :
    lowerTerms r S ∈ degreeBelow m r S.card := by
  classical
  unfold lowerTerms
  apply Submodule.sum_mem
  intro U hU
  have hu := Finset.mem_erase.mp hU
  have hsub := Finset.mem_powerset.mp hu.2
  exact Submodule.smul_mem _ _ (layerMono_mem_degreeBelow
    (Finset.card_lt_card (lt_of_le_of_ne hsub hu.1)))

theorem operator_layerMono {r : ℕ} {S : VertSet m} (hj : S.card ≤ r) (hr : r ≤ m-r) :
    operator m r (layerMono r S) =
      eigenvalue m r S.card • layerMono r S +
      ((r.descFactorial S.card : ℚ) / ((m-r).descFactorial S.card : ℚ)) • lowerTerms r S := by
  classical
  funext A
  by_cases hA : A.card = r
  · have hh : r ≤ m-A.card := by simpa [hA] using hr
    have h := average_monomial_triangular (A:=A) hj hh
    simpa [operator_apply,hA,average_layerMono,layerMono,lowerTerms,eigenvalue,
      Finset.sum_apply,Pi.smul_apply] using h
  · simp [operator_apply,layerMono,lowerTerms,hA,Finset.sum_apply]

def shiftedOperator (m r j : ℕ) : Vec m →ₗ[ℚ] Vec m :=
  operator m r - eigenvalue m r j • LinearMap.id

theorem shiftedOperator_apply (r j : ℕ) (f : Vec m) :
    shiftedOperator m r j f = operator m r f - eigenvalue m r j • f := rfl

/-- On the quotient by lower degree, the operator acts by the scalar
    (-1)^j times the falling-factorial ratio. -/
theorem shiftedOperator_mem_degreeBelow {r j : ℕ} (hj : j ≤ r) (hr : r ≤ m-r)
    {f : Vec m} (hf : f ∈ degreeBelow m r (j+1)) :
    shiftedOperator m r j f ∈ degreeBelow m r j := by
  have hspan : degreeBelow m r (j+1) ≤
      (degreeBelow m r j).comap (shiftedOperator m r j) := by
    apply Submodule.span_le.mpr
    rintro g ⟨S,hS,rfl⟩
    change shiftedOperator m r j (layerMono r S) ∈ degreeBelow m r j
    have hs : S.card ≤ j := by omega
    rw [shiftedOperator_apply, operator_layerMono (hs.trans hj) hr]
    have hm : lowerTerms r S ∈ degreeBelow m r j :=
      (degreeBelow_mono hs) (lowerTerms_mem S)
    have hterm := Submodule.smul_mem (degreeBelow m r j)
      ((r.descFactorial S.card : ℚ) / ((m-r).descFactorial S.card : ℚ)) hm
    by_cases he : S.card = j
    · rw [← he, add_sub_cancel_left]
      exact he.symm ▸ hterm
    · have hmono : layerMono r S ∈ degreeBelow m r j :=
        layerMono_mem_degreeBelow (lt_of_le_of_ne hs he)
      exact Submodule.sub_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hmono) hterm)
        (Submodule.smul_mem _ _ hmono)
  exact hspan hf


def supportedOnLayer (m r : ℕ) : Submodule ℚ (Vec m) where
  carrier := {f | ∀ A : VertSet m, A.card ≠ r → f A = 0}
  add_mem' := by
    intro f g hf hg A hA
    exact show f A + g A = 0 from by rw [hf A hA,hg A hA]; simp
  zero_mem' := by intro A hA; rfl
  smul_mem' := by
    intro c f hf A hA
    exact show c * f A = 0 from by rw [hf A hA]; simp

theorem degreeBelow_supported {r j : ℕ} : degreeBelow m r j ≤ supportedOnLayer m r := by
  apply Submodule.span_le.mpr
  rintro f ⟨S,_,rfl⟩ A hA
  simp [layerMono,hA]

theorem inner_operator_right (r : ℕ) (f g : Vec m) :
    inner r f (operator m r g) = inner r f (average r g) := by
  unfold inner
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  rw [operator_apply, ite_eq_left (mem_uniformLayer.mp hA)]

theorem operator_selfAdjoint (r : ℕ) (f g : Vec m) :
    inner r (operator m r f) g = inner r f (operator m r g) := by
  calc
    _ = inner r (average r f) g := by
      unfold inner
      congr 1
      apply Finset.sum_congr rfl
      intro A hA
      rw [operator_apply, ite_eq_left (mem_uniformLayer.mp hA)]
    _ = inner r f (average r g) := (inner_average_selfAdjoint r f g).symm
    _ = _ := (inner_operator_right r f g).symm

theorem inner_sub_left (r : ℕ) (f g h : Vec m) :
    inner r (f-g) h = inner r f h - inner r g h := by
  simp [inner, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem inner_smul_left (r : ℕ) (c : ℚ) (f g : Vec m) :
    inner r (c • f) g = c * inner r f g := by
  simp [inner, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem inner_self_eq_zero {r : ℕ} {f : Vec m}
    (hr : r ≤ m) (hs : f ∈ supportedOnLayer m r) (hz : inner r f f = 0) : f = 0 := by
  have hn : (uniformLayer m r).card ≠ 0 := by
    rw [uniformLayer,Finset.card_powersetCard]
    simpa using Nat.ne_of_gt (Nat.choose_pos hr)
  have hc : ((uniformLayer m r).card : ℚ) ≠ 0 := by exact_mod_cast hn
  have hsum : (∑ A ∈ uniformLayer m r, f A * f A) = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hc
  funext A
  by_cases hA : A.card = r
  · have hm := Finset.single_le_sum (f := fun B => f B * f B)
      (fun B _ => mul_self_nonneg (f B)) (mem_uniformLayer.mpr hA)
    rw [hsum] at hm
    exact mul_self_eq_zero.mp (le_antisymm hm (mul_self_nonneg _))
  · exact hs A hA

/-- Each layer orthogonal to the preceding degree layer is an eigenspace
    for the disjoint-averaging operator, with the expected signed ratio. -/
theorem eigen_of_orthogonal_degree {r j : ℕ} {f : Vec m} (hj : j ≤ r) (hr : r ≤ m-r)
    (hf : f ∈ degreeBelow m r (j+1))
    (horth : ∀ g ∈ degreeBelow m r j, inner r f g = 0) :
    operator m r f = eigenvalue m r j • f := by
  let d := shiftedOperator m r j f
  have hd : d ∈ degreeBelow m r j := shiftedOperator_mem_degreeBelow hj hr hf
  have hTd : operator m r d ∈ degreeBelow m r j := by
    have hh := shiftedOperator_mem_degreeBelow hj hr (degreeBelow_mono (Nat.le_succ j) hd)
    rw [shiftedOperator_apply] at hh
    have hadd := (degreeBelow m r j).add_mem hh
      ((degreeBelow m r j).smul_mem (eigenvalue m r j) hd)
    rwa [sub_add_cancel] at hadd
  have hz : inner r d d = 0 := by
    change inner r (shiftedOperator m r j f) d = 0
    rw [shiftedOperator_apply, inner_sub_left, inner_smul_left, operator_selfAdjoint,
      horth _ hTd, horth _ hd]
    simp
  have hzero : d = 0 := inner_self_eq_zero (by omega) (degreeBelow_supported hd) hz
  change shiftedOperator m r j f = 0 at hzero
  rw [shiftedOperator_apply] at hzero
  exact sub_eq_zero.mp hzero


/-- Degree r already spans all functions on rank r. A rank-r monomial
    restricted to rank r is a point mass. -/
theorem degreeBelow_full_layer (m r : ℕ) :
    degreeBelow m r (r+1) = supportedOnLayer m r := by
  classical
  apply le_antisymm degreeBelow_supported
  intro f hf
  have he : f = ∑ S ∈ uniformLayer m r, f S • layerMono r S := by
    funext A
    rw [Finset.sum_apply]
    by_cases hA : A.card = r
    · have hmem : A ∈ uniformLayer m r := mem_uniformLayer.mpr hA
      rw [Finset.sum_eq_single A]
      · simp [Pi.smul_apply,layerMono,hA,monomial]
      · intro B hB hne
        have hn : ¬ B ⊆ A := by
          intro hsub
          exact hne (Finset.eq_of_subset_of_card_le hsub (by
            rw [hA,mem_uniformLayer.mp hB]))
        simp [Pi.smul_apply,layerMono,hA,monomial,hn]
      · exact fun h => False.elim (h hmem)
    · have hz : f A = 0 := hf A hA
      simp [Pi.smul_apply,layerMono,hA,hz]
  rw [he]
  apply Submodule.sum_mem
  intro S hS
  apply Submodule.smul_mem
  exact layerMono_mem_degreeBelow <| by rw [mem_uniformLayer.mp hS]; omega

@[simp] theorem degreeBelow_zero (m r : ℕ) : degreeBelow m r 0 = ⊥ := by
  rw [degreeBelow]
  simp


theorem inner_swap (r : ℕ) (f g : Vec m) : inner r f g = inner r g f := by
  simp only [inner, mul_comm]

theorem inner_add_left (r : ℕ) (f g h : Vec m) :
    inner r (f+g) h = inner r f h + inner r g h := by
  simp [inner, add_mul, Finset.sum_add_distrib, add_div]

/-- The uniform normalization of the dot product, as a bilinear form. -/
def uniformForm (m r : ℕ) : LinearMap.BilinForm ℚ (Vec m) where
  toFun f :=
    { toFun := inner r f
      map_add' := fun g h => by
        rw [inner_swap r f (g+h),inner_add_left,inner_swap r g f,inner_swap r h f]
      map_smul' := fun c g => by
        rw [inner_swap r f (c • g),inner_smul_left,inner_swap r g f]
        rfl }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    change inner r (f+g) h = inner r f h + inner r g h
    exact inner_add_left r f g h
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    change inner r (c • f) h = c * inner r f h
    exact inner_smul_left r c f h

theorem uniformForm_apply (r : ℕ) (f g : Vec m) :
    uniformForm m r f g = inner r f g := rfl

theorem degreeBelow_compl_orthogonal {r j : ℕ} (hr : r ≤ m) :
    IsCompl (degreeBelow m r j) ((uniformForm m r).orthogonal (degreeBelow m r j)) := by
  apply LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
  · intro f g h
    exact (inner_swap r g f).trans h
  · have aux (f : degreeBelow m r j) (hf : inner r f.val f.val = 0) : f = 0 :=
      Subtype.ext (inner_self_eq_zero hr (degreeBelow_supported f.property) hf)
    exact ⟨fun f hf => aux f (hf f), fun f hf => aux f (hf f)⟩

/-- Split any next-degree vector into its lower-degree component and an
    orthogonal next-degree component. -/
theorem degreeBelow_split_orthogonal {r j : ℕ} {f : Vec m}
    (hr : r ≤ m) (hf : f ∈ degreeBelow m r (j+1)) :
    ∃ a b : Vec m, a ∈ degreeBelow m r j ∧ b ∈ degreeBelow m r (j+1) ∧
      (∀ g ∈ degreeBelow m r j, inner r b g = 0) ∧ a+b = f := by
  have hc := degreeBelow_compl_orthogonal (j:=j) hr
  have hs : f ∈ degreeBelow m r j ⊔ (uniformForm m r).orthogonal (degreeBelow m r j) := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hs
  have hb' : b ∈ degreeBelow m r (j+1) := by
    have hh := (degreeBelow m r (j+1)).sub_mem hf
      (degreeBelow_mono (Nat.le_succ j) ha)
    rwa [← hab, add_comm a b, add_sub_cancel_right] at hh
  exact ⟨a,b,ha,hb',fun g hg => (inner_swap r b g).trans (hb g hg),hab⟩

/-- A fixed-rank vector is a sum of the orthogonal degree components;
    each component is an eigenvector with its degree's signed ratio. -/
theorem exists_degree_components {r d : ℕ} {f : Vec m}
    (hr : r ≤ m-r) (hd : d ≤ r+1) (hf : f ∈ degreeBelow m r d) :
    ∃ w : ℕ → Vec m,
      (∀ j < d, w j ∈ degreeBelow m r (j+1) ∧
        operator m r (w j) = eigenvalue m r j • w j ∧
        (∀ g ∈ degreeBelow m r j, inner r (w j) g = 0)) ∧
      (∀ i j, i < j → j < d → inner r (w j) (w i) = 0) ∧
      (∑ j ∈ range d, w j) = f := by
  classical
  induction d generalizing f with
  | zero =>
    have hzero : f = 0 := by simpa using hf
    exact ⟨fun _ => 0, fun j hj => False.elim (Nat.not_lt_zero j hj),
      fun _ j _ hj => False.elim (Nat.not_lt_zero j hj), by simp [hzero]⟩
  | succ d ih =>
    obtain ⟨a,b,ha,hb,horth,hab⟩ := degreeBelow_split_orthogonal (by omega) hf
    obtain ⟨v,hv,horthv,hvsum⟩ := ih (f:=a) (by omega) ha
    let w : ℕ → Vec m := fun j => if j = d then b else v j
    refine ⟨w, ?_, ?_, ?_⟩
    · intro j hj
      by_cases he : j = d
      · subst j
        simpa [w] using ⟨hb, eigen_of_orthogonal_degree (by omega) hr hb horth, horth⟩
      · simpa [w,he] using hv j (by omega)
    · intro i j hij hj
      by_cases he : j = d
      · subst j
        have hne : i ≠ d := by omega
        have hh := degreeBelow_mono (show i+1 ≤ d by omega) (hv i hij).1
        simpa [w,hne] using horth (v i) hh
      · have hi : i ≠ d := by omega
        simpa [w,he,hi] using horthv i j hij (by omega)
    · rw [Finset.sum_range_succ]
      rw [show w d = b by simp [w]]
      have hh : (∑ j ∈ range d, w j) = ∑ j ∈ range d, v j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ d := ne_of_lt (Finset.mem_range.mp hj)
        simp [w,hne]
      rw [hh,hvsum,hab]

theorem exists_uniform_spectral_decomposition {r : ℕ} {f : Vec m}
    (hr : r ≤ m-r) (hf : f ∈ supportedOnLayer m r) :
    ∃ w : ℕ → Vec m,
      (∀ j ≤ r, w j ∈ degreeBelow m r (j+1) ∧
        operator m r (w j) = eigenvalue m r j • w j ∧
        (∀ g ∈ degreeBelow m r j, inner r (w j) g = 0)) ∧
      (∀ i j, i < j → j ≤ r → inner r (w j) (w i) = 0) ∧
      (∑ j ∈ range (r+1), w j) = f := by
  rw [← degreeBelow_full_layer] at hf
  simpa only [Nat.lt_succ_iff] using exists_degree_components hr (d:=r+1) le_rfl hf

#print axioms eigen_of_orthogonal_degree
#print axioms exists_uniform_spectral_decomposition
#print axioms degreeBelow_full_layer

end General.Strict.Kneser
