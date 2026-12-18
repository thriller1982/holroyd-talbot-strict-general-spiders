module

/- SPDX-License-Identifier: MIT -/
public import General.StrictRunWords
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace General.Strict.RunWords

open Finset

variable {α : Type*} [LinearOrder α]

/-- A pair of right letters cannot lie in one contiguous occupied run. -/
def RightSeparated (Left Right : Finset α) : Prop :=
  ∀ x ∈ Right, ∀ y ∈ Right, x < y → ∃ z, x < z ∧ z < y ∧ z ∉ Left ∧ z ∉ Right

/-- Right positions cannot be consecutive in the ordered list of missing
    left positions. -/
def MissingSeparated (Left Right : Finset α) : Prop :=
  ∀ x ∈ Right, ∀ y ∈ Right, x < y → ∃ z, x < z ∧ z < y ∧ z ∉ Left

theorem rightSeparated_iff_missing (Left Right : Finset α) :
    RightSeparated Left Right ↔ MissingSeparated Left Right := by
  constructor
  · exact fun h x hx y hy hxy =>
      (h x hx y hy hxy).imp (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.1⟩)
  · intro h x hx y hy hxy
    let T := Right.filter (fun a => x < a)
    have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hy,hxy⟩
    let w := T.min' ⟨y,hyT⟩
    have hw := Finset.mem_filter.mp (Finset.min'_mem T ⟨y,hyT⟩)
    have hwy : w ≤ y := Finset.min'_le T y hyT
    obtain ⟨z,hxz,hzw,hzL⟩ := h x hx w hw.1 hw.2
    exact ⟨z,hxz,hzw.trans_le hwy,hzL,fun hz => (not_lt_of_ge
      (Finset.min'_le T z (Finset.mem_filter.mpr ⟨hz,hxz⟩))) hzw⟩

variable {b : ℕ}

def GapRankIndependent {n : ℕ} (R : Finset (Fin n)) : Prop :=
  ∀ i ∈ R, ∀ j ∈ R, i < j → i.val+1 < j.val

noncomputable def gapOrder (L : Finset (Fin b)) : Fin (Lᶜ : Finset (Fin b)).card ↪o Fin b :=
  (Lᶜ : Finset (Fin b)).orderEmbOfFin rfl

theorem gapOrder_mem (L : Finset (Fin b)) (i : Fin (Lᶜ : Finset (Fin b)).card) :
    gapOrder L i ∉ L := by
  exact Finset.mem_compl.mp ((Lᶜ : Finset (Fin b)).orderEmbOfFin_mem rfl i)

theorem gapOrder_exists {L : Finset (Fin b)} {q : Fin b} (h : q ∉ L) :
    ∃ i, gapOrder L i = q := by
  have hh : q ∈ (Lᶜ : Finset (Fin b)) := Finset.mem_compl.mpr h
  change q ∈ ((Lᶜ : Finset (Fin b)) : Set (Fin b)) at hh
  rw [← Finset.range_orderEmbOfFin (Lᶜ : Finset (Fin b)) rfl] at hh
  exact hh

theorem separated_mapped_gaps (L : Finset (Fin b)) (R : Finset (Fin (Lᶜ : Finset (Fin b)).card)) :
    MissingSeparated L (R.map (gapOrder L).toEmbedding) ↔ GapRankIndependent R := by
  constructor
  · intro h i hi j hj hij
    let e := gapOrder L
    have hxy : e i < e j := e.strictMono hij
    obtain ⟨z,hiz,hzj,hz⟩ := h (e i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
      (e j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩) hxy
    obtain ⟨q,rfl⟩ := gapOrder_exists hz
    have h1 : i < q := e.lt_iff_lt.mp hiz
    have h2 : q < j := e.lt_iff_lt.mp hzj
    have h1' : i.val < q.val := h1
    have h2' : q.val < j.val := h2
    omega
  · intro h x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    let e := gapOrder L
    have hij : i < j := e.lt_iff_lt.mp hxy
    have hgap := h i hi j hj hij
    let z : Fin (Lᶜ : Finset (Fin b)).card := ⟨i.val+1,by have := j.isLt; omega⟩
    refine ⟨e z,e.strictMono (show i.val < z.val by dsimp [z]; omega),
      e.strictMono (show z.val < j.val from hgap),gapOrder_mem L z⟩

/-- Ordered reindexing of the missing-left list identifies permitted right
    sets with independent sets of an ordinary path on its length. -/
theorem trace_gap_bijection (L R : Finset (Fin b)) (hDis : Disjoint L R) :
    RightSeparated L R ↔ ∃ S : Finset (Fin (Lᶜ : Finset (Fin b)).card),
      R = S.map (gapOrder L).toEmbedding ∧ GapRankIndependent S ∧ S.card = R.card := by
  classical
  constructor
  · intro h
    let S := Finset.univ.filter (fun z => gapOrder L z ∈ R)
    have hm : R = S.map (gapOrder L).toEmbedding := by
      ext q
      constructor
      · intro hq
        have hq' : q ∉ L := fun h => Finset.disjoint_left.mp hDis h hq
        obtain ⟨z,hz⟩ := gapOrder_exists hq'
        exact Finset.mem_map.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.symm ▸ hq⟩,hz⟩
      · intro hq
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hq
        exact (Finset.mem_filter.mp hz).2
    refine ⟨S,hm,?_⟩
    rw [hm] at h
    exact ⟨(separated_mapped_gaps L S).mp ((rightSeparated_iff_missing L _).mp h),
      by rw [hm,Finset.card_map]⟩
  · rintro ⟨S,rfl,hS,_⟩
    exact (rightSeparated_iff_missing L _).mpr ((separated_mapped_gaps L S).mpr hS)

#print axioms trace_gap_bijection

end General.Strict.RunWords
