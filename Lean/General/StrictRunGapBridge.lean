module

/- SPDX-License-Identifier: MIT -/
public import General.StrictTraceCount
public import General.StrictOccupiedRuns

@[expose] public section

namespace General.Strict.RunWords

open Finset OccupiedRuns

variable {b : ℕ}

def LRoccupied (L R : Finset (Fin b)) (t : ℕ) : Prop :=
  ∃ h : t < b, (⟨t,h⟩ : Fin b) ∈ L ∨ (⟨t,h⟩ : Fin b) ∈ R

theorem LRoccupied_iff (L R : Finset (Fin b)) (t : Fin b) :
    LRoccupied L R t.val ↔ t ∈ L ∨ t ∈ R :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨t.isLt,h⟩⟩

theorem rightSeparated_iff_noJoined (L R : Finset (Fin b)) :
    RightSeparated L R ↔
      ∀ x ∈ R, ∀ y ∈ R, x < y → ¬ Joined (LRoccupied L R) x.val y.val := by
  classical
  constructor
  · intro h x hx y hy hxy hJ
    obtain ⟨z,hxz,hzy,hzL,hzR⟩ := h x hx y hy hxy
    have H := hJ z.val (by change x.val < z.val at hxz; omega)
      (by change z.val < y.val at hzy; omega)
    exact ((LRoccupied_iff L R z).mp H).elim hzL hzR
  · intro h x hx y hy hxy
    have h' := h x hx y hy hxy
    unfold Joined at h'
    push Not at h'
    obtain ⟨z,hz1,hz2,hz⟩ := h'
    have hxy' : x.val < y.val := hxy
    have hz1' : x.val ≤ z := by omega
    have hz2' : z ≤ y.val := by omega
    let t : Fin b := ⟨z,by have := y.isLt; omega⟩
    have htL : t ∉ L := fun ht => hz ⟨t.isLt,Or.inl ht⟩
    have htR : t ∉ R := fun ht => hz ⟨t.isLt,Or.inr ht⟩
    have hxz : x.val ≠ z := fun e => htR ((show x = t from Fin.ext e) ▸ hx)
    have hzy : z ≠ y.val := fun e => htR ((show t = y from Fin.ext e).symm ▸ hy)
    exact ⟨t,show x.val < z by omega,show z < y.val by omega,htL,htR⟩

/-- A missing-left position with no later missing-left position.  The
    predicate does not require the gap list to be nonempty globally. -/
def LastGap (L : Finset (Fin b)) (x : Fin b) : Prop :=
  x ∉ L ∧ ∀ y : Fin b, x < y → y ∈ L

/-- Connection from a right letter to the terminal pair, expressed
    without creating a last element of an empty type. -/
def TerminalRight (L R : Finset (Fin b)) (x : Fin b) : Prop :=
  ∀ y : Fin b, x ≤ y → LRoccupied L R y.val

theorem terminalRight_iff_lastGap (L R : Finset (Fin b)) (hd : Disjoint L R)
    (hSep : RightSeparated L R) (x : Fin b) (hx : x ∈ R) :
    TerminalRight L R x ↔ LastGap L x := by
  constructor
  · intro h
    refine ⟨fun he => Finset.disjoint_left.mp hd he hx,fun y hxy => ?_⟩
    have hy := (LRoccupied_iff L R y).mp (h y hxy.le)
    rcases hy with hy|hy
    · exact hy
    · obtain ⟨z,hxz,_,hzL,hzR⟩ := hSep x hx y hy hxy
      exact (((LRoccupied_iff L R z).mp (h z hxz.le)).elim hzL hzR).elim
  · rintro ⟨_,h⟩ y hy
    apply (LRoccupied_iff L R y).mpr
    rcases lt_or_eq_of_le hy with hy|rfl
    · exact Or.inl (h y hy)
    · exact Or.inr hx

theorem terminalRight_iff_joined_last (L R : Finset (Fin b)) (x : Fin b) :
    TerminalRight L R x ↔ Joined (LRoccupied L R) x.val (b-1) := by
  have hx := x.isLt
  constructor
  · intro h t ht ht'
    let y : Fin b := ⟨t,by omega⟩
    exact h y (show x.val ≤ t by omega)
  · intro h y hy
    have hy' : x.val ≤ y.val := hy
    have hy'' := y.isLt
    exact h y.val (by omega) (by omega)

theorem unique_lastGap {L : Finset (Fin b)} {g x : Fin b}
    (hg : LastGap L g) (hx : LastGap L x) : g = x := by
  rcases lt_trichotomy g x with h|h|h
  · exact (hx.1 (hg.2 x h)).elim
  · exact h
  · exact (hg.1 (hx.2 g h)).elim

theorem lastGap_exists {L : Finset (Fin b)} (hne : (Lᶜ : Finset (Fin b)).Nonempty) :
    ∃ g, LastGap L g := by
  let g := (Lᶜ : Finset (Fin b)).max' hne
  refine ⟨g,Finset.mem_compl.mp (Finset.max'_mem _ _),?_⟩
  intro y hy
  by_contra h
  exact (not_lt_of_ge (Finset.le_max' _ _ (Finset.mem_compl.mpr h))) hy

theorem rightSeparated_insert_lastGap {L R : Finset (Fin b)} {g : Fin b}
    (hg : LastGap L g) (hDis : Disjoint L R) :
    (Disjoint L R ∧ RightSeparated L R ∧ ∀ x ∈ R, ¬ LastGap L x) ↔
      Disjoint (insert g L) R ∧ RightSeparated (insert g L) R := by
  classical
  constructor
  · rintro ⟨_,hsep,hLast⟩
    have hgR : g ∉ R := fun h => hLast g h hg
    refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
    · intro a ha hr
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hgR hr
      · exact Finset.disjoint_left.mp hDis ha hr
    · intro x hx y hy hxy
      obtain ⟨z,hxz,hzy,hzL,hzR⟩ := hsep x hx y hy hxy
      refine ⟨z,hxz,hzy,?_ ,hzR⟩
      intro hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact Finset.disjoint_left.mp hDis (hg.2 y hzy) hy
      · exact hzL hz
  · rintro ⟨hd,hSep⟩
    refine ⟨hDis,?_,?_⟩
    · intro x hx y hy hxy
      obtain ⟨z,hxz,hzy,hzL,hzR⟩ := hSep x hx y hy hxy
      exact ⟨z,hxz,hzy, fun hh => hzL (Finset.mem_insert_of_mem hh),hzR⟩
    · intro x hx hg'
      have e := unique_lastGap hg hg'
      exact Finset.disjoint_left.mp hd (e ▸ Finset.mem_insert_self g L) hx

noncomputable def rightTraceTerminalLayer (L : Finset (Fin b)) (k : ℕ) :
    Finset (Finset (Fin b)) := by
  classical
  exact (rightTraceLayer L k).filter (fun R => ∀ x ∈ R, ¬ LastGap L x)

theorem rightTraceTerminalLayer_eq {L : Finset (Fin b)} (k : ℕ) {g : Fin b}
    (hg : LastGap L g) :
    rightTraceTerminalLayer L k = rightTraceLayer (insert g L) k := by
  classical
  ext R
  simp only [rightTraceTerminalLayer,rightTraceLayer,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hc,hd,hs⟩,ht⟩
    exact ⟨hc,(rightSeparated_insert_lastGap hg hd).mp ⟨hd,hs,ht⟩⟩
  · rintro ⟨hc,hd,hs⟩
    have hd' : Disjoint L R :=
      Finset.disjoint_left.mpr (fun x hx hr => Finset.disjoint_left.mp hd
        (Finset.mem_insert_of_mem hx) hr)
    obtain ⟨hd',hs',ht⟩ := (rightSeparated_insert_lastGap hg hd').mpr ⟨hd,hs⟩
    exact ⟨⟨hc,hd',hs'⟩,ht⟩

theorem rightTraceTerminalLayer_card {L : Finset (Fin b)} (k : ℕ) :
    (rightTraceTerminalLayer L k).card = PathRates.pathCoeff (b-L.card-1) k := by
  classical
  by_cases hn : (Lᶜ : Finset (Fin b)).Nonempty
  · obtain ⟨g,hg⟩ := lastGap_exists hn
    rw [rightTraceTerminalLayer_eq k hg,rightTraceLayer_card,Finset.card_insert_of_notMem hg.1]
    congr 1
  · have hL : L = (Finset.univ : Finset (Fin b)) := by
      ext x
      simp only [Finset.mem_univ,iff_true]
      by_contra hx
      exact hn ⟨x,Finset.mem_compl.mpr hx⟩
    have hNo (x : Fin b) : ¬ LastGap L x := fun hh => hh.1 (hL ▸ Finset.mem_univ x)
    have hT : rightTraceTerminalLayer L k = rightTraceLayer L k := by
      simp [rightTraceTerminalLayer,hNo]
    rw [hT,rightTraceLayer_card]
    simp [hL]

#print axioms terminalRight_iff_lastGap
#print axioms rightTraceTerminalLayer_card

end General.Strict.RunWords
