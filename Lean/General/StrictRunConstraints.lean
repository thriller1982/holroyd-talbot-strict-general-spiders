module

/- SPDX-License-Identifier: MIT -/
public import General.StrictSpiderRuns
public import General.StrictSliceIndependence
public import General.StrictRunWords

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "VS" => VertexSet ell

noncomputable def runWordAt (S : VS) (w : OccupiedIndex S → Bool) (j : SpiderRunStart S) :
    RunWords.Word (spiderRunLength S j) := fun t => w ((spiderRunEquiv S).symm ⟨j,t⟩)

theorem runWordAt_roundtrip (S : VS) (w : OccupiedIndex S → Bool) (p : OccupiedIndex S) :
    runWordAt S w (spiderRunEquiv S p).1 (spiderRunEquiv S p).2 = w p := by
  simp [runWordAt]

theorem noRL_iff_runWordAt (S : VS) (w : OccupiedIndex S → Bool) :
    (∀ p q : OccupiedIndex S, p.val.1 = q.val.1 → q.val.2.val = p.val.2.val+1 →
    w p = true → w q = true) ↔
      ∀ j, RunWords.NoRightThenLeft (runWordAt S w j) := by
  constructor
  · intro h j a b hab ha
    have hh := spiderRunEquiv_inv_adjacent S j a b hab
    exact h _ _ hh.1 hh.2 ha
  · intro h p q ha hb hp
    have e := spiderRunEquiv_start_eq p q ha hb
    have hn := spiderRunEquiv_next p q ha hb
    have hP := runWordAt_roundtrip S w p
    have hQ := runWordAt_roundtrip S w q
    generalize ep : spiderRunEquiv S p = x at e hn hP
    generalize eq : spiderRunEquiv S q = y at e hn hQ
    obtain ⟨j,a⟩ := x
    obtain ⟨k,b⟩ := y
    change j = k at e
    subst k
    rw [← hP] at hp
    rw [← hQ]
    exact h j a b hn hp

/-- An occupied run is forced all-left only if its end is the arm's
    terminal pair and the adjacent hub or final singleton is occupied. -/
def RunForced (S : VS) (j : SpiderRunStart S) : Prop :=
  j.2.val.val + spiderRunLength S j = ell j.1 / 2 ∧
    ((Has S .centre ∧ ell j.1 % 2 = 0) ∨ ∃ h : ell j.1 % 2 = 1, Has S (terminalSingle j.1 h))

theorem run_length_pos (S : VS) (j : SpiderRunStart S) : 0 < spiderRunLength S j := by
  let a := j.2.val
  let h := OccupiedRuns.run_nonempty a.property.1 a.property.2
  have hh := Finset.min'_le _ _ (Finset.max'_mem _ h)
  change 0 < (OccupiedRuns.run (ell j.1 / 2) (armOccupancy S j.1) a.val).max' h + 1 -
    (OccupiedRuns.run (ell j.1 / 2) (armOccupancy S j.1) a.val).min' h
  omega

theorem run_forced_allLeft (S : VS) (w : OccupiedIndex S → Bool)
    (h : SliceConstraints S w) (j : SpiderRunStart S) (hf : RunForced S j) :
    ∀ a, runWordAt S w j a = false := by
  let last : Fin (spiderRunLength S j) := ⟨spiderRunLength S j - 1,by
    have := run_length_pos S j
    omega⟩
  let p := (spiderRunEquiv S).symm ⟨j,last⟩
  have ha : p.val.1 = j.1 := spiderRunEquiv_inv_arm S j last
  have ht : p.val.2.val + 1 = ell p.val.1 / 2 := by
    have hp := spiderRunEquiv_inv_position S j last
    have hh := hf.1
    have hlen := run_length_pos S j
    have he := congrArg (fun i => ell i / 2) ha
    change p.val.2.val = j.2.val.val + (spiderRunLength S j - 1) at hp
    omega
  have hlast : runWordAt S w j last = false := by
    change w p = false
    rcases hf.2 with ⟨hc,he⟩|⟨ho,hs⟩
    · exact h.2.2.1 p hc (ha.symm ▸ he) ht
    · have hHas : ∃ h : ell p.val.1 % 2 = 1, Has S (terminalSingle p.val.1 h) := by
        rw [ha]
        exact ⟨ho,hs⟩
      obtain ⟨hh,hHas⟩ := hHas
      exact h.2.2.2 p hh hHas ht
  intro a
  cases hval : runWordAt S w j a with
  | false => rfl
  | true =>
    have hh : a.val ≤ last.val := by
      have := a.isLt
      change a.val ≤ spiderRunLength S j - 1
      omega
    exact Bool.noConfusion (hlast.symm.trans (RunWords.noRL_propagate
      ((noRL_iff_runWordAt S w).mp h.2.1 j) hh hval))

theorem terminal_gives_runForced {S : VS} (p : OccupiedIndex S)
    (ht : p.val.2.val+1 = ell p.val.1/2)
    (hb : (Has S .centre ∧ ell p.val.1 % 2 = 0) ∨
      ∃ h : ell p.val.1 % 2 = 1, Has S (terminalSingle p.val.1 h)) :
    RunForced S (spiderRunEquiv S p).1 := by
  let j := (spiderRunEquiv S p).1
  let t := (spiderRunEquiv S p).2
  have ha : j.1 = p.val.1 := spiderRunEquiv_arm S p
  have hp : p.val.2.val = j.2.val.val + t.val := spiderRunEquiv_position S p
  have hlen : ell j.1 / 2 = ell p.val.1 / 2 := congrArg (fun i => ell i / 2) ha
  have hend : j.2.val.val + t.val + 1 = ell j.1 / 2 := by omega
  have hfin := spiderRun_terminal_last S j t hend
  change RunForced S j
  refine ⟨by omega,?_⟩
  rw [ha]
  exact hb

noncomputable def initialRunFamily (S : VS) (j : SpiderRunStart S) :
    RunWords.Word (spiderRunLength S j) → Prop := by
  classical
  exact if RunForced S j then fun w => ∀ a, w a = false else RunWords.NoRightThenLeft

theorem independent_iff_initialRunFamily (S : VS) (w : OccupiedIndex S → Bool) :
    Independent (sliceWordSet S w) ↔
      (∀ i (h : ell i % 2 = 1), Has S .centre → ¬ Has S (terminalSingle i h)) ∧
        ∀ j, initialRunFamily S j (runWordAt S w j) := by
  classical
  rw [independent_sliceWord_iff]
  constructor
  · intro h
    refine ⟨h.1,fun j => ?_⟩
    unfold initialRunFamily
    split
    · exact run_forced_allLeft S w h j ‹RunForced S j›
    · exact (noRL_iff_runWordAt S w).mp h.2.1 j
  · rintro ⟨hFix,h⟩
    refine ⟨hFix,(noRL_iff_runWordAt S w).mpr (fun j => ?_),?_,?_⟩
    · have hJ := h j
      unfold initialRunFamily at hJ
      split at hJ
      · intro a b _ ha
        exact (Bool.noConfusion (ha.symm.trans (hJ a)))
      · exact hJ
    · intro p hc he ht
      have hf := terminal_gives_runForced p ht (Or.inl ⟨hc,he⟩)
      have hh := h (spiderRunEquiv S p).1
      rw [initialRunFamily,ite_eq_left hf] at hh
      simpa only [runWordAt_roundtrip] using hh (spiderRunEquiv S p).2
    · intro p ho hs ht
      have hf := terminal_gives_runForced p ht (Or.inr ⟨ho,hs⟩)
      have hh := h (spiderRunEquiv S p).1
      rw [initialRunFamily,ite_eq_left hf] at hh
      simpa only [runWordAt_roundtrip] using hh (spiderRunEquiv S p).2

#print axioms noRL_iff_runWordAt
#print axioms independent_iff_initialRunFamily

end General.Strict
