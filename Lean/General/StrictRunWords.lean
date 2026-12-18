module

/- SPDX-License-Identifier: MIT -/
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace General.Strict.RunWords

abbrev Word (k : ℕ) := Fin k → Bool

/-- A run after processing coordinates < i. Boolean true means a right
    letter; j is the switch index of the input word. -/
def runWord {k : ℕ} (i j : ℕ) (p : Fin k) : Bool :=
  if p.val < i then decide (p.val = j) else decide (j ≤ p.val)

def runFamily (k i : ℕ) (w : Word k) : Prop := ∃ j ≤ k, w = runWord i j

def flipAt {k : ℕ} (i : Fin k) (w : Word k) (q : Fin k) : Bool :=
  if q.val = i.val then !w q else w q

noncomputable def compressAt {k : ℕ} (i : Fin k) (F : Word k → Prop) (w : Word k) : Word k := by
  classical
  exact if w i = true ∧ ¬ F (flipAt i w) then flipAt i w else w

theorem runWord_increment {k i j : ℕ} (p : Fin k) (h : p.val ≠ i) :
    runWord (i+1) j p = runWord i j p := by
  have he : p.val < i+1 ↔ p.val < i := by omega
  simp [runWord,he]

theorem runWord_next_of_ge {k : ℕ} (i : Fin k) {j : ℕ} (hj : i.val ≤ j) :
    runWord (k:=k) (i.val+1) j = runWord i.val j := by
  funext q
  by_cases he : q.val = i.val
  · have heF : q = i := Fin.ext he
    subst q
    by_cases h : j = i.val
    · subst j
      simp [runWord]
    · have h' : ¬ j ≤ i.val := by omega
      simp [runWord,Ne.symm h,h']
  · exact runWord_increment q he

theorem runWord_next_of_lt {k : ℕ} (i : Fin k) {j : ℕ} (hj : j < i.val) :
    runWord (i.val+1) j = flipAt i (runWord i.val j) := by
  funext q
  by_cases he : q.val = i.val
  · have heF : q = i := Fin.ext he
    subst q
    have hne : i.val ≠ j := by omega
    simp [runWord,flipAt,hne,(show j ≤ i.val by omega)]
  · rw [runWord_increment q he]
    simp [flipAt,he]

theorem flip_boundary {k : ℕ} (i : Fin k) :
    flipAt i (runWord i.val i.val) = runWord i.val (i.val+1) := by
  funext q
  by_cases h : q.val = i.val
  · have heF : q = i := Fin.ext h
    subst q
    simp [flipAt,runWord]
  · by_cases hq : q.val < i.val
    · have hq1 : q.val ≠ i.val+1 := by omega
      simp [flipAt,h,runWord,hq,hq1]
    · have hle : i.val ≤ q.val := by omega
      have hle1 : i.val+1 ≤ q.val := by omega
      simp [flipAt,h,runWord,hq,hle,hle1]

theorem flip_prefix_missing {k : ℕ} (i : Fin k) {j : ℕ} (hj : j < i.val) :
    ¬ runFamily k i.val (flipAt i (runWord i.val j)) := by
  intro h
  obtain ⟨j',_,hEq⟩ := h
  let p : Fin k := ⟨j,by have := i.isLt; omega⟩
  have hp : p.val < i.val := hj
  have hn : p.val ≠ i.val := by omega
  have hval : runWord i.val j' p = true := by
    rw [← hEq]
    simp [flipAt,runWord,hp,hn,p]
  have hJ : j' = j := by
    have hh : j = j' := by simpa [runWord,hp,p] using hval
    exact hh.symm
  subst j'
  have hbad := congrFun hEq i
  simp [flipAt,runWord,(show j ≤ i.val by omega)] at hbad

theorem compress_runWord {k : ℕ} (i : Fin k) {j : ℕ} :
    compressAt i (runFamily k i.val) (runWord i.val j) = runWord (i.val+1) j := by
  classical
  by_cases hj : j < i.val
  · have hR : runWord i.val j i = true := by simp [runWord,(show j ≤ i.val by omega)]
    rw [compressAt,ite_eq_left ⟨hR,flip_prefix_missing i hj⟩,← runWord_next_of_lt i hj]
  · have hge : i.val ≤ j := by omega
    rw [runWord_next_of_ge i hge]
    by_cases he : j = i.val
    · subst j
      have hF : runFamily k i.val (flipAt i (runWord i.val i.val)) :=
        ⟨i.val+1,i.isLt,flip_boundary i⟩
      simp [compressAt,hF]
    · have hj' : ¬ j ≤ i.val := by omega
      simp [compressAt,runWord,hj']

/-- Exact description of one shift stage in an occupied run, for arbitrary
    run length. This is the word calculation used in Section 4. -/
theorem compress_run_family (k : ℕ) (i : Fin k) (w : Word k) :
    (∃ x, runFamily k i.val x ∧ compressAt i (runFamily k i.val) x = w) ↔
      runFamily k (i.val+1) w := by
  constructor
  · rintro ⟨x,⟨j,hj,rfl⟩,h⟩
    rw [compress_runWord] at h
    exact ⟨j,hj,h.symm⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨runWord i.val j,⟨j,hj,rfl⟩,compress_runWord i⟩

theorem final_run_words {k : ℕ} {w : Word k} :
    runFamily k k w ↔ (∀ p, w p = false) ∨ ∃ p, w p = true ∧
      ∀ q, q ≠ p → w q = false := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases he : j = k
    · subst j
      left
      intro p
      simp [runWord,p.isLt, Nat.ne_of_lt p.isLt]
    · have hlt : j < k := by omega
      let p : Fin k := ⟨j,hlt⟩
      right
      refine ⟨p,by simp [runWord,p,hlt],?_⟩
      intro q hq
      have hn : q.val ≠ j := fun h => hq (Fin.ext h)
      simp [runWord,q.isLt,hn]
  · rintro (h | ⟨p,ht,hf⟩)
    · refine ⟨k,Nat.le_refl _,?_⟩
      funext q
      simp [runWord,h q,q.isLt,Nat.ne_of_lt q.isLt]
    · refine ⟨p.val,(by have := p.isLt; omega),?_⟩
      funext q
      by_cases he : q = p
      · subst q
        simp [runWord,p.isLt,ht]
      · have he' : q.val ≠ p.val := fun h => he (Fin.ext h)
        simp [runWord,q.isLt,he',hf q he]

#print axioms compress_run_family
#print axioms final_run_words


def NoRightThenLeft {k : ℕ} (w : Word k) : Prop :=
  ∀ p q : Fin k, q.val = p.val+1 → w p = true → w q = true

theorem noRL_propagate {k : ℕ} {w : Word k} (hn : NoRightThenLeft w)
    {p q : Fin k} (h : p.val ≤ q.val) (hw : w p = true) : w q = true := by
  have walk (d : ℕ) : ∀ p q : Fin k, q.val = p.val+d → w p = true → w q = true := by
    induction d with
    | zero =>
      intro p q hq hwp
      have he : q = p := Fin.ext (by simpa using hq)
      simpa [he]
    | succ d ih =>
      intro p q hq hwp
      let e : Fin k := ⟨p.val+d,by have := q.isLt; omega⟩
      have hwe := ih p e rfl hwp
      exact hn _ _ (by dsimp [e]; omega) hwe
  exact walk (q.val-p.val) p q (by omega) hw

theorem initial_run_words {k : ℕ} {w : Word k} :
    runFamily k 0 w ↔ NoRightThenLeft w := by
  classical
  constructor
  · rintro ⟨j,_,rfl⟩ p q hq hp
    have h : j ≤ p.val := by simpa [runWord] using hp
    have hh : j ≤ q.val := by omega
    simp [runWord,hh]
  · intro hn
    let S : Finset (Fin k) := Finset.univ.filter (fun p => w p = true)
    by_cases hs : S.Nonempty
    · let p := S.min' hs
      have hp : p ∈ S := Finset.min'_mem S hs
      have hw : w p = true := (Finset.mem_filter.mp hp).2
      refine ⟨p.val,by have := p.isLt; omega,?_⟩
      funext q
      by_cases hq : p.val ≤ q.val
      · have hval := noRL_propagate hn hq hw
        simp [runWord,hq,hval]
      · have hval : w q = false := by
          cases he : w q
          · rfl
          · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
            exact (hq (Finset.min'_le S q hqS)).elim
        simp [runWord,hq,hval]
    · refine ⟨k,Nat.le_refl _,?_⟩
      funext q
      have hlt := q.isLt
      have hval : w q = false := by
        cases he : w q
        · rfl
        · exact (hs ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩).elim
      have hnk : ¬ k ≤ q.val := by omega
      simp [runWord,hval,hnk]

noncomputable def compressedPrefix (k : ℕ) (F : Word k → Prop) : ℕ → Word k → Prop
  | 0 => F
  | i+1 => if h : i < k then
      fun y => ∃ x, compressedPrefix k F i x ∧ compressAt ⟨i,h⟩ (compressedPrefix k F i) x = y
    else compressedPrefix k F i

theorem compressedPrefix_run (k i : ℕ) (hi : i ≤ k) :
    compressedPrefix k (@NoRightThenLeft k) i = runFamily k i := by
  induction i with
  | zero =>
    funext w
    exact propext initial_run_words.symm
  | succ i ih =>
    rw [compressedPrefix,dite_eq_left (show i < k by omega),ih (by omega)]
    funext w
    exact propext (compress_run_family k ⟨i,by omega⟩ w)

theorem compressedRun_final {k : ℕ} {w : Word k} :
    compressedPrefix k (@NoRightThenLeft k) k w ↔
      (∀ p, w p = false) ∨ ∃ p, w p = true ∧ ∀ q, q ≠ p → w q = false := by
  rw [compressedPrefix_run k k (Nat.le_refl _)]
  exact final_run_words

#print axioms compressedRun_final

end General.Strict.RunWords
