module

/- SPDX-License-Identifier: MIT -/
public import General.StrictActualTraceRuns

@[expose] public section

namespace General.Strict

open PairSeat
open RunWords

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "V" => Vertex ell
local notation "VS" => VertexSet ell

abbrev ArmTraces (ell : Fin m → ℕ) := (i : Fin m) → Finset (Fin (ell i / 2))

noncomputable def leftTrace (A : VS) : ArmTraces ell := by
  classical
  exact fun i => Finset.univ.filter (fun a => Has A (pairLeft ⟨i,a⟩))

noncomputable def rightTrace (A : VS) : ArmTraces ell := by
  classical
  exact fun i => Finset.univ.filter (fun a => Has A (pairRight ⟨i,a⟩))

theorem mem_leftTrace (A : VS) (i : Fin m) (a : Fin (ell i/2)) :
    a ∈ leftTrace A i ↔ Has A (pairLeft ⟨i,a⟩) := by
  classical
  simp [leftTrace]

theorem mem_rightTrace (A : VS) (i : Fin m) (a : Fin (ell i/2)) :
    a ∈ rightTrace A i ↔ Has A (pairRight ⟨i,a⟩) := by
  classical
  simp [rightTrace]

theorem leftTrace_slice (S : VS) (w : OccupiedIndex S → Bool) (i : Fin m) :
    leftTrace (sliceWordSet S w) i = armLeftTrace S w i := by
  classical
  rfl

theorem rightTrace_slice (S : VS) (w : OccupiedIndex S → Bool) (i : Fin m) :
    rightTrace (sliceWordSet S w) i = armRightTrace S w i := by
  classical
  rfl

def LoneCompatible (S : VS) : Prop :=
  ∀ i (h : ell i % 2 = 1), Has S .centre → ¬ Has S (terminalSingle i h)

def LoneAgrees (A S : VS) : Prop :=
  ∀ v, loneCoordinate v → (Has A v ↔ Has S v)

def AdmissibleRight (S : VS) (L R : ArmTraces ell) : Prop :=
  ∀ i, Disjoint (L i) (R i) ∧ RightSeparated (L i) (R i) ∧
    (ArmBoundary S i → ∀ a ∈ R i, ¬ LastGap (L i) a)

noncomputable def traceSet (S : VS) (L R : ArmTraces ell) : VS :=
  ofPredicate fun x =>
    (∃ p : PairIndex ell, x = pairLeft p ∧ p.2 ∈ L p.1) ∨
    (∃ p : PairIndex ell, x = pairRight p ∧ p.2 ∈ R p.1) ∨
    (loneCoordinate x ∧ Has S x)

theorem leftTrace_traceSet (S : VS) (L R : ArmTraces ell) : leftTrace (traceSet S L R) = L := by
  funext i
  ext a
  rw [mem_leftTrace,traceSet,ofPredicate_has]
  constructor
  · rintro (⟨p,h,hm⟩|⟨p,h,_⟩|⟨h,_⟩)
    · cases pairLeft_injective h
      exact hm
    · exact (cross_pair_left_right ⟨i,a⟩ p h).elim
    · exact ((h ⟨i,a⟩).1 rfl).elim
  · intro hm
    exact Or.inl ⟨⟨i,a⟩,rfl,hm⟩

theorem rightTrace_traceSet (S : VS) (L R : ArmTraces ell) : rightTrace (traceSet S L R) = R := by
  funext i
  ext a
  rw [mem_rightTrace,traceSet,ofPredicate_has]
  constructor
  · rintro (⟨p,h,_⟩|⟨p,h,hm⟩|⟨h,_⟩)
    · exact (cross_pair_left_right p ⟨i,a⟩ h.symm).elim
    · cases pairRight_injective h
      exact hm
    · exact ((h ⟨i,a⟩).2 rfl).elim
  · intro hm
    exact Or.inr (Or.inl ⟨⟨i,a⟩,rfl,hm⟩)

theorem traceSet_lone (S : VS) (L R : ArmTraces ell) : LoneAgrees (traceSet S L R) S := by
  intro v hv
  rw [traceSet,ofPredicate_has]
  constructor
  · rintro (⟨p,h,_⟩|⟨p,h,_⟩|⟨_,h⟩)
    · exact ((hv p).1 h).elim
    · exact ((hv p).2 h).elim
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨hv,h⟩)

theorem traceSet_of_loneAgrees {A S : VS} (h : LoneAgrees A S) :
    traceSet S (leftTrace A) (rightTrace A) = A := by
  classical
  apply vertexSet_ext
  intro v
  by_cases hl : ∃ p, v = pairLeft p
  · obtain ⟨⟨i,a⟩,rfl⟩ := hl
    rw [← mem_leftTrace, leftTrace_traceSet,mem_leftTrace]
  by_cases hr : ∃ p, v = pairRight p
  · obtain ⟨⟨i,a⟩,rfl⟩ := hr
    rw [← mem_rightTrace,rightTrace_traceSet,mem_rightTrace]
  have hv : loneCoordinate v := fun p => ⟨fun he => hl ⟨p,he⟩,fun he => hr ⟨p,he⟩⟩
  exact (traceSet_lone _ _ _ v hv).trans (h v hv).symm

theorem loneCompatible_congr {A S : VS} (h : LoneAgrees A S) :
    LoneCompatible A ↔ LoneCompatible S := by
  unfold LoneCompatible
  simp only [h .centre centre_lone,h _ (terminalSingle_lone _ _)]

theorem armBoundary_congr {A S : VS} (h : LoneAgrees A S) (i : Fin m) :
    ArmBoundary A i ↔ ArmBoundary S i := by
  unfold ArmBoundary
  simp only [h .centre centre_lone,h _ (terminalSingle_lone _ _)]

theorem noWord_from_empty (S : VS) (ps : List (PairIndex ell))
    {F : (OccupiedIndex S → Bool) → Prop} (h : ∀ w, ¬ F w) :
    ∀ w, ¬ runSliceWords S ps F w := by
  classical
  induction ps generalizing F with
  | nil => exact h
  | cons p ps ih =>
    rw [runSliceWords]
    by_cases hp : pairOccupied S p
    · rw [dite_eq_left hp]
      apply ih
      rintro w ⟨x,hx,_⟩
      exact h x hx
    · rw [dite_eq_right hp]
      exact ih h

theorem actualShift_iff_admissible (A : VS) :
    ordinaryShiftSequence Independent (spiderPairs ell) A ↔
      LoneCompatible A ∧ AdmissibleRight A (leftTrace A) (rightTrace A) := by
  have hs : sameShiftSlice A A := ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  constructor
  · intro hA
    have hV : LoneCompatible A := by
      by_contra hn
      obtain ⟨w,hw,_⟩ := (spiderShift_sliceWord A A).mp ⟨hA,hs⟩
      exact noWord_from_empty A _ (fun z hz => hn ((independent_iff_initialRunFamily A z).mp hz).1) w hw
    obtain ⟨w,hw,he⟩ := (spiderShift_exact_runWords A A hV).mp ⟨hA,hs⟩
    obtain ⟨hSep,hB⟩ := (finalRun_iff_armTraces A w).mp hw
    refine ⟨hV,fun i => ?_⟩
    rw [← congrArg leftTrace he,← congrArg rightTrace he]
    rw [leftTrace_slice,rightTrace_slice]
    exact ⟨disjoint_armTraces A w i,hSep i,hB i⟩
  · rintro ⟨hV,hR⟩
    have hn (p : PairIndex ell) : ¬ (Has A (pairLeft p) ∧ Has A (pairRight p)) := by
      rintro ⟨hL,hRight⟩
      exact Finset.disjoint_left.mp (hR p.1).1 ((mem_leftTrace A p.1 p.2).mpr hL)
        ((mem_rightTrace A p.1 p.2).mpr hRight)
    obtain ⟨w,he⟩ := exists_sliceWordSet hs hn
    have hTrace (i : Fin m) : AdmissibleRight A (leftTrace (sliceWordSet A w)) (rightTrace (sliceWordSet A w)) := by
      rw [he]
      exact hR
    have hw := (finalRun_iff_armTraces A w).mpr
      ⟨fun i => by simpa only [leftTrace_slice,rightTrace_slice] using (hTrace i i).2.1,
        fun i => by simpa only [leftTrace_slice,rightTrace_slice] using (hTrace i i).2.2⟩
    exact ((spiderShift_exact_runWords A A hV).mpr ⟨w,hw,he⟩).1

theorem traceSet_shifted_iff (S : VS) (L R : ArmTraces ell) (hV : LoneCompatible S) :
    ordinaryShiftSequence Independent (spiderPairs ell) (traceSet S L R) ↔
      AdmissibleRight S L R := by
  rw [actualShift_iff_admissible,leftTrace_traceSet,rightTrace_traceSet,
    loneCompatible_congr (traceSet_lone S L R)]
  simp only [hV,true_and,AdmissibleRight,armBoundary_congr (traceSet_lone S L R)]

/-- Fixing the left trace and all lone coordinates leaves a product
    of independent choices of admissible right positions on each arm. -/
noncomputable def shiftedTraceEquiv (S : VS) (L : ArmTraces ell) (hV : LoneCompatible S) :
    {A : VS // ordinaryShiftSequence Independent (spiderPairs ell) A ∧
      LoneAgrees A S ∧ leftTrace A = L} ≃ {R : ArmTraces ell // AdmissibleRight S L R} where
  toFun A := ⟨rightTrace A.val,by
    obtain ⟨hShift,hLone,hLeft⟩ := A.property
    have h := (actualShift_iff_admissible A.val).mp hShift
    have hh := h.2
    rw [hLeft] at hh
    simpa only [AdmissibleRight,armBoundary_congr hLone] using hh⟩
  invFun R := ⟨traceSet S L R.val, (traceSet_shifted_iff S L R.val hV).mpr R.property,
    traceSet_lone S L R.val,leftTrace_traceSet S L R.val⟩
  left_inv A := Subtype.ext (by
    change traceSet S L (rightTrace A.val) = A.val
    exact (congrArg (fun T => traceSet S T (rightTrace A.val)) A.property.2.2).symm.trans
      (traceSet_of_loneAgrees A.property.2.1))
  right_inv R := Subtype.ext (rightTrace_traceSet S L R.val)

noncomputable def armCompletionLayer (S : VS) (L : ArmTraces ell) (i : Fin m) (k : ℕ) :
    Finset (Finset (Fin (ell i/2))) := by
  classical
  exact if ArmBoundary S i then rightTraceTerminalLayer (L i) k else rightTraceLayer (L i) k

theorem mem_armCompletionLayer (S : VS) (L R : ArmTraces ell) (i : Fin m) (k : ℕ) :
    R i ∈ armCompletionLayer S L i k ↔
      (R i).card = k ∧ Disjoint (L i) (R i) ∧ RightSeparated (L i) (R i) ∧
        (ArmBoundary S i → ∀ a ∈ R i, ¬ LastGap (L i) a) := by
  classical
  unfold armCompletionLayer
  split
  · simp [rightTraceTerminalLayer,rightTraceLayer,Finset.mem_powersetCard,and_assoc,‹ArmBoundary S i›]
  · simp [rightTraceLayer,Finset.mem_powersetCard,‹¬ ArmBoundary S i›]

theorem armCompletionLayer_card (S : VS) (L : ArmTraces ell) (i : Fin m) (k : ℕ) :
    (armCompletionLayer S L i k).card =
      @ite ℕ (ArmBoundary S i) (Classical.propDecidable _)
        (PathRates.pathCoeff (ell i/2-(L i).card-1) k)
        (PathRates.pathCoeff (ell i/2-(L i).card) k) := by
  classical
  unfold armCompletionLayer
  split
  · exact rightTraceTerminalLayer_card k
  · exact rightTraceLayer_card _ k

#print axioms actualShift_iff_admissible
#print axioms shiftedTraceEquiv
#print axioms armCompletionLayer_card

end General.Strict
