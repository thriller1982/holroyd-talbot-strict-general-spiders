module

/- SPDX-License-Identifier: MIT -/
public import Init

@[expose] public section

namespace General

/-- A common centre and arms of arbitrary positive lengths. -/
inductive Vertex {m : Nat} (ell : Fin m → Nat) where
  | centre
  | arm (i : Fin m) (k : Fin (ell i))
  deriving DecidableEq

variable {m : Nat} {ell : Fin m → Nat}

def Edge : Vertex ell → Vertex ell → Prop
  | .centre, .centre => False
  | .centre, .arm _ k => k.val = 0
  | .arm _ k, .centre => k.val = 0
  | .arm i k, .arm j t => i = j ∧ (k.val + 1 = t.val ∨ t.val + 1 = k.val)

abbrev VertexSet {m : Nat} (ell : Fin m → Nat) := Vertex ell → Bool

def Has (A : VertexSet ell) (v : Vertex ell) : Prop := A v = true

def Independent (A : VertexSet ell) : Prop :=
  ∀ ⦃u v⦄, Has A u → Has A v → ¬ Edge u v

def Subset (A B : VertexSet ell) : Prop := ∀ v, Has A v → Has B v

def MaximalIndependent (A : VertexSet ell) : Prop :=
  Independent A ∧ ∀ B, Independent B → Subset A B → A = B

def Intersect (A B : VertexSet ell) : Prop := ∃ v, Has A v ∧ Has B v

def Intersecting (F : VertexSet ell → Prop) : Prop :=
  ∀ ⦃A B⦄, F A → F B → Intersect A B

/-- The shortest odd arm if any, otherwise a longest even arm.
Ties are permitted. -/
def PreferredArm (ell : Fin m → Nat) (i : Fin m) : Prop :=
  (ell i % 2 = 1 ∧ ∀ j, ell j % 2 = 1 → ell i ≤ ell j) ∨
    ((∀ j, ell j % 2 = 0) ∧ ∀ j, ell j ≤ ell i)

end General

namespace General.Palomar

variable {m : Nat} {ell : Fin m → Nat}

/-- The finite list of all indices in ascending order. -/
def indices (n : Nat) : List (Fin n) :=
  Nat.rec (motive := fun n => List (Fin n)) []
    (fun n old => ⟨0, Nat.zero_lt_succ n⟩ :: old.map Fin.succ) n

def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

def functions (xs : List α) (n : Nat) : List (Fin n → α) :=
  Nat.rec (motive := fun n => List (Fin n → α))
    [fun i => Fin.elim0 i]
    (fun _n old => (pairs xs old).map (fun p => Fin.cases p.1 p.2)) n

def dependentItems {m : Nat} {β : Fin m → Type}
    (xs : (i : Fin m) → List (β i)) : List ((i : Fin m) → β i) :=
  Nat.rec (motive := fun m => {β : Fin m → Type} →
      ((i : Fin m) → List (β i)) → List ((i : Fin m) → β i))
    (fun {_} _ => [fun i => Fin.elim0 i])
    (fun m rec {β} xs => (pairs (xs 0) (rec (fun i : Fin m => xs i.succ))).map
      (fun p => Fin.cases (motive := β) p.1 p.2)) m xs

def vertices (ell : Fin m → Nat) : List (Vertex ell) :=
  .centre :: (indices m).flatMap (fun i => (indices (ell i)).map (.arm i))

def vertexSets (ell : Fin m → Nat) : List (VertexSet ell) :=
  (pairs [false, true] (dependentItems (fun i => functions [false, true] (ell i)))).map
    (fun p v => match v with | .centre => p.1 | .arm i k => p.2 i k)

def card (A : VertexSet ell) : Nat := ((vertices ell).filter A).length

def RankIndependent (r : Nat) (A : VertexSet ell) : Prop :=
  Independent A ∧ card A = r

noncomputable def indicator (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

/-- Count a predicate family by evaluating it at each vertex set once. -/
noncomputable def familyCard (F : VertexSet ell → Prop) : Nat :=
  @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat 0))
    ((vertexSets ell).map (fun A => indicator (F A)))

/-- The end of arm i, not a surrogate vertex. -/
def tip (i : Fin m) (h : 0 < ell i) : Vertex ell :=
  .arm i ⟨ell i - 1, Nat.sub_lt h (Nat.zero_lt_succ 0)⟩

noncomputable def starCard (r : Nat) (v : Vertex ell) : Nat :=
  familyCard (fun A => RankIndependent r A ∧ Has A v)

/-- The strict range compares with every graph-maximal independent set. -/
def InStrictRange (ell : Fin m → Nat) (r : Nat) : Prop :=
  1 ≤ r ∧ ∀ A : VertexSet ell, MaximalIndependent A → 2 * r < card A

/-- For a spider with positive arms,
a chosen preferred leaf gives the maximal size, and equality characterizes
all full stars of that size, regardless of their centre. -/
def StrictSpiderConclusion (ell : Fin m → Nat) (r : Nat)
    (hl : ∀ i, 0 < ell i) (i : Fin m) (F : VertexSet ell → Prop) : Prop :=
  familyCard F ≤ starCard r (tip i (hl i)) ∧
  (familyCard F = starCard r (tip i (hl i)) ↔
    ∃ v : Vertex ell, (∀ A, F A ↔ RankIndependent r A ∧ Has A v) ∧
      starCard r v = starCard r (tip i (hl i)))

/-- Main strict theorem statement. -/
def StrictSpiderTheorem : Prop :=
  ∀ {m r : Nat} {ell : Fin m → Nat}, 0 < m →
  ∀ (hl : ∀ i, 0 < ell i), InStrictRange ell r →
  ∀ (F : VertexSet ell → Prop),
    (∀ A, F A → RankIndependent r A) →
    Intersecting F →
    ∃ i : Fin m, PreferredArm ell i ∧ StrictSpiderConclusion ell r hl i F

/-- The strict Holroyd–Talbot conclusion for any preferred leaf.
    Equality characterizes the full stars of maximum size, at any vertex. -/
theorem strictSpiderConclusion (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    {r : Nat} (hr : InStrictRange ell r) {i : Fin m} (hi : PreferredArm ell i)
    {F : VertexSet ell → Prop} (hRank : ∀ A, F A → RankIndependent r A)
    (hMeet : Intersecting F) : StrictSpiderConclusion ell r hl i F := by
  sorry

/-- Full strict Holroyd–Talbot theorem for arbitrary positive-length spiders. -/
theorem strictSpiderTheorem : StrictSpiderTheorem := by
  sorry

end General.Palomar
