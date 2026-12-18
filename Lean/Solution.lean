module

/- SPDX-License-Identifier: MIT -/
public import General.StrictRankTwo
public import General.StrictFinalEven

@[expose] public section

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

/-- The non-strict Holroyd–Talbot range, with maximal independent sets of the
actual underlying graph used for the minimum rank threshold. -/
def InRange (ell : Fin m → Nat) (r : Nat) : Prop :=
  1 ≤ r ∧ ∀ A : VertexSet ell, MaximalIndependent A → 2 * r ≤ card A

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

private theorem indices_eq (n : Nat) : indices n = PairSeat.indices n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ⟨0, Nat.zero_lt_succ n⟩ :: (indices n).map Fin.succ = _
    rw [ih]
    rfl

private theorem functions_eq (A : PairSeat.Listing α) (n : Nat) :
    functions A.items n = (A.functions n).items := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pairs A.items (functions A.items n)).map
      (fun p => (Fin.cases p.1 p.2 : Fin (n+1) → α)) = _
    rw [ih]
    rfl

private theorem dependentItems_eq {m : Nat} {β : Fin m → Type}
    (B : (i : Fin m) → PairSeat.Listing (β i)) :
    dependentItems (fun i => (B i).items) = (General.dependentFunctions B).items := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (pairs (B 0).items (dependentItems (fun i : Fin m => (B i.succ).items))).map
      (fun p => (Fin.cases (motive := β) p.1 p.2 : (i : Fin (m+1)) → β i)) = _
    rw [ih]
    rfl

private theorem vertices_eq (ell : Fin m → Nat) : vertices ell = (General.vertices ell).items := by
  simp only [vertices, General.vertices, indices_eq]
  rfl

private theorem sets_eq (ell : Fin m → Nat) : vertexSets ell = (General.vertexSets ell).items := by
  rw [vertexSets]
  change ((pairs PairSeat.Listing.bool.items
    (dependentItems (fun i : Fin m => functions PairSeat.Listing.bool.items (ell i)))).map _) = _
  simp only [functions_eq, dependentItems_eq]
  rfl

private theorem card_eq (A : VertexSet ell) : card A = General.card A := by
  simp only [card, General.card, vertices_eq]

private theorem familyCard_eq (F : VertexSet ell → Prop) : familyCard F = General.familyCard F := by
  simp only [familyCard, General.familyCard, sets_eq, PairSeat.count, PairSeat.total]
  rfl

private theorem range_eq {r : Nat} : InRange ell r ↔ General.InRange ell r := by
  simp only [InRange, General.InRange, card_eq]

private theorem rank_eq {r : Nat} (A : VertexSet ell) : RankIndependent r A ↔ General.RankIndependent r A := by
  simp only [RankIndependent, General.RankIndependent, card_eq]

private theorem tip_eq (i : Fin m) (h : 0 < ell i) : tip i h = General.leaf i h := rfl

private theorem starCard_eq (r : Nat) (v : Vertex ell) :
    starCard r v = (General.vertexStar r v).items.length := by
  rw [starCard, familyCard_eq, ← General.vertexStar_card]
  congr 1
  funext A
  exact propext (and_congr (rank_eq A) Iff.rfl)

/-- For every positive number of positive arm lengths, any intersecting
family of independent sets of rank 1 ≤ r ≤ ⌊μ/2⌋ has cardinality at most
the star at the preferred leaf. Here μ is the minimum size of a maximal
independent set. No restriction that arms have equal lengths is imposed. -/
theorem graph_holroydTalbot {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (range : InRange ell r) {i : Fin m} (hi : PreferredArm ell i)
    {F : VertexSet ell → Prop} (hRank : ∀ A, F A → RankIndependent r A)
    (hMeet : Intersecting F) : familyCard F ≤ starCard r (tip i (hl i)) := by
  rw [familyCard_eq, starCard_eq, tip_eq]
  exact General.graph_holroydTalbot hm hl (range_eq.mp range) hi
    (fun A hA => (rank_eq A).mp (hRank A hA)) hMeet

#print axioms graph_holroydTalbot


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

/-- The rank-one equality case. -/
theorem rankOneEquality {F : VertexSet ell → Prop}
    (hRank : ∀ A, F A → RankIndependent 1 A) (hMeet : Intersecting F)
    (heq : familyCard F = 1) :
    ∃ v : Vertex ell, ∀ A, F A ↔ RankIndependent 1 A ∧ Has A v := by
  have he : General.familyCard F = 1 := (familyCard_eq F).symm.trans heq
  obtain ⟨v, h⟩ := General.Strict.rank_one_equality
    (fun A hA => (rank_eq A).mp (hRank A hA)) hMeet he
  refine ⟨v, fun A => ?_⟩
  rw [h]
  exact and_congr (rank_eq A).symm Iff.rfl

#print axioms rankOneEquality

/-- The strict rank-two instance of the manuscript's classification. -/
theorem rankTwoConclusion (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InStrictRange ell 2) {i : Fin m} (hi : PreferredArm ell i)
    {F : VertexSet ell → Prop} (hRank : ∀ A, F A → RankIndependent 2 A)
    (hMeet : Intersecting F) : StrictSpiderConclusion ell 2 hl i F := by
  have hr' : General.Strict.InStrictRange ell 2 :=
    ⟨hr.1, fun A hA => by simpa only [card_eq] using hr.2 A hA⟩
  have hR : ∀ A, F A → General.RankIndependent 2 A :=
    fun A hA => (rank_eq A).mp (hRank A hA)
  refine ⟨graph_holroydTalbot hm hl ((range_eq).mpr hr'.toInRange) hi hRank hMeet, ?_⟩
  constructor
  · intro he
    have hc : General.familyCard F = (General.vertexStar 2 (General.leaf i (hl i))).items.length := by
      simpa only [familyCard_eq, starCard_eq, tip_eq] using he
    obtain ⟨v, hF, hv⟩ := General.Strict.rank_two_equality hm hl hr' hi hR hMeet hc
    exact ⟨v, fun A => by rw [hF]; exact and_congr (rank_eq A).symm Iff.rfl,
      by simpa only [starCard_eq, tip_eq]⟩
  · rintro ⟨v,hF,hv⟩
    have h : familyCard F = starCard 2 v := by
      unfold starCard
      congr 1
      funext A
      exact propext (hF A)
    exact h.trans hv

#print axioms rankTwoConclusion


/-- The strict Holroyd–Talbot conclusion for any preferred leaf.
    Equality characterizes the full stars of maximum size, at any vertex. -/
theorem strictSpiderConclusion (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    {r : ℕ} (hr : InStrictRange ell r) {i : Fin m} (hi : PreferredArm ell i)
    {F : VertexSet ell → Prop} (hRank : ∀ A, F A → RankIndependent r A)
    (hMeet : Intersecting F) : StrictSpiderConclusion ell r hl i F := by
  have hr' : General.Strict.InStrictRange ell r :=
    ⟨hr.1,fun A hA => by simpa only [card_eq] using hr.2 A hA⟩
  have hR : ∀ A, F A → General.RankIndependent r A := fun A hA => (rank_eq A).mp (hRank A hA)
  by_cases hTwo : r = 2
  · subst r
    exact rankTwoConclusion hm hl hr hi hRank hMeet
  refine ⟨graph_holroydTalbot hm hl (range_eq.mpr hr'.toInRange) hi hRank hMeet,?_⟩
  constructor
  · intro he
    have hc : General.familyCard F = (General.vertexStar r (General.leaf i (hl i))).items.length := by
      simpa only [familyCard_eq,starCard_eq,tip_eq] using he
    have hCommon : ∃ v, ∀ A, F A → Has A v := by
      by_cases hOne : r = 1
      · subst r
        have hOneCard := hc.trans (General.rank_one_star_card _)
        obtain ⟨v,hF⟩ := General.Strict.rank_one_equality hR hMeet hOneCard
        exact ⟨v,fun A hA => (hF ▸ hA).2⟩
      · have hr3 : 3 ≤ r := by have := hr.1; omega
        classical
        by_cases hEven : ∀ j, ell j % 2 = 0
        · exact (General.Strict.main_bound_and_common_even hm hl hr' hr3 hi hR hMeet hEven).2 hc
        · have hOdd : ∃ j, ell j % 2 = 1 := by
            by_contra hn
            apply hEven
            intro j
            have hh : ell j % 2 ≠ 1 := fun h => hn ⟨j,h⟩
            omega
          obtain ⟨j,hj⟩ := hOdd
          exact (General.Strict.main_bound_and_common_odd hm hl hr' hr3 hi hR hMeet j hj).2 hc
    obtain ⟨v,hF,hv⟩ :=
      (General.Strict.equality_iff_common_vertex hm hl hr'.toInRange hi hR hc).mp hCommon
    exact ⟨v,fun A => by rw [hF]; exact and_congr (rank_eq A).symm Iff.rfl,
      by simpa only [starCard_eq,tip_eq]⟩
  · rintro ⟨v,hF,hv⟩
    have h : familyCard F = starCard r v := by
      unfold starCard
      congr 1
      funext A
      exact propext (hF A)
    exact h.trans hv

/-- Full strict Holroyd–Talbot theorem for arbitrary positive-length spiders. -/
theorem strictSpiderTheorem : StrictSpiderTheorem := by
  intro m r ell hm hl hr F hRank hMeet
  obtain ⟨i,hi⟩ := General.preferredArm_exists hm ell
  exact ⟨i,hi,strictSpiderConclusion hm hl hr hi hRank hMeet⟩

#print axioms strictSpiderConclusion
#print axioms strictSpiderTheorem

end General.Palomar
