module

/- SPDX-License-Identifier: MIT -/
public import General.StrictSliceWords
public import General.StrictPairEdges

@[expose] public section

namespace General.Strict

open PairSeat

variable {m : ℕ} {ell : Fin m → ℕ}
local notation "VS" => VertexSet ell

/-- Fixed hub and singleton coordinates give one global exclusion.
    Other constraints act within individual occupied runs. -/
def SliceConstraints (S : VS) (w : OccupiedIndex S → Bool) : Prop :=
  (∀ i (h : ell i % 2 = 1), Has S .centre → ¬ Has S (terminalSingle i h)) ∧
  (∀ p q : OccupiedIndex S, p.val.1 = q.val.1 → q.val.2.val = p.val.2.val+1 →
    w p = true → w q = true) ∧
  (∀ p : OccupiedIndex S, Has S .centre → ell p.val.1 % 2 = 0 →
    p.val.2.val+1 = ell p.val.1/2 → w p = false) ∧
  (∀ (p : OccupiedIndex S) (h : ell p.val.1 % 2 = 1),
    Has S (terminalSingle p.val.1 h) → p.val.2.val+1 = ell p.val.1/2 → w p = false)

theorem centre_lone : loneCoordinate (.centre : Vertex ell) :=
  (loneCoordinate_iff .centre).mpr (Or.inl rfl)

private theorem noEdge_lone_lone {S : VS} {u v : Vertex ell}
    (hu : loneCoordinate u ∧ Has S u) (hv : loneCoordinate v ∧ Has S v)
    (h : ∀ i (h : ell i % 2 = 1), Has S .centre → ¬ Has S (terminalSingle i h)) :
    ¬ Edge u v := by
  rcases (loneCoordinate_iff u).mp hu.1 with rfl|⟨i,hi,rfl⟩ <;>
    rcases (loneCoordinate_iff v).mp hv.1 with rfl|⟨j,hj,rfl⟩
  · exact edge_irrefl _
  · exact fun _ => h j hj hu.2 hv.2
  · exact fun _ => h i hi hv.2 hu.2
  · exact terminalSingles_noEdge i j hi hj

theorem independent_sliceWord_iff (S : VS) (w : OccupiedIndex S → Bool) :
    Independent (sliceWordSet S w) ↔ SliceConstraints S w := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi hc ht
      exact h ((sliceWordSet_lone S w centre_lone).mpr hc)
        ((sliceWordSet_lone S w (terminalSingle_lone i hi)).mpr ht)
        (centre_terminalSingle_edge i hi)
    · intro p q hi hnext hp
      cases hq : w q with
      | true => rfl
      | false =>
        exact (h ((sliceWordSet_has_right S w p).mpr hp)
          ((sliceWordSet_has_left S w q).mpr hq)
          ((pairRight_pairLeft_edge_iff p.val q.val).mpr ⟨hi,Or.inr hnext⟩)).elim
    · intro p hc he hf
      cases hp : w p with
      | false => rfl
      | true =>
        exact (h ((sliceWordSet_lone S w centre_lone).mpr hc)
          ((sliceWordSet_has_right S w p).mpr hp)
          ((centre_pair_right_iff p.val).mpr ⟨he,hf⟩)).elim
    · intro p hp ht hf
      cases hr : w p with
      | false => rfl
      | true =>
        exact (h ((sliceWordSet_has_right S w p).mpr hr)
          ((sliceWordSet_lone S w (terminalSingle_lone p.val.1 hp)).mpr ht)
          ((terminalSingle_pair_edge_iff _ hp p.val).mpr ⟨rfl,hf⟩)).elim
  · rintro ⟨hL,hW,hC,hT⟩ u v hu hv he
    rw [sliceWordSet,ofPredicate_has] at hu hv
    have cross (p q : OccupiedIndex S) (hp : w p = true) (hq : w q = false)
        (h : Edge (pairRight p.val) (pairLeft q.val)) : False := by
      obtain ⟨hi,hh|hh⟩ := (pairRight_pairLeft_edge_iff p.val q.val).mp h
      · have e : p = q := Subtype.ext (by
          rcases p with ⟨⟨i,a⟩,hp'⟩
          rcases q with ⟨⟨j,b⟩,hq'⟩
          change i = j at hi
          change b.val = a.val at hh
          subst j
          have eab : a = b := Fin.ext hh.symm
          subst b
          rfl)
        subst q
        exact Bool.noConfusion (hp.symm.trans hq)
      · exact Bool.noConfusion ((hW p q hi hh hp).symm.trans hq)
    have leftLone (p : OccupiedIndex S) {x : Vertex ell} (hx : loneCoordinate x)
        (h : Edge (pairLeft p.val) x) : False := by
      rcases (loneCoordinate_iff x).mp hx with rfl|⟨i,hi,rfl⟩
      · exact centre_pair_noEdge_left p.val (edge_symm.mp h)
      · exact terminalSingle_pairLeft_noEdge i hi p.val h
    have rightLone (p : OccupiedIndex S) (hp : w p = true) {x : Vertex ell}
        (hx : loneCoordinate x ∧ Has S x) (h : Edge (pairRight p.val) x) : False := by
      rcases (loneCoordinate_iff x).mp hx.1 with rfl|⟨i,hi,rfl⟩
      · obtain ⟨hev,hend⟩ := (centre_pair_right_iff p.val).mp (edge_symm.mp h)
        exact Bool.noConfusion (hp.symm.trans (hC p hx.2 hev hend))
      · obtain ⟨hei,hend⟩ := (terminalSingle_pair_edge_iff i hi p.val).mp h
        subst i
        exact Bool.noConfusion (hp.symm.trans (hT p hi hx.2 hend))
    rcases hu with ⟨p,rfl,hp⟩|⟨p,rfl,hp⟩|hu <;>
      rcases hv with ⟨q,rfl,hq⟩|⟨q,rfl,hq⟩|hv
    · exact pairLeft_noEdge p.val q.val he
    · exact cross q p hq hp (edge_symm.mp he)
    · exact leftLone p hv.1 he
    · exact cross p q hp hq he
    · exact pairRight_noEdge p.val q.val he
    · exact rightLone p hp hv he
    · exact leftLone q hu.1 (edge_symm.mp he)
    · exact rightLone q hq hu (edge_symm.mp he)
    · exact noEdge_lone_lone hu hv hL he

#print axioms independent_sliceWord_iff

end General.Strict
