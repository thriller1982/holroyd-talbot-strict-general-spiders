module

/- SPDX-License-Identifier: MIT -/
public import General.StrictTraceGaps
public import General.StrictPathCoefficients
public import General.ForestRecurrence

@[expose] public section

namespace General.Strict.RunWords

open Finset
open PairSeat General.ForestRecurrence General.PathFacts General.GraphCounts
open General.Strict.PathRates

private theorem pathMoment_const_zero (L : ℕ) :
    pathMoment L (fun _ => 0) = 0 := by
  unfold pathMoment
  generalize select (propWords L).items PathIndependent = xs
  induction xs with
  | nil => rfl
  | cons A l ih => simp [total]

theorem pathMoment_rank (L k : ℕ) :
    pathMoment L (fun j => indicator (j = k)) = pathCoeff L k := by
  induction L using Nat.strong_induction_on generalizing k with
  | ind L ih =>
    cases L with
    | zero =>
      rw [pathMoment_zero]
      cases k with
      | zero => simp [pathCoeff,indicator]
      | succ k =>
        simp [indicator,pathCoeff]
    | succ L =>
      rw [pathMoment_succ,ih L (by omega)]
      cases k with
      | zero =>
        simp only [Nat.succ_ne_zero,indicator,ite_false]
        rw [pathMoment_const_zero,pathCoeff_zero,pathCoeff_zero]
      | succ k =>
        have he : (fun j : ℕ => indicator (j+1 = k+1)) = fun j => indicator (j=k) := by
          funext j
          simp [indicator]
        rw [he,ih (L-1) (by omega)]
        cases L with
        | zero =>
          simp only [Nat.zero_sub]
          have h : 1+1-(k+1) = 1-k := by omega
          unfold pathCoeff
          rw [h]
          cases k with
          | zero => decide
          | succ k =>
            simp
        | succ L =>
          exact (pathCoeff_succ_succ L k).symm

noncomputable def separatedPathLayer (L k : ℕ) : Finset (Finset (Fin L)) := by
  classical
  exact ((univ : Finset (Fin L)).powersetCard k).filter GapRankIndependent

theorem separatedPathLayer_card (L k : ℕ) :
    (separatedPathLayer L k).card = pathCoeff L k := by
  classical
  let S := (select (propWords L).items
    (fun P => PathIndependent P ∧ count (indices L) P = k)).toFinset
  let f := fun P : Fin L → Prop => (Finset.univ : Finset (Fin L)).filter P
  have hList : (indices L).toFinset = (univ : Finset (Fin L)) := by
    ext x
    simp [mem_indices]
  have hc (P : Fin L → Prop) : (f P).card = count (indices L) P := by
    rw [count_length, ← List.toFinset_card_of_nodup (nodup_select (nodup_indices _) _)]
    unfold f
    rw [← hList]
    congr 1
    ext x
    simp [mem_select,mem_indices]
  have hP (P : Fin L → Prop) : GapRankIndependent (f P) ↔ PathIndependent P := by
    constructor
    · intro h u v hu hv hclose
      by_contra hne
      have hu' : u ∈ f P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
      have hv' : v ∈ f P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
      have hne' : u.val ≠ v.val := fun he => hne (Fin.ext he)
      obtain ⟨h1,h2⟩ := hclose
      by_cases huv : u.val < v.val
      · have hh := h u hu' v hv' huv
        omega
      · have hvu : v.val < u.val := by omega
        have hh := h v hv' u hu' hvu
        omega
    · intro h u hu v hv hvu
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have hvu' : u.val < v.val := hvu
      by_contra hb
      have hh := h u v hu' hv' ⟨by omega,by omega⟩
      exact (Nat.ne_of_lt hvu') (congrArg Fin.val hh)
  have hS : S.image f = separatedPathLayer L k := by
    ext R
    constructor
    · intro hR
      obtain ⟨P,hP',rfl⟩ := Finset.mem_image.mp hR
      have hh := (mem_select.mp (List.mem_toFinset.mp hP')).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (hc P).trans hh.2⟩,(hP P).mpr hh.1⟩
    · intro hR
      obtain ⟨hRk,hRg⟩ := Finset.mem_filter.mp hR
      let P := fun x => x ∈ R
      have hf : f P = R := by ext x; simp [f,P]
      have hPi := (hP P).mp (by rwa [hf])
      have hPk : count (indices L) P = k := by rw [← hc,hf]; exact (Finset.mem_powersetCard.mp hRk).2
      exact Finset.mem_image.mpr ⟨P,List.mem_toFinset.mpr
        (mem_select.mpr ⟨(propWords L).full _,hPi,hPk⟩),hf⟩
  have hi : Set.InjOn f S := by
    intro P _ Q _ h
    funext x
    apply propext
    have hh := congrArg (fun R : Finset (Fin L) => x ∈ R) h
    simpa [f] using Iff.of_eq hh
  rw [← hS,Finset.card_image_of_injOn hi]
  unfold S
  rw [List.toFinset_card_of_nodup (nodup_select (propWords L).nodup _),← count_length,← pathMoment_rank]
  unfold count pathMoment
  rw [total_select]
  apply total_congr_on
  intro P _
  (by_cases h : PathIndependent P <;> simp [h,indicator,count]); split <;> simp_all

noncomputable def rightTraceLayer {b : ℕ} (L : Finset (Fin b)) (k : ℕ) : Finset (Finset (Fin b)) := by
  classical
  exact ((univ : Finset (Fin b)).powersetCard k).filter (fun R => Disjoint L R ∧ RightSeparated L R)

theorem rightTraceLayer_card {b : ℕ} (L : Finset (Fin b)) (k : ℕ) :
    (rightTraceLayer L k).card = pathCoeff (b-L.card) k := by
  classical
  let n := (Lᶜ : Finset (Fin b)).card
  let e := (gapOrder L).toEmbedding
  let em := (Finset.mapEmbedding e).toEmbedding
  have hn : n = b-L.card := by simp [n,Finset.card_compl]
  have he : (separatedPathLayer n k).map em =
      ((univ : Finset (Fin b)).powersetCard k).filter (fun R => Disjoint L R ∧ RightSeparated L R) := by
    ext R
    constructor
    · intro h
      obtain ⟨S,hS,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hSk,hSp⟩ := Finset.mem_filter.mp hS
      have hm : Disjoint L (S.map e) := Finset.disjoint_left.mpr (fun j hj hjS => by
        obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hjS
        exact gapOrder_mem L z hj)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
          change (S.map e).card = k
          rw [Finset.card_map]
          exact (Finset.mem_powersetCard.mp hSk).2⟩,hm,
        (rightSeparated_iff_missing L _).mpr ((separated_mapped_gaps L S).mpr hSp)⟩
    · intro h
      obtain ⟨hR,hd,hSep⟩ := Finset.mem_filter.mp h
      obtain ⟨S,hS,hInd,hCard⟩ := (trace_gap_bijection L R hd).mp hSep
      exact Finset.mem_map.mpr ⟨S,Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hCard.trans (Finset.mem_powersetCard.mp hR).2⟩,hInd⟩,
        hS.symm⟩
  unfold rightTraceLayer
  rw [← he,Finset.card_map,separatedPathLayer_card,hn]

#print axioms separatedPathLayer_card
#print axioms rightTraceLayer_card

end General.Strict.RunWords
