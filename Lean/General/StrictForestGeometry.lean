module

/- SPDX-License-Identifier: MIT -/
public import General.StrictForestProduct
public import General.StrictEndpointRecovery

@[expose] public section

namespace General.Strict.PathRates

open Finset PairSeat General.ForestRecurrence General.PathFacts General.GraphCounts
open scoped BigOperators

abbrev Site (m : ℕ) := Fin m × ℕ

def legEmb {m : ℕ} (i : Fin m) : ℕ ↪ Site m :=
  ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩

def forestSites {m : ℕ} (w : Fin m → ℕ) : Finset (Site m) :=
  univ.biUnion (fun i => (range (w i)).map (legEmb i))

@[simp] theorem mem_forestSites {m : ℕ} {w : Fin m → ℕ} {x : Site m} :
    x ∈ forestSites w ↔ x.2 < w x.1 := by
  obtain ⟨i,j⟩ := x
  change (i,j) ∈ forestSites w ↔ j < w i
  constructor
  · intro hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,he⟩ := mem_map.mp ha
    change (a,b) = (i,j) at he
    cases he
    exact mem_range.mp hb
  · intro h
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨j,mem_range.mpr h,rfl⟩⟩

def ForestInd {m : ℕ} (S : Finset (Site m)) : Prop :=
  ∀ ⦃i a b⦄, (i,a) ∈ S → (i,b) ∈ S → a+1 ≠ b

theorem forestInd_hereditary {m : ℕ} {A B : Finset (Site m)} (hAB : A ⊆ B) (hB : ForestInd B) :
    ForestInd A := fun {_ _ _} h1 h2 => hB (hAB h1) (hAB h2)

def insertEnd {m : ℕ} (v : Fin m → ℕ) : Fin m ↪ Site m :=
  ⟨fun i => (i,v i),fun _ _ h => congrArg Prod.fst h⟩

def endNeighbor {m : ℕ} (v : Fin m → ℕ) (i : Fin m) : Option (Site m) :=
  if v i = 0 then none else some (i,v i-1)

theorem endNeighbor_distinct {m : ℕ} (v : Fin m → ℕ) : DistinctNeighbors (endNeighbor v) := by
  intro i j a hi hj
  unfold endNeighbor at hi hj
  split at hi <;> split at hj <;> simp_all
  exact congrArg Prod.fst (hi.trans hj.symm)

theorem forestSites_append_ends {m : ℕ} (v w : Fin m → ℕ) (T : Finset (Fin m))
    (h : ∀ i, w i = v i + if i ∈ T then 1 else 0) :
    forestSites w = forestSites v ∪ T.map (insertEnd v) := by
  ext x
  obtain ⟨i,j⟩ := x
  rw [mem_forestSites,mem_union,mem_forestSites,h i]
  have he : (i,j) ∈ T.map (insertEnd v) ↔ i ∈ T ∧ j = v i := by
    constructor
    · intro hx
      obtain ⟨a,ha,he⟩ := mem_map.mp hx
      change (a,v a)=(i,j) at he
      cases he
      exact ⟨ha,rfl⟩
    · rintro ⟨hi,rfl⟩
      exact mem_map.mpr ⟨i,hi,rfl⟩
  rw [he]
  by_cases hi : i ∈ T
  · simp [hi]; omega
  · simp [hi]

theorem forestSites_disjoint_ends {m : ℕ} (v : Fin m → ℕ) (R : Finset (Fin m)) :
    Disjoint (forestSites v) (R.map (insertEnd v)) := by
  apply disjoint_left.mpr
  intro x hx he
  obtain ⟨i,_,rfl⟩ := mem_map.mp he
  have hh := mem_forestSites.mp hx
  exact (Nat.lt_irrefl (v i)) hh

theorem forestInd_append_ends {m : ℕ} {v : Fin m → ℕ} {S : Finset (Site m)} {R : Finset (Fin m)}
    (hS : S ⊆ forestSites v) :
    ForestInd (S ∪ R.map (insertEnd v)) ↔
      ForestInd S ∧ ∀ i ∈ R, ¬ blocks (endNeighbor v) S i := by
  constructor
  · intro h
    refine ⟨forestInd_hereditary subset_union_left h,?_⟩
    intro i hi hn
    obtain ⟨x,hx,he⟩ := hn
    by_cases h0 : v i = 0
    · simp [endNeighbor,h0] at he
    · have hx' : x = (i,v i-1) := by simpa [endNeighbor,h0] using he.symm
      subst x
      have h1 : (i,v i-1) ∈ S ∪ R.map (insertEnd v) := mem_union_left _ hx
      have h2 : (i,v i) ∈ S ∪ R.map (insertEnd v) := mem_union_right _ (mem_map.mpr ⟨i,hi,rfl⟩)
      exact h h1 h2 (by omega)
  · rintro ⟨hI,hB⟩ i a b ha hb hab
    have hEnd (r : ℕ) (hr : (i,r) ∈ R.map (insertEnd v)) : i ∈ R ∧ r = v i := by
      obtain ⟨j,hj,he⟩ := mem_map.mp hr
      change (j,v j)=(i,r) at he
      cases he
      exact ⟨hj,rfl⟩
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hI ha hb hab
    · obtain ⟨hi,hb⟩ := hEnd b hb
      have h0 : v i ≠ 0 := by omega
      have he : a = v i-1 := by omega
      exact hB i hi ⟨(i,a),ha,by simp [endNeighbor,h0,he]⟩
    · obtain ⟨_,ha⟩ := hEnd a ha
      have hlt := mem_forestSites.mp (hS hb)
      change b < v i at hlt
      omega
    · have ha' := (hEnd a ha).2
      have hb' := (hEnd b hb).2
      omega

noncomputable def actualForestLayer {m : ℕ} (w : Fin m → ℕ) (q : ℕ) : Finset (Finset (Site m)) :=
  oldConfigurations (forestSites w) ForestInd q

theorem actualForestLayer_extension {m : ℕ} (v w : Fin m → ℕ) (T : Finset (Fin m))
    (h : ∀ i, w i = v i + if i ∈ T then 1 else 0) (q : ℕ) :
    (newConfigurations (forestSites v) T (endNeighbor v) ForestInd q).card =
      (actualForestLayer w q).card := by
  classical
  have hUnion := forestSites_append_ends v w T h
  apply Finset.card_bij (fun p _ => p.1 ∪ p.2.map (insertEnd v))
  · rintro ⟨S,R⟩ hp
    obtain ⟨hS,hq,hV⟩ := mem_newConfigurations.mp hp
    have hD := (forestSites_disjoint_ends v R).mono_left hS
    refine mem_oldConfigurations.mpr ⟨?_,?_,(forestInd_append_ends hS).mpr ⟨hV.1,hV.2.2⟩⟩
    · rw [hUnion]
      exact union_subset_union hS (map_subset_map.mpr hV.2.1)
    · rwa [card_union_of_disjoint hD,card_map]
  · rintro ⟨S,R⟩ hp ⟨S',R'⟩ hp' he
    obtain ⟨hS,_,_⟩ := mem_newConfigurations.mp hp
    obtain ⟨hS',_,_⟩ := mem_newConfigurations.mp hp'
    have hOld (A : Finset (Site m)) (D : Finset (Fin m)) (ha : A ⊆ forestSites v) :
        (A ∪ D.map (insertEnd v)) ∩ forestSites v = A := by
      ext x
      simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨hx|hx,hu⟩
        · exact hx
        · exact (disjoint_left.mp (forestSites_disjoint_ends v D) hu hx).elim
      · exact fun hx => ⟨Or.inl hx,ha hx⟩
    have hSS : S=S' := by
      have hh := congrArg (· ∩ forestSites v) he
      simpa [hOld _ _ hS,hOld _ _ hS'] using hh
    have hNew (A : Finset (Site m)) (D : Finset (Fin m)) (ha : A ⊆ forestSites v) :
        (A ∪ D.map (insertEnd v)) \ forestSites v = D.map (insertEnd v) := by
      ext x
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨hx|hx,hn⟩
        · exact (hn (ha hx)).elim
        · exact hx
      · exact fun hx => ⟨Or.inr hx,fun hh => disjoint_left.mp (forestSites_disjoint_ends v D) hh hx⟩
    have hRR : R=R' := (map_injective (insertEnd v)) (by
      have hh := congrArg (· \ forestSites v) he
      simpa [hNew _ _ hS,hNew _ _ hS'] using hh)
    exact Prod.ext hSS hRR
  · intro X hX
    obtain ⟨hXw,hXq,hXI⟩ := mem_oldConfigurations.mp hX
    let S := X ∩ forestSites v
    let R := T.filter (fun i => (i,v i) ∈ X)
    have hS : S ⊆ forestSites v := inter_subset_right
    have hR : R ⊆ T := filter_subset _ _
    have hu : S ∪ R.map (insertEnd v) = X := by
      ext a
      constructor
      · intro ha
        rcases mem_union.mp ha with ha | ha
        · exact inter_subset_left ha
        · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
          exact (mem_filter.mp hi).2
      · intro ha
        have hmem := hXw ha
        rw [hUnion] at hmem
        rcases mem_union.mp hmem with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨ha,h1⟩)
        · obtain ⟨i,hi,rfl⟩ := mem_map.mp h2
          exact mem_union_right _ (mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩,rfl⟩)
    refine ⟨(S,R),mem_newConfigurations.mpr ⟨hS,?_,?_⟩,hu⟩
    · have hc := congrArg Finset.card hu
      rw [card_union_of_disjoint ((forestSites_disjoint_ends v R).mono_left hS),card_map,hXq] at hc
      exact hc
    · obtain ⟨hSI,hR'⟩ := (forestInd_append_ends hS).mp (hu.symm ▸ hXI)
      exact ⟨hSI,hR,hR'⟩

#print axioms actualForestLayer_extension


private theorem total_finset_equiv {α : Type*} [DecidableEq α] (xs : List α) (h : xs.Nodup) (f : α → ℕ) :
    total xs f = ∑ a ∈ xs.toFinset, f a := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp h
    rw [total_cons,ih hx,List.toFinset_cons,sum_insert]
    simpa using ha

noncomputable def tableSites {m : ℕ} {w : Fin m → ℕ} (A : Table w) : Finset (Site m) := by
  classical
  exact univ.biUnion fun i => ((univ : Finset (Fin (w i))).filter (A i)).map
    ⟨fun j => (i,j.val),fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩

theorem tableSites_mem_iff {m : ℕ} {w : Fin m → ℕ} (A : Table w) (i : Fin m) (j : ℕ) :
    (i,j) ∈ tableSites A ↔ ∃ h : j < w i, A i ⟨j,h⟩ := by
  classical
  constructor
  · intro hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,he⟩ := mem_map.mp ha
    change (a,b.val) = (i,j) at he
    cases he
    exact ⟨b.isLt,(mem_filter.mp hb).2⟩
  · rintro ⟨h,hA⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨⟨j,h⟩,mem_filter.mpr ⟨mem_univ _,hA⟩,rfl⟩⟩

@[simp] theorem tableSites_mem {m : ℕ} {w : Fin m → ℕ} (A : Table w) (i : Fin m) (j : Fin (w i)) :
    (i,j.val) ∈ tableSites A ↔ A i j := by
  rw [tableSites_mem_iff]
  exact ⟨fun ⟨_,ha⟩ => ha,fun ha => ⟨j.isLt,ha⟩⟩

theorem tableSites_subset {m : ℕ} {w : Fin m → ℕ} (A : Table w) :
    tableSites A ⊆ forestSites w := by
  rintro ⟨i,j⟩ hx
  exact mem_forestSites.mpr ((tableSites_mem_iff A i j).mp hx).choose

theorem tableSites_ind {m : ℕ} {w : Fin m → ℕ} (A : Table w) :
    ForestInd (tableSites A) ↔ IndependentTable A := by
  constructor
  · intro h i a b ha hb hab
    by_contra hn
    have hd : a.val ≠ b.val := fun he => hn (Fin.ext he)
    rcases lt_or_gt_of_ne hd with ht|ht
    · exact h ((tableSites_mem A i a).mpr ha) ((tableSites_mem A i b).mpr hb) (by
        have := hab.2
        omega)
    · exact h ((tableSites_mem A i b).mpr hb) ((tableSites_mem A i a).mpr ha) (by
        have := hab.1
        omega)
  · intro h i a b ha hb he
    obtain ⟨h1,hA⟩ := (tableSites_mem_iff A i a).mp ha
    obtain ⟨h2,hB⟩ := (tableSites_mem_iff A i b).mp hb
    have hh := h i ⟨a,h1⟩ ⟨b,h2⟩ hA hB ⟨by change a≤b+1; omega,by change b≤a+1; omega⟩
    have hv : a=b := congrArg Fin.val hh
    omega

theorem tableSites_card {m : ℕ} {w : Fin m → ℕ} (A : Table w) :
    (tableSites A).card = tableRank A := by
  classical
  unfold tableSites tableRank
  have hdis : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i =>
      (((univ : Finset (Fin (w i))).filter (A i)).map
        ⟨fun j => (i,j.val),fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,ha⟩ := mem_map.mp hp
    obtain ⟨b,_,hb⟩ := mem_map.mp hq
    exact hij (congrArg Prod.fst (ha.trans hb.symm))
  rw [card_biUnion hdis,total_finset_equiv _ (nodup_indices _)]
  have hu : (indices m).toFinset = univ := by ext i; simp [mem_indices]
  rw [hu]
  apply sum_congr rfl
  intro i _
  rw [card_map,count_length,← List.toFinset_card_of_nodup (nodup_select (nodup_indices _) _)]
  congr 1
  ext x
  simp [mem_select,mem_indices]

theorem actualForestLayer_card {m : ℕ} (w : Fin m → ℕ) (q : ℕ) :
    (actualForestLayer w q).card = forestCard w q := by
  classical
  let L := select (General.dependentFunctions (fun i => General.GraphCounts.propWords (w i))).items
    (fun A => IndependentTable A ∧ tableRank A=q)
  have hLn : L.Nodup := nodup_select (General.dependentFunctions _).nodup _
  have hcard : L.toFinset.card = forestCard w q := by
    rw [List.toFinset_card_of_nodup hLn]
    exact (count_length _ _).symm
  rw [← hcard]
  symm
  apply card_bij (fun A _ => tableSites A)
  · intro A ha
    obtain ⟨hI,hq⟩ := (mem_select.mp (List.mem_toFinset.mp ha)).2
    exact mem_oldConfigurations.mpr ⟨tableSites_subset _,(tableSites_card _).trans hq,(tableSites_ind _).mpr hI⟩
  · intro A _ B _ he
    funext i j
    apply propext
    rw [← tableSites_mem A i j,he, tableSites_mem B i j]
  · intro S hs
    obtain ⟨hS,hq,hI⟩ := mem_oldConfigurations.mp hs
    let A : Table w := fun i j => (i,j.val) ∈ S
    have he : tableSites A = S := by
      ext x
      obtain ⟨i,j⟩ := x
      rw [tableSites_mem_iff]
      exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨mem_forestSites.mp (hS h),h⟩⟩
    refine ⟨A,List.mem_toFinset.mpr (mem_select.mpr
      ⟨(General.dependentFunctions _).full _,(tableSites_ind _).mp (he.symm ▸ hI),?_⟩),he⟩
    rw [← tableSites_card,he,hq]

#print axioms actualForestLayer_card

end General.Strict.PathRates
