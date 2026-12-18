module

/- SPDX-License-Identifier: MIT -/
public import General.StrictLexRatios
public import General.StrictLayerMarginals
public import Mathlib.Data.Fin.Embedding

@[expose] public section

namespace General.Strict.Shadow

open Finset
open scoped FinsetFamily

variable {n : ℕ}

def liftOff (i : Fin (n+1)) (A : Ground n) : Ground (n+1) :=
  A.map i.succAboveEmb

def lowerOff (i : Fin (n+1)) (A : Ground (n+1)) : Ground n :=
  univ.filter (fun j => i.succAbove j ∈ A)

@[simp] theorem center_not_mem_liftOff (i : Fin (n+1)) (A : Ground n) : i ∉ liftOff i A := by
  intro h
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
  exact Fin.succAbove_ne i j hj

@[simp] theorem liftOff_card (i : Fin (n+1)) (A : Ground n) :
    (liftOff i A).card = A.card := Finset.card_map _

@[simp] theorem lift_lowerOff (i : Fin (n+1)) (A : Ground (n+1)) :
    liftOff i (lowerOff i A) = A.erase i := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, (Finset.mem_filter.mp hj).2⟩
  · intro hx
    obtain ⟨hj,hm⟩ := Finset.mem_erase.mp hx
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hj
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm ▸ hm⟩,hj⟩

def liftIn (i : Fin (n+1)) (A : Ground n) : Ground (n+1) := insert i (liftOff i A)

@[simp] theorem liftIn_card (i : Fin (n+1)) (A : Ground n) :
    (liftIn i A).card = A.card+1 := by
  rw [liftIn, Finset.card_insert_of_notMem (center_not_mem_liftOff i A), liftOff_card]

theorem liftIn_lowerOff_of_mem {i : Fin (n+1)} {A : Ground (n+1)} (hi : i ∈ A) :
    liftIn i (lowerOff i A) = A := by rw [liftIn, lift_lowerOff, Finset.insert_erase hi]

theorem liftOff_injective (i : Fin (n+1)) : Function.Injective (liftOff i) :=
  Finset.map_injective _

theorem liftIn_injective (i : Fin (n+1)) : Function.Injective (liftIn i) := by
  intro A B he
  apply liftOff_injective i
  have hh := congrArg (fun S : Ground (n+1) => S.erase i) he
  simpa [liftIn] using hh

noncomputable def deletedOutside (r : ℕ) (F : Family (n+1)) (i : Fin (n+1)) : Family n :=
  (rankLayer n r).filter (fun A => liftOff i A ∈ F)

noncomputable def deletedLink (r : ℕ) (F : Family (n+1)) (i : Fin (n+1)) : Family n :=
  (rankLayer n (r-1)).filter (fun A => liftIn i A ∈ F)

theorem deletedOutside_sized (r : ℕ) (F : Family (n+1)) (i : Fin (n+1)) :
    (deletedOutside r F i : Set (Ground n)).Sized r := by
  intro X hx
  exact mem_rankLayer.mp (Finset.mem_filter.mp hx).1

theorem deletedLink_sized (r : ℕ) (F : Family (n+1)) (i : Fin (n+1)) :
    (deletedLink r F i : Set (Ground n)).Sized (r-1) := by
  intro X hx
  exact mem_rankLayer.mp (Finset.mem_filter.mp hx).1

theorem deletedOutside_card {r : ℕ} {F : Family (n+1)}
    (hF : ∀ X ∈ F, X.card = r) (i : Fin (n+1)) :
    (deletedOutside r F i).card = Kneser.antiStarCount F i := by
  let e : Ground n ↪ Ground (n+1) := ⟨liftOff i, liftOff_injective i⟩
  have he : (deletedOutside r F i).map e = F.filter (i ∉ ·) := by
    ext X
    constructor
    · intro hX
      obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hX
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).2,center_not_mem_liftOff _ _⟩
    · intro hX
      obtain ⟨hXF,hXi⟩ := Finset.mem_filter.mp hX
      have hh : liftOff i (lowerOff i X) = X := by
        rw [lift_lowerOff, Finset.erase_eq_of_notMem hXi]
      refine Finset.mem_map.mpr ⟨lowerOff i X,Finset.mem_filter.mpr ⟨mem_rankLayer.mpr ?_,by simpa only [hh] using hXF⟩,hh⟩
      rw [← liftOff_card i (lowerOff i X),hh]
      exact hF X hXF
  rw [Kneser.antiStarCount,← he,Finset.card_map]

theorem deletedLink_card {r : ℕ} {F : Family (n+1)}
    (hF : ∀ X ∈ F, X.card = r) (i : Fin (n+1)) :
    (deletedLink r F i).card = Kneser.starCount F i := by
  let e : Ground n ↪ Ground (n+1) := ⟨liftIn i, liftIn_injective i⟩
  have he : (deletedLink r F i).map e = F.filter (i ∈ ·) := by
    ext X
    constructor
    · intro hX
      obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hX
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).2,Finset.mem_insert_self _ _⟩
    · intro hX
      obtain ⟨hXF,hXi⟩ := Finset.mem_filter.mp hX
      have hh : liftIn i (lowerOff i X) = X := liftIn_lowerOff_of_mem hXi
      refine Finset.mem_map.mpr ⟨lowerOff i X,Finset.mem_filter.mpr ⟨mem_rankLayer.mpr ?_,by simpa only [hh] using hXF⟩,hh⟩
      have h := liftIn_card i (lowerOff i X)
      rw [hh,hF X hXF] at h
      omega
  rw [Kneser.starCount,← he,Finset.card_map]

theorem deleted_cross {r : ℕ} {F : Family (n+1)}
    (hF : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y) (i : Fin (n+1)) :
    CrossMeets (deletedOutside r F i) (deletedLink r F i) := by
  intro X hX Y hY hdis
  apply hF _ (Finset.mem_filter.mp hX).2 _ (Finset.mem_filter.mp hY).2
  rw [liftIn,Finset.disjoint_insert_right]
  exact ⟨center_not_mem_liftOff _ _, (Finset.disjoint_map i.succAboveEmb).mpr hdis⟩

theorem deleted_cross_star_ceiling {r l : ℕ} (hr : 3 ≤ r) (hrl : r < l) (hl : 4 ≤ l)
    {F : Family ((r+l-1)+1)} (hF : ∀ X ∈ F, X.card = r)
    (hiF : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y) (i : Fin ((r+l-1)+1))
    (hG : 0 < Kneser.antiStarDensity r F i)
    (hlarge : ((r : ℚ)/l)^2*(1-Kneser.starDensity r F i) ≤ Kneser.antiStarDensity r F i) :
    Kneser.starDensity r F i ≤ 1 - blockShadowDensity (r+l-1) l := by
  have hD : rankDensity (r-1) (deletedLink r F i) = Kneser.starDensity r F i := by
    rw [rankDensity, deletedLink_card hF, Kneser.starDensity, Nat.add_sub_cancel]
  have hO : rankDensity r (deletedOutside r F i) = Kneser.antiStarDensity r F i := by
    rw [rankDensity, deletedOutside_card hF, Kneser.antiStarDensity, Nat.add_sub_cancel]
  rw [← hD] at hlarge ⊢
  rw [← hO] at hlarge hG
  exact cross_star_density_ceiling hr hrl hl (deletedOutside_sized r F i)
    (deletedLink_sized r F i) (deleted_cross hiF i) hG hlarge

theorem rankLayer_card (n r : ℕ) : (rankLayer n r).card = n.choose r := by
  simp [rankLayer]

theorem starDensity_one_antiStar_zero {r : ℕ} {F : Family (n+1)}
    (hr : r ≤ n) (hwide : r-1 ≤ n-r)
    (hF : ∀ X ∈ F, X.card = r) (hiF : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y)
    (i : Fin (n+1)) (hD : Kneser.starDensity r F i = 1) :
    Kneser.antiStarDensity r F i = 0 := by
  let L := deletedLink r F i
  let O := deletedOutside r F i
  have hL : L ⊆ rankLayer n (r-1) := Finset.filter_subset _ _
  have hR : (n.choose (r-1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show r-1 ≤ n by omega))
  rw [Kneser.starDensity, Nat.add_sub_cancel, ← deletedLink_card hF] at hD
  change (L.card : ℚ) / (n.choose (r-1) : ℚ) = 1 at hD
  have hcard := (div_eq_iff hR).mp hD
  rw [one_mul] at hcard
  have hLfull : L = rankLayer n (r-1) := Finset.eq_of_subset_of_card_le hL
    (by rw [rankLayer_card]; exact_mod_cast hcard.ge)
  have he : O = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro X hX
    have hc : r-1 ≤ Xᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin, deletedOutside_sized r F i hX]
      exact hwide
    obtain ⟨Y,hYX,hY⟩ := Finset.exists_subset_card_eq hc
    have hYL : Y ∈ L := by rw [hLfull]; exact mem_rankLayer.mpr hY
    exact deleted_cross hiF i X hX Y hYL
      (disjoint_of_subset_right hYX disjoint_compl_right)
  rw [Kneser.antiStarDensity, ← deletedOutside_card hF]
  change (O.card : ℚ) / _ = _
  rw [he,Finset.card_empty,Nat.cast_zero,zero_div]

#print axioms deleted_cross_star_ceiling
#print axioms starDensity_one_antiStar_zero

end General.Strict.Shadow
