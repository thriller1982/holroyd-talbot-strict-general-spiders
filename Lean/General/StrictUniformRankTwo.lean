module

/- SPDX-License-Identifier: MIT -/
public import General.StrictUniformCast

@[expose] public section

namespace General.Strict.Uniform

open Finset
open Kneser Constants

variable {m : ℕ}

theorem finite_pair_eq {i a : Fin m} {X : VertSet m} (hX : X.card = 2)
    (hi : i ∈ X) (ha : a ∈ X) (hne : a ≠ i) : X = {i,a} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,hi,ha]
  · rw [hX, Finset.card_insert_of_notMem (by simpa using hne.symm)]
    simp

theorem finite_pair_other {i : Fin m} {X : VertSet m} (hX : X.card = 2) (hi : i ∈ X) :
    ∃ a : Fin m, a ≠ i ∧ X = {i,a} := by
  have he : (X.erase i).card = 1 := by rw [Finset.card_erase_of_mem hi,hX]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp he
  have ha' : a ∈ X.erase i := by rw [ha]; simp
  obtain ⟨hne,haX⟩ := Finset.mem_erase.mp ha'
  exact ⟨a,hne,finite_pair_eq hX hi haX hne⟩

theorem outside_pair_bounds {F : Finset (VertSet m)}
    (hF : ∀ X ∈ F, X.card = 2) (hint : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y)
    (i : Fin m) (hmax : ∀ j, starCount F j ≤ starCount F i)
    (hO : 0 < antiStarCount F i) :
    starCount F i ≤ 2 ∧ antiStarCount F i ≤ 1 := by
  let In := F.filter (i ∈ ·)
  let Out := F.filter (i ∉ ·)
  obtain ⟨X,hX⟩ := Finset.card_pos.mp hO
  have hXF := (Finset.mem_filter.mp hX).1
  have hXi := (Finset.mem_filter.mp hX).2
  have hInSub : In ⊆ X.image (fun a => insert i ({a} : VertSet m)) := by
    intro Y hY
    obtain ⟨hYF,hYi⟩ := Finset.mem_filter.mp hY
    obtain ⟨a,haX,haY⟩ := Finset.not_disjoint_iff.mp (hint X hXF Y hYF)
    have hne : a ≠ i := fun h => hXi (h ▸ haX)
    exact Finset.mem_image.mpr ⟨a,haX,(finite_pair_eq (hF Y hYF) hYi haY hne).symm⟩
  have hCount : In.card ≤ 2 := (Finset.card_le_card hInSub).trans (Finset.card_image_le.trans (hF X hXF).le)
  have h2 : 1 < In.card := by
    have hXpos : 0 < X.card := by rw [hF X hXF]; decide
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hXpos
    have hin : X ∈ F.filter (a ∈ ·) := Finset.mem_filter.mpr ⟨hXF,ha⟩
    have h1i : 1 ≤ In.card := (Finset.card_pos.mpr ⟨X,hin⟩).trans_le (hmax a)
    obtain ⟨Y,hY⟩ := Finset.card_pos.mp h1i
    obtain ⟨hYF,hYi⟩ := Finset.mem_filter.mp hY
    obtain ⟨b,hbX,hbY⟩ := Finset.not_disjoint_iff.mp (hint X hXF Y hYF)
    have hne : X ≠ Y := fun he => hXi (he.symm ▸ hYi)
    have hCb : 1 < (F.filter (b ∈ ·)).card :=
      Finset.one_lt_card_iff.mpr ⟨X,Y,Finset.mem_filter.mpr ⟨hXF,hbX⟩,
        Finset.mem_filter.mpr ⟨hYF,hbY⟩,hne⟩
    exact hCb.trans_le (hmax b)
  obtain ⟨Y,Z,hY,hZ,hYZ⟩ := Finset.one_lt_card_iff.mp h2
  obtain ⟨hYF,hYi⟩ := Finset.mem_filter.mp hY
  obtain ⟨hZF,hZi⟩ := Finset.mem_filter.mp hZ
  obtain ⟨a,hai,ha⟩ := finite_pair_other (hF Y hYF) hYi
  obtain ⟨b,hbi,hb⟩ := finite_pair_other (hF Z hZF) hZi
  have hab : a ≠ b := by intro h; exact hYZ (ha.trans (h ▸ hb.symm))
  have hOut : Out ⊆ ({ {a,b} } : Finset (VertSet m)) := by
    intro T hT
    obtain ⟨hTF,hTi⟩ := Finset.mem_filter.mp hT
    have hTA : a ∈ T := by
      obtain ⟨p,hpT,hpY⟩ := Finset.not_disjoint_iff.mp (hint T hTF Y hYF)
      rw [ha, Finset.mem_insert, Finset.mem_singleton] at hpY
      rcases hpY with rfl | rfl
      · exact (hTi hpT).elim
      · exact hpT
    have hTB : b ∈ T := by
      obtain ⟨p,hpT,hpZ⟩ := Finset.not_disjoint_iff.mp (hint T hTF Z hZF)
      rw [hb, Finset.mem_insert, Finset.mem_singleton] at hpZ
      rcases hpZ with rfl | rfl
      · exact (hTi hpT).elim
      · exact hpT
    exact Finset.mem_singleton.mpr (finite_pair_eq (hF T hTF) hTA hTB hab.symm)
  exact ⟨hCount,by simpa [antiStarCount,Out] using Finset.card_le_card hOut⟩

theorem rank_two_uniform_strict (N : ℕ) (hN : 4 ≤ N)
    (F : Finset (VertSet ((2+N-1)+1))) (hF : ∀ X ∈ F, X.card = 2)
    (hint : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y) (i : Fin ((2+N-1)+1))
    (hmax : ∀ j, starDensity 2 F j ≤ starDensity 2 F i)
    (hD : starDensity 2 F i < 1) :
    antiStarDensity 2 F i < (paperConstants 2 N).c*(1-starDensity 2 F i) := by
  let k := paperConstants 2 N
  let D := starDensity 2 F i
  let G := antiStarDensity 2 F i
  have hNQ : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have hC := c_is_max 2 (N:Int) (by decide) (by exact_mod_cast hN)
  change k.c = max k.cFirst k.cSecond at hC
  have hC₂ : 2/((N : ℚ)+5) ≤ k.c := by
    rw [hC]
    have he : k.cSecond = 2/((N : ℚ)+5) := by simp [k,paperConstants,cSecond]; ring
    rw [← he]
    exact le_max_right _ _
  have hCpos : 0 < k.c := (div_pos (by norm_num) (by linarith)).trans_le hC₂
  change G < k.c*(1-D)
  by_cases ho : antiStarCount F i = 0
  · have hG : G = 0 := by simp [G,antiStarDensity,ho]
    rw [hG]
    exact mul_pos hCpos (sub_pos.mpr hD)
  have hstep : ∀ j, starCount F j ≤ starCount F i := by
    intro j
    have hy := hmax j
    unfold starDensity at hy
    simp only [Nat.add_sub_cancel, Nat.reduceSub, Nat.choose_one_right] at hy
    have hd : (0 : ℚ) < (2+N-1 : ℕ) := by exact_mod_cast (show 0 < 2+N-1 by omega)
    have h := (div_le_div_iff_of_pos_right hd).mp hy
    exact_mod_cast h
  obtain ⟨hCnt,hOut⟩ := outside_pair_bounds hF hint i hstep (Nat.pos_of_ne_zero ho)
  have hGD : G ≤ 2/(((N : ℚ)+1)*N) := by
    have heNat := Nat.choose_succ_right_eq (N+1) 1
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at heNat
    have he : ((N+1).choose 2 : ℚ)*2 = ((N : ℚ)+1)*N := by exact_mod_cast heNat
    unfold G antiStarDensity
    simp only [Nat.add_sub_cancel, show 2+N-1 = N+1 by omega]
    rw [← he]
    have hden : 0 < ((N+1).choose 2 : ℚ) := by exact_mod_cast Nat.choose_pos (show 2 ≤ N+1 by omega)
    rw [show (2 : ℚ)/(((N+1).choose 2 : ℚ)*2) = 1/((N+1).choose 2 : ℚ) by
      have hh := hden.ne'; field_simp]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hOut) hden.le
  have hDD : D ≤ 2/((N : ℚ)+1) := by
    unfold D starDensity
    simp only [Nat.add_sub_cancel, show 2+N-1 = N+1 by omega, Nat.reduceSub,
      Nat.choose_one_right, Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hCnt) (by linarith)
  have hcmp : 2/(((N : ℚ)+1)*N) < (2/((N : ℚ)+5))*(1-2/((N : ℚ)+1)) := by
    have hd : 0 < (N : ℚ)+1 := by linarith
    have he : 0 < (N : ℚ)+5 := by linarith
    have hn : (0 : ℚ) < N := by linarith
    have hleft : 2/(((N : ℚ)+1)*N)*(((N : ℚ)+1)*N*((N : ℚ)+5)) = 2*((N : ℚ)+5) := by
      have h1 := hd.ne'; have h2 := hn.ne'; field_simp
    have hright : (2/((N : ℚ)+5))*(1-2/((N : ℚ)+1))*(((N : ℚ)+1)*N*((N : ℚ)+5)) =
        2*(N : ℚ)*((N : ℚ)-1) := by
      have h1 := hd.ne'; have h2 := he.ne'; field_simp; ring
    apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos hd hn) he).le
    rw [hleft,hright]
    nlinarith only [mul_nonneg (show 0 ≤ (N : ℚ)-4 by linarith) (show 0 ≤ (N : ℚ)+2 by linarith)]
  exact hGD.trans_lt (hcmp.trans_le
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left hDD 1) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₂ (sub_pos.mpr hD).le)))

#print axioms rank_two_uniform_strict

end General.Strict.Uniform
