module

/- SPDX-License-Identifier: MIT -/
public import General.StrictUniformRankTwo
public import General.StrictUniformRankThree

@[expose] public section

namespace General.Strict.Uniform

open Finset
open Kneser Constants

theorem starDensity_le_one {n r : ℕ} (F : Finset (VertSet (n+1)))
    (hF : ∀ X ∈ F, X.card = r) (i : Fin (n+1)) (hr : r-1 ≤ n) :
    starDensity r F i ≤ 1 := by
  have hh : Shadow.deletedLink r F i ⊆ Shadow.rankLayer n (r-1) := Finset.filter_subset _ _
  have hc := Finset.card_le_card hh
  rw [Shadow.deletedLink_card hF,Shadow.rankLayer_card] at hc
  have hp : (0 : ℚ) < n.choose (r-1) := by exact_mod_cast Nat.choose_pos hr
  unfold starDensity
  rw [Nat.add_sub_cancel]
  exact (div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hc)

/-- The complete quantitative uniform-layer lemma from Section 1 of the
    manuscript, including the strict inequality unless the star is full.
    The ambient size (r+N-1)+1 is r+N in the asserted parameter range. -/
theorem strict_uniform_layer (r N : ℕ) (hr : 2 ≤ r) (hN : 2*r ≤ N)
    (F : Finset (VertSet ((r+N-1)+1))) (hF : ∀ X ∈ F, X.card = r)
    (hint : ∀ X ∈ F, ∀ Y ∈ F, ¬ Disjoint X Y) (i : Fin ((r+N-1)+1))
    (hmax : ∀ j, starDensity r F j ≤ starDensity r F i) :
    let D := starDensity r F i
    let G := antiStarDensity r F i
    let c := max (2*(r : ℚ)/(5*N-4*r+6)) ((r : ℚ)/(N+2*r+1))
    G ≤ c*(1-D) ∧ (D < 1 → G < c*(1-D)) := by
  intro D G c
  let k := paperConstants r N
  have hr' : (2 : Int) ≤ r := by exact_mod_cast hr
  have hn' : 2*(r : Int) ≤ N := by exact_mod_cast hN
  have he : k.c = c := by
    have hh := c_is_max (r:Int) N hr' hn'
    simpa [k,c,cFirst,cSecond,paperConstants] using hh
  have hd : D ≤ 1 := starDensity_le_one F hF i (by omega)
  have hc : D < 1 → G < c*(1-D) := by
    intro ht
    rw [← he]
    by_cases h3 : 3 ≤ r
    · exact rank_three_uniform_strict r N h3 hN F hF hint i hmax ht
    · obtain rfl : r = 2 := by omega
      exact rank_two_uniform_strict N (by omega) F hF hint i hmax ht
  refine ⟨?_,hc⟩
  rcases hd.lt_or_eq with hd | he'
  · exact (hc hd).le
  · have hg : G = 0 := Shadow.starDensity_one_antiStar_zero (by omega) (by omega) hF hint i he'
    rw [he',hg,sub_self,mul_zero]

#print axioms strict_uniform_layer

end General.Strict.Uniform
