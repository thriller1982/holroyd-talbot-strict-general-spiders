module

/- SPDX-License-Identifier: MIT -/
public import General.StrictRateAssembly

@[expose] public section

namespace General.Strict.PathRates

open Finset

variable {V J : Type*} [DecidableEq V] [DecidableEq J]

/-- A new endpoint has at most one old neighbor; different endpoints may
    be isolated but cannot share an old neighbor. -/
def DistinctNeighbors (near : J → Option V) : Prop :=
  ∀ ⦃i j v⦄, near i = some v → near j = some v → i = j

def blocks (near : J → Option V) (S : Finset V) (i : J) : Prop :=
  ∃ v ∈ S, near i = some v

noncomputable def blocked (near : J → Option V) (T : Finset J) (S : Finset V) : Finset J := by
  classical
  exact T.filter (blocks near S)

noncomputable def swappedNeighbors (near : J → Option V) (S : Finset V) (R : Finset J) :
    Finset V := by
  classical
  exact S.filter (fun v => ∃ i ∈ R, near i = some v)

def ValidRecovery (near : J → Option V) (Ind : Finset V → Prop) (T : Finset J)
    (S : Finset V) (W : Finset J) : Prop :=
  Ind S ∧ W ⊆ T ∧ ∀ i ∈ W, ¬ blocks near S i

omit [DecidableEq V] [DecidableEq J] in
@[simp] theorem mem_blocked {near : J → Option V} {T : Finset J} {S : Finset V} {i : J} :
    i ∈ blocked near T S ↔ i ∈ T ∧ blocks near S i := by classical simp [blocked]

omit [DecidableEq J] in
@[simp] theorem mem_swappedNeighbors {near : J → Option V} {S : Finset V} {R : Finset J} {v : V} :
    v ∈ swappedNeighbors near S R ↔ v ∈ S ∧ ∃ i ∈ R, near i = some v := by
  classical
  simp [swappedNeighbors]

omit [DecidableEq J] in
theorem swappedNeighbors_subset (near : J → Option V) (S : Finset V) (R : Finset J) :
    swappedNeighbors near S R ⊆ S := fun _ h => (mem_swappedNeighbors.mp h).1

omit [DecidableEq J] in
theorem recover_swap_card {near : J → Option V} (hn : DistinctNeighbors near)
    {T : Finset J} {S : Finset V} {R : Finset J} (hR : R ⊆ blocked near T S) :
    (swappedNeighbors near S R).card = R.card := by
  classical
  have hv (i : J) (hi : i ∈ R) : ∃ v ∈ S, near i = some v :=
    (mem_blocked.mp (hR hi)).2
  let f (i : J) (hi : i ∈ R) := Classical.choose (hv i hi)
  have hfs (i : J) (hi : i ∈ R) : f i hi ∈ S := (Classical.choose_spec (hv i hi)).1
  have hfn (i : J) (hi : i ∈ R) : near i = some (f i hi) := (Classical.choose_spec (hv i hi)).2
  symm
  apply Finset.card_bij f
  · intro i hi
    exact mem_swappedNeighbors.mpr ⟨hfs i hi,⟨i,hi,hfn i hi⟩⟩
  · intro i hi j hj h
    exact hn (hfn i hi) (h.trans (by rfl) ▸ hfn j hj)
  · intro v hv
    obtain ⟨_,i,hi,he⟩ := mem_swappedNeighbors.mp hv
    exact ⟨i,hi,Option.some.inj ((hfn i hi).symm.trans he)⟩

omit [DecidableEq J] in
/-- All replaced neighbors can be reconstructed from the final old set
    and the subset of endpoints marked as replacements. -/
theorem recover_original_set {near : J → Option V} {T : Finset J} {S : Finset V} {R : Finset J}
    (hR : R ⊆ blocked near T S) (x : V) :
    x ∈ S ↔ x ∈ S \ swappedNeighbors near S R ∨ ∃ i ∈ R, near i = some x := by
  constructor
  · intro hx
    by_cases h : x ∈ swappedNeighbors near S R
    · exact Or.inr (mem_swappedNeighbors.mp h).2
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  · rintro (h | ⟨i,hi,hx⟩)
    · exact (Finset.mem_sdiff.mp h).1
    · obtain ⟨y,hy,he⟩ := (mem_blocked.mp (hR hi)).2
      obtain rfl : x = y := Option.some.inj (hx.symm.trans he)
      exact hy

omit [DecidableEq J] in
theorem full_recovery_injective {near : J → Option V} {T : Finset J}
    {S S' : Finset V} {R R' : Finset J}
    (hR : R ⊆ blocked near T S) (hR' : R' ⊆ blocked near T S')
    (he : (S \ swappedNeighbors near S R,R) = (S' \ swappedNeighbors near S' R',R')) :
    S = S' ∧ R = R' := by
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change S \ swappedNeighbors near S R = S' \ swappedNeighbors near S' R' at h₁
  change R = R' at h₂
  refine ⟨?_,h₂⟩
  ext x
  rw [recover_original_set hR, recover_original_set hR', h₁,h₂]

omit [DecidableEq J] in
theorem swap_recovers_independent {near : J → Option V} {Ind : Finset V → Prop} {T : Finset J}
    (hInd : ∀ ⦃X Y⦄, X ⊆ Y → Ind Y → Ind X)
    {S : Finset V} (hS : Ind S) {R : Finset J} (hR : R ⊆ blocked near T S) :
    ValidRecovery near Ind T (S \ swappedNeighbors near S R) R := by
  refine ⟨hInd Finset.sdiff_subset hS, fun _ hi => (mem_blocked.mp (hR hi)).1,?_⟩
  intro i hi
  rintro ⟨v,hv,he⟩
  obtain ⟨hvS,hvn⟩ := Finset.mem_sdiff.mp hv
  exact hvn (mem_swappedNeighbors.mpr ⟨hvS,i,hi,he⟩)

theorem add_available_recovers_independent {near : J → Option V} {Ind : Finset V → Prop} {T : Finset J}
    (hInd : ∀ ⦃X Y⦄, X ⊆ Y → Ind Y → Ind X)
    {S : Finset V} (hS : Ind S) {R : Finset J} (hR : R ⊆ blocked near T S)
    {i : J} (hi : i ∈ T) (hNo : ¬ blocks near S i) :
    ValidRecovery near Ind T (S \ swappedNeighbors near S R) (insert i R) := by
  have h := swap_recovers_independent hInd hS hR
  refine ⟨h.1,Finset.insert_subset_iff.mpr ⟨hi,h.2.1⟩,?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact fun ⟨v,hv,he⟩ => hNo ⟨v,Finset.sdiff_subset hv,he⟩
  · exact h.2.2 _ hj

omit [DecidableEq J] in
theorem replacement_size {near : J → Option V} (hn : DistinctNeighbors near) {T : Finset J}
    {S : Finset V} {R : Finset J} (hR : R ⊆ blocked near T S) :
    (S \ swappedNeighbors near S R).card + R.card = S.card := by
  rw [Finset.card_sdiff_of_subset (swappedNeighbors_subset near S R),recover_swap_card hn hR]
  have hh := Finset.card_le_card (swappedNeighbors_subset near S R)
  rw [recover_swap_card hn hR] at hh
  omega

theorem addition_size {near : J → Option V} (hn : DistinctNeighbors near) {T : Finset J}
    {S : Finset V} {R : Finset J} (hR : R ⊆ blocked near T S)
    {i : J} (hi : ¬ blocks near S i) :
    (S \ swappedNeighbors near S R).card + (insert i R).card = S.card+1 := by
  have hni : i ∉ R := fun h => hi ((mem_blocked.mp (hR h)).2)
  rw [Finset.card_insert_of_notMem hni, ← Nat.add_assoc,replacement_size hn hR]

/-- Once the added endpoint is marked, two constructions with the same
    output must agree, including the replacement choices and the input. -/
theorem marked_add_injective {near : J → Option V} {T : Finset J}
    {S S' : Finset V} {R R' : Finset J} {i : J}
    (hR : R ⊆ blocked near T S) (hR' : R' ⊆ blocked near T S')
    (hi : ¬ blocks near S i) (hi' : ¬ blocks near S' i)
    (he : (S \ swappedNeighbors near S R,insert i R) =
          (S' \ swappedNeighbors near S' R',insert i R')) :
    S = S' ∧ R = R' := by
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun z : Finset V × Finset J => z.2.erase i) he
  have hni : i ∉ R := fun h => hi ((mem_blocked.mp (hR h)).2)
  have hni' : i ∉ R' := fun h => hi' ((mem_blocked.mp (hR' h)).2)
  have hRrec : R = R' := by simpa [hni,hni'] using h₂
  exact full_recovery_injective hR hR' (Prod.ext h₁ hRrec)

#print axioms add_available_recovers_independent
#print axioms marked_add_injective
#print axioms full_recovery_injective
#print axioms addition_size


noncomputable def fullBlockInputs (near : J → Option V) (T : Finset J) (Y : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact Y.filter (fun S => T ⊆ blocked near T S)

noncomputable def availableInputs (near : J → Option V) (T : Finset J) (Y : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact Y.filter (fun S => ¬ T ⊆ blocked near T S)

/-- If all designated endpoints are blocked, toggling any subset gives
    distinct outputs, both within an input and across inputs. -/
theorem full_block_card_charge {near : J → Option V}
    {T : Finset J} {Y : Finset (Finset V)} {X : Finset (Finset V × Finset J)}
    (hX : ∀ S ∈ fullBlockInputs near T Y, ∀ R ⊆ T, (S \ swappedNeighbors near S R,R) ∈ X) :
    2^T.card*(fullBlockInputs near T Y).card ≤ X.card := by
  classical
  let Z := (fullBlockInputs near T Y) ×ˢ T.powerset
  let f (p : Finset V × Finset J) := (p.1 \ swappedNeighbors near p.1 p.2,p.2)
  have hZ : Z.image f ⊆ X := by
    intro p hp
    obtain ⟨⟨S,R⟩,hSR,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hS,hR⟩ := Finset.mem_product.mp hSR
    exact hX S hS R (Finset.mem_powerset.mp hR)
  have hInj : Set.InjOn f Z := by
    rintro ⟨S,R⟩ hp ⟨S',R'⟩ hp' he
    obtain ⟨hS,hR⟩ := Finset.mem_product.mp hp
    obtain ⟨hS',hR'⟩ := Finset.mem_product.mp hp'
    have hS'' := (Finset.mem_filter.mp hS).2
    have hS''' := (Finset.mem_filter.mp hS').2
    obtain ⟨he1,he2⟩ := full_recovery_injective
      ((Finset.mem_powerset.mp hR).trans hS'')
      ((Finset.mem_powerset.mp hR').trans hS''') he
    exact Prod.ext he1 he2
  have hh := Finset.card_le_card hZ
  rw [Finset.card_image_of_injOn hInj] at hh
  simpa [Z,Finset.card_product,Finset.card_powerset,Nat.mul_comm] using hh

#print axioms full_block_card_charge



theorem choose_two_rat (b : ℕ) :
    (b.choose 2 : ℚ) = (b : ℚ)*((b : ℚ)-1)/2 := by
  cases b with
  | zero => norm_num
  | succ b =>
    have hh := Nat.choose_succ_right_eq (b+1) 1
    rw [Nat.choose_one_right, Nat.add_sub_cancel] at hh
    have hq : (((b+1).choose 2 : ℕ) : ℚ)*2 = ((b : ℚ)+1)*(b : ℚ) := by exact_mod_cast hh
    apply (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mpr
    push_cast
    linarith only [hq]

theorem replacement_weights_ge (B : Finset J) :
    1 ≤ (∑ R ∈ B.powerset, 1/((R.card : ℚ)+1)) ∧
    (B.card : ℚ) ≤ (∑ R ∈ B.powerset, 1/((R.card : ℚ)+1)) := by
  classical
  let W := fun R : Finset J => (1/((R.card : ℚ)+1))
  let P₀ := B.powersetCard 0
  let P₁ := B.powersetCard 1
  let P₂ := B.powersetCard 2
  have hD (a b : ℕ) (hne : a ≠ b) : Disjoint (B.powersetCard a) (B.powersetCard b) := by
    rw [Finset.disjoint_left]
    intro X hx hy
    exact hne ((Finset.mem_powersetCard.mp hx).2.symm.trans (Finset.mem_powersetCard.mp hy).2)
  have hu : (P₀ ∪ P₁) ∪ P₂ ⊆ B.powerset := by
    intro X hX
    rw [Finset.mem_union,Finset.mem_union] at hX
    rcases hX with (h|h)|h <;> exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  have ht : (∑ R ∈ (P₀ ∪ P₁) ∪ P₂, W R) ≤ ∑ R ∈ B.powerset, W R :=
    Finset.sum_le_sum_of_subset_of_nonneg hu (fun R _ _ => div_nonneg (by norm_num) (by positivity))
  have hc (k : ℕ) : (∑ R ∈ B.powersetCard k, W R) = (B.card.choose k : ℚ)/(k+1) := by
    calc
      _ = ∑ _R ∈ B.powersetCard k, (1/((k : ℚ)+1)) := by
        apply Finset.sum_congr rfl
        intro R hR
        dsimp [W]
        rw [(Finset.mem_powersetCard.mp hR).2]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,mul_one_div]
  have hD₂ : Disjoint (P₀ ∪ P₁) P₂ :=
    Finset.disjoint_union_left.mpr ⟨hD 0 2 (by decide),hD 1 2 (by decide)⟩
  rw [Finset.sum_union hD₂,Finset.sum_union (hD 0 1 (by decide))] at ht
  change (∑ R ∈ B.powersetCard 0, W R) +(∑ R ∈ B.powersetCard 1, W R)+
    (∑ R ∈ B.powersetCard 2, W R) ≤ _ at ht
  rw [hc,hc,hc,Nat.choose_zero_right,Nat.choose_one_right] at ht
  have h1 : 1 ≤ 1+((B.card : ℚ)/2)+((B.card.choose 2 : ℚ)/3) := by
    have hn : 0 ≤ (B.card : ℚ)/2 := by positivity
    have hn' : 0 ≤ (B.card.choose 2 : ℚ)/3 := by positivity
    linarith only [hn,hn']
  have h2 : (B.card : ℚ) ≤ 1+((B.card : ℚ)/2)+((B.card.choose 2 : ℚ)/3) := by
    rw [choose_two_rat]
    nlinarith only [sq_nonneg ((B.card : ℚ)-2)]
  have ht' : _ ≤ (∑ R ∈ B.powerset, W R) := ht
  norm_num at ht'
  exact ⟨h1.trans ht',h2.trans ht'⟩

omit [DecidableEq V] in
/-- Charging only zero, one or two swaps is sufficient for the required
    lower bound, so the finite audit never needs a closed-form power sum. -/
theorem available_weight_lower (near : J → Option V) (T : Finset J) (S : Finset V)
    (hAvail : ¬ T ⊆ blocked near T S) :
    (T.card : ℚ)-1 ≤ ((T \ blocked near T S).card : ℚ) *
      (∑ R ∈ (blocked near T S).powerset, 1/((R.card : ℚ)+1)) := by
  let B := blocked near T S
  let b := (B.card : ℚ)
  let t := (T.card : ℚ)
  let z := ∑ R ∈ B.powerset, (1/((R.card : ℚ)+1))
  have hsub : B ⊆ T := fun _ h => (mem_blocked.mp h).1
  have hc : ((T \ B).card : ℚ) = t-b := by
    rw [Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub)]
  have hne : (T \ B).Nonempty := Finset.sdiff_nonempty.mpr hAvail
  have hp : 0 < (t-b) := by rw [← hc]; exact_mod_cast Finset.card_pos.mpr hne
  obtain ⟨h1,h2⟩ := replacement_weights_ge B
  change t-1 ≤ ((T \ B).card : ℚ)*z
  rw [hc]
  by_cases hb : B.card = 0
  · have hb' : b = 0 := by simp [b,hb]
    have hh := mul_le_mul_of_nonneg_left h1 hp.le
    rw [hb',sub_zero,mul_one] at hh
    rw [hb',sub_zero]
    change t ≤ t*z at hh
    linarith only [hh]
  · have hb' : (1 : ℚ) ≤ b := by dsimp [b]; exact_mod_cast (show 1 ≤ B.card by omega)
    have hp' : (1 : ℚ) ≤ t-b := by rw [← hc]; exact_mod_cast Finset.card_pos.mpr hne
    have hprod := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hp')
    have hh := mul_le_mul_of_nonneg_left h2 hp.le
    change (t-b)*b ≤ (t-b)*z at hh
    nlinarith only [hprod,hh]

#print axioms available_weight_lower


/-- Weighting by the reciprocal of the number of new endpoints compensates
    for the forgotten choice of which endpoint was added. -/
theorem available_block_card_charge {near : J → Option V} {T : Finset J} {Y : Finset (Finset V)}
    {X : Finset (Finset V × Finset J)}
    (hX : ∀ S ∈ availableInputs near T Y, ∀ R ⊆ blocked near T S,
       ∀ i ∈ T \ blocked near T S, (S \ swappedNeighbors near S R,insert i R) ∈ X) :
    ((T.card : ℚ)-1)*(availableInputs near T Y).card ≤ X.card := by
  classical
  let U := availableInputs near T Y
  let Z : Finset (Σ _ : Finset V, J × Finset J) :=
    U.sigma (fun S => (T \ blocked near T S) ×ˢ (blocked near T S).powerset)
  let W : Finset (Σ _ : Finset V × Finset J, J) := X.sigma (fun S => S.2)
  let f := fun (p : Σ _ : Finset V, J × Finset J) =>
    (⟨(p.1 \ swappedNeighbors near p.1 p.2.2,insert p.2.1 p.2.2),p.2.1⟩ :
      Σ _ : Finset V × Finset J, J)
  let u : (Σ _ : Finset V × Finset J, J) → ℚ :=
    fun out => 1/(out.1.2.card : ℚ)
  have hImage : Z.image f ⊆ W := by
    intro p hp
    obtain ⟨⟨S,i,R⟩,hSIR,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hSU,hz⟩ := Finset.mem_sigma.mp hSIR
    obtain ⟨hi,hR⟩ := Finset.mem_product.mp hz
    exact Finset.mem_sigma.mpr
      ⟨hX S hSU R (Finset.mem_powerset.mp hR) i hi,Finset.mem_insert_self _ _⟩
  have hInject : Set.InjOn f Z := by
    rintro ⟨S,i,R⟩ hSIR ⟨S',i',R'⟩ hSIR' he
    obtain ⟨_,hz⟩ := Finset.mem_sigma.mp hSIR
    obtain ⟨_,hz'⟩ := Finset.mem_sigma.mp hSIR'
    obtain ⟨hi,hR⟩ := Finset.mem_product.mp hz
    obtain ⟨hi',hR'⟩ := Finset.mem_product.mp hz'
    have hii : i = i' := by simpa [f] using congrArg (fun p : Σ _ : Finset V × Finset J, J => p.2) he
    subst i'
    have hNo : ¬ blocks near S i := fun h =>
      (Finset.mem_sdiff.mp hi).2 (mem_blocked.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)
    have hNo' : ¬ blocks near S' i := fun h =>
      (Finset.mem_sdiff.mp hi').2 (mem_blocked.mpr ⟨(Finset.mem_sdiff.mp hi').1,h⟩)
    obtain ⟨he1,he2⟩ := marked_add_injective (Finset.mem_powerset.mp hR)
      (Finset.mem_powerset.mp hR') hNo hNo' (congrArg Sigma.fst he)
    change S = S' at he1
    change R = R' at he2
    subst S'
    subst R'
    rfl
  have hWbound : (∑ out ∈ W, u out) ≤ X.card := by
    unfold W
    rw [Finset.sum_sigma]
    rw [show (X.card : ℚ) = ∑ _ ∈ X, (1 : ℚ) by simp]
    apply Finset.sum_le_sum
    intro out _
    dsimp [u]
    rw [Finset.sum_const,nsmul_eq_mul]
    by_cases h : out.2.card = 0
    · simp [h]
    · have hh : (out.2.card : ℚ) ≠ 0 := by exact_mod_cast h
      rw [← mul_div_assoc,mul_one,div_self hh]
  have hZbound : (∑ inp ∈ Z, u (f inp)) ≤ X.card := by
    rw [← Finset.sum_image hInject]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hImage
      (fun out _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _))).trans hWbound
  apply le_trans _ hZbound
  unfold Z
  rw [Finset.sum_sigma]
  rw [show ((T.card : ℚ)-1)*(U.card : ℚ) = ∑ _S ∈ U, ((T.card : ℚ)-1) by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]]
  apply Finset.sum_le_sum
  intro S hS
  have ha : ¬ T ⊆ blocked near T S := (Finset.mem_filter.mp hS).2
  have hh := available_weight_lower near T S ha
  rw [Finset.sum_product]
  have hsum : (∑ i ∈ T \ blocked near T S, ∑ R ∈ (blocked near T S).powerset,
      u (f ⟨S,i,R⟩)) = ((T \ blocked near T S).card : ℚ) *
        (∑ R ∈ (blocked near T S).powerset, 1/((R.card : ℚ)+1)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro R hR
    have hni : i ∉ R := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_powerset.mp hR h)
    dsimp [u,f]
    rw [Finset.card_insert_of_notMem hni,Nat.cast_add,Nat.cast_one]
  rw [hsum]
  exact hh

omit [DecidableEq V] in
theorem recovery_inputs_partition (near : J → Option V) (T : Finset J) (Y : Finset (Finset V)) :
    (fullBlockInputs near T Y).card + (availableInputs near T Y).card = Y.card := by
  classical
  exact Finset.card_filter_add_card_filter_not (s:=Y) (fun S => T ⊆ blocked near T S)

#print axioms available_block_card_charge
#print axioms recovery_inputs_partition


theorem endpoint_recovery_B13 {near : J → Option V} {T : Finset J}
    {Y : Finset (Finset V)} {X Xsmall : Finset (Finset V × Finset J)} {s : ℚ}
    (ht : 4 ≤ T.card) (hs : 2 ≤ s)
    (hAdd : ∀ S ∈ availableInputs near T Y, ∀ R ⊆ blocked near T S,
       ∀ i ∈ T \ blocked near T S, (S \ swappedNeighbors near S R,insert i R) ∈ X)
    (hSwap : ∀ S ∈ fullBlockInputs near T Y, ∀ R ⊆ T, (S \ swappedNeighbors near S R,R) ∈ Xsmall)
    (hGrowth : 2*(Xsmall.card : ℚ) ≤ (s-1)*(X.card : ℚ)) :
    ((T.card : ℚ)-3-(s-2)/20)*(Y.card : ℚ) ≤ X.card := by
  have h0 := available_block_card_charge hAdd
  have hq : (2 : ℚ)^T.card*((fullBlockInputs near T Y).card : ℚ) ≤ (Xsmall.card : ℚ) := by
    exact_mod_cast full_block_card_charge hSwap
  have h1 : (2 : ℚ)^(T.card+1)*((fullBlockInputs near T Y).card : ℚ) ≤ (s-1)*(X.card : ℚ) := by
    have h := (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℚ) ≤ 2)).trans hGrowth
    rw [pow_succ]
    nlinarith only [h]
  have hr := recovery_merge ht hs (Nat.cast_nonneg X.card)
    (Nat.cast_nonneg (availableInputs near T Y).card)
    (Nat.cast_nonneg (fullBlockInputs near T Y).card) h0 h1
  have hcard : ((availableInputs near T Y).card : ℚ)+((fullBlockInputs near T Y).card : ℚ) = Y.card := by
    exact_mod_cast (by simpa only [Nat.add_comm] using recovery_inputs_partition near T Y :
      (availableInputs near T Y).card+(fullBlockInputs near T Y).card = Y.card)
  rwa [hcard] at hr

theorem endpoint_recovery_B2 {near : J → Option V} {T : Finset J}
    {Y : Finset (Finset V)} {X Xsmall : Finset (Finset V × Finset J)}
    (ht : 6 ≤ T.card)
    (hAdd : ∀ S ∈ availableInputs near T Y, ∀ R ⊆ blocked near T S,
       ∀ i ∈ T \ blocked near T S, (S \ swappedNeighbors near S R,insert i R) ∈ X)
    (hSwap : ∀ S ∈ fullBlockInputs near T Y, ∀ R ⊆ T, (S \ swappedNeighbors near S R,R) ∈ Xsmall)
    (hGrowth : (Xsmall.card : ℚ)/15 ≤ X.card) :
    ((T.card : ℚ)-5)*(Y.card : ℚ) ≤ 2*(X.card : ℚ) := by
  have h0 := available_block_card_charge hAdd
  have hq : (2 : ℚ)^T.card*((fullBlockInputs near T Y).card : ℚ) ≤ (Xsmall.card : ℚ) := by
    exact_mod_cast full_block_card_charge hSwap
  have h1 := (div_le_div_of_nonneg_right hq (by norm_num : (0:ℚ) ≤ 15)).trans hGrowth
  have hr := recovery_B₂_merge ht (Nat.cast_nonneg (availableInputs near T Y).card)
    (Nat.cast_nonneg (fullBlockInputs near T Y).card) h0 h1
  have hcard : ((availableInputs near T Y).card : ℚ)+((fullBlockInputs near T Y).card : ℚ) = Y.card := by
    exact_mod_cast (by simpa only [Nat.add_comm] using recovery_inputs_partition near T Y :
      (availableInputs near T Y).card+(fullBlockInputs near T Y).card = Y.card)
  rwa [hcard] at hr

#print axioms endpoint_recovery_B13
#print axioms endpoint_recovery_B2


noncomputable def oldConfigurations (B : Finset V) (Ind : Finset V → Prop) (r : ℕ) : Finset (Finset V) := by
  classical
  exact (B.powersetCard r).filter Ind

noncomputable def newConfigurations (B : Finset V) (T : Finset J) (near : J → Option V)
    (Ind : Finset V → Prop) (r : ℕ) : Finset (Finset V × Finset J) := by
  classical
  exact (B.powerset ×ˢ T.powerset).filter
    (fun p => p.1.card+p.2.card = r ∧ ValidRecovery near Ind T p.1 p.2)

omit [DecidableEq V] in
theorem mem_oldConfigurations {B : Finset V} {Ind : Finset V → Prop} {r : ℕ} {S : Finset V} :
    S ∈ oldConfigurations B Ind r ↔ S ⊆ B ∧ S.card = r ∧ Ind S := by
  classical
  simp [oldConfigurations,and_assoc]

omit [DecidableEq V] [DecidableEq J] in
theorem mem_newConfigurations {B : Finset V} {T : Finset J} {near : J → Option V}
    {Ind : Finset V → Prop} {r : ℕ} {S : Finset V} {R : Finset J} :
    (S,R) ∈ newConfigurations B T near Ind r ↔
      S ⊆ B ∧ S.card+R.card = r ∧ ValidRecovery near Ind T S R := by
  classical
  rw [newConfigurations,Finset.mem_filter,Finset.mem_product,Finset.mem_powerset,Finset.mem_powerset]
  constructor
  · exact fun ⟨⟨hB,_⟩,hCard,hValid⟩ => ⟨hB,hCard,hValid⟩
  · exact fun ⟨hB,hCard,hValid⟩ => ⟨⟨hB,hValid.2.1⟩,hCard,hValid⟩

theorem newConfigurations_add {B : Finset V} {T : Finset J} {near : J → Option V}
    {Ind : Finset V → Prop} {r : ℕ}
    (hInd : ∀ ⦃X Y⦄, X ⊆ Y → Ind Y → Ind X)
    (hn : DistinctNeighbors near)
    {S : Finset V} (hS : S ∈ oldConfigurations B Ind r)
    {R : Finset J} (hR : R ⊆ blocked near T S)
    {i : J} (hi : i ∈ T \ blocked near T S) :
    (S \ swappedNeighbors near S R, insert i R) ∈ newConfigurations B T near Ind (r+1) := by
  obtain ⟨hSB,hSr,hSI⟩ := mem_oldConfigurations.mp hS
  obtain ⟨hiT,hiN⟩ := Finset.mem_sdiff.mp hi
  have hNone : ¬ blocks near S i := fun h => hiN (mem_blocked.mpr ⟨hiT,h⟩)
  exact mem_newConfigurations.mpr
    ⟨Finset.sdiff_subset.trans hSB,(addition_size hn hR hNone).trans (by rw [hSr]),
     add_available_recovers_independent hInd hSI hR hiT hNone⟩

omit [DecidableEq J] in
theorem newConfigurations_swap {B : Finset V} {T : Finset J} {near : J → Option V}
    {Ind : Finset V → Prop} {r : ℕ}
    (hInd : ∀ ⦃X Y⦄, X ⊆ Y → Ind Y → Ind X)
    (hn : DistinctNeighbors near)
    {S : Finset V} (hS : S ∈ oldConfigurations B Ind r)
    {R : Finset J} (hR : R ⊆ blocked near T S) :
    (S \ swappedNeighbors near S R, R) ∈ newConfigurations B T near Ind r := by
  obtain ⟨hSB,hSr,hSI⟩ := mem_oldConfigurations.mp hS
  exact mem_newConfigurations.mpr
    ⟨Finset.sdiff_subset.trans hSB,(replacement_size hn hR).trans hSr,
     swap_recovers_independent hInd hSI hR⟩

/-- Endpoint-recovery inequalities for finite configuration families, with
    their membership, injectivity and charge assumptions discharged. -/
theorem configuration_recovery_B13 {B : Finset V} {T : Finset J} {near : J → Option V}
    {Ind : Finset V → Prop} {q : ℕ}
    (hInd : ∀ ⦃X Y⦄, X ⊆ Y → Ind Y → Ind X) (hn : DistinctNeighbors near)
    (ht : 4 ≤ T.card)
    (hGrowth : 2*((newConfigurations B T near Ind q).card : ℚ) ≤
      ((q : ℚ)+1)*(newConfigurations B T near Ind (q+1)).card) :
    ((T.card : ℚ)-3-(q : ℚ)/20)*(oldConfigurations B Ind q).card ≤
      (newConfigurations B T near Ind (q+1)).card := by
  have hq : 0 ≤ (q : ℚ) := Nat.cast_nonneg _
  have hh := endpoint_recovery_B13 (near:=near) (Y:=oldConfigurations B Ind q)
    (X:=newConfigurations B T near Ind (q+1)) (Xsmall:=newConfigurations B T near Ind q)
    (s:=(q : ℚ)+2) ht (by linarith)
    (fun _S hS _ hR _ hi => newConfigurations_add hInd hn ((Finset.mem_filter.mp hS).1) hR hi)
    (fun _S hS _ hR => newConfigurations_swap hInd hn ((Finset.mem_filter.mp hS).1)
      (hR.trans (Finset.mem_filter.mp hS).2))
    (by linarith only [hGrowth,show (q : ℚ)+2-1 = (q : ℚ)+1 by ring])
  simpa only [add_sub_cancel_right] using hh

theorem configuration_recovery_B2 {B : Finset V} {T : Finset J} {near : J → Option V}
    {Ind : Finset V → Prop} {q : ℕ}
    (hInd : ∀ ⦃X Y⦄, X ⊆ Y → Ind Y → Ind X) (hn : DistinctNeighbors near)
    (ht : 6 ≤ T.card)
    (hGrowth : ((newConfigurations B T near Ind q).card : ℚ)/15 ≤
      (newConfigurations B T near Ind (q+1)).card) :
    ((T.card : ℚ)-5)*(oldConfigurations B Ind q).card ≤
      2*(newConfigurations B T near Ind (q+1)).card :=
  endpoint_recovery_B2 (near:=near) ht
    (fun _S hS _ hR _ hi => newConfigurations_add hInd hn ((Finset.mem_filter.mp hS).1) hR hi)
    (fun _S hS _ hR => newConfigurations_swap hInd hn ((Finset.mem_filter.mp hS).1)
      (hR.trans (Finset.mem_filter.mp hS).2))
    hGrowth

#print axioms configuration_recovery_B13
#print axioms configuration_recovery_B2

end General.Strict.PathRates
