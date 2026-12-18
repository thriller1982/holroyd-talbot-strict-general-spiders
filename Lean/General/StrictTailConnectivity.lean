module

/- SPDX-License-Identifier: MIT -/
public import General.StrictShiftCore

@[expose] public section

namespace General.Strict

open PairSeat

variable {α : Type}

def TailDisjoint (a b : List α) : Prop := ∀ x ∈ a, x ∉ b

theorem TailDisjoint.symm {a b : List α} (h : TailDisjoint a b) : TailDisjoint b a :=
  fun x hb ha => h x ha hb

def PureTail (U : List α) (k : Nat) (a : List α) : Prop :=
  a.Nodup ∧ a.length = k ∧ ∀ x ∈ a, x ∈ U

def ActiveDisjoint (active : List α → Prop) (a b : List α) : Prop :=
  active a ∧ active b ∧ TailDisjoint a b

theorem TailChain.trans {step : α → α → Prop} {a b c : α}
    (h : TailChain step a b) (h' : TailChain step b c) : TailChain step a c := by
  induction h with
  | refl => exact h'
  | cons hStep _ ih => exact .cons hStep (ih h')

private theorem count_compl (U : List α) (p : α → Prop) :
    count U p + count U (fun x => ¬ p x) = U.length := by
  classical
  unfold count
  rw [← total_add]
  calc
    total U (fun x => indicator (p x) + indicator (¬ p x)) = total U (fun _ => 1) := by
      apply total_congr_on
      intro x _
      by_cases h : p x <;> simp [indicator, h]
    _ = _ := total_one U

/-- At least k unexcluded points give a pure k-tail avoiding the whole forbidden list,
    which need not itself be a subset of U or duplicate-free. -/
theorem exists_pure_tail_avoiding {U forbidden : List α} {k : Nat}
    (hU : U.Nodup) (hs : k + forbidden.length ≤ U.length) :
    ∃ c, PureTail U k c ∧ TailDisjoint c forbidden := by
  classical
  let V := select U (fun x => x ∉ forbidden)
  have hc : count U (fun x => x ∈ forbidden) ≤ forbidden.length := by
    rw [count_length]
    exact length_le_of_subset (nodup_select hU _) (fun x hx => (mem_select.mp hx).2)
  have hlen : k ≤ V.length := by
    have := count_compl U (fun x => x ∈ forbidden)
    change k ≤ (select U (fun x => x ∉ forbidden)).length
    rw [← count_length]
    omega
  have hn := nodup_select hU (fun x => x ∉ forbidden)
  refine ⟨V.take k, ⟨(List.take_sublist k V).nodup hn, ?_, ?_⟩, ?_⟩
  · rw [List.length_take, Nat.min_eq_left hlen]
  · intro x hx
    exact (mem_select.mp (List.mem_of_mem_take hx)).1
  · intro x hx
    exact (mem_select.mp (List.mem_of_mem_take hx)).2

private theorem exists_notMem_of_notSubset {a b : List α}
    (h : ¬ ∀ x ∈ a, x ∈ b) : ∃ x ∈ a, x ∉ b := by
  classical
  apply Classical.byContradiction
  intro hn
  exact h (fun x hx => Classical.byContradiction (fun hxb => hn ⟨x, hx, hxb⟩))

private theorem exists_other_of_equal_lengths {U a b : List α} {k : Nat}
    (hU : U.Nodup) (ha : PureTail U k a) (hb : PureTail U k b)
    {x : α} (hx : x ∈ a) (hxb : x ∉ b) :
    ∃ y ∈ b, y ∉ a := by
  classical
  apply Classical.byContradiction
  intro hn
  have hsub : ∀ y ∈ b, y ∈ a := fun y hy =>
    Classical.byContradiction (fun hya => hn ⟨y, hy, hya⟩)
  have hlt : count U (fun y => y ∈ b) < count U (fun y => y ∈ a) := by
    unfold count
    apply total_lt
    · intro y _
      by_cases hy : y ∈ b
      · simp [indicator, hy, hsub y hy]
      · simp [indicator, hy]
    · exact ⟨x, ha.2.2 x hx, by simp [indicator, hxb, hx]⟩
  have lens (c : List α) (h : PureTail U k c) :
      count U (fun y => y ∈ c) = k := by
    rw [count_length, ← h.2.1]
    refine (perm_of_mem_iff (nodup_select hU _) h.1 (fun z => ?_)).length_eq
    exact ⟨fun hz => (mem_select.mp hz).2, fun hz => mem_select.mpr ⟨h.2.2 z hz, hz⟩⟩
  rw [lens _ ha, lens _ hb] at hlt
  exact Nat.lt_irrefl _ hlt

/-- Disjointness chains connect any two pure k-tails once there are 2k+1 points.
    The chain consists entirely of active tails, if all pure tails are active. -/
theorem pure_tail_chain {U a b : List α} {k : Nat} {active : List α → Prop}
    (hU : U.Nodup) (hs : 2 * k + 1 ≤ U.length)
    (hActive : ∀ c, PureTail U k c → active c)
    (ha : PureTail U k a) (hb : PureTail U k b) :
    TailChain (ActiveDisjoint active) a b := by
  classical
  let gap (c : List α) := count U (fun x => x ∈ c ∧ x ∉ b)
  suffices general : ∀ n c, gap c = n → PureTail U k c →
      TailChain (ActiveDisjoint active) c b by
    exact general (gap a) a rfl ha
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hn hc
    by_cases hsub : ∀ x ∈ c, x ∈ b
    · obtain ⟨d, hd, hdb⟩ := exists_pure_tail_avoiding (U := U) (forbidden := b) (k := k)
        hU (by have := hb.2.1; omega)
      have hdc : TailDisjoint d c := fun x hxd hxc => hdb x hxd (hsub x hxc)
      exact .cons ⟨hActive _ hc, hActive _ hd, hdc.symm⟩
        (.cons ⟨hActive _ hd, hActive _ hb, hdb⟩ (.refl b))
    · obtain ⟨x, hxc, hxb⟩ := exists_notMem_of_notSubset hsub
      obtain ⟨y, hyb, hyc⟩ := exists_other_of_equal_lengths hU hc hb hxc hxb
      let e := y :: c.erase x
      have he : PureTail U k e := by
        refine ⟨List.nodup_cons.mpr ⟨fun h => hyc (List.mem_of_mem_erase h), hc.1.erase x⟩,
          ?_, ?_⟩
        · change (y :: c.erase x).length = k
          rw [List.length_cons, List.length_erase_of_mem hxc]
          have := hc.2.1
          have hcpos : 0 < c.length := List.length_pos_of_mem hxc
          omega
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hb.2.2 _ hyb
          · exact hc.2.2 _ (List.mem_of_mem_erase hz)
      have hgap : gap e < gap c := by
        unfold gap count
        apply total_lt
        · intro z _
          by_cases h : z ∈ e ∧ z ∉ b
          · have hz : z ∈ c := by
              rcases List.mem_cons.mp h.1 with hzy | hz
              · exact False.elim (h.2 (hzy ▸ hyb))
              · exact List.mem_of_mem_erase hz
            simp [indicator, h, hz]
          · simp [indicator, h]
        · have hxe : x ∉ e := by
            intro hx
            rcases List.mem_cons.mp hx with hxy | hx
            · exact hxb (hxy ▸ hyb)
            · exact hc.1.not_mem_erase hx
          exact ⟨x, hc.2.2 _ hxc, by simp [indicator, hxe, hxc, hxb]⟩
      obtain ⟨d, hd, hdyc⟩ := exists_pure_tail_avoiding (U := U) (forbidden := y :: c) (k := k)
        hU (by simp only [List.length_cons]; have := hc.2.1; omega)
      have hdc : TailDisjoint d c := fun z hz hz' => hdyc z hz (.tail y hz')
      have hde : TailDisjoint d e := by
        intro z hz hze
        rcases List.mem_cons.mp hze with rfl | hh
        · exact hdyc _ hz (.head c)
        · exact hdc z hz (List.mem_of_mem_erase hh)
      exact .cons ⟨hActive _ hc, hActive _ hd, hdc.symm⟩
        (.cons ⟨hActive _ hd, hActive _ he, hde⟩
          (ih (gap e) (hn ▸ hgap) e rfl he))

/-- Any active tail of size at most k attaches to the pure-tail component;
    it is allowed to contain points outside U. -/
theorem active_tail_chain {U a b : List α} {k : Nat} {active : List α → Prop}
    (hU : U.Nodup) (hs : 2 * k + 1 ≤ U.length)
    (hActive : ∀ c, PureTail U k c → active c)
    (ha : PureTail U k a) (hb : active b) (hbl : b.length ≤ k) :
    TailChain (ActiveDisjoint active) a b := by
  obtain ⟨d, hd, hdb⟩ := exists_pure_tail_avoiding hU (k := k) (forbidden := b) (by omega)
  exact (pure_tail_chain hU hs hActive ha hd).trans
    (.cons ⟨hActive _ hd, hb, hdb⟩ (.refl b))

/-- The marking conclusion with a concrete finite-cardinality hypothesis
    in place of abstract connectivity. -/
theorem one_side_of_tail_bound {U : List α} {k : Nat}
    {active oldLeft oldRight : List α → Prop}
    (hU : U.Nodup) (hs : 2 * k + 1 ≤ U.length)
    (hPure : ∀ a, PureTail U k a → active a)
    (hSize : ∀ a, active a → a.length ≤ k)
    (hLeft : ∀ a, oldLeft a → active a)
    (hRight : ∀ a, oldRight a → active a)
    (hUnique : ∀ a, active a → (oldLeft a ∨ oldRight a) ∧ ¬ (oldLeft a ∧ oldRight a))
    (hNoMix : ∀ ⦃a b⦄, active a → active b → TailDisjoint a b →
      ¬ (oldLeft a ∧ oldRight b) ∧ ¬ (oldRight a ∧ oldLeft b)) :
    (∀ a, ¬ oldLeft a) ∨ ∀ a, ¬ oldRight a := by
  obtain ⟨root, hroot, _⟩ := exists_pure_tail_avoiding hU (k := k) (forbidden := [])
    (by simp; omega)
  exact one_side_of_connected_marks (step := ActiveDisjoint active) root (hPure _ hroot)
    hLeft hRight hUnique (fun {_ _} h => ⟨h.1, h.2.1⟩)
    (fun {_ _} h => hNoMix h.1 h.2.1 h.2.2)
    (fun a ha => active_tail_chain hU hs hPure hroot ha (hSize a ha))

#print axioms pure_tail_chain
#print axioms one_side_of_tail_bound

end General.Strict
