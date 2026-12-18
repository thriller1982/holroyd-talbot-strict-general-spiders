module

/- SPDX-License-Identifier: MIT -/
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace General.Strict.OccupiedRuns

/-- All the coordinates between two occupied positions are present. -/
def Joined (O : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ t, min a b ≤ t → t ≤ max a b → O t

theorem joined_comm {O : ℕ → Prop} {a b : ℕ} :
    Joined O a b ↔ Joined O b a := by
  simp [Joined,min_comm,max_comm]

theorem joined_self {O : ℕ → Prop} {a : ℕ} : Joined O a a ↔ O a := by
  constructor
  · intro h
    exact h a (by simp) (by simp)
  · intro h t ht1 ht2
    have ht : t = a := by omega
    exact ht ▸ h

theorem joined_trans {O : ℕ → Prop} {a b c : ℕ}
    (hab : Joined O a b) (hbc : Joined O b c) : Joined O a c := by
  intro t ht ht'
  have h : (min a b ≤ t ∧ t ≤ max a b) ∨ (min b c ≤ t ∧ t ≤ max b c) := by omega
  rcases h with hh|hh
  · exact hab t hh.1 hh.2
  · exact hbc t hh.1 hh.2

theorem joined_adjacent {O : ℕ → Prop} {a : ℕ} (ha : O a) (hb : O (a+1)) :
    Joined O a (a+1) := by
  intro t hl hr
  obtain ht|ht : t = a ∨ t = a+1 := by omega
  · exact ht ▸ ha
  · exact ht ▸ hb

theorem joined_interval {O : ℕ → Prop} {a b t : ℕ} (h : Joined O a b)
    (ha : a ≤ t) (hb : t ≤ b) : Joined O a t := by
  intro s hs hs'
  exact h s (by omega) (by omega)

/-- The connected components of the subpath on occupied positions. -/
def runSetoid (O : ℕ → Prop) : Setoid {a // O a} where
  r a b := Joined O a.val b.val
  iseqv := ⟨fun a => joined_self.mpr a.property,
    fun h => joined_comm.mp h,fun h h' => joined_trans h h'⟩

variable {n : ℕ} {O : ℕ → Prop}

noncomputable def run (n : ℕ) (O : ℕ → Prop) (a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (Joined O a)

@[simp] theorem mem_run {a b : ℕ} : b ∈ run n O a ↔ b < n ∧ Joined O a b := by
  classical
  simp [run]

theorem run_nonempty {a : ℕ} (ha : a < n) (hO : O a) :
    (run n O a).Nonempty := ⟨a,mem_run.mpr ⟨ha,joined_self.mpr hO⟩⟩

theorem run_eq_of_joined {a b : ℕ} (h : Joined O a b) : run n O a = run n O b := by
  ext t
  simp only [mem_run]
  exact and_congr_right fun _ =>
    ⟨joined_trans (joined_comm.mp h),joined_trans h⟩

theorem run_interval {a : ℕ} (h : (run n O a).Nonempty) (b : ℕ) :
    b ∈ run n O a ↔ (run n O a).min' h ≤ b ∧ b ≤ (run n O a).max' h := by
  constructor
  · intro hb
    exact ⟨Finset.min'_le _ _ hb,Finset.le_max' _ _ hb⟩
  · intro hb
    have hl := mem_run.mp (Finset.min'_mem _ h)
    have hr := mem_run.mp (Finset.max'_mem _ h)
    have hJ := joined_trans (joined_comm.mp hl.2) hr.2
    exact mem_run.mpr ⟨by omega,joined_trans hl.2 (joined_interval hJ hb.1 hb.2)⟩

/-- Indexing one physical run by a contiguous initial interval. -/
noncomputable def runIndex {a : ℕ} (h : (run n O a).Nonempty) :
    Fin ((run n O a).max' h + 1 - (run n O a).min' h) ≃ {b // b ∈ run n O a} where
  toFun i := ⟨(run n O a).min' h + i.val, (run_interval h _).mpr
    (by have := i.isLt; omega)⟩
  invFun b := ⟨b.val - (run n O a).min' h,by
    have hh := (run_interval h _).mp b.property
    omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv b := Subtype.ext (by
    have hh := (run_interval h _).mp b.property
    simpa using Nat.add_sub_of_le hh.1)

abbrev Occupied (n : ℕ) (O : ℕ → Prop) := {a : ℕ // a < n ∧ O a}

noncomputable def first (a : Occupied n O) : Occupied n O :=
  ⟨(run n O a.val).min' (run_nonempty a.property.1 a.property.2),by
    have hh := mem_run.mp (Finset.min'_mem _ (run_nonempty a.property.1 a.property.2))
    exact ⟨hh.1,hh.2 _ (by omega) (by omega)⟩⟩

theorem joined_first (a : Occupied n O) : Joined O a.val (first a).val :=
  (mem_run.mp (Finset.min'_mem _ (run_nonempty a.property.1 a.property.2))).2

theorem first_eq_iff (a b : Occupied n O) :
    first a = first b ↔ Joined O a.val b.val := by
  constructor
  · intro h
    have ha := joined_first a
    rw [h] at ha
    exact joined_trans ha (joined_comm.mp (joined_first b))
  · intro hj
    apply Subtype.ext
    let ha := run_nonempty a.property.1 a.property.2
    let hb := run_nonempty b.property.1 b.property.2
    change (run n O a.val).min' ha = (run n O b.val).min' hb
    have e : run n O a.val = run n O b.val := run_eq_of_joined hj
    apply Nat.le_antisymm
    · apply Finset.min'_le
      rw [e]
      exact Finset.min'_mem _ hb
    · apply Finset.min'_le
      rw [← e]
      exact Finset.min'_mem _ ha

@[simp] theorem first_idempotent (a : Occupied n O) : first (first a) = first a :=
  (first_eq_iff _ _).mpr (joined_comm.mp (joined_first a))

abbrev RunStart (n : ℕ) (O : ℕ → Prop) := {a : Occupied n O // first a = a}

theorem fibre_iff_mem_run (a b : Occupied n O) (ha : first a = a) :
    first b = a ↔ b.val ∈ run n O a.val := by
  calc
    first b = a ↔ first b = first a := by rw [ha]
    _ ↔ b.val ∈ run n O a.val := by
      rw [first_eq_iff, mem_run, joined_comm]
      exact ⟨fun h => ⟨b.property.1,h⟩,And.right⟩

/-- Every occupied coordinate has a unique run start and a member of that run. -/
noncomputable def runPartition : Occupied n O ≃
    Σ a : RunStart n O, {b : ℕ // b ∈ run n O a.val.val} where
  toFun b := ⟨⟨first b,first_idempotent b⟩,⟨b.val,mem_run.mpr
    ⟨b.property.1,joined_comm.mp (joined_first b)⟩⟩⟩
  invFun p := ⟨p.2.val,by
    have hh := mem_run.mp p.2.property
    exact ⟨hh.1, hh.2 _ (by omega) (by omega)⟩⟩
  left_inv b := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have e : first (⟨b,by
      have hh := mem_run.mp hb
      exact ⟨hh.1,hh.2 _ (by omega) (by omega)⟩⟩ : Occupied n O) = a :=
      (fibre_iff_mem_run a _ ha).mpr hb
    apply Sigma.ext
    · exact Subtype.ext e
    · apply (Subtype.heq_iff_coe_eq (fun x => ?_)).mpr (by rfl)
      change x ∈ run n O (first _).val ↔ x ∈ run n O a.val
      rw [e]

#print axioms runIndex
#print axioms runPartition

end General.Strict.OccupiedRuns
