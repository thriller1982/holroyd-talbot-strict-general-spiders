module

/- SPDX-License-Identifier: MIT -/
public import Init

@[expose] public section

namespace General.Strict.Cert

/-- A signed monomial in three variables. -/
structure Term where
  i : Nat
  j : Nat
  k : Nat
  c : Int
  deriving DecidableEq

abbrev Poly := List Term

def Term.eval (x y z : Int) (t : Term) : Int :=
  t.c * (x ^ t.i * (y ^ t.j * z ^ t.k))

def eval (x y z : Int) : Poly → Int
  | [] => 0
  | t :: ts => t.eval x y z + eval x y z ts

def before (a b : Term) : Bool :=
  if a.i ≠ b.i then decide (a.i < b.i)
  else if a.j ≠ b.j then decide (a.j < b.j)
  else decide (a.k < b.k)

/-- Straight-line merge; fuel is a structural bound, not a truncated result. -/
def merge : Nat → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _+1, [], q => q
  | _+1, p, [] => p
  | fuel+1, a :: as, b :: bs =>
    if a.i = b.i ∧ a.j = b.j ∧ a.k = b.k then
      if a.c + b.c = 0 then merge fuel as bs
      else {a with c := a.c + b.c} :: merge fuel as bs
    else if before a b then a :: merge fuel as (b :: bs)
    else b :: merge fuel (a :: as) bs

def add (p q : Poly) : Poly := merge (p.length + q.length) p q

def neg (p : Poly) : Poly := p.map fun s => {s with c := -s.c}

def Term.mul (s t : Term) : Term :=
  ⟨s.i+t.i,s.j+t.j,s.k+t.k,s.c*t.c⟩

def mul (p q : Poly) : Poly := p.foldr (fun t acc => add (q.map (t.mul ·)) acc) []

@[simp] theorem eval_cons (x y z : Int) (t : Term) (p : Poly) :
    eval x y z (t :: p) = t.eval x y z + eval x y z p := rfl
@[simp] theorem eval_nil (x y z : Int) : eval x y z [] = 0 := rfl

theorem eval_append (x y z : Int) (p q : Poly) :
    eval x y z (p ++ q) = eval x y z p + eval x y z q := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp only [List.cons_append, eval_cons, ih]
    grind

theorem eval_merge (x y z : Int) (n : Nat) (p q : Poly) :
    eval x y z (merge n p q) = eval x y z p + eval x y z q := by
  induction n generalizing p q with
  | zero => exact eval_append x y z p q
  | succ n ih =>
    cases p with
    | nil => simp [merge]
    | cons a as =>
      cases q with
      | nil => simp [merge]
      | cons b bs =>
        unfold merge
        split
        · obtain ⟨hi,hj,hk⟩ := ‹_ ∧ _ ∧ _›
          split
          · simp only [ih, eval_cons, Term.eval, hi,hj,hk]
            grind
          · simp only [eval_cons, ih, Term.eval, hi,hj,hk]
            grind
        · split <;> simp only [eval_cons, ih] <;> grind

theorem eval_add (x y z : Int) (p q : Poly) :
    eval x y z (add p q) = eval x y z p + eval x y z q :=
  eval_merge x y z _ p q

theorem eval_neg (x y z : Int) (p : Poly) :
    eval x y z (neg p) = -eval x y z p := by
  induction p with
  | nil => simp [neg]
  | cons t ts ih =>
    change eval x y z ({t with c := -t.c} :: neg ts) = _
    rw [eval_cons,ih,eval_cons]
    simp only [Term.eval]
    grind

theorem eval_term_mul (x y z : Int) (s t : Term) :
    (s.mul t).eval x y z = s.eval x y z * t.eval x y z := by
  simp only [Term.eval, Term.mul, Int.pow_add]
  grind

theorem eval_map_mul (x y z : Int) (t : Term) (p : Poly) :
    eval x y z (p.map (t.mul ·)) = t.eval x y z * eval x y z p := by
  induction p with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, eval_cons, eval_term_mul, ih]
    grind

theorem eval_mul (x y z : Int) (p q : Poly) :
    eval x y z (mul p q) = eval x y z p * eval x y z q := by
  induction p with
  | nil => simp [mul]
  | cons t ts ih =>
    change eval x y z (add (q.map (t.mul ·)) (mul ts q)) = _
    rw [eval_add, eval_map_mul, ih, eval_cons]
    grind

def constant (c : Int) : Poly := [⟨0,0,0,c⟩]
def X : Poly := [⟨1,0,0,1⟩]
def Y : Poly := [⟨0,1,0,1⟩]
def Z : Poly := [⟨0,0,1,1⟩]

@[simp] theorem eval_constant (x y z c : Int) : eval x y z (constant c) = c := by
  simp [constant, Term.eval]
@[simp] theorem eval_X (x y z : Int) : eval x y z X = x := by simp [X, Term.eval, Int.pow_succ]
@[simp] theorem eval_Y (x y z : Int) : eval x y z Y = y := by simp [Y, Term.eval, Int.pow_succ]
@[simp] theorem eval_Z (x y z : Int) : eval x y z Z = z := by simp [Z, Term.eval, Int.pow_succ]

/-- A homogeneous expression in h,r,N. Degree is checked by the type. -/
inductive Form : Nat → Type where
  | lit (c : Int) : Form 0
  | unit : Form 1
  | r : Form 1
  | n : Form 1
  | add {d} : Form d → Form d → Form d
  | sub {d} : Form d → Form d → Form d
  | mul {d e} : Form d → Form e → Form (d+e)

scoped infixl:65 " ⊞ " => Form.add
scoped infixl:65 " ⊟ " => Form.sub
scoped infixl:70 " ⊠ " => Form.mul

def Form.eval (h r n : Int) : Form d → Int
  | .lit c => c
  | .unit => h
  | .r => r
  | .n => n
  | .add a b => a.eval h r n + b.eval h r n
  | .sub a b => a.eval h r n - b.eval h r n
  | .mul a b => a.eval h r n * b.eval h r n

def Form.expand (h r n : Poly) : Form d → Poly
  | .lit c => constant c
  | .unit => h
  | .r => r
  | .n => n
  | .add a b => Cert.add (a.expand h r n) (b.expand h r n)
  | .sub a b => Cert.add (a.expand h r n) (neg (b.expand h r n))
  | .mul a b => Cert.mul (a.expand h r n) (b.expand h r n)

theorem Form.eval_expand (h r n : Poly) (x y z : Int) (f : Form d) :
    Cert.eval x y z (f.expand h r n) = f.eval (Cert.eval x y z h) (Cert.eval x y z r) (Cert.eval x y z n) := by
  induction f with
  | lit => simp [Form.expand, Form.eval]
  | unit | r | n => rfl
  | add a b ih₁ ih₂ => simp [Form.expand, Form.eval, eval_add, ih₁, ih₂]
  | sub a b ih₁ ih₂ => simp [Form.expand, Form.eval, eval_add, eval_neg, ih₁, ih₂, Int.sub_eq_add_neg]
  | mul a b ih₁ ih₂ => simp [Form.expand, Form.eval, eval_mul, ih₁, ih₂]

theorem Form.eval_scaled (f : Form d) (h r n : Int) :
    f.eval h (h*r) (h*n) = h^d * f.eval 1 r n := by
  induction f with
  | lit => simp [Form.eval]
  | unit | r | n => simp [Form.eval, Int.pow_succ]
  | add a b ih₁ ih₂ =>
    simp only [Form.eval, ih₁, ih₂]
    grind
  | sub a b ih₁ ih₂ =>
    simp only [Form.eval, ih₁, ih₂]
    grind
  | mul a b ih₁ ih₂ =>
    simp only [Form.eval, ih₁, ih₂, Int.pow_add]
    grind

def certified (p : Poly) : Bool :=
  p.all (fun t => decide (0 ≤ t.c)) &&
  p.any (fun t => decide (0 < t.c ∧ t.i = 0 ∧ t.j = 0))

private theorem eval_nonneg (p : Poly) {x y z : Int}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ t ∈ p, 0 ≤ t.c) : 0 ≤ eval x y z p := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    rw [eval_cons]
    exact Int.add_nonneg
      (Int.mul_nonneg (h t (.head _)) (Int.mul_nonneg (Int.pow_nonneg hx)
        (Int.mul_nonneg (Int.pow_nonneg hy) (Int.pow_nonneg hz))))
      (ih fun s hs => h s (.tail _ hs))

private theorem eval_pos_of_mem (p : Poly) {x y z : Int}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (h : ∀ t ∈ p, 0 ≤ t.c) {t : Term}
    (ht : t ∈ p) (hc : 0 < t.c) (hi : t.i = 0) (hj : t.j = 0) :
    0 < eval x y z p := by
  induction p with
  | nil => cases ht
  | cons s ss ih =>
    rw [eval_cons]
    have hn (a) (ha : a ∈ ss) := h a (.tail _ ha)
    rcases List.mem_cons.mp ht with rfl | hs
    · have hp : 0 < t.eval x y z := by
        simpa [Term.eval,hi,hj] using Int.mul_pos hc (Int.pow_pos (m := t.k) hz)
      have := eval_nonneg ss hx hy (Int.le_of_lt hz) hn
      omega
    · have hp := ih hn hs
      have hzero : 0 ≤ s.eval x y z := Int.mul_nonneg (h s (.head _))
        (Int.mul_nonneg (Int.pow_nonneg hx)
          (Int.mul_nonneg (Int.pow_nonneg hy) (Int.pow_nonneg (Int.le_of_lt hz))))
      omega

theorem eval_pos_of_certified {p : Poly} {x y z : Int}
    (hc : certified p = true) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) :
    0 < eval x y z p := by
  obtain ⟨hn,hp⟩ := Bool.and_eq_true_iff.mp hc
  have hn' : ∀ t ∈ p, 0 ≤ t.c := by
    intro t ht
    exact of_decide_eq_true ((List.all_eq_true.mp hn) t ht)
  obtain ⟨t, ht, ht'⟩ := List.any_eq_true.mp hp
  obtain ⟨hpos, hi, hj⟩ := of_decide_eq_true ht'
  exact eval_pos_of_mem p hx hy hz hn' ht hpos hi hj

end General.Strict.Cert
