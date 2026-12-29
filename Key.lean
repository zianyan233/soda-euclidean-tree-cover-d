import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A bit vector records interval coordinates in their backwards scan order.
   D is encoded by 1. After dualization, exchange 0 and 1 throughout. -/
namespace Atlas
abbrev Bits := ℕ → ℕ
def wt (x : Bits) : ℕ → ℕ
  | 0 => 0
  | n+1 => wt x n + (n+1) * x n

theorem wt_bound (x : Bits) (h : ∀ i, x i ≤ 1) (n : ℕ) :
    wt x n ≤ n*n := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [wt, Nat.mul_succ (n+1) n, Nat.succ_mul n n]
    have hh := Nat.mul_le_mul_left (n+1) (h n)
    simp only [Nat.mul_one] at hh
    omega

structure Scan (x y : Bits) (a : ℕ → ℕ) (n : ℕ) : Prop where
  start : a 0 = 0
  move : ∀ i, i < n → x i + a (i+1) = y i + a i

theorem account {x y : Bits} {a : ℕ → ℕ} {n : ℕ} (s : Scan x y a n) :
    wt y n + (List.range n |>.map a).sum = wt x n + n * a n := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    have e := ih ⟨s.start, fun i hi => s.move i (by omega)⟩
    have m := congrArg (fun z => (n+1)*z) (s.move n (by omega))
    rw [Nat.mul_add, Nat.mul_add] at m
    rw [wt, wt, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.succ_mul n (a n)] at m
    omega

theorem scan_drop {x y : Bits} {a : ℕ → ℕ} {n : ℕ} (s : Scan x y a n)
    (e : a n = 0) : wt y n < wt x n ∨ (∀ i, i < n → x i = y i) ∧ (∀ j, j ≤ n → a j = 0) := by
  have z := account s
  rw [e, Nat.mul_zero, Nat.add_zero] at z
  by_cases h : wt y n < wt x n
  · exact Or.inl h
  right
  have zero : ∀ j, j ≤ n → a j = 0 := by
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · exact e
    have mem : a j ∈ (List.range n).map a :=
      List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩
    have le : ∀ l : List ℕ, a j ∈ l → a j ≤ l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        simp only [List.mem_cons, List.sum_cons]
        intro hh
        rcases hh with h1 | h1
        · omega
        · have := ih h1
          omega
    have := le _ mem
    omega
  refine ⟨?_,zero⟩
  intro i hi
  have := s.move i hi
  rw [zero i (by omega),zero (i+1) hi] at this
  omega

def Flat (n : ℕ) (x y : Bits) := ∀ i, i < n → x i = y i
theorem flat_wt {n : ℕ} {x y : Bits} (h : Flat n x y) : wt x n = wt y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wt,wt,ih (fun i hi => h i (by omega)),h n (by omega)]

inductive Block (n : ℕ) : Bits → Bits → Prop
  | nil (x) : Block n x x
  | cons {x y z a} (s : Scan x y a n) (e : a n = 0)
      (tail : Block n y z) : Block n x z

theorem block_drop {n : ℕ} {x y : Bits} (p : Block n x y) :
    wt y n < wt x n ∨ Flat n x y := by
  induction p with
  | nil => exact Or.inr (fun _ _ => rfl)
  | cons s e _ ih =>
    rcases scan_drop s e with l | ⟨r,_⟩ <;> rcases ih with l' | r'
    · exact Or.inl (by omega)
    · have := flat_wt r'
      exact Or.inl (by omega)
    · have := flat_wt r
      exact Or.inl (by omega)
    · exact Or.inr (fun i hi => (r i hi).trans (r' i hi))

theorem stable_block (n : ℕ) (x : ℕ → Bits) (bound : ∀ i, x 0 i ≤ 1)
    (run : ∀ j, j ≤ n*n → Block n (x j) (x (j+1))) :
    ∃ j, j ≤ n*n ∧ Flat n (x j) (x (j+1)) ∧ wt (x j) n = wt (x (j+1)) n := by
  by_contra fail
  have dec : ∀ i, i ≤ n*n+1 → wt (x i) n + i ≤ n*n := by
    intro i
    induction i with
    | zero => exact fun _ => wt_bound _ bound _
    | succ i ih =>
      intro hi
      have := ih (by omega)
      rcases block_drop (run i (by omega)) with lt | eq
      · omega
      · exact False.elim (fail ⟨i,by omega,eq,flat_wt eq⟩)
  have := dec (n*n+1) (by omega)
  omega

theorem monotone_block {n : ℕ} {x y : Bits} (p : Block n x y) :
    wt y n ≤ wt x n := by
  rcases block_drop p with h | h
  · exact Nat.le_of_lt h
  · exact le_of_eq (flat_wt h).symm

/-- Every scan in an equal-weight block has only U states and preserves
    every bit. The prefix/suffix may be arbitrarily long. -/
theorem internal_quiet {n : ℕ} {s x y t : Bits} {a : ℕ → ℕ}
    (pre : Block n s x) (step : Scan x y a n) (e : a n = 0)
    (post : Block n y t) (bal : wt s n = wt t n) :
    Flat n s x ∧ Flat n x y ∧ (∀ j, j ≤ n → a j = 0) := by
  have pl := monotone_block pre
  have pr := monotone_block post
  have eq := account step
  rw [e,Nat.mul_zero,Nat.add_zero] at eq
  have no : ¬ wt y n < wt x n := by omega
  have h := scan_drop step e
  have h' := block_drop pre
  exact ⟨h'.resolve_left (by omega), h.resolve_left no⟩

/-- Each entry in 'seen' is an axis state at a specified scan in the block.
    If every axis outside H has some observation at which it must be zero
    under U, an equal-weight block has no extra occupied coordinate. -/
theorem no_extra_window (n : ℕ) (x : ℕ → Bits) (bound : ∀ i, x 0 i ≤ 1)
    (run : ∀ j, j ≤ n*n → Block n (x j) (x (j+1))) (H : ℕ → Prop)
    (seen : ∀ j, j ≤ n*n → ∀ i, i < n → ¬ H i →
      ∃ u v a, Block n (x j) u ∧ Scan u v a n ∧ a n = 0 ∧
        Block n v (x (j+1)) ∧ (a i = 0 → u i = 0)) :
    ∃ j, j ≤ n*n ∧ ∀ i, i < n → ¬ H i → x j i = 0 := by
  obtain ⟨j,hj,_,bal⟩ := stable_block n x bound run
  refine ⟨j,hj,?_⟩
  intro i hi out
  obtain ⟨u,v,a,pre,sc,e,post,check⟩ := seen j hj i hi out
  obtain ⟨flat,_,zero⟩ := internal_quiet pre sc e post bal
  exact (flat i hi).trans (check (zero i (by omega)))

theorem middle_margin {s err gap z : ℝ} (he : err < gap)
    (hx : z ≤ s/2-gap) (hf : s-z ≤ s/2+err) : False := by
  linarith

theorem active_two_rounds {s z : ℝ} (hs : 0 < s)
    (ha : s/10 < z) (hr : z ≤ (51/100)*(s/9)) : False := by
  linarith

/- The four-point cut. With root p, the product at p of x and y
   controls which side of the cut through [p,q] each point lies on. -/
section Cut
variable {X : Type} (d : X → X → ℝ)
def Four := ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)
def prod (p x y : X) := d p x + d p y - d x y

theorem branching (h : Four d) (sym : ∀ x y, d x y = d y x) (p x y z : X) :
    min (prod d p x y) (prod d p y z) ≤ prod d p x z := by
  have l := h x z p y
  rw [sym x p, sym z y, sym z p] at l
  unfold prod
  rcases le_max_iff.mp l with a | a
  · exact le_trans (min_le_right _ _) (by linarith)
  · exact le_trans (min_le_left _ _) (by linarith)

theorem unique_gate (h : Four d) (sym : ∀ x y, d x y = d y x)
    (sep : ∀ x y, d x y ≤ 0 → x = y) (p q x y : X) (t : ℝ)
    (hx : d p x = t) (hy : d p y = t)
    (ax : prod d p x q ≥ 2*t) (ay : prod d p y q ≥ 2*t) : x = y := by
  have b := branching d h sym p x q y
  have eq : prod d p q y = prod d p y q := by
    unfold prod
    rw [sym q y]
    ring
  rw [eq] at b
  have l := le_trans (le_min ax ay) b
  unfold prod at l
  exact sep _ _ (by linarith)

theorem local_side (h : Four d) (sym : ∀ x y, d x y = d y x)
    (p q x y : X) (t : ℝ) (ax : 2*t ≤ prod d p x q)
    (near : d x y < d p x - t) (tri : d p x ≤ d p y + d y x) :
    2*t ≤ prod d p y q := by
  have b := branching d h sym p y x q
  apply le_trans _ b
  apply le_min _ ax
  unfold prod
  rw [sym x y] at near
  linarith
end Cut

#print axioms account
#print axioms scan_drop
#print axioms block_drop
#print axioms stable_block
#print axioms internal_quiet
#print axioms no_extra_window
#print axioms middle_margin
#print axioms active_two_rounds
#print axioms branching
#print axioms unique_gate
#print axioms local_side
end Atlas
