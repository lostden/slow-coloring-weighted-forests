module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! Independent statements. Lister scores the weight of every marked vertex.
After charging each vertex once, the remainder is the excess in Value. -/
@[expose] public section
namespace Grove
open Finset

section
structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬Adj x x

variable {V : Type*} [DecidableEq V] {G : Graph V} {S A B M I : Finset V}
  {x y : V} {w d : V → ℝ}

def Free (G : Graph V) (A : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ¬G.Adj x y

def mass (w : V → ℝ) (A : Finset V) : ℝ := ∑ x ∈ A, w x

def Positive (w : V → ℝ) (S : Finset V) := ∀ x ∈ S, 0 < w x
end

/-- Lister forces the lower inequality for one mark. Painter forces
the upper inequality for every mark. The charge is exactly the weight
of the marked vertices not removed in the round. -/
inductive Value {V : Type*} [DecidableEq V] (G : Graph V) (w : V → ℝ) :
    Finset V → ℝ → Prop
  | empty : Value G w ∅ 0
  | play {S : Finset V} {b : ℝ} (val : Finset V → ℝ)
      (rest : ∀ I ⊆ S, I.Nonempty → Value G w (S \ I) (val I))
      (mark : ∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
        b ≤ mass w (M \ I) + val I)
      (answer : ∀ M ⊆ S, M.Nonempty →
        ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ mass w (M \ I) + val I ≤ b) : Value G w S b

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I : Finset V}
  {w : V → ℝ} {b e : ℝ}

theorem has_value (G : Graph V) (w : V → ℝ) (S : Finset V) :
    ∃ b, Value G w S b := by
  sorry

theorem unique_value (v : Value G w S b) (u : Value G w S e) : b = e := by
  sorry
end

section
variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

/-- A fixed point has no parent. The order condition is local to the finite
position and is inherited by all later positions. -/
def Forest (p : V → V) (S : Finset V) : Prop :=
  ∃ d : V → ℕ, ∀ x ∈ S, p x ∈ S → p x ≠ x → d (p x) < d x

def graph (p : V → V) : Graph V where
  Adj x y := x ≠ y ∧ (p x = y ∨ p y = x)
  symm := fun e => ⟨Ne.symm e.1,e.2.symm⟩
  loop := fun _ e => e.1 rfl

noncomputable def excess (p : V → V) (w : V → ℝ) (S : Finset V) : ℝ :=
  sSup {r : ℝ | Value (graph p) w S r}

def roots (p : V → V) (S : Finset V) := S.filter fun y => p y = y ∨ p y ∉ S

def kids (p : V → V) (S X : Finset V) := S.filter fun y => p y ≠ y ∧ p y ∈ X

noncomputable section

def offspring (p : V → V) (w : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  mass w (kids p S {x})

def second (p : V → V) (w : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  mass w (kids p S (kids p S {x}))

def localLoss (p : V → V) (w : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  max 0 (offspring p w S x + second p w S x - w x)

def totalLoss (p : V → V) (w : V → ℝ) (S : Finset V) : ℝ :=
  mass (localLoss p w S) S

noncomputable def slack (p : V → V) (w : V → ℝ) (S : Finset V) : ℝ :=
  mass w S - mass w (roots p S) - excess p w S

def Covers (p : V → V) (w : V → ℝ) (S : Finset V) : Prop :=
  ∀ x ∈ S, offspring p w S x + second p w S x ≤ w x
end

structure Ratio (q : ℝ) : Prop where
  pos : 0 < q
  small : q < 1/2
  eqn : q^2 - 3*q + 1 = 0

noncomputable def fib (n : ℕ) : ℝ := Nat.fib n
noncomputable def total (n : ℕ) : ℝ := fib (n+2) - 1

theorem value (p : V → V) (w : V → ℝ) (S : Finset V) :
    Value (graph p) w S (excess p w S) := by
  sorry

theorem mono_game (p : V → V) (h : Positive w S) (a : T ⊆ S) :
    excess p w T ≤ excess p w S := by
  sorry

theorem serial (p : V → V) (h : Positive w S) (a : A ⊆ S) (b : B ⊆ S)
    (d : Disjoint A B) : excess p w A + excess p w B ≤ excess p w S := by
  sorry

theorem peel (h : Positive w S) (a : X ⊆ roots p S) :
    excess p w S ≤ excess p w (S \ X) + mass w (kids p S X) := by
  sorry

theorem baseline (f : Forest p S) (h : Positive w S) :
    excess p w S ≤ mass w S - mass w (roots p S) := by
  sorry

theorem corrected (q : ℝ) (c : Ratio q) (f : Forest p S) (h : Positive w S) :
    excess p w S ≤ q*(2*mass w S - mass w (roots p S)) := by
  sorry

theorem star_play (f : Forest p S) (h : Positive w S) :
    slack p w S ≤ totalLoss p w S := by
  sorry

theorem stability (f : Forest p S) (h : Positive w S) :
    totalLoss p w S ≤ 16 * slack p w S := by
  sorry

theorem saturation (f : Forest p S) (h : Positive w S) :
    excess p w S = mass w S - mass w (roots p S) ↔ Covers p w S := by
  sorry

theorem repair (f : Forest p S) (h : Positive w S) :
    ∃ v : V → ℝ, Positive v S ∧ (∀ x ∈ S, v x ≤ w x) ∧
      (∀ x ∈ roots p S, v x = w x) ∧ Covers p v S ∧
      mass w S - mass v S ≤ 2*totalLoss p w S ∧
      mass w S - mass v S ≤ 32*slack p w S := by
  sorry

theorem cost_lower {v : V → ℝ} (f : Forest p S) (a : Positive v S)
    (d : ∀ x ∈ S, v x ≤ w x) (l : Covers p v S) :
    slack p w S ≤ mass w S - mass v S := by
  sorry

theorem finite_bound (f : Forest p S) (h : Positive w S)
    (e : excess p w S = mass w S - mass w (roots p S)) :
    fib S.card * mass w S ≤ total S.card * mass w (roots p S) := by
  sorry

theorem near_bound (f : Forest p S) (h : Positive w S) :
    fib S.card * (mass w S - 2*totalLoss p w S) ≤ total S.card * mass w (roots p S) ∧
    fib S.card * (mass w S - 32*slack p w S) ≤ total S.card * mass w (roots p S) := by
  sorry
end

noncomputable def price (i : ℕ) := fib (i+1)

theorem fib_path (n : ℕ) :
    Forest Nat.succ (range n) ∧ Positive price (range n) ∧
    mass price (range n) = total n ∧ mass price (roots Nat.succ (range n)) = fib n ∧
    excess Nat.succ price (range n) = total n - fib n := by
  sorry

def Universal (a b : ℝ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (p : V → V) (w : V → ℝ) (S : Finset V),
    Forest p S → Positive w S → excess p w S ≤ a*mass w S - b*mass w (roots p S)

theorem golden_ratio : Ratio ((3-Real.sqrt 5)/2) := by
  sorry

theorem main_bound : Universal (3-Real.sqrt 5) ((3-Real.sqrt 5)/2) := by
  sorry

theorem sharp_coefficient {a : ℝ} :
    Universal (2*a) a ↔ (3-Real.sqrt 5)/2 ≤ a := by
  sorry

section
variable {q a b : ℝ}

theorem affine_criterion (c : Ratio q) (ha : 2*q ≤ a) :
    Universal a b ↔ b ≤ a ∧ (a ≤ 1 → 1-a ≤ q*(1-b)) := by
  sorry
end

abbrev Node := List Bool × Bool

def above (x : Node) : Node :=
  if x.2 then (x.1,false) else List.casesOn x.1 ([],false) (fun b i => (i,b))

noncomputable def scale (i : List Bool) : ℝ := (1/2:ℝ)^i.length

noncomputable def wt (x : Node) := scale x.1

def box (n : ℕ) : List Bool → Finset Node :=
  Nat.rec (motive := fun _ => List Bool → Finset Node) (fun i => {(i,false),(i,true)})
    (fun _ prev i => insert (i,false) (insert (i,true)
      (prev (false::i) ∪ prev (true::i)))) n

def Subcubic {V : Type*} (p : V → V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ u v z, ∀ y ∈ S, (graph p).Adj x y → y = u ∨ y = v ∨ y = z

theorem binary_trees (n : ℕ) :
    Forest above (box n []) ∧ Positive wt (box n []) ∧ Subcubic above (box n []) ∧
    mass wt (box n []) = 2*n+2 ∧ mass wt (roots above (box n [])) = 1 ∧
    1+3/2*n ≤ excess above wt (box n []) := by
  sorry

theorem uncorrected {a b : ℝ} (u : Universal a b) : 3/4 ≤ a := by
  sorry

theorem factor_obstruction {c : ℝ} (hc : 0 ≤ c)
    (univ : ∀ (V : Type) [DecidableEq V] (p : V → V) (w : V → ℝ) (S : Finset V),
      Forest p S → Positive w S → totalLoss p w S ≤ c*slack p w S) :
    4 ≤ c := by
  sorry

theorem factor_implies_bound {c : ℝ} (hc : 0 < c)
    (univ : ∀ (V : Type) [DecidableEq V] (p : V → V) (w : V → ℝ) (S : Finset V),
      Forest p S → Positive w S → totalLoss p w S ≤ c*slack p w S) :
    Universal ((c-1)/c) 0 := by
  sorry

end Grove
