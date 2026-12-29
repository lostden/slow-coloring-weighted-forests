module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-! Finite weighted graphs. Adapted from Weighted.Basic (Apache 2.0). -/
@[expose] public section
namespace Grove
open Finset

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

omit [DecidableEq V] in
lemma Free.sub (f : Free G A) (s : B ⊆ A) : Free G B :=
  fun _ i _ j => f (s i) (s j)

omit [DecidableEq V] in
lemma Positive.sub (h : Positive w S) (s : A ⊆ S) : Positive w A :=
  fun _ i => h _ (s i)

omit [DecidableEq V] in
lemma mass_pos (h : Positive w S) (s : A ⊆ S) (p : A.Nonempty) : 0 < mass w A :=
  sum_pos (fun i m => h i (s m)) p

omit [DecidableEq V] in
lemma mass_nn (h : Positive w S) (s : A ⊆ S) : 0 ≤ mass w A :=
  sum_nonneg (fun i m => (h i (s m)).le)

lemma mass_sdiff (w : V → ℝ) (s : A ⊆ S) : mass w (S \ A) + mass w A = mass w S :=
  sum_sdiff s

lemma mass_insert (w : V → ℝ) (n : x ∉ A) : mass w (insert x A) = w x + mass w A := by
  simp [mass,n]

lemma mass_le (h : Positive w S) (a : A ⊆ S) (e : x ∈ A) : w x ≤ mass w A := by
  have g := mass_sdiff w (singleton_subset_iff.mpr e : {x} ⊆ A)
  have l := mass_nn h ((sdiff_subset : A \ {x} ⊆ A).trans a)
  rw [show mass w {x} = w x by simp [mass]] at g
  linarith

omit [DecidableEq V] in
lemma edge_ne (e : G.Adj x y) : x ≠ y := by
  rintro rfl
  exact G.loop x e

end Grove
