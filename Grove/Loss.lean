module
public import Grove.Split
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Local violations of the condition that every weight cover both of the next two generations. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

noncomputable section

def offspring (p : V → V) (w : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  mass w (kids p S {x})

def second (p : V → V) (w : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  mass w (kids p S (kids p S {x}))

def localLoss (p : V → V) (w : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  max 0 (offspring p w S x + second p w S x - w x)

def premium (p : V → V) (w : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  localLoss p w S x + max 0 (offspring p w S x - w x)

def totalLoss (p : V → V) (w : V → ℝ) (S : Finset V) : ℝ :=
  mass (localLoss p w S) S

def liability (p : V → V) (w : V → ℝ) (S : Finset V) : ℝ :=
  totalLoss p w S + mass (premium p w S) (roots p S)

noncomputable def slack (p : V → V) (w : V → ℝ) (S : Finset V) : ℝ :=
  mass w S - mass w (roots p S) - excess p w S

def Covers (p : V → V) (w : V → ℝ) (S : Finset V) : Prop :=
  ∀ x ∈ S, offspring p w S x + second p w S x ≤ w x

omit [DecidableEq V] in
lemma sum_nn {f : V → ℝ} (a : ∀ x, 0 ≤ f x) (S : Finset V) : 0 ≤ mass f S :=
  sum_nonneg fun i _ => a i

omit [DecidableEq V] in
lemma mass_of_le {f g : V → ℝ} (a : ∀ x ∈ S, f x ≤ g x) : mass f S ≤ mass g S :=
  sum_le_sum a

lemma loss_nn (p : V → V) (w : V → ℝ) (S : Finset V) (x : V) :
    0 ≤ localLoss p w S x := le_max_left _ _

lemma due_nn (p : V → V) (w : V → ℝ) (S : Finset V) (x : V) :
    0 ≤ premium p w S x := add_nonneg (loss_nn _ _ _ _) (le_max_left _ _)

lemma loss_mono (p : V → V) (h : Positive w S) (i : T ⊆ S) (x : V) :
    localLoss p w T x ≤ localLoss p w S x := by
  apply max_le_max le_rfl
  refine sub_le_sub ?_ le_rfl
  exact add_le_add
    (mass_mono h (kid_mono p (by rfl) i) (kid_sub _ _ _))
    (mass_mono h (kid_mono p (kid_mono p (by rfl) i) i) (kid_sub _ _ _))

lemma loss_part (p : V → V) (h : Positive w S) (i : T ⊆ S) :
    totalLoss p w T ≤ totalLoss p w S :=
  (mass_of_le (fun x _ => loss_mono p h i x)).trans
    (sum_le_sum_of_subset_of_nonneg i fun _ _ _ => loss_nn _ _ _ _)

lemma due_ge (h : Positive w S) (p : V → V) (x : V) :
    2 * (offspring p w S x - w x) ≤ premium p w S x := by
  have a : 0 ≤ second p w S x := mass_nn h (kid_sub _ _ _)
  have b := le_max_right (0:ℝ) (offspring p w S x - w x)
  have c := le_max_right (0:ℝ) (offspring p w S x + second p w S x - w x)
  unfold premium localLoss
  linarith

lemma due_main (p : V → V) (w : V → ℝ) (S X : Finset V) :
    mass (localLoss p w S) X ≤ mass (premium p w S) X :=
  mass_of_le fun _ _ => le_add_of_nonneg_right (le_max_left _ _)

lemma children_sum (p : V → V) (w : V → ℝ) (S X : Finset V) :
    mass (offspring p w S) X = mass w (kids p S X) := by
  induction X using Finset.induction_on with
  | empty => simp [kids]
  | @insert x X e ih =>
    have a : Disjoint ({x} : Finset V) X := disjoint_singleton_left.mpr e
    rw [mass_insert _ e,ih,← singleton_union, children_union,
      mass_union _ (children_disjoint p S a)]
    rfl

lemma due_sum (p : V → V) (h : Positive w S) (X : Finset V) :
    2 * (mass w (kids p S X) - mass w X) ≤ mass (premium p w S) X := by
  rw [← children_sum]
  have d := mass_of_le (S:=X) (fun x _ => due_ge h p x)
  simpa only [mass,← mul_sum,sum_sub_distrib] using d

end

end Grove
