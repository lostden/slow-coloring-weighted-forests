module
public import Grove.Delta

/-! Unmarked roots survive a deletion. The new roots supply a correction for the deleted vertices. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

lemma carried (p : V → V) (h : Positive w S) (x : V) (t : 0 ≤ w x) :
    localLoss p w S x ≤ 2 * offspring p w S x +
      mass (premium p w S) (kids p S {x}) := by
  have b := due_sum p h (kids p S {x})
  have n := sum_nn (due_nn p w S) (kids p S {x})
  have a := mass_nn h (kid_sub p S {x})
  unfold localLoss second offspring
  apply max_le <;> linarith

lemma loss_credit (h : Positive w S) (i : I ⊆ S) (f : Free (graph p) I) :
    mass (localLoss p w (S \ I)) I ≤ 2 * mass w (kids p S I) +
      mass (premium p w (S \ I)) (kids p S I) := by
  have z : kids p (S \ I) I = kids p S I := by
    rw [children_cut,sdiff_eq_self_of_disjoint (free_cut f)]
  have d := mass_of_le (S:=I) (fun x g => carried p
    (h.sub (sdiff_subset : S \ I ⊆ S)) x (h x (i g)).le)
  rw [← z,← children_sum,← children_sum p (premium p w (S \ I))]
  simpa only [mass,offspring,sum_add_distrib,← mul_sum] using d

lemma cut_bound (h : Positive w S) (i : I ⊆ S) (f : Free (graph p) I)
    (t : Disjoint (roots p S) I) :
    liability p w S ≤ liability p w (S \ I) + 4*(mass w I + mass w (kids p S I)) := by
  have a := change_losses p h i
  have b := change_fees p h i
  have d := loss_credit h i f
  have g := roots_wt (premium p w (S \ I)) i f
  rw [sdiff_eq_self_of_disjoint t] at g
  have j := mass_sdiff (localLoss p w (S \ I)) i
  unfold liability totalLoss
  linarith only [a,b,d,g,j]

lemma roots_after (X : Finset V) (a : X ⊆ roots p S) :
    roots p (S \ X) = (roots p S \ X) ∪ kids p S X := by
  rw [root_drop,sdiff_eq_self_of_disjoint (free_cut (free_roots a))]

lemma offspring_fixed (a : X ⊆ roots p S) (g : y ∈ S) :
    kids p (S \ X) {y} = kids p S {y} := by
  rw [children_cut,sdiff_eq_self_of_disjoint]
  exact ((no_child_root (singleton_subset_iff.mpr g)).mono_left a).symm

lemma root_formulas (w : V → ℝ) (a : X ⊆ roots p S) :
    totalLoss p w (S \ X) + mass (localLoss p w S) X = totalLoss p w S ∧
    liability p w (S \ X) + mass (localLoss p w S) X + mass (premium p w S) X =
      liability p w S + mass (premium p w S) (kids p S X) := by
  have n := a.trans (root_sub _ _)
  have same (y : V) (g : y ∈ S) : localLoss p w (S \ X) y = localLoss p w S y ∧
      premium p w (S \ X) y = premium p w S y := by
    have e : kids p (S \ X) (kids p S {y}) = kids p S (kids p S {y}) := by
      rw [children_cut,sdiff_eq_self_of_disjoint]
      exact ((no_child_root (kid_sub p S {y})).mono_left a).symm
    simp only [premium,localLoss,offspring,second,offspring_fixed a g,e,and_self]
  have b : totalLoss p w (S \ X) = mass (localLoss p w S) (S \ X) :=
    sum_congr rfl fun i g => (same i (mem_sdiff.mp g).1).1
  have d : mass (premium p w (S \ X)) (roots p (S \ X)) =
      mass (premium p w S) (roots p (S \ X)) :=
    sum_congr rfl fun i g => (same i (mem_sdiff.mp (root_sub _ _ g)).1).2
  have e : totalLoss p w (S \ X) + mass (localLoss p w S) X = totalLoss p w S := by
    rw [b,mass_sdiff _ n]
    rfl
  refine ⟨e,?_⟩
  unfold liability
  rw [d,roots_wt _ n (free_roots a)]
  linarith only [e,mass_sdiff (premium p w S) a]

end Grove
