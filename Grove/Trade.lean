module
public import Grove.Spare

/-! Balancing the reply at a root against the reply at its marked children. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

lemma trade {j u k h z x a b : ℝ} (un : 0 ≤ u) (hn : 0 ≤ h) (kn : 0 ≤ k)
    (zn : 0 ≤ z) (an : 0 ≤ a) (_bn : 0 ≤ b) (bu : 2*(h-u) ≤ b) :
    let fee := 2*max 0 (j+u+k+h-x) + max 0 (j+u-x)
    fee ≤ 16*u+4*z+a+b ∨ fee ≤ 16*(j+k-x-z)+b-a := by
  dsimp only
  rcases le_total (j+u+k) x with l|l
  · left
    rw [max_eq_left (show j+u-x ≤ 0 by linarith)]
    have d : max 0 (j+u+k+h-x) ≤ h := max_le hn (by linarith)
    linarith
  · rw [max_eq_right (show 0 ≤ j+u+k+h-x by linarith)]
    have d : max 0 (j+u-x) ≤ j+u+k-x := max_le (by linarith) (by linarith)
    by_contra! failure
    obtain ⟨f,g⟩ := failure
    linarith only [un,zn,an,bu,d,f,g]

lemma dues_fixed (w : V → ℝ) (a : X ⊆ roots p S) (t : Y ⊆ S) :
    mass (premium p w (S \ X)) Y = mass (premium p w S) Y := by
  apply sum_congr rfl
  intro i g
  simp only [premium,localLoss,offspring,second,offspring_fixed a (t g),
    root_children_fixed a (kid_sub p S {i})]

lemma fee_drop (w : V → ℝ) (a : X ⊆ roots p S) (j : Y ⊆ kids p S X) :
    liability p w (S \ X) ≤ liability p w ((S \ X) \ Y) + 2 * mass (premium p w S) Y := by
  have r := j.trans (new_roots (free_roots a))
  have e := (root_formulas w r).2
  have b := due_main p w (S \ X) Y
  rw [dues_fixed w a (j.trans (kid_sub _ _ _))] at b e
  linarith only [b,e,sum_nn (due_nn p w (S \ X)) (kids p (S \ X) Y)]

lemma balance (h : Positive w S) (m : M ⊆ S) (a : ({x} : Finset V) ⊆ roots p S) :
    let X : Finset V := {x}
    let J := M ∩ kids p S X
    let k := mass w (kids p S J)
    let z := mass w (M ∩ kids p S J)
    liability p w S ≤ liability p w (S \ X) + 16*(mass w (kids p S X)-mass w J) + 4*z ∨
    liability p w S ≤ liability p w ((S \ X) \ J) + 16*(mass w J+k-mass w X-z) := by
  dsimp only
  let X : Finset V := {x}
  let J := M ∩ kids p S X
  let U := kids p S X \ M
  have d : Disjoint J U := by
    rw [disjoint_left]
    exact fun _ i g => (mem_sdiff.mp g).2 (mem_inter.mp i).1
  have e : kids p S X = J ∪ U := by
    ext i
    simp only [J,U,mem_inter,mem_union,mem_sdiff]
    tauto
  have t : mass w (kids p S X) = mass w J + mass w U := by
    rw [e,mass_union w d]
  have l : mass (premium p w S) (kids p S X) =
      mass (premium p w S) J + mass (premium p w S) U := by
    rw [e,mass_union _ d]
  have y : second p w S x = mass w (kids p S J) + mass w (kids p S U) := by
    change mass w (kids p S (kids p S X)) = _
    rw [e,children_union,mass_union w (children_disjoint _ _ d)]
  have fee := (root_formulas w a).2
  rw [mass_single,mass_single,l] at fee
  unfold premium localLoss at fee
  rw [y,show offspring p w S x = _ from t] at fee
  have Xw : mass w X = w x := mass_single _ _
  have g := trade (j:=mass w J) (x:=w x)
    (mass_nn h (show U ⊆ S from sdiff_subset.trans (kid_sub _ _ _)))
    (mass_nn h (kid_sub p S U)) (mass_nn h (kid_sub p S J))
    (mass_nn h (show M ∩ kids p S J ⊆ S from inter_subset_left.trans m))
    (sum_nn (due_nn p w S) J) (sum_nn (due_nn p w S) U) (due_sum p h U)
  have q := fee_drop w a (show J ⊆ kids p S X from inter_subset_right)
  dsimp only [J,X,U] at t g q fee Xw
  unfold premium localLoss at g q
  simp only [add_assoc] at g fee
  rcases g with g|g
  · left
    linarith only [fee,t,g]
  · right
    linarith only [fee,Xw,q,g]

end Grove
