module
public import Grove.Deletion
public import Grove.Bound

/-! A reserve for marks avoiding the current roots. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

def nextLayer (p : V → V) (S M : Finset V) :=
  M ∩ kids p S (roots p S \ M)

def Pays (p : V → V) (w : V → ℝ) (S M I : Finset V) : Prop :=
  liability p w S + 4*mass w (nextLayer p S M) ≤
    16*(mass w S - mass w (roots p S) - mass w (M \ I) - excess p w (S \ I))

def Handles (p : V → V) (w : V → ℝ) (S M : Finset V) : Prop :=
  ∃ I ⊆ M, Free (graph p) I ∧ Pays p w S M I

def Stable (p : V → V) (w : V → ℝ) (S : Finset V) : Prop :=
  liability p w S ≤ 16*slack p w S

lemma reserve (h : Positive w S) (m : M ⊆ S) (i : I ⊆ M) (a : I.Nonempty)
    (f : Free (graph p) I) (t : Disjoint (roots p S) M)
    (ih : ∀ T ⊂ S, Stable p w T) :
    12*(mass w I + mass w (kids p S I)) - 16*mass w (M \ I) ≤
      16*(mass w S - mass w (roots p S) - mass w (M \ I) - excess p w (S \ I))
        - liability p w S := by
  have b := i.trans m
  have z := t.mono_right i
  have e := ih _ (smaller b a)
  unfold Stable slack at e
  rw [roots_wt w b f,sdiff_eq_self_of_disjoint z] at e
  linarith only [e,mass_sdiff w b,cut_bound h b f z]

lemma quiet (h : Positive w S) (f : Forest p S) (m : M ⊆ S) (n : M.Nonempty)
    (t : Disjoint (roots p S) M) (ih : ∀ T ⊂ S, Stable p w T) :
    Handles p w S M := by
  obtain ⟨A,B,s⟩ := partition (f.sub m)
  have e := (f.sub m).root n |>.mono s.base
  have a := reserve h m s.first e s.left t ih
  have cover : nextLayer p S M ⊆ A := by
    intro x g
    obtain ⟨y,z⟩ := mem_inter.mp g
    exact s.base (root_mem.mpr ⟨y,.inr (mem_sdiff.mp (kid_mem.mp z).2.2).2⟩)
  have smaller' := mass_mono h cover (s.first.trans m)
  have pos := mass_nn h (s.first.trans m)
  have many := mass_mono h (s.later m) (kid_sub _ _ _)
  by_cases k : Pays p w S M A
  · exact ⟨A,s.first,s.left,k⟩
  unfold Pays at k
  have fail := lt_of_not_ge k
  rw [s.leftover] at fail a
  rcases B.eq_empty_or_nonempty with rfl|g
  · rw [mass_empty] at a many fail
    linarith only [pos,smaller',many,fail,a]
  have b := reserve h m s.second g s.right t ih
  refine ⟨B,s.second,s.right,?_⟩
  unfold Pays
  rw [s.other] at b ⊢
  linarith only [b,fail,a,smaller',pos,many,mass_nn h (kid_sub p S B)]

end Grove
