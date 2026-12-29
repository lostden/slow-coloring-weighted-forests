module
public import Grove.Split

/-! Three estimates for the two replies. Here q is the smaller root of q² − 3q + 1. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

structure Ratio (q : ℝ) : Prop where
  pos : 0 < q
  small : q < 1/2
  eqn : q^2 - 3*q + 1 = 0

variable {q : ℝ}

lemma combine (c : Ratio q) {a b h u v o D : ℝ}
    (s : h ≤ a)
    (first : 2*q*a-b + q*(o+u+b) ≤ D)
    (second : 2*q*a-b + q*(o+u)+2*q*b-(1-q)*v ≤ D)
    (third : 2*q*b-a + q*(o+v)+2*q*h-(1-q)*u ≤ D) :
    q*(o+h) ≤ D := by
  have j := c.pos.le
  have k : 0 ≤ 1-2*q := by linarith [c.small]
  have rel := congrArg (fun t => (b+v)*t) c.eqn
  linarith only [rel,mul_le_mul_of_nonneg_left first j,
    mul_le_mul_of_nonneg_left second k,mul_le_mul_of_nonneg_left third j,
    mul_le_mul_of_nonneg_left s (mul_nonneg j k)]

def Saved (p : V → V) (w : V → ℝ) (q : ℝ) (S : Finset V) : Prop :=
  q * mass w (roots p S) ≤ 2*q*mass w S - excess p w S

lemma boost (h : Positive w S) (a : X ⊆ roots p S)
    (k : Saved p w q (S \ X)) :
    q * mass w (roots p S \ X) + 2*q*mass w X - (1-q)*mass w (kids p S X)
      ≤ 2*q*mass w S - excess p w S := by
  have e := roots_wt w (a.trans (root_sub _ _)) (free_roots a)
  have t := mass_sdiff w (a.trans (root_sub _ _))
  unfold Saved at k
  rw [e] at k
  linarith only [k,peel h a,congrArg (fun z => q*z) t]

lemma Split.later (s : Split p M A B) (m : M ⊆ S) :
    B ⊆ kids p S A := s.up.trans (kid_mono p (by rfl) m)

lemma Split.fresh (s : Split p M A B) (m : M ⊆ S) :
    B ⊆ roots p (S \ A) := (s.later m).trans (new_roots s.left)

lemma Split.untouched (s : Split p M A B) (m : M ⊆ S) :
    Disjoint (roots p S) B := (no_child_root (s.first.trans m)).mono_right (s.later m)

lemma Split.both (s : Split p M A B) (m : M ⊆ S) :
    roots p S ∩ A ⊆ roots p (S \ B) := by
  intro i t
  have j := (mem_inter.mp t).1
  exact root_keep _ _ _ (mem_sdiff.mpr ⟨j,disjoint_left.mp (s.untouched m) j⟩)

lemma Split.saved (c : Ratio q) (h : Positive w S) (s : Split p M A B) (m : M ⊆ S)
    (a : A.Nonempty) (b : B.Nonempty)
    (policy : ∀ I ⊆ M, Free (graph p) I →
      excess p w S ≤ mass w (M \ I) + excess p w (S \ I))
    (ih : ∀ T ⊂ S, Saved p w q T) : Saved p w q S := by
  have i := s.first.trans m
  have j := s.second.trans m
  have ea := smaller i a
  have eb := smaller j b
  have sa := ih _ ea
  have pa := policy A s.first s.left
  have pb := policy B s.second s.right
  rw [s.leftover] at pa
  rw [s.other] at pb
  let H := roots p S ∩ A
  let U := kids p S A \ B
  let V' := kids p S B \ A
  have f := boost (h.sub sdiff_subset) (s.fresh m)
    (ih _ (Finset.ssubset_of_subset_of_ssubset sdiff_subset ea))
  have g := boost (h.sub sdiff_subset) (s.both m)
    (ih _ (Finset.ssubset_of_subset_of_ssubset sdiff_subset eb))
  have ra : mass w (roots p (S \ A)) = mass w (roots p S \ A) + mass w U + mass w B := by
    rw [roots_wt w i s.left]
    dsimp [U]
    linarith [mass_sdiff w (s.later m)]
  have rb : mass w (roots p (S \ B) \ H) = mass w (roots p S \ A) + mass w (kids p S B) := by
    have ex := roots_wt w j s.right
    rw [sdiff_eq_self_of_disjoint (s.untouched m)] at ex
    have t := mass_sdiff w (s.both m)
    have r := mass_split w (roots p S) A
    dsimp [H]
    linarith
  have wb : mass w V' ≤ mass w (kids p S B) :=
    mass_mono h sdiff_subset (kid_sub _ _ _)
  have ub : mass w (kids p (S \ B) H) ≤ mass w U := by
    rw [children_cut]
    exact mass_mono h (fun y d => mem_sdiff.mpr
      ⟨kid_mono p (inter_subset_right : H ⊆ A) (Subset.refl S) (mem_sdiff.mp d).1,
        (mem_sdiff.mp d).2⟩) (sdiff_subset.trans (kid_sub _ _ _))
  have tA := congrArg (fun z => q*z) (mass_sdiff w i)
  have tB := congrArg (fun z => q*z) (mass_sdiff w j)
  have hu : mass w H ≤ mass w A := mass_mono h inter_subset_right i
  unfold Saved
  rw [← mass_split w (roots p S) A]
  refine combine (u:=mass w U) (v:=mass w V') (b:=mass w B) c hu ?_ ?_ ?_
  · unfold Saved at sa
    rw [ra] at sa
    linarith only [sa,tA,pa]
  · have t := mass_sdiff w (s.fresh m)
    rw [ra] at t
    rw [children_cut] at f
    dsimp [V']
    linarith only [f,tA,pa,congrArg (fun z => q*z) t]
  · change _ * mass w (roots p (S \ B) \ H) + _ - _ ≤ _ at g
    rw [rb] at g
    change 2*q*mass w B-mass w A + q*(_ + mass w V')+2*q*mass w H-(1-q)*mass w U ≤ _
    linarith only [pb,tB,g,mul_le_mul_of_nonneg_left wb c.pos.le,
      mul_le_mul_of_nonneg_left ub (show 0 ≤ 1-q by linarith [c.small])]

end Grove
