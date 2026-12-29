module
public import Grove.Fibonacci

/-! The level calculation uses the sum of root weights. No assumption on the branching degrees is needed. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

lemma Covers.sub (g : Covers p w S) (h : Positive w S) (j : T ⊆ S) :
    Covers p w T := by
  intro x m
  apply le_trans _ (g _ (j m))
  exact add_le_add
    (mass_mono h (kid_mono p (by rfl) j) (kid_sub _ _ _))
    (mass_mono h (kid_mono p (kid_mono p (by rfl) j) j) (kid_sub _ _ _))

lemma Covers.layer (g : Covers p w S) :
    mass w (kids p S (roots p S)) + mass w (kids p S (kids p S (roots p S))) ≤
      mass w (roots p S) := by
  rw [← children_sum,← grandchildren_sum]
  have d := sum_le_sum (s:=roots p S) (fun x j => g x (root_sub p S j))
  simpa only [mass,sum_add_distrib] using d

lemma dual_levels (f : Forest p S) (h : Positive w S) (g : Covers p w S)
    (a b v : ℝ) (n : ℕ) (l : S.card ≤ n)
    (cone : ∀ i : ℕ, i < n → v*total (i+1) ≤ a*fib (i+1) + b*fib i) :
    v*mass w S ≤ a*mass w (roots p S) + b*mass w (kids p S (roots p S)) := by
  induction S using Finset.strongInductionOn generalizing a b n with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|t
    · simp [roots,kids]
    obtain _|n := n
    · have z := card_pos.mpr t
      omega
    have d : v ≤ a := by simpa using cone 0 (Nat.zero_lt_succ _)
    have u := smaller (root_sub p S) (f.root t)
    have c := card_lt_card u
    have t' : (S \ roots p S).card ≤ n := by omega
    have y := ih _ u (f.sub u.1) (h.sub u.1) (g.sub h u.1) (a-v+b) (a-v) n t'
    have q : ∀ i : ℕ, i < n → v*total (i+1) ≤
        (a-v+b)*fib (i+1) + (a-v)*fib i := by
      intro i k
      have z := cone (i+1) (by omega)
      rw [diff (i+1),recur i] at z
      linarith only [z]
    have z := y q
    have e : roots p (S \ roots p S) = kids p S (roots p S) := by
      rw [roots_after _ (Subset.refl _)]
      simp
    rw [e,root_children_fixed (Subset.refl (roots p S)) (kid_sub _ _ _)] at z
    have r := mul_le_mul_of_nonneg_left g.layer (sub_nonneg.mpr d)
    linarith only [z,r,congrArg (fun u => v*u) (mass_sdiff w (root_sub p S))]

theorem finite_bound (f : Forest p S) (h : Positive w S)
    (e : excess p w S = mass w S - mass w (roots p S)) :
    fib S.card * mass w S ≤ total S.card * mass w (roots p S) := by
  have d := dual_levels f h ((saturation f h).mp e) (total S.card) 0 (fib S.card)
    S.card le_rfl
  simp only [zero_mul,add_zero] at d
  apply d
  intro i k
  rw [mul_comm (total S.card)]
  exact ratio_increase k

end Grove
