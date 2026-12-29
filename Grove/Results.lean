module
public import Grove.Formula

/-! Consequences of stability. A robust size bound and an obstruction to small constants. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

theorem near_bound (f : Forest p S) (h : Positive w S) :
    fib S.card * (mass w S - 2*totalLoss p w S) ≤ total S.card * mass w (roots p S) ∧
    fib S.card * (mass w S - 32*slack p w S) ≤ total S.card * mass w (roots p S) := by
  obtain ⟨v,b,_,r,c,a,e⟩ := repair f h
  have u := finite_bound f b ((saturation f b).mpr c)
  have g : mass v (roots p S) = mass w (roots p S) := sum_congr rfl r
  rw [g] at u
  have t : 0 ≤ fib S.card := by simpa using fmono (Nat.zero_le S.card)
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith only [a]) t).trans u,
    (mul_le_mul_of_nonneg_left (by linarith only [e]) t).trans u⟩

lemma first_two (p : V → V) (w : V → ℝ) (S : Finset V) :
    mass w S - 2*mass w (roots p S) - mass w (kids p S (roots p S)) ≤ totalLoss p w S := by
  have g : mass (fun x => offspring p w S x + second p w S x - w x) S ≤
      totalLoss p w S := mass_of_le (fun i _ => le_max_right _ _)
  have k : mass (fun x => offspring p w S x + second p w S x - w x) S =
      mass (offspring p w S) S + mass (second p w S) S - mass w S := by
    simp only [mass,sum_add_distrib,sum_sub_distrib]
  have v : mass (second p w S) S = mass (offspring p w S) (kids p S S) := by
    rw [grandchildren_sum,children_sum]
  rw [k,v,all_children,mass_sub _ (root_sub _ _),children_sum,children_sum,
    all_children,mass_sub _ (root_sub _ _)] at g
  linarith only [g]

lemma top_children (n : ℕ) :
    mass wt (kids above (box n []) (roots above (box n []))) ≤ 3/2 := by
  rw [bin_roots]
  let Y : Finset Node := {([],true),([false],false)}
  have a : kids above (box n []) {([],false)} ⊆ Y := by
    rintro ⟨i,b⟩ e
    obtain ⟨_,u,t⟩ := kid_mem.mp e
    rw [mem_singleton] at t
    cases b
    · cases i with
      | nil => exact (u rfl).elim
      | cons b i =>
        change (i,b) = ([],false) at t
        cases t
        exact mem_insert_of_mem (mem_singleton_self _)
    · change (i,false) = ([],false) at t
      have r := congrArg Prod.fst t
      change i = [] at r
      subst i
      exact mem_insert_self _ _
  refine (mass_mono (wtpos Y) a (Subset.refl Y)).trans ?_
  unfold Y
  rw [mass_insert _ (by simp),mass_single]
  norm_num [wt,scale]

theorem factor_obstruction {c : ℝ} (hc : 0 ≤ c)
    (univ : ∀ (V : Type) [DecidableEq V] (p : V → V) (w : V → ℝ) (S : Finset V),
      Forest p S → Positive w S → totalLoss p w S ≤ c*slack p w S) :
    4 ≤ c := by
  by_contra! q
  have t : 0 < 4-c := by linarith
  obtain ⟨n,k⟩ := exists_nat_gt (3/(4-c))
  obtain ⟨f,h,_,a,b,e⟩ := binary_trees n
  have g := first_two above wt (box n [])
  have z := univ Node above wt _ f h
  have l : slack above wt (box n []) ≤ n/2 := by
    unfold slack
    linarith only [a,b,e]
  linarith only [g,a,b,z,top_children n,(div_lt_iff₀ t).mp k,mul_le_mul_of_nonneg_left l hc]

end Grove
