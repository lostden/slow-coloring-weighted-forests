module
public import Grove.Path
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Exactly which coefficients of total weight and root weight work on the upper portion of the frontier. -/
@[expose] public section
namespace Grove
open Finset

def Universal (a b : ℝ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (p : V → V) (w : V → ℝ) (S : Finset V),
    Forest p S → Positive w S → excess p w S ≤ a*mass w S - b*mass w (roots p S)

lemma Universal.line {a b : ℝ} (e : Universal a b) (n : ℕ) :
    (1-a)*total n ≤ (1-b)*fib n := by
  obtain ⟨f,h,m,r,x⟩ := fib_path n
  have u := e ℕ Nat.succ price _ f h
  rw [x,m,r] at u
  linarith

lemma Universal.single {a b : ℝ} (e : Universal a b) : b ≤ a := by
  have h := e.line 1
  rw [tone,fone] at h
  linarith

variable {q a b : ℝ}

lemma approximate (c : Ratio q) (n : ℕ) :
    -(1:ℝ) ≤ fib n - q*fib (n+2) ∧ fib n - q*fib (n+2) ≤ 1 := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,fzero,ftwo]
    constructor <;> linarith [c.pos,c.small]
  | succ n ih =>
    have t : fib (n+1) - q*fib (n+1+2) = (q-1)*(fib n-q*fib (n+2)) := by
      rw [recur (n+1)]
      have y := congrArg (fun u => fib (n+2)*u) c.eqn
      rw [recur n] at y ⊢
      linarith only [y]
    rw [t]
    have s : 0 ≤ 1-q := by linarith [c.small]
    constructor <;> linarith only [c.pos,mul_le_mul_of_nonneg_left ih.1 s,
      mul_le_mul_of_nonneg_left ih.2 s]

lemma at_infinity (c : Ratio q) (u : Universal a b) (aa : a ≤ 1) :
    1-a ≤ q*(1-b) := by
  by_contra! v
  have e : 0 < (1-a)-q*(1-b) := by linarith
  obtain ⟨n,k⟩ := exists_nat_gt (2*(1-b)/((1-a)-q*(1-b)))
  have d := lt_of_lt_of_le k (grows n)
  have n' : fib (n+2) ≤ total (n+2) := ratio_floor _
  have r := (div_lt_iff₀ e).mp (d.trans_le n')
  have o := (approximate c (n+2)).2
  have m : fib (n+2) ≤ q*total (n+2)+2 := by
    unfold total
    linarith only [o,c.small]
  have l : 0 ≤ 1-b := by linarith [u.single]
  linarith only [r,u.line (n+2),mul_le_mul_of_nonneg_left m l]

lemma mix (c : Ratio q) (ha : 2*q ≤ a) (aa : a ≤ 1) (hb : 1-a ≤ q*(1-b)) :
    Universal a b := by
  intro V _ p w S f h
  have k : 0 < 1-2*q := by linarith [c.small]
  have x := mul_le_mul_of_nonneg_left (corrected q c f h) (sub_nonneg.mpr aa)
  have y := mul_le_mul_of_nonneg_left (baseline f h) (sub_nonneg.mpr ha)
  have d : (1-2*q)*b ≤ q*(1-a)+(a-2*q) := by
    have r := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-q by linarith [c.small])
    have e := congrArg (fun t => (1-b)*t) c.eqn
    linarith only [r,e]
  apply le_of_mul_le_mul_left _ k
  linarith only [x,y,mul_le_mul_of_nonneg_right d (mass_nn h (root_sub p S))]

theorem affine_criterion (c : Ratio q) (ha : 2*q ≤ a) :
    Universal a b ↔ b ≤ a ∧ (a ≤ 1 → 1-a ≤ q*(1-b)) := by
  refine ⟨fun u => ⟨u.single,at_infinity c u⟩,?_⟩
  rintro ⟨j,v⟩
  rcases le_total a 1 with t|t
  · exact mix c ha t (v t)
  intro V _ p w S f h
  have e := mass_nn h (root_sub p S)
  have y := mass_mono h (root_sub p S) (Subset.refl S)
  linarith only [baseline f h,mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr y),
    mul_nonneg (sub_nonneg.mpr j) e]

theorem sharp (c : Ratio q) (u : Universal (2*a) a) : q ≤ a := by
  by_contra! g
  have l : 2*a ≤ 1 := by linarith [c.small]
  have d := at_infinity c u l
  linarith only [d,c.eqn,mul_pos (sub_pos.mpr g) (show 0 < 2-q by linarith [c.small])]

end Grove
