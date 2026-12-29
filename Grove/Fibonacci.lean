module
public import Grove.Repair
public import Mathlib.Data.Nat.Fib.Basic

/-! A finite Fibonacci inequality for a sequence of weights on successive levels. -/
@[expose] public section
namespace Grove
open Finset

noncomputable def fib (n : ℕ) : ℝ := Nat.fib n
noncomputable def total (n : ℕ) : ℝ := fib (n+2) - 1

@[simp] lemma fzero : fib 0 = 0 := by simp [fib]
@[simp] lemma fone : fib 1 = 1 := by simp [fib]
@[simp] lemma ftwo : fib 2 = 1 := by simp [fib]
@[simp] lemma tzero : total 0 = 0 := by norm_num [total]

lemma recur (n : ℕ) : fib (n+2) = fib n + fib (n+1) := by
  simp only [fib,Nat.fib_add_two,Nat.cast_add]

lemma diff (n : ℕ) : total (n+1) = total n + fib (n+1) := by
  unfold total
  rw [recur (n+1)]
  ring

@[simp] lemma tone : total 1 = 1 := by simpa using diff 0

lemma fpos {n : ℕ} (g : 0 < n) : 0 < fib n := by
  unfold fib
  exact_mod_cast Nat.fib_pos.mpr g

lemma fmono {n m : ℕ} (g : n ≤ m) : fib n ≤ fib m := by
  unfold fib
  exact_mod_cast Nat.fib_mono g

lemma grows (n : ℕ) : n ≤ fib (n+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [recur (n+1)]
    have t := fmono (show 1 ≤ n+1 by omega)
    rw [fone] at t
    push_cast
    linarith

noncomputable def cross (n : ℕ) := fib n * total (n+1) - fib (n+1) * total n

lemma cross_sum (n : ℕ) : cross (n+1) + cross n = fib (n+1) := by
  unfold cross total
  rw [recur (n+2),recur n,recur (n+1)]
  rw [recur n]
  ring

lemma cross_range (n : ℕ) : 0 ≤ cross n ∧ cross n ≤ fib (n+1) := by
  induction n with
  | zero => simp [cross]
  | succ n ih =>
    have t := fmono (show n+1 ≤ n+2 by omega)
    have k := cross_sum n
    constructor <;> linarith

lemma ratio_increase {i n : ℕ} (h : i ≤ n) : fib n * total i ≤ fib i * total n := by
  by_cases e : i = 0
  · simp [e]
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    have u := fpos (show 0 < i by omega)
    have v := fpos (show 0 < n by omega)
    have z := fpos (show 0 < n+1 by omega)
    have a := (cross_range n).1
    unfold cross at a
    apply le_of_mul_le_mul_left _ v
    linarith only [mul_nonneg u.le a, mul_le_mul_of_nonneg_left ih z.le]

lemma ratio_floor (n : ℕ) : fib n ≤ total n := by
  unfold total
  rw [recur n]
  have u := fmono (show 1 ≤ n+1 by omega)
  rw [fone] at u
  linarith

end Grove
