module
public import Grove.Levels

/-! An ordinary path with increasing Fibonacci weights attains every finite bound. -/
@[expose] public section
namespace Grove
open Finset

noncomputable def price (i : ℕ) := fib (i+1)

lemma path_forest (n : ℕ) : Forest Nat.succ (range n) :=
  ⟨fun i => n-i, fun i _ e _ => by rw [mem_range] at e; change n-i.succ < n-i; omega⟩

lemma path_pos (n : ℕ) : Positive price (range n) := fun i _ => fpos (Nat.succ_pos i)

lemma path_roots (n : ℕ) : roots Nat.succ (range (n+1)) = {n} := by
  ext y
  simp only [root_mem,mem_range,mem_singleton]
  omega

lemma path_children {i n : ℕ} (e : i < n) :
    kids Nat.succ (range n) {i+1} = {i} := by
  ext y
  simp only [kid_mem,mem_range,mem_singleton]
  omega

lemma no_children (n : ℕ) : kids Nat.succ (range n) {0} = ∅ := by
  ext y
  simp [kid_mem]

lemma path_cover (n : ℕ) : Covers Nat.succ price (range n) := by
  intro y t
  unfold offspring second
  rw [mem_range] at t
  rcases y with _|(_|i)
  · rw [no_children]
    simp [kids,price]
  · rw [path_children (i:=0) (by omega : 0 < n),no_children]
    simp [price]
  rw [path_children (i:=i+1) (by omega : i+1 < n),path_children (by omega : i < n)]
  simp only [mass_single,price]
  rw [recur (i+1),add_comm]

lemma path_mass (n : ℕ) : mass price (range n) = total n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change ∑ i ∈ range (n+1), price i = _
    rw [sum_range_succ,diff,← ih]
    rfl

theorem fib_path (n : ℕ) :
    Forest Nat.succ (range n) ∧ Positive price (range n) ∧
    mass price (range n) = total n ∧ mass price (roots Nat.succ (range n)) = fib n ∧
    excess Nat.succ price (range n) = total n - fib n := by
  have a : mass price (roots Nat.succ (range n)) = fib n := by
    cases n with
    | zero => simp [roots]
    | succ n => rw [path_roots,mass_single]; rfl
  refine ⟨path_forest n,path_pos n,path_mass n,a,?_⟩
  rw [(saturation (path_forest n) (path_pos n)).2 (path_cover n),a,path_mass]

end Grove
