module
public import Grove.Signals

/-! The total cost of reducing weights without changing any root. The accounting counts each loss twice. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

variable {u z : V → ℝ}

lemma all_children (p : V → V) (S : Finset V) :
    kids p S S = S \ roots p S := by
  ext x
  simp only [kid_mem,mem_sdiff,root_mem]
  tauto

lemma Signals.flow (e : Signals p w S u z) (b : V → ℝ) :
    (∑ x ∈ S, z x * offspring p b S x) = ∑ x ∈ S, u x * b x := by
  have v : ∀ x ∈ S, z x * offspring p b S x = offspring p (fun y => u y*b y) S x := by
    intro x g
    simp only [offspring,mass,mul_sum]
    exact sum_congr rfl fun i j => by rw [e.next x g i j]
  rw [sum_congr rfl v]
  change mass (offspring p (fun y => u y*b y) S) S = _
  rw [children_sum,all_children,mass_sub _ (root_sub _ _)]
  have k : mass (fun y => u y*b y) (roots p S) = 0 :=
    sum_eq_zero fun i j => by rw [e.zero i j,zero_mul]
  rw [k,sub_zero]
  rfl

lemma Signals.cost (e : Signals p w S u z) :
    (∑ x ∈ S, u x*w x) ≤ 2*totalLoss p w S := by
  have a := e.flow w
  have d := e.flow (offspring p w S)
  have k : offspring p (offspring p w S) S = second p w S := by
    funext i
    exact children_sum _ _ _ _
  rw [k] at d
  have l := sum_le_sum e.full
  have r := sum_le_sum e.part
  simp only [mul_add,sum_add_distrib] at l
  simp only [sub_mul,sum_sub_distrib] at r
  unfold totalLoss mass
  linarith only [l,r,a,d]

lemma Signals.works (h : Positive w S) (e : Signals p w S u z) :
    Covers p (fun i => (1-u i)*w i) S := by
  intro i g
  have j := e.cover i g
  rw [mul_add] at j
  refine le_trans (add_le_add ?_ ?_) j
  · simp only [offspring,mass,mul_sum]
    exact sum_le_sum fun y l => by rw [e.next i g y l]
  · simp only [second,mass,mul_sum]
    apply sum_le_sum
    intro y l
    obtain ⟨a,b,c⟩ := kid_mem.mp l
    have t := (kid_mem.mp c).1
    have r := e.next (p y) t y (kid_mem.mpr ⟨a,b,mem_singleton_self _⟩)
    have o : z i ≤ u y := by
      rw [r,← e.next i g _ c]
      exact (e.step _ t).1
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left o _) (h y a).le

theorem repair (f : Forest p S) (h : Positive w S) :
    ∃ v : V → ℝ, Positive v S ∧ (∀ x ∈ S, v x ≤ w x) ∧
      (∀ x ∈ roots p S, v x = w x) ∧ Covers p v S ∧
      mass w S - mass v S ≤ 2*totalLoss p w S ∧
      mass w S - mass v S ≤ 32*slack p w S := by
  obtain ⟨u,z,e⟩ := signals_exist f h
  let v := fun i => (1-u i)*w i
  have j : mass w S - mass v S ≤ 2*totalLoss p w S := by
    have a := e.cost
    simp only [mass,v,sub_mul,one_mul,sum_sub_distrib]
    linarith only [a]
  refine ⟨v,?_,?_,?_,e.works h,j,by linarith only [j,stability f h]⟩
  · exact fun x g => mul_pos (sub_pos.mpr (e.range _ g).2) (h x g)
  · intro x g
    exact mul_le_of_le_one_left (h x g).le (sub_le_self _ (e.range _ g).1)
  · intro i g
    simp [v,e.zero i g]

lemma monotone_weights {v : V → ℝ} (p : V → V) (a : Positive v S)
    (d : ∀ x ∈ S, v x ≤ w x) : excess p v S ≤ excess p w S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|n
    · simp
    obtain ⟨M,m,b,k⟩ := mark p a n
    obtain ⟨I,i,l,g,y⟩ := answer p w m b
    have r := ih _ (smaller (i.trans m) l) (a.sub sdiff_subset)
      (fun x t => d x (mem_sdiff.mp t).1)
    have e : mass v (M \ I) ≤ mass w (M \ I) :=
      mass_of_le fun x t => d x (m (mem_sdiff.mp t).1)
    linarith only [e,k _ i g,y,r]

theorem cost_lower {v : V → ℝ} (f : Forest p S) (a : Positive v S)
    (d : ∀ x ∈ S, v x ≤ w x) (l : Covers p v S) :
    slack p w S ≤ mass w S - mass v S := by
  have e := (saturation f a).2 l
  have z := monotone_weights p a d
  have r : mass v (roots p S) ≤ mass w (roots p S) :=
    mass_of_le fun x g => d x (root_sub _ _ g)
  unfold slack
  linarith

end Grove
