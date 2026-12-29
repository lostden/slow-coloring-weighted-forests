module
public import Grove.Value
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The graph of a parent map and the excess over charging each vertex once. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

/-- A fixed point has no parent. The order condition is local to the finite
position and is inherited by all later positions. -/
def Forest (p : V → V) (S : Finset V) : Prop :=
  ∃ d : V → ℕ, ∀ x ∈ S, p x ∈ S → p x ≠ x → d (p x) < d x

def graph (p : V → V) : Graph V where
  Adj x y := x ≠ y ∧ (p x = y ∨ p y = x)
  symm := fun e => ⟨Ne.symm e.1,e.2.symm⟩
  loop := fun _ e => e.1 rfl

noncomputable def excess (p : V → V) (w : V → ℝ) (S : Finset V) : ℝ :=
  sSup {r : ℝ | Value (graph p) w S r}

def roots (p : V → V) (S : Finset V) := S.filter fun y => p y = y ∨ p y ∉ S

def kids (p : V → V) (S X : Finset V) := S.filter fun y => p y ≠ y ∧ p y ∈ X

@[simp] lemma root_mem : x ∈ roots p S ↔ x ∈ S ∧ (p x = x ∨ p x ∉ S) :=
  mem_filter

@[simp] lemma kid_mem : x ∈ kids p S X ↔ x ∈ S ∧ p x ≠ x ∧ p x ∈ X :=
  mem_filter

lemma root_sub (p : V → V) (S : Finset V) : roots p S ⊆ S := filter_subset _ _

lemma kid_sub (p : V → V) (S X : Finset V) : kids p S X ⊆ S := filter_subset _ _

omit [DecidableEq V] in
lemma Forest.sub (h : Forest p S) (s : T ⊆ S) : Forest p T := by
  obtain ⟨d,g⟩ := h
  exact ⟨d,fun x e l => g x (s e) (s l)⟩

lemma Forest.root (h : Forest p S) (n : S.Nonempty) : (roots p S).Nonempty := by
  obtain ⟨d,g⟩ := h
  obtain ⟨x,a,m⟩ := exists_min_image S d n
  refine ⟨x,root_mem.mpr ⟨a,or_iff_not_imp_left.mpr fun t b => ?_⟩⟩
  exact (g x a b t).not_ge (m _ b)

lemma value (p : V → V) (w : V → ℝ) (S : Finset V) :
    Value (graph p) w S (excess p w S) := by
  obtain ⟨b,e⟩ := has_value (graph p) w S
  have r : {t : ℝ | Value (graph p) w S t} = {b} := by
    ext t
    change Value (graph p) w S t ↔ t = b
    exact ⟨fun v => unique_value v e,fun a => a.symm ▸ e⟩
  rw [excess,r,csSup_singleton]
  exact e

@[simp] lemma zero_game (p : V → V) (w : V → ℝ) : excess p w ∅ = 0 :=
  (value p w ∅).zero

lemma mark (p : V → V) (h : Positive w S) (n : S.Nonempty) :
    ∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, Free (graph p) I →
      excess p w S ≤ mass w (M \ I) + excess p w (S \ I) := by
  obtain ⟨M,a,b,c⟩ := (value p w S).mark n
  refine ⟨M,a,b,fun I i f => ?_⟩
  rcases I.eq_empty_or_nonempty with rfl|e
  · simp only [sdiff_empty]
    linarith [mass_pos h a b]
  obtain ⟨t,g,u⟩ := c _ i e f
  exact u.trans (add_le_add_right (g.le (value p w _)) _)

lemma answer (p : V → V) (w : V → ℝ) (a : M ⊆ S) (b : M.Nonempty) :
    ∃ I ⊆ M, I.Nonempty ∧ Free (graph p) I ∧
      mass w (M \ I) + excess p w (S \ I) ≤ excess p w S := by
  obtain ⟨I,i,n,f,t,g,u⟩ := (value p w S).answer a b
  exact ⟨I,i,n,f,(add_le_add_right ((value p w _).le g) _).trans u⟩

omit [DecidableEq V] in
lemma free_empty (p : V → V) : Free (graph p) ∅ := fun _ h => (notMem_empty _ h).elim

lemma choose_reply (p : V → V) (w : V → ℝ) (a : M ⊆ S) :
    ∃ I ⊆ M, Free (graph p) I ∧
      mass w (M \ I) + excess p w (S \ I) ≤ excess p w S := by
  rcases M.eq_empty_or_nonempty with rfl|e
  · exact ⟨∅,by rfl,free_empty p,by simp [mass]⟩
  obtain ⟨I,i,_,f,t⟩ := answer p w a e
  exact ⟨I,i,f,t⟩

lemma mono_game (p : V → V) (h : Positive w S) (a : T ⊆ S) :
    excess p w T ≤ excess p w S := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|n
    · rw [subset_empty.mp a]
    rcases T.eq_empty_or_nonempty with rfl|m
    · obtain ⟨I,i,b,_,t⟩ := answer p w (Subset.refl S) n
      have q := ih _ (smaller i b) (h.sub sdiff_subset) (empty_subset _)
      linarith [mass_nn h (sdiff_subset : S \ I ⊆ S)]
    obtain ⟨M,d,e,g⟩ := mark p (h.sub a) m
    obtain ⟨I,i,b,f,t⟩ := answer p w (d.trans a) e
    have z := ih _ (smaller (i.trans (d.trans a)) b) (h.sub sdiff_subset)
      (show T \ I ⊆ S \ I from fun x j =>
        mem_sdiff.mpr ⟨a (mem_sdiff.mp j).1,(mem_sdiff.mp j).2⟩)
    exact (g I i f).trans ((add_le_add_right z _).trans t)

end Grove
