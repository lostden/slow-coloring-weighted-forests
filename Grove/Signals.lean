module
public import Grove.Optimal

/-! Passing a common reduction factor to all children of one vertex. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

omit [DecidableEq V] in
lemma propagate (f : Forest p S) (g : V → ℝ → ℝ)
    (ok : ∀ x ∈ S, ∀ a, 0 ≤ a → a < 1 → a ≤ g x a ∧ g x a < 1) :
    ∃ u : V → ℝ, (∀ x ∈ S, 0 ≤ u x ∧ u x < 1) ∧
      (∀ x ∈ S, p x = x ∨ p x ∉ S → u x = 0) ∧
      ∀ x ∈ S, p x ≠ x → p x ∈ S → u x = g (p x) (u (p x)) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|n
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨d,b⟩ := f
    obtain ⟨x,e,m⟩ := exists_max_image S d n
    obtain ⟨u,r,t,v⟩ := ih (S.erase x) (erase_ssubset e)
      ⟨d,fun i j k => b i (mem_erase.mp j).2 (mem_erase.mp k).2⟩
      (fun i j => ok i (mem_erase.mp j).2)
    let a := if p x ≠ x ∧ p x ∈ S then g (p x) (u (p x)) else 0
    let z := fun i => if i = x then a else u i
    have same : ∀ i, i ≠ x → z i = u i := fun i j => ite_eq_right j
    have yes : z x = a := ite_eq_left rfl
    refine ⟨z,?_,?_,?_⟩
    · intro i j
      by_cases y : i = x
      · subst i
        rw [yes]
        dsimp only [a]
        split
        · next h =>
            obtain ⟨s,w⟩ := r _ (mem_erase.mpr h)
            have l := ok _ h.2 _ s w
            exact ⟨s.trans l.1,l.2⟩
        · exact ⟨le_rfl,zero_lt_one⟩
      rw [same i y]
      exact r _ (mem_erase.mpr ⟨y,j⟩)
    · intro i j c
      by_cases y : i = x
      · subst i
        exact yes.trans (ite_eq_right fun h => c.elim h.1 fun o => o h.2)
      rw [same i y]
      exact t _ (mem_erase.mpr ⟨y,j⟩) (c.imp_right fun g h => g (mem_erase.mp h).2)
    · intro i j c k
      have l : p i ≠ x := fun y => (b i j k c).not_ge
        (by rw [y]; exact m _ j)
      rw [same _ l]
      by_cases y : i = x
      · subst i
        exact yes.trans (ite_eq_left ⟨c,k⟩)
      rw [same i y]
      exact v _ (mem_erase.mpr ⟨y,j⟩) c (mem_erase.mpr ⟨l,k⟩)

lemma pass {a s t b : ℝ} (ha : 0 ≤ a) (aa : a < 1) (_hs : 0 ≤ s) (ht : 0 ≤ t)
    (hb : 0 < b) :
    let z := if s+t ≤ b then a else a+(1-a)*((s+t-b)/(s+t))
    a ≤ z ∧ z < 1 ∧ (1-z)*(s+t) ≤ (1-a)*b ∧
      z*(s+t) ≤ a*b + max 0 (s+t-b) ∧
      (z-a)*s ≤ max 0 (s+t-b) := by
  dsimp only
  by_cases e : s+t ≤ b
  · rw [ite_eq_left e,max_eq_left (sub_nonpos.mpr e)]
    have v := mul_le_mul_of_nonneg_left e ha
    exact ⟨le_rfl,aa,mul_le_mul_of_nonneg_left e (by linarith),
      by linarith,by simp⟩
  have d : 0 < s+t := hb.trans (lt_of_not_ge e)
  rw [ite_eq_right e,max_eq_right (by linarith : 0 ≤ s+t-b)]
  set z := a+(1-a)*((s+t-b)/(s+t))
  have g : (z-a)*(s+t) = (1-a)*(s+t-b) := by
    dsimp [z]
    field_simp
    ring
  have u : 0 ≤ z-a :=
    nonneg_of_mul_nonneg_left (by rw [g]; exact mul_nonneg (by linarith) (by linarith)) d
  have j : 0 < (1-a)*b := mul_pos (by linarith) hb
  have v := mul_nonneg ha (show 0 ≤ s+t-b by linarith)
  have i : z < 1 := sub_pos.mp (pos_of_mul_pos_left (by linarith only [g,j] :
    0 < (1-z)*(s+t)) d.le)
  exact ⟨by linarith,i,by linarith,by linarith,by linarith [mul_nonneg u ht]⟩

structure Signals (p : V → V) (w : V → ℝ) (S : Finset V) (u z : V → ℝ) : Prop where
  range : ∀ x ∈ S, 0 ≤ u x ∧ u x < 1
  step : ∀ x ∈ S, u x ≤ z x ∧ z x < 1
  zero : ∀ x ∈ roots p S, u x = 0
  next : ∀ x ∈ S, ∀ y ∈ kids p S {x}, u y = z x
  cover : ∀ x ∈ S, (1-z x)*(offspring p w S x + second p w S x) ≤ (1-u x)*w x
  full : ∀ x ∈ S, z x*(offspring p w S x + second p w S x) ≤
    u x*w x + localLoss p w S x
  part : ∀ x ∈ S, (z x-u x)*offspring p w S x ≤ localLoss p w S x

lemma signals_exist (f : Forest p S) (h : Positive w S) :
    ∃ u z, Signals p w S u z := by
  let g := fun x (a : ℝ) =>
    let d := offspring p w S x + second p w S x
    if d ≤ w x then a else a+(1-a)*((d-w x)/d)
  have hy (x : V) (e : x ∈ S) (a : ℝ) (p₁ : 0 ≤ a) (p₂ : a < 1) :=
    pass p₁ p₂ (show 0 ≤ offspring p w S x from mass_nn h (kid_sub _ _ _))
      (show 0 ≤ second p w S x from mass_nn h (kid_sub _ _ _)) (h x e)
  obtain ⟨u,r,t,v⟩ := propagate f g (fun x e a b c =>
    ⟨(hy x e a b c).1,(hy x e a b c).2.1⟩)
  have k (x : V) (e : x ∈ S) := hy x e _ (r x e).1 (r x e).2
  refine ⟨u,fun x => g x (u x),⟨r,fun x e => ⟨(k x e).1,(k x e).2.1⟩,
    fun i j => t i (root_mem.mp j).1 (root_mem.mp j).2,?_,
    fun x e => (k x e).2.2.1,fun x e => (k x e).2.2.2.1,fun x e => (k x e).2.2.2.2⟩⟩
  intro x e y i
  obtain ⟨a,b,c⟩ := kid_mem.mp i
  have d := mem_singleton.mp c
  subst x
  exact v _ a b e

end Grove
