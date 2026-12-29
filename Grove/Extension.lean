module
public import Grove.Embedding

/-! Place a new root over all old roots and estimate the change in excess. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

lemma grow {r : ℝ} (f : Forest p S) (h : Positive w S) (a : 0 < r) :
    ∃ (q : Option V → Option V) (v : Option V → ℝ) (T : Finset (Option V)),
      Forest q T ∧ Positive v T ∧ mass v T = mass w S + r ∧
      mass v (roots q T) = r ∧ mass v (kids q T (roots q T)) = mass w (roots p S) ∧
      excess p w S ≤ excess q v T := by
  let q : Option V → Option V := fun x => Option.elim x none
    (fun z => if p z = z ∨ p z ∉ S then none else some (p z))
  let v : Option V → ℝ := fun x => Option.elim x r w
  let T := insert (none : Option V) (S.image some)
  have t (x : V) : some x ∈ T ↔ x ∈ S := by simp [T]
  have ne (x : V) : q (some x) ≠ some x := by
    change (if _ then _ else _) ≠ _
    split
    · simp
    · rename_i e; exact fun l => e (.inl (Option.some.inj l))
  have rel (x : V) : q (some x) ∈ T := by
    change (if _ then _ else _) ∈ _
    split
    · exact mem_insert_self _ _
    · rename_i e; exact (t _).mpr (not_not.mp (not_or.mp e).2)
  have n : (none : Option V) ∈ T := mem_insert_self _ _
  have bf : Forest q T := by
    obtain ⟨d,g⟩ := f
    refine ⟨fun x => Option.elim x 0 (fun y => d y + 1),?_⟩
    rintro (_|x) i _ e
    · exact (e rfl).elim
    change Option.elim (if _ then _ else _) _ _ < d x + 1
    split
    · exact Nat.zero_lt_succ _
    · rename_i c
      exact Nat.succ_lt_succ (g _ ((t _).mp i)
        (not_not.mp (not_or.mp c).2) (not_or.mp c).1)
  have bp : Positive v T := by
    rintro (_|x) i
    · exact a
    · exact h _ ((t _).mp i)
  have br : roots q T = {none} := by
    ext z
    cases z with
    | none => exact iff_of_true (root_mem.mpr ⟨n,.inl rfl⟩) (mem_singleton_self _)
    | some x => simp [ne x,rel x]
  have bc : kids q T {none} = (roots p S).image some := by
    ext z
    cases z with
    | none => simp [q]
    | some x =>
      rw [kid_mem,t x,mem_singleton]
      rw [and_iff_right (ne x)]
      change (x ∈ S ∧ (if _ then _ else _) = none) ↔ _
      by_cases u : p x = x ∨ p x ∉ S
      · simp [u]
      · simp [u]
  have wt' (X : Finset V) : mass v (X.image some) = mass w X := by
    rw [mass,sum_image]
    · rfl
    · exact (show Function.Injective (@some V) from fun _ _ => Option.some.inj).injOn
  refine ⟨q,v,T,bf,bp,?_,?_,?_,?_⟩
  · dsimp [T]
    rw [mass_insert _ (by simp),wt',add_comm]
    rfl
  · rw [br,mass_single]; rfl
  · rw [br,bc,wt']
  refine copy_lower (j:=some) h bp (fun x i => (t x).mpr i)
    (fun _ _ => Option.some.inj) (fun _ => rfl) ?_
  rintro x i y j ⟨e,d⟩
  refine ⟨fun a' => e (Option.some.inj a'),?_⟩
  rcases d with b|b
  · left
    have k : ¬(p x = x ∨ p x ∉ S) := by rw [b]; simp [j,Ne.symm e]
    change (if _ then _ else _) = _
    rw [ite_eq_right k,b]
  · right
    have k : ¬(p y = y ∨ p y ∉ S) := by rw [b]; simp [i,e]
    change (if _ then _ else _) = _
    rw [ite_eq_right k,b]


theorem factor_implies_bound {c : ℝ} (hc : 0 < c)
    (univ : ∀ (V : Type) [DecidableEq V] (p : V → V) (w : V → ℝ) (S : Finset V),
      Forest p S → Positive w S → totalLoss p w S ≤ c*slack p w S) :
    Universal ((c-1)/c) 0 := by
  intro V _ p w S f h
  rw [zero_mul,sub_zero,div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  by_contra! t
  obtain ⟨r,a,b⟩ : ∃ r : ℝ, 0 < r ∧ (1+c)*r < excess p w S*c - (c-1)*mass w S := by
    let d := excess p w S*c - (c-1)*mass w S
    have k : 0 < d := sub_pos.mpr t
    have e : 0 < 1+c := by linarith
    refine ⟨(d/2)/(1+c),div_pos (half_pos k) e,?_⟩
    rw [mul_div_cancel₀ _ e.ne']
    exact half_lt_self k
  obtain ⟨q,v,T,g,l,y,j,_,z⟩ := grow f h a
  obtain ⟨p',w',U,f',h',m,n,s,t'⟩ := grow g l a
  have r' := first_two p' w' U
  have k := univ _ p' w' _ f' h'
  unfold slack at k
  rw [m,y,n] at k
  rw [m,y,n,s,j] at r'
  linarith only [b,r',k,mul_le_mul_of_nonneg_left (z.trans t') hc.le]

end Grove
