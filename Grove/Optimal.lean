module
public import Grove.Stability

/-! Marking a root together with all its children gives the converse estimate. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

lemma largest_star (h : Positive w S) (a : x ∈ roots p S) :
    min (offspring p w S x + excess p w (S \ {x}))
      (w x + excess p w ((S \ {x}) \ kids p S {x})) ≤ excess p w S := by
  have m : insert x (kids p S {x}) ⊆ S :=
    insert_subset (root_sub _ _ a) (kid_sub _ _ _)
  obtain ⟨I,i,n,f,g⟩ := answer p w m (insert_nonempty x _)
  by_cases b : x ∈ I
  · have c : kids p S {x} ⊆ insert x (kids p S {x}) \ I := by
      intro y t
      obtain ⟨_,e,d⟩ := kid_mem.mp t
      exact mem_sdiff.mpr ⟨mem_insert_of_mem t,fun z =>
        free_iff.mp f _ z e ((mem_singleton.mp d).symm ▸ b)⟩
    have v : S \ {x} ⊆ S \ I := by
      intro y t
      obtain ⟨d,e⟩ := mem_sdiff.mp t
      refine mem_sdiff.mpr ⟨d,fun g' => ?_⟩
      have j := (mem_insert.mp (i g')).resolve_left (fun z => e (mem_singleton.mpr z))
      exact (mem_sdiff.mp (c j)).2 g'
    exact (min_le_left _ _).trans
      ((add_le_add (mass_mono h c (sdiff_subset.trans m))
        (mono_game p (h.sub sdiff_subset) v)).trans g)
  · have e := mass_le h (sdiff_subset.trans m) (mem_sdiff.mpr ⟨mem_insert_self _ _,b⟩)
    have v : (S \ {x}) \ kids p S {x} ⊆ S \ I := by
      intro y t
      obtain ⟨d,z⟩ := mem_sdiff.mp t
      obtain ⟨r,j⟩ := mem_sdiff.mp d
      exact mem_sdiff.mpr ⟨r,fun g' => (mem_insert.mp (i g')).elim
        (fun o => j (mem_singleton.mpr o)) z⟩
    exact (min_le_right _ _).trans
      ((add_le_add e (mono_game p (h.sub sdiff_subset) v)).trans g)

theorem star_play (f : Forest p S) (h : Positive w S) :
    slack p w S ≤ totalLoss p w S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|n
    · simp [slack,totalLoss,roots]
    obtain ⟨x,g⟩ := f.root n
    have a := singleton_subset_iff.mpr g
    have i := smaller (a.trans (root_sub _ _)) (singleton_nonempty x)
    have e := new_roots (free_roots a) (S:=S)
    have j := Finset.ssubset_of_subset_of_ssubset
      (sdiff_subset : (S \ {x}) \ kids p S {x} ⊆ S \ {x}) i
    have b := ih _ i (f.sub i.1) (h.sub i.1)
    have d := ih _ j (f.sub j.1) (h.sub j.1)
    have y := loss_part p (h.sub i.1) (sdiff_subset : (S \ {x}) \ kids p S {x} ⊆ S \ {x})
    have l := (root_formulas w a).1
    rw [mass_single] at l
    have v := root_base w a
    have z := root_base w e
    rw [root_children_fixed a (kid_sub p S {x})] at z
    have t := largest_star h g
    unfold slack at b d ⊢
    rcases min_le_iff.mp t with m|m
    · unfold offspring at m
      linarith only [m,v,b,l,loss_nn p w S x]
    · have r : offspring p w S x + second p w S x - w x ≤ localLoss p w S x :=
        le_max_right _ _
      unfold offspring second at r
      linarith only [m,v,z,d,l,y,r]

theorem saturation (f : Forest p S) (h : Positive w S) :
    excess p w S = mass w S - mass w (roots p S) ↔ Covers p w S := by
  constructor
  · intro e x g
    have a := stability f h
    have b : mass (localLoss p w S) {x} ≤ totalLoss p w S :=
      sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr g)
        (fun _ _ _ => loss_nn _ _ _ _)
    rw [mass_single] at b
    unfold slack at a
    have r : offspring p w S x + second p w S x - w x ≤ localLoss p w S x :=
      le_max_right _ _
    linarith
  · intro g
    have a := star_play f h
    have z : totalLoss p w S = 0 := sum_eq_zero fun i t =>
      max_eq_left (sub_nonpos.mpr (g i t))
    unfold slack at a
    linarith [baseline f h]

end Grove
