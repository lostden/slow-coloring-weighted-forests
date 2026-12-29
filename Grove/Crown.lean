module
public import Grove.Quiet

/-! When a set of marked roots is taken, ignore their marked children and play the rest of the mark. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

def rest (p : V → V) (S M X : Finset V) :=
  (M \ X) \ kids p S X

noncomputable def margin (p : V → V) (w : V → ℝ) (S M I : Finset V) :=
  mass w S - mass w (roots p S) - mass w (M \ I) - excess p w (S \ I)

lemma rest_sub (p : V → V) (m : M ⊆ S) (X : Finset V) :
    rest p S M X ⊆ S \ X := by
  intro y g
  obtain ⟨k,l⟩ := mem_sdiff.mp (mem_sdiff.mp g).1
  exact mem_sdiff.mpr ⟨m k,l⟩

lemma root_base (w : V → ℝ) (a : X ⊆ roots p S) :
    mass w (S \ X) - mass w (roots p (S \ X)) + mass w (kids p S X)
      = mass w S - mass w (roots p S) := by
  have n := a.trans (root_sub p S)
  rw [roots_wt w n (free_roots a)]
  linarith only [mass_sdiff w n,mass_sdiff w a]

lemma take_roots (h : Positive w S) (m : M ⊆ S) (a : X ⊆ roots p S) (b : X ⊆ M)
    (g : Handles p w (S \ X) (rest p S M X)) :
    ∃ I ⊆ M, X ⊆ I ∧ Free (graph p) I ∧
      liability p w (S \ X) + 4*mass w (nextLayer p (S \ X) (rest p S M X)) +
        16*(mass w (kids p S X) - mass w (M ∩ kids p S X)) ≤ 16*margin p w S M I := by
  obtain ⟨Y,d,f,k⟩ := g
  have t : Y ⊆ (S \ X) \ kids p S X := by
    intro y j
    exact mem_sdiff.mpr ⟨rest_sub p m X (d j),(mem_sdiff.mp (d j)).2⟩
  have l : Y ⊆ M := d.trans (sdiff_subset.trans sdiff_subset)
  refine ⟨X ∪ Y,union_subset b l,subset_union_left,root_compatible a t f,?_⟩
  have v : M \ (X ∪ Y) ⊆ (rest p S M X \ Y) ∪ (M ∩ kids p S X) := by
    intro y j
    simp only [mem_sdiff,mem_union] at j
    simp only [rest,mem_sdiff,mem_union,mem_inter]
    tauto
  have u := mass_cover h v
    (sdiff_subset.trans ((rest_sub p m X).trans sdiff_subset))
    (inter_subset_left.trans m)
  unfold Pays at k
  unfold margin
  rw [drop_union S]
  linarith only [root_base w a,u,k]

lemma start_preserved (_m : M ⊆ S) (a : X ⊆ roots p S) (b : X ⊆ M) :
    nextLayer p S M ⊆ nextLayer p (S \ X) (rest p S M X) := by
  intro y t
  obtain ⟨e,f⟩ := mem_inter.mp t
  obtain ⟨j,k,l⟩ := kid_mem.mp f
  obtain ⟨r,n⟩ := mem_sdiff.mp l
  have u : y ∉ X := fun z =>
    disjoint_left.mp (no_child_root (sdiff_subset.trans (root_sub p S))) (a z) f
  have v : p y ∉ X := fun g => n (b g)
  have z : p y ∉ rest p S M X := fun g => n (mem_sdiff.mp (mem_sdiff.mp g).1).1
  have w : y ∉ kids p S X := fun g => v (kid_mem.mp g).2.2
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨e,u⟩,w⟩,
    kid_mem.mpr ⟨mem_sdiff.mpr ⟨j,u⟩,k,mem_sdiff.mpr
      ⟨root_keep p S X (mem_sdiff.mpr ⟨r,v⟩),z⟩⟩⟩

lemma upper_layer (h : Positive w S) (m : M ⊆ S) (a : X ⊆ roots p S) (b : X ⊆ M) :
    mass w (nextLayer p S M) + mass w (M ∩ kids p S (M ∩ kids p S X)) ≤
      mass w (nextLayer p (S \ X) (rest p S M X)) := by
  let J := M ∩ kids p S X
  have j : J ⊆ kids p S X := inter_subset_right
  have v := no_child_root (p:=p) (a.trans (root_sub p S))
  have r : J ⊆ roots p (S \ X) := j.trans (new_roots (free_roots a))
  have d : Disjoint (nextLayer p S M) (M ∩ kids p S J) :=
    (children_disjoint p S (v.mono sdiff_subset j)).mono inter_subset_right inter_subset_right
  have k : M ∩ kids p S J ⊆ nextLayer p (S \ X) (rest p S M X) := by
    intro y t
    obtain ⟨e,f⟩ := mem_inter.mp t
    obtain ⟨z,n,l⟩ := kid_mem.mp f
    have u : y ∉ X := fun i =>
      disjoint_left.mp (no_child_root (inter_subset_left.trans m)) (a i) f
    have g : y ∉ kids p S X := fun i =>
      disjoint_left.mp v (a (kid_mem.mp i).2.2) (j l)
    have o : p y ∉ rest p S M X := fun i => (mem_sdiff.mp i).2 (j l)
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨e,u⟩,g⟩,kid_mem.mpr
      ⟨mem_sdiff.mpr ⟨z,u⟩,n,mem_sdiff.mpr ⟨r l,o⟩⟩⟩
  rw [← mass_union w d]
  exact mass_mono h (union_subset (start_preserved m a b) k)
    (inter_subset_right.trans ((kid_sub _ _ _).trans sdiff_subset))

end Grove
