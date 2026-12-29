module
public import Grove.Crown

/-! A second reply leaves a marked root in play and takes all its marked children. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

lemma child_roots (a : X ⊆ roots p S) (M : Finset V) :
    M ∩ kids p S X ⊆ roots p (S \ X) :=
  inter_subset_right.trans (new_roots (free_roots a))

lemma child_available (a : X ⊆ roots p S) (M : Finset V) :
    M ∩ kids p S X ⊆ M \ X := by
  intro y e
  exact mem_sdiff.mpr ⟨(mem_inter.mp e).1,
    (mem_sdiff.mp (child_sub a (mem_inter.mp e).2)).2⟩

lemma layer_remains (a : X ⊆ roots p S) (b : X ⊆ M) :
    nextLayer p S M ⊆ nextLayer p (S \ X) (M \ X) := by
  intro i g
  obtain ⟨y,z⟩ := mem_inter.mp g
  obtain ⟨d,n,l⟩ := kid_mem.mp z
  obtain ⟨r,t⟩ := mem_sdiff.mp l
  have o : i ∉ X := fun h =>
    disjoint_left.mp (no_child_root (sdiff_subset.trans (root_sub p S))) (a h) z
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨y,o⟩,kid_mem.mpr ⟨mem_sdiff.mpr ⟨d,o⟩,n,
    mem_sdiff.mpr ⟨root_keep _ _ _ (mem_sdiff.mpr ⟨r,fun k => t (b k)⟩),
      fun k => t (mem_sdiff.mp k).1⟩⟩⟩

lemma root_children_fixed (a : X ⊆ roots p S) (g : Y ⊆ S) :
    kids p (S \ X) Y = kids p S Y := by
  rw [children_cut,sdiff_eq_self_of_disjoint]
  exact ((no_child_root g).mono_left a).symm

lemma keep_margin (h : Positive w S) (a : X ⊆ roots p S) (b : X ⊆ M)
    (i : I ⊆ M \ X) (j : M ∩ kids p S X ⊆ I) :
    margin p w (S \ X) (M \ X) I + mass w (M ∩ kids p S X) - mass w X ≤
      margin p w S M I := by
  have u : X ⊆ roots p (S \ I) := fun y g => root_keep p S I
    (mem_sdiff.mpr ⟨a g,fun t => (mem_sdiff.mp (i t)).2 g⟩)
  have d : X ⊆ M \ I := fun y g =>
    mem_sdiff.mpr ⟨b g,fun t => (mem_sdiff.mp (i t)).2 g⟩
  have e := peel (h.sub sdiff_subset) u
  have c : M ∩ kids p S X ⊆ kids p S X := inter_subset_right
  have l : kids p (S \ I) X ⊆ kids p S X \ (M ∩ kids p S X) := by
    rw [children_cut]
    exact fun y g => mem_sdiff.mpr ⟨(mem_sdiff.mp g).1,fun r => (mem_sdiff.mp g).2 (j r)⟩
  have v := mass_mono h l (sdiff_subset.trans (kid_sub _ _ _))
  have k := mass_sdiff w d
  rw [drop_comm S I X] at e
  rw [drop_comm M I X] at k
  unfold margin
  linarith only [e,k,v,root_base w a,mass_sdiff w c]

lemma keep_roots (h : Positive w S) (m : M ⊆ S) (a : X ⊆ roots p S) (b : X ⊆ M)
    (ih : ∀ T ⊂ S, ∀ N ⊆ T, Handles p w T N) (t : X.Nonempty) :
    ∃ I ⊆ M, Free (graph p) I ∧
      liability p w ((S \ X) \ (M ∩ kids p S X)) + 4*mass w (nextLayer p S M) +
        16*(mass w (M ∩ kids p S X) + mass w (kids p S (M ∩ kids p S X)) -
          mass w X - mass w (M ∩ kids p S (M ∩ kids p S X))) ≤ 16*margin p w S M I := by
  let J := M ∩ kids p S X
  have j := child_roots a M
  have c := child_available a M
  have l : M \ X ⊆ S \ X := fun _ g =>
    mem_sdiff.mpr ⟨m (mem_sdiff.mp g).1,(mem_sdiff.mp g).2⟩
  have e := smaller (b.trans m) t
  have q := ih _ (Finset.ssubset_of_subset_of_ssubset sdiff_subset e) _
    (rest_sub p l J)
  obtain ⟨I,i,u,f,v⟩ := take_roots (h.sub sdiff_subset) l j c q
  have d := (layer_remains a b).trans (start_preserved l j c)
  have r := mass_mono h d (inter_subset_left.trans
    ((rest_sub p l J).trans (sdiff_subset.trans sdiff_subset)))
  have s := keep_margin h a b i u
  have y : J ⊆ S := inter_subset_left.trans m
  have w' : (M \ X) ∩ kids p (S \ X) J = M ∩ kids p S J := by
    rw [root_children_fixed a y]
    ext z
    have g : z ∈ kids p S J → z ∉ X :=
      fun k x => disjoint_left.mp (no_child_root y) (a x) k
    simp only [mem_inter,mem_sdiff]
    tauto
  change _ + _ + 16*(mass w (kids p (S \ X) J)-mass w ((M \ X) ∩ kids p (S \ X) J)) ≤ _ at v
  rw [w',root_children_fixed a y] at v
  refine ⟨I,i.trans sdiff_subset,f,?_⟩
  dsimp only [J] at v
  linarith only [r,v,s]

end Grove
