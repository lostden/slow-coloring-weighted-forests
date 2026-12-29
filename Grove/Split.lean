module
public import Grove.Peel

/-! Two independent replies. Every vertex whose parent is absent from the mark belongs to the first. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

structure Split (p : V → V) (M A B : Finset V) : Prop where
  cover : M = A ∪ B
  apart : Disjoint A B
  left : Free (graph p) A
  right : Free (graph p) B
  up : B ⊆ kids p M A

lemma partition (h : Forest p M) : ∃ A B, Split p M A B := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,∅,by exact ⟨by simp,by simp,free_empty _,free_empty _,empty_subset _⟩⟩
    obtain ⟨d,r⟩ := h
    obtain ⟨x,e,t⟩ := exists_max_image M d ne
    have k : ∀ y ∈ M, p y ≠ y → p y ≠ x := by
      intro y g n u
      have a := r y g (u.symm ▸ e) n
      rw [u] at a
      exact a.not_ge (t _ g)
    obtain ⟨A,B,q⟩ := ih _ (erase_ssubset e) ⟨d,fun i a b =>
      r i (mem_erase.mp a).2 (mem_erase.mp b).2⟩
    have l : A ⊆ M.erase x := q.cover.symm ▸ subset_union_left
    have b : B ⊆ M.erase x := q.cover.symm ▸ subset_union_right
    have u : M = insert x (A ∪ B) := by rw [← q.cover,insert_erase e]
    have i : B ⊆ kids p M A := q.up.trans (kid_mono p (by rfl) (erase_subset _ _))
    have f : ∀ I ⊆ M.erase x, Free (graph p) I → p x ∉ I → Free (graph p) (insert x I) := by
      intro I s a v
      apply free_iff.mpr
      intro y g n j
      rcases mem_insert.mp g with rfl|g
      · exact v ((mem_insert.mp j).resolve_left n)
      · have m := k y (mem_erase.mp (s g)).2 n
        exact free_iff.mp a y g n ((mem_insert.mp j).resolve_left m)
    by_cases a : p x ∈ A
    · refine ⟨A,insert x B,?_,?_,q.left,f _ b q.right (disjoint_left.mp q.apart a),?_⟩
      · rw [union_insert,u]
      · exact disjoint_insert_right.mpr ⟨fun c => (mem_erase.mp (l c)).1 rfl,q.apart⟩
      · exact insert_subset (kid_mem.mpr ⟨e,(mem_erase.mp (l a)).1,a⟩) i
    · refine ⟨insert x A,B,?_,?_,f _ l q.left a,q.right,?_⟩
      · rw [insert_union,u]
      · exact disjoint_insert_left.mpr ⟨fun c => (mem_erase.mp (b c)).1 rfl,q.apart⟩
      · exact i.trans (kid_mono p (subset_insert _ _) (by rfl))

lemma Split.first (s : Split p M A B) : A ⊆ M := s.cover.symm ▸ subset_union_left
lemma Split.second (s : Split p M A B) : B ⊆ M := s.cover.symm ▸ subset_union_right

lemma Split.base (s : Split p M A B) : roots p M ⊆ A := by
  intro y e
  rcases mem_union.mp (s.cover ▸ root_sub _ _ e) with g|g
  · exact g
  · exact (disjoint_left.mp (no_child_root s.first) e (s.up g)).elim

lemma Split.top (s : Split p M A B) (m : M ⊆ S) :
    M ∩ roots p S ⊆ A := by
  intro y e
  obtain ⟨i,t⟩ := mem_inter.mp e
  exact s.base (root_mem.mpr ⟨i,(root_mem.mp t).2.imp_right fun n g => n (m g)⟩)

lemma Split.leftover (s : Split p M A B) : M \ A = B := by
  rw [s.cover,union_sdiff_left,sdiff_eq_self_of_disjoint s.apart.symm]

lemma Split.other (s : Split p M A B) : M \ B = A := by
  rw [s.cover,union_sdiff_right,sdiff_eq_self_of_disjoint s.apart]

lemma free_cut (f : Free (graph p) I) : Disjoint (kids p S I) I :=
  disjoint_left.mpr fun y e g => free_iff.mp f y g (kid_mem.mp e).2.1 (kid_mem.mp e).2.2

lemma new_roots (f : Free (graph p) I) : kids p S I ⊆ roots p (S \ I) := by
  have a := promoted p S I
  rwa [sdiff_eq_self_of_disjoint (free_cut f)] at a

lemma roots_wt (w : V → ℝ) (i : I ⊆ S) (f : Free (graph p) I) :
    mass w (roots p (S \ I)) = mass w (roots p S \ I) + mass w (kids p S I) := by
  rw [root_drop,sdiff_eq_self_of_disjoint (free_cut f),mass_union]
  exact (no_child_root i).mono_left sdiff_subset

end Grove
