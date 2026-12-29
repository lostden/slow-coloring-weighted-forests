module
public import Grove.Mass

/-! Restoring a set of roots costs at most the total weight of their children. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

omit [DecidableEq V] in
lemma free_iff : Free (graph p) I ↔ ∀ y ∈ I, p y ≠ y → p y ∉ I := by
  constructor
  · exact fun f y i n j => f i j ⟨Ne.symm n,Or.inl rfl⟩
  · intro a y i z j g
    obtain ⟨n,u|u⟩ := g
    · subst z
      exact a y i (Ne.symm n) j
    · subst y
      exact a z j n i

lemma free_roots (a : X ⊆ roots p S) : Free (graph p) X := by
  refine free_iff.mpr fun y h n t => ?_
  exact ((root_mem.mp (a h)).2.resolve_left n) ((root_sub p S) (a t))

lemma root_compatible (a : X ⊆ roots p S) (b : I ⊆ (S \ X) \ kids p S X)
    (f : Free (graph p) I) : Free (graph p) (X ∪ I) := by
  have c := a.trans (root_sub p S)
  refine free_iff.mpr fun y h n t => ?_
  rcases mem_union.mp h with g|g
  · have j := (union_subset c (b.trans (sdiff_subset.trans sdiff_subset))) t
    exact ((root_mem.mp (a g)).2.resolve_left n) j
  · obtain ⟨i,j⟩ := mem_sdiff.mp (b g)
    rcases mem_union.mp t with u|u
    · exact j (kid_mem.mpr ⟨(mem_sdiff.mp i).1,n,u⟩)
    · exact free_iff.mp f y g n u

lemma child_free (a : X ⊆ roots p S) : Free (graph p) (kids p S X) := by
  refine free_iff.mpr fun y g _ j => ?_
  exact (mem_sdiff.mp (child_sub a j)).2 (kid_mem.mp g).2.2

lemma peel (h : Positive w S) (a : X ⊆ roots p S) :
    excess p w S ≤ excess p w (S \ X) + mass w (kids p S X) := by
  induction S using Finset.strongInductionOn generalizing X with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|n
    · have z := subset_empty.mp (a.trans (root_sub p ∅))
      subst X
      simp [kids]
    obtain ⟨M,m,b,k⟩ := mark p h n
    let U := M ∩ X
    have u : U ⊆ X := inter_subset_right
    have v : U ⊆ M := inter_subset_left
    let L := kids p S U
    let J := (M \ X) \ L
    have j : J ⊆ S \ X := fun y g =>
      let e := mem_sdiff.mp (mem_sdiff.mp g).1
      mem_sdiff.mpr ⟨m e.1,e.2⟩
    obtain ⟨I,i,f,budget⟩ := choose_reply p w j
    have im : I ⊆ M := i.trans (sdiff_subset.trans sdiff_subset)
    have g : I ⊆ (S \ U) \ L := by
      intro x t
      obtain ⟨e,o⟩ := mem_sdiff.mp (i t)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m (mem_sdiff.mp e).1,
        fun r => (mem_sdiff.mp e).2 (u r)⟩,o⟩
    let R := U ∪ I
    have r : R ⊆ M := union_subset v im
    have nz : R.Nonempty := by
      by_cases e : U.Nonempty
      · exact e.mono subset_union_left
      have z := not_nonempty_iff_eq_empty.mp e
      have l : L = ∅ := by simp [L,z,kids]
      have j' : J = M := by
        ext y
        simp only [J,l,sdiff_empty,mem_sdiff]
        exact and_iff_left_of_imp fun ym yx => e ⟨y,mem_inter.mpr ⟨ym,yx⟩⟩
      by_contra t
      have iz : I = ∅ := eq_empty_of_forall_notMem fun y h' => t ⟨y,mem_union_right _ h'⟩
      rw [j',iz,sdiff_empty,sdiff_empty] at budget
      linarith [mass_pos h m b]
    have low := k R r (root_compatible (u.trans a) g f)
    have sub : X \ R ⊆ roots p (S \ R) :=
      fun y t => root_keep _ _ _ (mem_sdiff.mpr ⟨a (mem_sdiff.mp t).1,(mem_sdiff.mp t).2⟩)
    have upper := ih _ (smaller (r.trans m) nz) (h.sub sdiff_subset) sub
    have id : (S \ R) \ (X \ R) = (S \ X) \ I := by
      ext y
      have t : y ∈ U → y ∈ X := @u y
      simp only [R,mem_sdiff,mem_union]
      tauto
    rw [id] at upper
    have cover : M \ R ⊆ (J \ I) ∪ L := by
      intro y t
      simp only [R,mem_sdiff,mem_union,U,mem_inter] at t
      simp only [J,mem_union,mem_sdiff]
      tauto
    have pay := mass_cover h cover ((sdiff_subset.trans (j.trans sdiff_subset))) (kid_sub _ _ _)
    have dis : Disjoint L (kids p (S \ R) (X \ R)) := by
      rw [disjoint_left]
      exact fun _ h₁ h₂ => (mem_sdiff.mp (kid_mem.mp h₂).2.2).2
        (mem_union_left _ (kid_mem.mp h₁).2.2)
    have ss : L ∪ kids p (S \ R) (X \ R) ⊆ kids p S X :=
      union_subset (kid_mono p u (by rfl)) (kid_mono p sdiff_subset sdiff_subset)
    have bound := mass_mono h ss (kid_sub _ _ _)
    rw [mass_union w dis] at bound
    linarith

end Grove
