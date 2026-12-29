module
public import Grove.Results

/-! Carrying a Lister strategy into a larger position, with the same weights on the copy. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

variable {U : Type*} [DecidableEq U] {q : U → U} {v : U → ℝ}
  {R : Finset U} {j : V → U}

lemma copy_lower (h : Positive w S) (g : Positive v R)
    (inc : ∀ x ∈ S, j x ∈ R)
    (inj : Function.Injective j) (price : ∀ x, v (j x) = w x)
    (pres : ∀ x ∈ S, ∀ y ∈ S, (graph p).Adj x y → (graph q).Adj (j x) (j y)) :
    excess p w S ≤ excess q v R := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · rw [zero_game]
      exact excess_nn _ g
    obtain ⟨M,m,n,a⟩ := mark p h ne
    have sub : M.image j ⊆ R := by
      intro z t
      obtain ⟨x,l,rfl⟩ := mem_image.mp t
      exact inc _ (m l)
    obtain ⟨I,i,e,f,d⟩ := answer q v sub (n.image j)
    let A := M.filter fun x => j x ∈ I
    have k : A ⊆ M := filter_subset _ _
    have b : A.Nonempty := by
      obtain ⟨z,t⟩ := e
      obtain ⟨x,l,rfl⟩ := mem_image.mp (i t)
      exact ⟨x,mem_filter.mpr ⟨l,t⟩⟩
    have r : Free (graph p) A := fun x t y u v' =>
      f (mem_filter.mp t).2 (mem_filter.mp u).2 (pres _ (m (k t)) _ (m (k u)) v')
    have ss := smaller (k.trans m) b
    have keep : ∀ x ∈ S \ A, j x ∈ R \ I := by
      intro x t
      obtain ⟨l,o⟩ := mem_sdiff.mp t
      refine mem_sdiff.mpr ⟨inc _ l, fun u => ?_⟩
      obtain ⟨y,y',e'⟩ := mem_image.mp (i u)
      rw [inj e'] at y'
      exact o (mem_filter.mpr ⟨y',u⟩)
    have cost := ih _ ss (h.sub sdiff_subset) (g.sub sdiff_subset) keep
      (fun x l y u => pres x (mem_sdiff.mp l).1 y (mem_sdiff.mp u).1)
    have rest : (M \ A).image j ⊆ M.image j \ I := by
      intro z t
      obtain ⟨x,l,rfl⟩ := mem_image.mp t
      obtain ⟨y,o⟩ := mem_sdiff.mp l
      exact mem_sdiff.mpr ⟨mem_image_of_mem j y,fun e' => o (mem_filter.mpr ⟨y,e'⟩)⟩
    have weight : mass w (M \ A) = mass v ((M \ A).image j) := by
      rw [mass,mass,sum_image inj.injOn]
      exact sum_congr rfl (fun x _ => (price x).symm)
    have t := mass_mono g rest (sdiff_subset.trans sub)
    linarith only [a A k r,weight,t,d,cost]

end Grove
