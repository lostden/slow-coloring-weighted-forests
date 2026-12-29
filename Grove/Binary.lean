module
public import Grove.Shape
public import Grove.Affine

/-! Lower bounds are obtained by marking only edges, so we can bound both possible continuations. -/
@[expose] public section
namespace Grove
open Finset

lemma branch_gain {i : List Bool} {b : Bool} {n : ℕ}
    (u : (1+3/2*n)*scale (b::i) ≤ excess above wt (box n (b::i)))
    (v : (3/2*n)*scale (b::i) ≤ excess above wt (box n (b::i) \ {(b::i,false)})) :
    (2+3/2*n)*scale (b::i) ≤ excess above wt (branch b n i) := by
  have a := underneath n i b
  have e : (graph above).Adj (i,b) (b::i,false) :=
    ⟨fun t => off_top _ _ _ _ (t.symm ▸ at_top n (b::i) false),.inr rfl⟩
  refine pair (wtpos _) (mem_insert_self _ _) (a (at_top _ _ false)) e ?_ ?_
  · have k : box n (b::i) \ {(b::i,false)} ⊆ branch b n i \ {(b::i,false)} := by
      intro z t
      exact mem_sdiff.mpr ⟨a (mem_sdiff.mp t).1,(mem_sdiff.mp t).2⟩
    have f := v.trans (mono_game _ (wtpos _) k)
    change _ ≤ scale i + _
    rw [halved] at f ⊢
    linarith
  · have k : box n (b::i) ⊆ branch b n i \ {(i,b)} := by
      intro z t
      exact mem_sdiff.mpr ⟨a t,fun r => off_top n i b b (mem_singleton.mp r ▸ t)⟩
    have f := u.trans (mono_game _ (wtpos _) k)
    change _ ≤ scale (b::i) + _
    linarith

lemma two_ways (n : ℕ) (i : List Bool) :
    (1+3/2*n)*scale i ≤ excess above wt (box n i) ∧
    ∀ b, (3/2*n)*scale i ≤ excess above wt (box n i \ {(i,b)}) := by
  have e : (graph above).Adj (i,false) (i,true) := ⟨by simp,.inr rfl⟩
  suffices k : ∀ b, (3/2*n)*scale i ≤ excess above wt (box n i \ {(i,b)}) by
    refine ⟨pair (wtpos _) (at_top _ _ false) (at_top _ _ true) e ?_ ?_,k⟩
    · change _ ≤ scale i + _
      linarith only [k true]
    · change _ ≤ scale i + _
      linarith only [k false]
  clear e
  induction n generalizing i with
  | zero =>
    intro b
    simpa using excess_nn above (wtpos (box 0 i \ {(i,b)}))
  | succ n ih =>
    intro b
    have pos (d : Bool) : (1+3/2*n)*scale (d::i) ≤ excess above wt (box n (d::i)) := by
      have g : (graph above).Adj (d::i,false) (d::i,true) := ⟨by simp,.inr rfl⟩
      refine pair (wtpos _) (at_top _ _ false) (at_top _ _ true) g ?_ ?_
      · change _ ≤ scale (d::i) + _
        linarith only [ih (d::i) true]
      · change _ ≤ scale (d::i) + _
        linarith only [ih (d::i) false]
    have u := pos b
    have v := branch_gain (pos (!b)) (ih ((!b)::i) false)
    have d : Disjoint (branch b n i) (branch (!b) n i) := by
      cases b
      · exact forks n i
      · exact (forks n i).symm
    have s : box n (b::i) ⊆ box (n+1) i \ {(i,b)} := by
      intro z t
      exact mem_sdiff.mpr ⟨inside _ _ _ (underneath _ _ _ t),
        fun r => off_top n i b b (mem_singleton.mp r ▸ t)⟩
    have l : branch (!b) n i ⊆ box (n+1) i \ {(i,b)} := by
      intro z t
      exact mem_sdiff.mpr ⟨inside _ _ _ t,fun r => disjoint_left.mp d
        (mem_insert.mpr (.inl (mem_singleton.mp r))) t⟩
    have t := serial above (wtpos _) s l (d.mono_left (underneath _ _ _))
    rw [halved] at u v
    rw [Nat.cast_succ]
    linarith only [u,v,t]

theorem binary_trees (n : ℕ) :
    Forest above (box n []) ∧ Positive wt (box n []) ∧ Subcubic above (box n []) ∧
    mass wt (box n []) = 2*n+2 ∧ mass wt (roots above (box n [])) = 1 ∧
    1+3/2*n ≤ excess above wt (box n []) := by
  refine ⟨binary_forest _,wtpos _,bin_degree _,?_,?_,?_⟩
  · simp [load_box,scale]
  · simp [bin_roots,wt,scale]
  · simpa [scale] using (two_ways n []).1

theorem uncorrected {a b : ℝ} (u : Universal a b) : 3/4 ≤ a := by
  by_contra! g
  have j : 0 < 3/2-2*a := by linarith
  obtain ⟨n,e⟩ := exists_nat_gt ((2*a-b-1)/(3/2-2*a))
  obtain ⟨f,h,_,r,s,t⟩ := binary_trees n
  have k := u Node above wt _ f h
  rw [r,s] at k
  linarith only [(div_lt_iff₀ j).mp e,k,t]

end Grove
