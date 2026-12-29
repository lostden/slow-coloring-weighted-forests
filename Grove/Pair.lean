module
public import Grove.Optimal

/-! Lister can play on disjoint boards in turn. A single marked edge gives two possible continuations. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

lemma excess_nn (p : V → V) (h : Positive w S) : 0 ≤ excess p w S := by
  simpa only [zero_game] using mono_game p h (empty_subset _)

lemma serial (p : V → V) (h : Positive w S) (a : A ⊆ S) (b : B ⊆ S)
    (d : Disjoint A B) : excess p w A + excess p w B ≤ excess p w S := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    rcases A.eq_empty_or_nonempty with rfl|n
    · simpa using mono_game p h b
    obtain ⟨M,m,t,g⟩ := mark p (h.sub a) n
    obtain ⟨I,i,e,f,r⟩ := answer p w (m.trans a) t
    have v : A \ I ⊆ S \ I :=
      fun _ j => mem_sdiff.mpr ⟨a (mem_sdiff.mp j).1,(mem_sdiff.mp j).2⟩
    have u : B ⊆ S \ I :=
      fun _ j => mem_sdiff.mpr ⟨b j,disjoint_left.mp (d.mono_left (i.trans m)).symm j⟩
    have k := ih _ (smaller (i.trans (m.trans a)) e) (h.sub sdiff_subset)
      v u (d.mono_left sdiff_subset)
    linarith only [k,g _ i f,r]

lemma pair {z : ℝ} (h : Positive w S) (a : x ∈ S) (b : y ∈ S) (e : (graph p).Adj x y)
    (g : z ≤ w x + excess p w (S \ {y}))
    (j : z ≤ w y + excess p w (S \ {x})) : z ≤ excess p w S := by
  have v : ({x,y} : Finset V) ⊆ S := insert_subset a (singleton_subset_iff.mpr b)
  obtain ⟨I,i,_,f,t⟩ := answer p w v (insert_nonempty _ _)
  by_cases c : x ∈ I
  · have o : y ∉ I := fun d => f c d e
    have l := mass_le h (sdiff_subset.trans v)
      (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_singleton_self y),o⟩)
    have k : S \ {x} ⊆ S \ I := by
      intro m u
      obtain ⟨p₁,p₂⟩ := mem_sdiff.mp u
      have d : m ≠ x := fun r => p₂ (mem_singleton.mpr r)
      exact mem_sdiff.mpr ⟨p₁,fun s => o ((mem_singleton.mp
        ((mem_insert.mp (i s)).resolve_left d)) ▸ s)⟩
    have r := mono_game p (h.sub sdiff_subset) k
    linarith only [l,j,r,t]
  · have l := mass_le h (sdiff_subset.trans v) (mem_sdiff.mpr ⟨mem_insert_self x _,c⟩)
    have k : S \ {y} ⊆ S \ I := by
      intro m u
      obtain ⟨p₁,p₂⟩ := mem_sdiff.mp u
      exact mem_sdiff.mpr ⟨p₁,fun s => (mem_insert.mp (i s)).elim
        (fun r => c (r ▸ s)) p₂⟩
    have r := mono_game p (h.sub sdiff_subset) k
    linarith only [l,g,r,t]

end Grove
