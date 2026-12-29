module
public import Grove.Gold

/-! The sharp bound with one half of the root weight deducted from the denominator. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

theorem corrected (q : ℝ) (c : Ratio q) (f : Forest p S) (h : Positive w S) :
    excess p w S ≤ q*(2*mass w S - mass w (roots p S)) := by
  suffices Saved p w q S by unfold Saved at this; linarith
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|n
    · simp [Saved,roots]
    obtain ⟨M,m,b,k⟩ := mark p h n
    obtain ⟨A,B,s⟩ := partition (f.sub m)
    have r : ∀ T ⊂ S, Saved p w q T := fun _ i => ih _ i (f.sub i.1) (h.sub i.1)
    rcases B.eq_empty_or_nonempty with e|u
    · have am : M = A := by simp [s.cover,e]
      have g := k M (by rfl) (am.symm ▸ s.left)
      simp only [show M \ M = ∅ by ext; simp, mass_empty] at g
      have t := r _ (smaller m b)
      unfold Saved at t ⊢
      have a := mass_sdiff w m
      have j := mass_mono h (root_keep p S M) ((root_sub _ _).trans sdiff_subset)
      have l := mass_mono h (inter_subset_right : roots p S ∩ M ⊆ M) m
      have o : mass w (roots p S) ≤ mass w (roots p (S \ M)) + 2*mass w M := by
        linarith [mass_split w (roots p S) M,mass_pos h m b]
      linarith only [g,t,congrArg (fun z => q*z) a,mul_le_mul_of_nonneg_left o c.pos.le]
    · exact s.saved c h m ((f.sub m).root b |>.mono s.base) u k r

theorem baseline (f : Forest p S) (h : Positive w S) :
    excess p w S ≤ mass w S - mass w (roots p S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|n
    · simp [roots]
    have e := h.sub (sdiff_subset : S \ roots p S ⊆ S)
    have a := ih _ (smaller (root_sub _ _) (f.root n)) (f.sub sdiff_subset) e
    have b := peel h (Subset.refl (roots p S))
    have d := mass_mono e (new_roots (free_roots (Subset.refl (roots p S)))) (root_sub p _)
    linarith [mass_sdiff w (root_sub p S)]

end Grove
