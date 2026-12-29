module
public import Grove.Trade

/-! A uniform upper bound on the sum of local violations in terms of the global shortfall. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

lemma marked_root (h : Positive w S) (m : M ⊆ S)
    (ih : ∀ T ⊂ S, ∀ N ⊆ T, Handles p w T N) (r : x ∈ roots p S) (g : x ∈ M) :
    Handles p w S M := by
  have a := singleton_subset_iff.mpr r
  have b := singleton_subset_iff.mpr g
  have nn := singleton_nonempty x
  rcases balance h m a with u|u
  · have y := ih _ (smaller (b.trans m) nn) _ (rest_sub p m {x})
    obtain ⟨I,i,_,f,v⟩ := take_roots h m a b y
    refine ⟨I,i,f,?_⟩
    unfold Pays
    unfold margin at v
    linarith only [upper_layer h m a b,u,v]
  · obtain ⟨I,i,f,v⟩ := keep_roots h m a b ih nn
    refine ⟨I,i,f,?_⟩
    unfold Pays
    unfold margin at v
    linarith only [u,v]

lemma stable_all (f : Forest p S) (h : Positive w S) :
    Stable p w S ∧ ∀ M ⊆ S, Handles p w S M := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have smaller' := fun T (i : T ⊂ S) => ih T i (f.sub i.1) (h.sub i.1)
    have play : ∀ M ⊆ S, M.Nonempty → Handles p w S M := by
      intro M m n
      by_cases e : Disjoint (roots p S) M
      · exact quiet h f m n e (fun t i => (smaller' t i).1)
      obtain ⟨x,r,g⟩ := not_disjoint_iff.mp e
      exact marked_root h m (fun t i => (smaller' t i).2) r g
    have finish : Stable p w S := by
      rcases S.eq_empty_or_nonempty with rfl|n
      · simp [Stable,liability,totalLoss,slack,roots]
      obtain ⟨M,m,t,k⟩ := mark p h n
      obtain ⟨I,i,g,d⟩ := play _ m t
      have a := k I i g
      have l := mass_nn h (show nextLayer p S M ⊆ S from inter_subset_left.trans m)
      unfold Pays at d
      unfold Stable slack
      linarith only [d,a,l]
    refine ⟨finish,fun M m => ?_⟩
    rcases M.eq_empty_or_nonempty with rfl|n
    · refine ⟨∅,by rfl,free_empty p,?_⟩
      unfold Stable slack at finish
      simpa [Pays,nextLayer] using finish
    exact play _ m n

theorem stability (f : Forest p S) (h : Positive w S) :
    totalLoss p w S ≤ 16 * slack p w S := by
  have a := (stable_all f h).1
  unfold Stable liability at a
  linarith only [a,sum_nn (due_nn p w S) (roots p S)]

end Grove
