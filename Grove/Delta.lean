module
public import Grove.Loss

/-! The effect of deleting a set on sums over the next two generations. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

lemma grandchildren_sum (p : V → V) (w : V → ℝ) (S X : Finset V) :
    mass (second p w S) X = mass w (kids p S (kids p S X)) := by
  have e : second p w S = offspring p (offspring p w S) S := by
    funext i
    unfold second
    exact (children_sum p w S (kids p S {i})).symm
  rw [e,children_sum,children_sum]

lemma cut_second (h : Positive w S) (p : V → V) (X I : Finset V) :
    mass (second p w S) X - mass (second p w (S \ I)) X ≤
      mass w (kids p S (kids p S X) ∩ I) + mass w (kids p S I) := by
  rw [grandchildren_sum,grandchildren_sum]
  have v : kids p S (kids p S X) \ I ⊆
      kids p (S \ I) (kids p (S \ I) X) ∪ kids p S I := by
    intro y g
    obtain ⟨a,b⟩ := mem_sdiff.mp g
    obtain ⟨e,n,i⟩ := kid_mem.mp a
    by_cases t : p y ∈ I
    · exact mem_union_right _ (kid_mem.mpr ⟨e,n,t⟩)
    · have j : p y ∈ kids p (S \ I) X := by
        rw [children_cut]
        exact mem_sdiff.mpr ⟨i,t⟩
      exact mem_union_left _ (kid_mem.mpr ⟨mem_sdiff.mpr ⟨e,b⟩,n,j⟩)
  have a := mass_cover h v ((kid_sub _ _ _).trans sdiff_subset) (kid_sub _ _ _)
  linarith [mass_split w (kids p S (kids p S X)) I]

lemma cut_first (p : V → V) (w : V → ℝ) (S X I : Finset V) :
    mass (offspring p w S) X - mass (offspring p w (S \ I)) X =
      mass w (kids p S X ∩ I) := by
  rw [children_sum,children_sum,children_cut]
  linarith [mass_split w (kids p S X) I]

lemma positive_cut {a b : ℝ} (h : b ≤ a) : max 0 a - max 0 b ≤ a-b := by
  rcases le_total a 0 with u|u
  · rw [max_eq_left u,max_eq_left (h.trans u)]
    linarith
  · rw [max_eq_right u]
    linarith [le_max_right (0:ℝ) b]

lemma change_terms (p : V → V) (h : Positive w S) (Tsub : T ⊆ S) (x : V) :
    localLoss p w S x - localLoss p w T x ≤
      (offspring p w S x - offspring p w T x) + (second p w S x - second p w T x) ∧
    premium p w S x - premium p w T x ≤
      2 * (offspring p w S x - offspring p w T x) + (second p w S x - second p w T x) := by
  have a : offspring p w T x ≤ offspring p w S x :=
    mass_mono h (kid_mono p (by rfl) Tsub) (kid_sub _ _ _)
  have b : second p w T x ≤ second p w S x :=
    mass_mono h (kid_mono p (kid_mono p (by rfl) Tsub) Tsub) (kid_sub _ _ _)
  have d := positive_cut (sub_le_sub (add_le_add a b) (le_refl (w x)))
  have e := positive_cut (sub_le_sub a (le_refl (w x)))
  unfold premium localLoss
  constructor <;> linarith only [d,e]

lemma change_losses (p : V → V) (h : Positive w S) (i : I ⊆ S) :
    mass (localLoss p w S) S - mass (localLoss p w (S \ I)) S ≤
      2*mass w I + mass w (kids p S I) := by
  have d := mass_of_le (S:=S) (fun x _ => (change_terms p h
    (sdiff_subset : S \ I ⊆ S) x).1)
  simp only [mass,sum_sub_distrib,sum_add_distrib] at d
  have e := cut_first p w S S I
  have a := cut_second h p S I
  have b := mass_mono h (inter_subset_right : kids p S S ∩ I ⊆ I) i
  have c := mass_mono h (inter_subset_right : kids p S (kids p S S) ∩ I ⊆ I) i
  unfold mass at *
  linarith only [d,e,a,b,c]

lemma change_fees (p : V → V) (h : Positive w S) (i : I ⊆ S) :
    mass (premium p w S) (roots p S) - mass (premium p w (S \ I)) (roots p S) ≤
      2*mass w I + mass w (kids p S I) := by
  let R := roots p S
  have d := mass_of_le (S:=R) (fun x _ => (change_terms p h
    (sdiff_subset : S \ I ⊆ S) x).2)
  simp only [mass,sum_sub_distrib,sum_add_distrib,← mul_sum] at d
  have e := cut_first p w S R I
  have a := cut_second h p R I
  let A := kids p S R ∩ I
  let B := kids p S (kids p S R) ∩ I
  have z : Disjoint A B :=
    (children_disjoint p S (no_child_root (root_sub p S))).mono inter_subset_left inter_subset_left
  have b : A ∪ B ⊆ I := union_subset inter_subset_right inter_subset_right
  have c := mass_mono h b i
  rw [mass_union w z] at c
  have u := mass_nn h ((inter_subset_right : B ⊆ I).trans i)
  change mass _ R - mass _ R ≤ _
  change _ = mass w A at e
  change _ ≤ mass w B + _ at a
  unfold mass at *
  linarith only [d,e,a,c,u]

end Grove
