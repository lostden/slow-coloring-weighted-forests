module
public import Grove.Game

/-! Finite sums and basic set operations used to add and remove roots. -/
@[expose] public section
namespace Grove
open Finset

variable {V : Type*} [DecidableEq V] {p : V → V} {w : V → ℝ}
  {S T M I A B X Y : Finset V} {x y z : V}

omit [DecidableEq V] in
@[simp] lemma mass_empty (w : V → ℝ) : mass w ∅ = 0 := by simp [mass]

omit [DecidableEq V] in
@[simp] lemma mass_single (w : V → ℝ) (x : V) : mass w {x} = w x := by simp [mass]

lemma mass_union (w : V → ℝ) (h : Disjoint A B) :
    mass w (A ∪ B) = mass w A + mass w B := sum_union h

omit [DecidableEq V] in
lemma mass_mono (h : Positive w S) (a : A ⊆ B) (b : B ⊆ S) : mass w A ≤ mass w B :=
  sum_le_sum_of_subset_of_nonneg a fun i m _ => (h i (b m)).le

lemma mass_cover (h : Positive w S) (a : A ⊆ X ∪ Y) (b : X ⊆ S) (c : Y ⊆ S) :
    mass w A ≤ mass w X + mass w Y := by
  have k : mass w (X ∪ Y) + mass w (X ∩ Y) = mass w X + mass w Y :=
    sum_union_inter
  have z := mass_nn h ((inter_subset_left : X ∩ Y ⊆ X).trans b)
  have t := mass_mono h a (union_subset b c)
  linarith

lemma mass_split (w : V → ℝ) (A B : Finset V) :
    mass w (A \ B) + mass w (A ∩ B) = mass w A := by
  rw [← mass_union]
  · congr 1
    ext i
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  · simp only [disjoint_left,mem_sdiff,mem_inter]
    tauto

lemma mass_take (w : V → ℝ) (a : A ⊆ S) (b : B ⊆ S \ A) :
    mass w ((S \ A) \ B) + mass w A + mass w B = mass w S := by
  linarith [mass_sdiff w a,mass_sdiff w b]

lemma mass_sub (w : V → ℝ) (s : A ⊆ S) : mass w (S \ A) = mass w S - mass w A :=
  eq_sub_of_add_eq (mass_sdiff w s)

lemma drop_union (S A B : Finset V) : S \ (A ∪ B) = (S \ A) \ B := by
  ext x
  simp only [mem_sdiff,mem_union]
  tauto

lemma drop_comm (S A B : Finset V) : (S \ A) \ B = (S \ B) \ A := by
  ext x
  simp only [mem_sdiff]
  tauto

lemma drop_restore (S I X : Finset V) :
    (S \ I) \ (X \ I) = (S \ X) \ I := by
  ext x
  simp only [mem_sdiff]
  tauto

lemma no_child_root (a : X ⊆ S) : Disjoint (roots p S) (kids p S X) := by
  rw [disjoint_left]
  intro y r t
  have b := kid_mem.mp t
  exact ((root_mem.mp r).2.resolve_left b.2.1) (a b.2.2)

lemma child_sub (a : X ⊆ roots p S) : kids p S X ⊆ S \ X := by
  intro y t
  exact mem_sdiff.mpr ⟨(kid_mem.mp t).1,fun r =>
    disjoint_left.mp (no_child_root (a.trans (root_sub _ _))) (a r) t⟩

lemma kid_mono (p : V → V) (a : X ⊆ Y) (b : S ⊆ T) : kids p S X ⊆ kids p T Y := by
  intro y h
  obtain ⟨e,f,i⟩ := kid_mem.mp h
  exact kid_mem.mpr ⟨b e,f,a i⟩

lemma children_disjoint (p : V → V) (S : Finset V) (a : Disjoint X Y) :
    Disjoint (kids p S X) (kids p S Y) :=
  disjoint_left.mpr fun _ h k =>
    disjoint_left.mp a (kid_mem.mp h).2.2 (kid_mem.mp k).2.2

lemma children_union (p : V → V) (S X Y : Finset V) :
    kids p S (X ∪ Y) = kids p S X ∪ kids p S Y := by
  ext x
  simp only [kid_mem,mem_union]
  tauto

lemma children_cut (p : V → V) (S X I : Finset V) :
    kids p (S \ I) X = kids p S X \ I := by
  ext x
  simp only [kid_mem,mem_sdiff]
  tauto

lemma root_keep (p : V → V) (S I : Finset V) : roots p S \ I ⊆ roots p (S \ I) := by
  intro y h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨e,f⟩ := root_mem.mp a
  exact root_mem.mpr ⟨mem_sdiff.mpr ⟨e,b⟩,f.imp_right fun n z => n (mem_sdiff.mp z).1⟩

lemma promoted (p : V → V) (S I : Finset V) : kids p S I \ I ⊆ roots p (S \ I) := by
  intro y h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨e,_,f⟩ := kid_mem.mp a
  exact root_mem.mpr ⟨mem_sdiff.mpr ⟨e,b⟩,.inr fun n => (mem_sdiff.mp n).2 f⟩

lemma root_drop (p : V → V) (S I : Finset V) :
    roots p (S \ I) = (roots p S \ I) ∪ (kids p S I \ I) := by
  apply Subset.antisymm _ (union_subset (root_keep p S I) (promoted p S I))
  intro y h
  obtain ⟨a,b⟩ := root_mem.mp h
  obtain ⟨e,f⟩ := mem_sdiff.mp a
  by_cases c : p y = y ∨ p y ∉ S
  · exact mem_union_left _ (mem_sdiff.mpr ⟨root_mem.mpr ⟨e,c⟩,f⟩)
  have d := not_or.mp c
  have t := Classical.byContradiction fun g =>
    (b.resolve_left d.1) (mem_sdiff.mpr ⟨not_not.mp d.2,g⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨kid_mem.mpr ⟨e,d.1,t⟩,f⟩)

end Grove
