module
public import Grove.Branches

/-! The weight, root and degree assertions for the examples. -/
@[expose] public section
namespace Grove
open Finset

lemma bin_split (n : ℕ) (i : List Bool) :
    box (n+1) i = branch false n i ∪ branch true n i := by
  rw [box_succ]
  ext x
  simp only [branch,mem_insert,mem_union]
  tauto

lemma forks (n : ℕ) (i : List Bool) : Disjoint (branch false n i) (branch true n i) := by
  rw [disjoint_left]
  intro x a b
  rcases mem_insert.mp a with rfl|l <;> rcases mem_insert.mp b with e|r
  · cases e
  · exact off_top _ _ _ _ r
  · subst x; exact off_top _ _ _ _ l
  · exact disjoint_left.mp (sides n i) l r

lemma inside (n : ℕ) (i : List Bool) (b : Bool) : branch b n i ⊆ box (n+1) i := by
  rw [bin_split]
  cases b
  · exact subset_union_left
  · exact subset_union_right

lemma underneath (n : ℕ) (i : List Bool) (b : Bool) :
    box n (b::i) ⊆ branch b n i := subset_insert _ _

lemma load_box (n : ℕ) (i : List Bool) : mass wt (box n i) = (2*n+2)*scale i := by
  induction n generalizing i with
  | zero =>
    change mass wt ({(i,false),(i,true)} : Finset Node) = _
    rw [mass_insert _ (by simp),mass_single]
    simp only [wt,Nat.cast_zero]
    ring
  | succ n ih =>
    rw [bin_split,mass_union _ (forks n i)]
    unfold branch
    rw [mass_insert _ (off_top _ _ _ _),mass_insert _ (off_top _ _ _ _),ih,ih,halved,halved]
    simp only [wt,Nat.cast_succ]
    ring

lemma above_top (b : Bool) (i : List Bool) : above (b::i,false) = (i,b) := rfl

lemma has_parent {x : Node} {n : ℕ} {i : List Bool} (h : x ∈ box n i) :
    x = (i,false) ∨ (above x ≠ x ∧ above x ∈ box n i) := by
  induction n generalizing i with
  | zero =>
    change x ∈ ({(i,false),(i,true)} : Finset Node) at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact .inl rfl
    · exact .inr ⟨by simp [above],at_top 0 i false⟩
  | succ n ih =>
    rw [bin_split] at h
    obtain ⟨b,m⟩ : ∃ b, x ∈ branch b n i :=
      (mem_union.mp h).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
    rcases mem_insert.mp m with rfl|e
    · cases b
      · exact .inl rfl
      · exact .inr ⟨by simp [above],at_top _ _ _⟩
    right
    rcases ih e with rfl|⟨a,g⟩
    · exact ⟨fun t => off_top n i b b ((above_top b i).symm.trans t ▸ e : (i,b) ∈ box n (b::i)),at_top _ _ _⟩
    · exact ⟨a,inside _ _ _ (underneath _ _ _ g)⟩

lemma bin_roots (n : ℕ) : roots above (box n []) = {([],false)} := by
  ext x
  rw [root_mem,mem_singleton]
  constructor
  · rintro ⟨b,h⟩
    exact (has_parent b).resolve_right fun v => (h.resolve_left v.1) v.2
  · rintro rfl
    exact ⟨at_top _ _ _,.inl rfl⟩

def Subcubic {V : Type*} (p : V → V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ u v z, ∀ y ∈ S, (graph p).Adj x y → y = u ∨ y = v ∨ y = z

lemma bin_degree (S : Finset Node) : Subcubic above S := by
  rintro ⟨i,b⟩ _
  refine ⟨above (i,b),(i,true),(b::i,false),?_⟩
  rintro ⟨j,c⟩ _ ⟨e,a|a⟩
  · exact .inl a.symm
  right
  cases c
  · cases j with
    | nil => exact (e a.symm).elim
    | cons d j =>
      change (j,d) = (i,b) at a
      cases a
      exact .inr rfl
  · change (j,false) = (i,b) at a
    cases a
    exact .inl rfl

end Grove
