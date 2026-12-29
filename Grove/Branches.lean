module
public import Grove.Pair

/-! A binary family with an edge at each address. The two child subtrees attach to opposite ends. -/
@[expose] public section
namespace Grove
open Finset

abbrev Node := List Bool × Bool

def above (x : Node) : Node :=
  if x.2 then (x.1,false) else List.casesOn x.1 ([],false) (fun b i => (i,b))

noncomputable def scale (i : List Bool) : ℝ := (1/2:ℝ)^i.length

noncomputable def wt (x : Node) := scale x.1

def box (n : ℕ) : List Bool → Finset Node :=
  Nat.rec (motive := fun _ => List Bool → Finset Node) (fun i => {(i,false),(i,true)})
    (fun _ prev i => insert (i,false) (insert (i,true)
      (prev (false::i) ∪ prev (true::i)))) n

def branch (b : Bool) (n : ℕ) (i : List Bool) := insert (i,b) (box n (b::i))

variable {n : ℕ} {i : List Bool} {x : Node} {b : Bool}

lemma wtpos (S : Finset Node) : Positive wt S :=
  fun _ _ => pow_pos (by norm_num : (0:ℝ) < 1/2) _

lemma halved (i : List Bool) (b : Bool) : scale (b::i) = scale i / 2 := by
  unfold scale
  rw [List.length_cons,pow_succ]
  ring

lemma binary_forest (S : Finset Node) : Forest above S := by
  refine ⟨fun x => 2*x.1.length + if x.2 then 1 else 0,?_⟩
  rintro ⟨i,b⟩ _ _ e
  cases b
  · cases i with
    | nil => exact (e rfl).elim
    | cons c i => cases c <;> simp [above]; omega
  · simp [above]

lemma at_top (n : ℕ) (i : List Bool) (b : Bool) : (i,b) ∈ box n i := by
  cases n <;> cases b <;> simp [box]

lemma box_succ (n : ℕ) (i : List Bool) :
    box (n+1) i = insert (i,false) (insert (i,true)
      (box n (false::i) ∪ box n (true::i))) := rfl

lemma below (h : x ∈ box n i) : ∃ j, x.1 = j ++ i := by
  induction n generalizing i with
  | zero =>
    change x ∈ ({(i,false),(i,true)} : Finset Node) at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> exact ⟨[],rfl⟩
  | succ n ih =>
    rw [box_succ] at h
    simp only [mem_insert,mem_union] at h
    rcases h with rfl|rfl|l|r
    · exact ⟨[],rfl⟩
    · exact ⟨[],rfl⟩
    · obtain ⟨j,e⟩ := ih l
      exact ⟨j ++ [false],by simpa using e⟩
    · obtain ⟨j,e⟩ := ih r
      exact ⟨j ++ [true],by simpa using e⟩

lemma off_top (n : ℕ) (i : List Bool) (b c : Bool) : (i,c) ∉ box n (b::i) := by
  intro h
  obtain ⟨j,e⟩ := below h
  have t := congrArg List.length e
  simp only [List.length_append,List.length_cons] at t
  change i.length = j.length + (i.length+1) at t
  omega

lemma sides (n : ℕ) (i : List Bool) :
    Disjoint (box n (false::i)) (box n (true::i)) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨j,u⟩ := below a
  obtain ⟨k,v⟩ := below b
  have e := congrArg List.reverse (u.symm.trans v)
  simp at e

end Grove
