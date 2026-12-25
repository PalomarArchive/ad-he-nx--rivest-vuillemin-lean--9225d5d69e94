module

public import UP0693.Cover

@[expose] public section

namespace UP
open Set
open scoped Classical
noncomputable section

/-- Deterministic decision trees. Both branches count towards the depth, even if
one of them cannot be reached. -/
inductive Tree (A : Type)
  | leaf (b : Bool)
  | ask (i : A) (no yes : Tree A)

variable {A : Type}
def Tree.eval : Tree A → Set A → Bool
  | .leaf b, _ => b
  | .ask i l r, x => if i ∈ x then r.eval x else l.eval x

def Tree.depth : Tree A → ℕ
  | .leaf _ => 0
  | .ask _ l r => max l.depth r.depth + 1

variable {P : Family A} {x y z u v s : Set A}
theorem Off.mono (h : Off v x y) (e : v ⊆ u) : Off u x y :=
  fun i a => h i (fun q => a (e q))
theorem Off.trans (h : Off u x y) (g : Off u y z) : Off u x z :=
  fun i a => (h i a).trans (g i a)
theorem Off.symm (h : Off u x y) : Off u y x := fun i a => (h i a).symm
theorem Off.refl (u x : Set A) : Off u x x := fun _ _ => Iff.rfl

variable [Fintype A]

def size (s : Set A) := s.toFinset.card

theorem size_diff {i : A} (a : i ∈ u) : size (u \ {i}) + 1 = size u := by
  have t : ∀ (s : Set A) [Fintype s], size s = s.toFinset.card := by
    intro s f
    unfold size
    congr 2
    exact Subsingleton.elim _ _
  rw [t (u \ {i}),toFinset_diff, t u]
  have h := Finset.card_sdiff_add_card_eq_card
    (toFinset_subset_toFinset.mpr (singleton_subset_iff.mpr a))
  simpa only [toFinset_singleton,Finset.card_singleton] using h

/-- The coordinates outside u have been read and are given by x. The position is
hard if no tree saves a query from here on. -/
def Hard (P : Family A) (u x : Set A) :=
  ¬∃ t : Tree A, t.depth < size u ∧ ∀ y, Off u x y → (t.eval y = true ↔ P y)

namespace Hard

theorem ask (h : Hard P u x) {i : A} (a : i ∈ u) :
    ∃ y, Off u x y ∧ Hard P (u \ {i}) y := by
  by_contra hn
  have branch (y : Set A) (e : Off u x y) :
      ∃ t : Tree A, t.depth < size (u \ {i}) ∧
        ∀ z, Off (u \ {i}) y z → (t.eval z = true ↔ P z) :=
    by
      have q : ¬Hard P (u \ {i}) y := fun q => hn ⟨y,e,q⟩
      unfold Hard at q
      simpa only [not_not,Set.toFinset_card] using q
  have ne {j} (hj : j ∉ u) : j ≠ i := fun e => hj (e.symm ▸ a)
  obtain ⟨l,hl,el⟩ := branch (x \ {i}) (fun j hj => by simp [ne hj])
  obtain ⟨r,hr,er⟩ := branch (insert i x) (fun j hj => by simp [ne hj])
  apply h
  refine ⟨.ask i l r,?_,?_⟩
  · have c := size_diff a
    rw [Tree.depth]
    omega
  · intro y e
    rw [Tree.eval]
    split
    next hi =>
      apply er
      intro j hj
      by_cases ji : j = i
      · simp [ji,hi]
      · simpa [ji] using e j (fun q => hj ⟨q,ji⟩)
    next hi =>
      apply el
      intro j hj
      by_cases ji : j = i
      · simp [ji,hi]
      · simpa [ji] using e j (fun q => hj ⟨q,ji⟩)

theorem read {u x : Set A} (h : Hard P u x) (e : v ⊆ u) : ∃ y, Off u x y ∧ Hard P v y := by
  by_cases q : u ⊆ v
  · rw [Subset.antisymm e q]
    exact ⟨x,Off.refl _ _,h⟩
  obtain ⟨i,a,b⟩ := Set.exists_of_ssubset (show v ⊂ u from ⟨e,q⟩)
  obtain ⟨y,f,k⟩ := h.ask a
  obtain ⟨z,g,l⟩ := k.read (show v ⊆ u \ {i} from
    fun j hj => ⟨e hj,fun ji => b ((show j = i from ji) ▸ hj)⟩)
  exact ⟨z,f.trans (g.mono diff_subset),l⟩
termination_by size u
decreasing_by exact Nat.lt_of_succ_le (size_diff a).le

theorem save (h : Hard P u x) {i : A} (a : i ∈ u)
    (f : ∀ y z, Off u x y → Off u x z → Away i y z → P y → P z) : False := by
  have sub := singleton_subset_iff.mpr a
  obtain ⟨y,e,k⟩ := h.read sub
  apply k
  refine ⟨.leaf (decide (P y)),by unfold size; simp [Tree.depth,Set.toFinset_card],?_⟩
  intro z g
  have t := e.trans (g.mono sub)
  have diff : Away i y z := fun j ne => g j ne
  simpa only [Tree.eval,decide_eq_true_eq] using
    (show P y ↔ P z from ⟨f y z e t diff,f z y t e diff.symm⟩)

def rest (u s : Set A) (w : A → ℕ) (i : A) : Set A :=
  {j | j ∈ u ∧ (j ∈ s → w j < w i)}

/-- Read s in order of decreasing weight, and stop after the first weight at which
some bit is 1. -/
theorem scan {s u x : Set A} (h : Hard P u x) (sub : s ⊆ u) (w : A → ℕ) :
    ∃ y, Off u x y ∧
      (((∀ i ∈ s, i ∉ y) ∧ Hard P (u \ s) y) ∨
       ∃ i ∈ s, i ∈ y ∧ (∀ j ∈ s, w i < w j → j ∉ y) ∧ Hard P (rest u s w i) y) := by
  by_cases q : s.Nonempty
  · obtain ⟨i,hi,m⟩ := Finset.exists_max_image s.toFinset w (toFinset_nonempty.mpr q)
    rw [mem_toFinset] at hi
    have mx (j) (hj : j ∈ s) := m j (mem_toFinset.mpr hj)
    obtain ⟨y,e,k⟩ := h.ask (sub hi)
    by_cases b : i ∈ y
    · have r : rest u s w i ⊆ u \ {i} := by
        rintro j ⟨a,t⟩
        exact ⟨a, fun ji => (lt_irrefl _) ((show j = i from ji) ▸
          t (by rwa [show j = i from ji]))⟩
      obtain ⟨z,g,l⟩ := k.read r
      exact ⟨z,e.trans (g.mono diff_subset),.inr ⟨i,hi,
        (g i (by simp)).mp b,fun j hj lt => (Nat.not_lt.mpr (mx j hj) lt).elim,l⟩⟩
    · have r : s \ {i} ⊆ u \ {i} := fun _ a => ⟨sub a.1,a.2⟩
      obtain ⟨z,g,l⟩ := k.scan r w
      refine ⟨z,e.trans (g.mono diff_subset),?_⟩
      have nz : i ∉ z := fun a => b ((g i (by simp)).mpr a)
      rcases l with ⟨t,l⟩ | ⟨j,hj,bj,t,l⟩
      · left
        have eq : (u \ {i}) \ (s \ {i}) = u \ s := by
          ext j
          by_cases a : j = i
          · simp [a,hi]
          · simp [a]
        rw [eq] at l
        exact ⟨fun j hj => if a : j = i then a.symm ▸ nz else t j ⟨hj,a⟩,l⟩
      · right
        have eq : rest (u \ {i}) (s \ {i}) w j = rest u s w j := by
          ext a
          by_cases t : a = i
          · simp [rest,t,hi,Nat.not_lt.mpr (mx j hj.1)]
          · simp [rest,t]
        rw [eq] at l
        exact ⟨j,hj.1,bj,fun a ha lt => if p : a = i then p.symm ▸ nz
          else t a ⟨ha,p⟩ lt,l⟩
  · have : s = ∅ := Set.ext fun i => iff_of_false (fun a => q ⟨i,a⟩) (by simp)
    subst s
    exact ⟨x,Off.refl _ _,.inl ⟨by simp,by simpa using h⟩⟩
termination_by size s
decreasing_by exact Nat.lt_of_succ_le (size_diff (mem_toFinset.mp hi)).le
end Hard
end
end UP
