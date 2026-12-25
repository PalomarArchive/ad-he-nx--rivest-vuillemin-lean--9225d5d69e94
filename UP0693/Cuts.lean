module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Push

@[expose] public section

/-!
Cut decompositions as in Section 2 of the paper. A family is 'Simple' if a
sequence of Alexander duals, extensions by unused coordinates and renamings
leads to a family with a cut decomposition.
-/
namespace UP
open Set
variable {A B C : Type}

abbrev Family (A : Type) := Set A → Prop
def Lower (P : Family A) : Prop := ∀ ⦃x y⦄, x ⊆ y → P y → P x
def Away (i : A) (x y : Set A) : Prop := ∀ j, j ≠ i → (j ∈ x ↔ j ∈ y)

theorem Away.symm {i : A} {x y : Set A} (h : Away i x y) : Away i y x :=
  fun j hj => (h j hj).symm

theorem Away.compl {i : A} {x y : Set A} (h : Away i x y) : Away i xᶜ yᶜ :=
  fun j hj => not_congr (h j hj)

inductive Cut : Family A → Prop
  | empty {P} (h : ∀ x, ¬ P x) : Cut P
  | cone {P} (i : A) (h : ∀ x y, P x → Away i x y → P y) : Cut P
  | split {P} (D : Family A) (hd : Lower D)
      (lo : Cut fun x => P x ∧ D x) (hi : Cut fun x => P x ∧ ¬ D x) : Cut P

variable {P Q : Family A}

theorem Cut.congr (h : Cut P) (e : ∀ x, P x ↔ Q x) : Cut Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

theorem Cut.union (d : Lower P) (l : Cut P) (u : Cut (fun x => Q x ∧ ¬ P x))
    (s : ∀ x, P x → Q x) : Cut Q :=
  .split P d (l.congr fun x => ⟨fun h => ⟨s x h, h⟩, And.right⟩) u

/-- If every part of P on which the monotone map f is constant has a cut
decomposition, then P has one as well. -/
theorem Cut.fibres [Fintype B] (f : Set A → Set B) (hf : Monotone f)
    (h : ∀ b, Cut fun x => P x ∧ f x = b) : Cut P := by
  classical
  suffices ∀ (s : Finset B) (Q : Family A),
      (∀ x, Q x → P x) →
      (∀ x y, Q x → Q y → (∀ j ∈ s, (j ∈ f x ↔ j ∈ f y)) → f x = f y) →
      (∀ x y, Q x → P y → f x = f y → Q y) → Cut Q by
    exact this Finset.univ P (fun _ => id)
      (fun _ _ _ _ e => Set.ext fun j => e j (Finset.mem_univ _)) (fun _ _ _ hp _ => hp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Q sub det sat
    by_cases ne : ∃ x, Q x
    · obtain ⟨x,hx⟩ := ne
      apply (h (f x)).congr
      exact fun y => ⟨fun a => sat x y hx a.1 a.2.symm,
        fun a => ⟨sub _ a, det y x a hx (by simp)⟩⟩
    · exact .empty (fun x hx => ne ⟨x,hx⟩)
  | @insert j s hj ih =>
    intro Q sub det sat
    apply Cut.split (fun x => j ∉ f x) (fun _ _ h hn hm => hn (hf h hm))
    · refine ih _ (fun _ a => sub _ a.1) ?_ ?_
      · intro x y a b eq
        apply det _ _ a.1 b.1
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact iff_of_false a.2 b.2
        · exact eq _ hk
      · intro x y a b eq
        exact ⟨sat _ _ a.1 b eq, eq ▸ a.2⟩
    · refine ih _ (fun _ a => sub _ a.1) ?_ ?_
      · intro x y a b eq
        apply det _ _ a.1 b.1
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact iff_of_true (not_not.mp a.2) (not_not.mp b.2)
        · exact eq _ hk
      · intro x y a b eq
        exact ⟨sat _ _ a.1 b eq, eq ▸ a.2⟩

def Dual (P : Family A) : Family A := fun x => ¬ P xᶜ
def Ghost (B : Type) (P : Family A) : Family (A ⊕ B) :=
  fun x => P (Sum.inl ⁻¹' x) ∧ ∀ b, Sum.inr b ∉ x

theorem Lower.dual (h : Lower P) : Lower (Dual P) :=
  fun _ _ e hn hp => hn (h (compl_subset_compl.mpr e) hp)

theorem Lower.ghost (h : Lower P) (B : Type) : Lower (Ghost B P) :=
  fun _ _ e hp => ⟨h (preimage_mono e) hp.1, fun b hb => hp.2 b (e hb)⟩

/-- Every coordinate i has a private coordinate j: toggling j can change f x in
the element i only. -/
def Private (f : Set B → Set A) : Prop :=
  ∀ i, ∃ j, ∀ x y, Away j x y → Away i (f x) (f y)

theorem Cut.pull (h : Cut P) (f : Set B → Set A) (hf : Monotone f) (p : Private f) :
    Cut (fun x => P (f x)) := by
  induction h with
  | empty h => exact .empty (fun _ => h _)
  | cone i h =>
    obtain ⟨j,hj⟩ := p i
    exact .cone j (fun x y hx e => h _ _ hx (hj x y e))
  | split D hd _ _ l r => exact .split (fun x => D (f x)) (fun _ _ e => hd (hf e)) l r

theorem Cut.rev (h : Cut P) : Cut fun x => P xᶜ := by
  induction h with
  | empty h => exact .empty (fun _ => h _)
  | cone i h => exact .cone i (fun _ _ hx e => h _ _ hx e.compl)
  | split D hd _ _ l r =>
    exact .split (Dual D) hd.dual r (l.congr fun x => by simp [Dual])

theorem Cut.ghost (h : Cut P) (B : Type) : Cut (Ghost B P) := by
  induction h with
  | empty h => exact .empty (fun _ a => h _ a.1)
  | cone i h =>
    refine .cone (.inl i) ?_
    intro x y hx e
    exact ⟨h _ _ hx.1 (fun j hj => e (.inl j) (by simp [hj])),
      fun j a => hx.2 j ((e _ (by simp)).mpr a)⟩
  | split D hd _ _ l r =>
    apply Cut.split (fun x => D (Sum.inl ⁻¹' x)) (fun _ _ e => hd (preimage_mono e))
    · exact l.congr fun x => by unfold Ghost; tauto
    · exact r.congr fun x => by unfold Ghost; tauto

inductive Simple : {A : Type} → Family A → Prop
  | done {A : Type} {P : Family A} (h : Cut P) : Simple P
  | dual {A : Type} {P : Family A} (h : Simple (Dual P)) : Simple P
  | ghost {A B : Type} [Fintype B] {P : Family A} (h : Simple (Ghost B P)) : Simple P
  | rename {A B : Type} (e : A ≃ B) {P : Family A}
      (h : Simple (fun y => P (e ⁻¹' y))) : Simple P

theorem Simple.congr (h : Simple P) (e : ∀ x, P x ↔ Q x) : Simple Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

def Step (P Q : Family A) : Prop := (∀ x, P x → Q x) ∧ Cut (fun x => Q x ∧ ¬ P x)

theorem Step.dual (s : Step P Q) : Step (Dual Q) (Dual P) :=
  ⟨fun x a b => a (s.1 _ b), s.2.rev.congr fun x => by unfold Dual; tauto⟩

theorem Step.ghost (s : Step P Q) (B : Type) : Step (Ghost B P) (Ghost B Q) :=
  ⟨fun _ a => ⟨s.1 _ a.1,a.2⟩, (s.2.ghost B).congr fun x => by unfold Ghost; tauto⟩

theorem Step.rename (s : Step P Q) (e : A ≃ B) :
    Step (fun y => P (e ⁻¹' y)) (fun y => Q (e ⁻¹' y)) := by
  refine ⟨fun _ => s.1 _, s.2.pull (fun y => e ⁻¹' y) (fun _ _ h => preimage_mono h) ?_⟩
  exact fun i => ⟨e i, fun _ _ h j hj => h (e j) (e.injective.ne hj)⟩

theorem Cut.addDual (h : Cut P) (d : Lower P) : Cut (Dual (Ghost Unit P)) := by
  let D : Family (A ⊕ Unit) := fun y => Dual P (Sum.inl ⁻¹' y)
  apply Cut.split D (fun _ _ e => d.dual (preimage_mono e))
  · refine .cone (.inr ()) ?_
    intro x y hx e
    have eq : Sum.inl ⁻¹' x = Sum.inl ⁻¹' y := Set.ext fun j => e (.inl j) (by simp)
    have a : D y := by unfold D; rw [← eq]; exact hx.2
    exact ⟨fun z => a z.1,a⟩
  · -- The remaining part is P on complemented inputs with the new bit absent.
    apply (h.rev.ghost Unit).congr
    intro x
    simp [D, Ghost, Dual, preimage_compl]
    tauto

theorem Simple.transfer (h : Simple P) (d : Lower P) (e : Lower Q)
    (s : Step P Q ∨ Step Q P) : Simple Q := by
  induction h with
  | done h =>
    rcases s with s | s
    · exact .done (Cut.union d h s.2 s.1)
    · have a := (s.ghost Unit).dual
      exact .ghost (B := Unit) (.dual (.done (Cut.union (d.ghost Unit).dual
        (h.addDual d) a.2 a.1)))
  | dual _ ih =>
    apply Simple.dual
    exact ih d.dual e.dual (s.elim (fun t => .inr t.dual) (fun t => .inl t.dual))
  | @ghost A B _ P _ ih =>
    apply Simple.ghost (B := B)
    exact ih (d.ghost B) (e.ghost B)
      (s.elim (fun t => .inl (t.ghost B)) (fun t => .inr (t.ghost B)))
  | rename f _ ih =>
    apply Simple.rename f
    exact ih (fun _ _ u => d (preimage_mono u)) (fun _ _ u => e (preimage_mono u))
      (s.elim (fun t => .inl (t.rename f)) (fun t => .inr (t.rename f)))
end UP
