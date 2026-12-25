module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import UP0693.Cuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace UP
open Set
variable {A B C I : Type}

def Symmetric (P : Family A) : Prop :=
  ∀ i j : A, ∃ e : Equiv.Perm A, e i = j ∧ ∀ x, P (e ⁻¹' x) ↔ P x

structure Nice (P : Family A) : Prop where
  down : Lower P
  bot : P ∅
  top : ¬ P univ
  sym : Symmetric P

variable {P : Family A}
theorem Nice.nonempty (p : Nice P) : Nonempty A := by
  by_contra h
  have e : (∅ : Set A) = univ := Set.ext fun i => (h ⟨i⟩).elim
  exact p.top (e ▸ p.bot)

theorem Nice.dual (p : Nice P) : Nice (Dual P) := by
  refine ⟨p.down.dual, by simpa [Dual] using p.top, by simpa [Dual] using p.bot, ?_⟩
  intro i j
  obtain ⟨e,he,h⟩ := p.sym i j
  exact ⟨e,he,fun x => not_congr (h xᶜ)⟩

def row (x : Set (I × A)) (i : I) := Prod.mk i ⁻¹' x
def Join (I : Type) (P : Family A) : Family (I × A) := fun x => ∀ i, P (row x i)

theorem row_shear (e : Equiv.Perm I) (g : I → Equiv.Perm A) (x : Set (I × A)) (i : I) :
    row ((Equiv.prodShear e g) ⁻¹' x) i = (g i) ⁻¹' row x (e i) := rfl

theorem Nice.join (p : Nice P) (I : Type) [Nonempty I] : Nice (Join I P) := by
  classical
  refine ⟨fun _ _ h a i => p.down (preimage_mono h) (a i),
    fun _ => p.bot, fun h => p.top (h (Classical.arbitrary I)), ?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩
  obtain ⟨e,he,hs⟩ := p.sym u v
  refine ⟨Equiv.prodCongr (Equiv.swap i j) e, ?_, ?_⟩
  · simp [he]
  · intro x
    constructor
    · intro h k
      obtain ⟨l,rfl⟩ := (Equiv.swap i j).surjective k
      exact (hs _).mp (h l)
    · exact fun h k => (hs _).mpr (h _)

def ExistsSeed := ∃ (A : Type) (_ : Fintype A) (P : Family A), Nice P ∧ Cut P

/-- There is a map f as in the proof of Lemma 3, so that the sets x with P (f x)
form a proper transitive lower family. -/
def Realized (P : Family A) :=
  ∃ (B : Type) (_ : Fintype B) (f : Set B → Set A),
    Monotone f ∧ Private f ∧ Nice (fun x => P (f x))

theorem Nice.realized (p : Nice P) [Fintype A] : Realized P :=
  ⟨A,inferInstance,id,monotone_id,fun i => ⟨i,fun _ _ => id⟩,p⟩

theorem Realized.dual (a : Realized P) : Realized (Dual P) := by
  obtain ⟨B,hB,f,hf,pr,p⟩ := a
  refine ⟨B,hB,fun x => (f xᶜ)ᶜ,fun _ _ h => compl_subset_compl.mpr
    (hf (compl_subset_compl.mpr h)), ?_, ?_⟩
  · intro i
    obtain ⟨j,hj⟩ := pr i
    exact ⟨j,fun x y e => (hj _ _ e.compl).compl⟩
  · simpa only [Dual,compl_compl] using! p.dual

theorem Realized.rename (a : Realized P) (e : A ≃ C) :
    Realized (fun y => P (e ⁻¹' y)) := by
  obtain ⟨B,hB,f,hf,pr,p⟩ := a
  refine ⟨B,hB,fun x => e.symm ⁻¹' f x, fun _ _ h => preimage_mono (hf h), ?_, ?_⟩
  · intro i
    obtain ⟨j,hj⟩ := pr (e.symm i)
    exact ⟨j,fun _ _ u k hk => hj _ _ u _ (e.symm.injective.ne hk)⟩
  · have eq : ∀ x : Set A, e ⁻¹' (e.symm ⁻¹' x) = x := fun x => Set.ext fun i => by simp
    simp only [eq]
    exact p

theorem Realized.ghost (a : Realized P) (C : Type) [Fintype C] : Realized (Ghost C P) := by
  classical
  obtain ⟨B,hB,f,hf,pr,p⟩ := a
  let R : Family B := fun x => P (f x)
  let g : Set (Option C × B) → Set (A ⊕ C) :=
    fun x => Sum.elim (f (row x none)) (fun c => ¬ R (row x (some c)))
  have diff : ∀ {i : Option C} {j : B} {x y : Set (Option C × B)}, Away (i,j) x y →
      ∀ k, k ≠ i → row x k = row y k :=
    fun h k ne => Set.ext fun _ => h _ (fun h => ne (congrArg Prod.fst h))
  refine ⟨Option C × B,inferInstance,g,?_,?_,?_⟩
  · intro x y le v
    cases v with
    | inl i => exact fun h => hf (show row x none ⊆ row y none from preimage_mono le) h
    | inr c => exact fun h b => h (p.down (preimage_mono le) b)
  · rintro (i|c)
    · obtain ⟨j,hj⟩ := pr i
      refine ⟨(none,j),?_⟩
      rintro x y u (k|k) ne
      · exact hj _ _ (fun l h => u (none,l) (by simp [h])) k (by simpa using ne)
      · change (¬R (row x (some k))) ↔ ¬R (row y (some k))
        rw [diff u (some k) (by simp)]
    · obtain ⟨j⟩ := p.nonempty
      refine ⟨(some c,j),?_⟩
      rintro x y u (k|k) ne
      · change k ∈ f (row x none) ↔ k ∈ f (row y none)
        rw [diff u none (by simp)]
      · change (¬R (row x (some k))) ↔ ¬R (row y (some k))
        rw [diff u (some k) (by simpa using ne)]
  · have eq : (fun x => Ghost C P (g x)) = Join (Option C) R := by
      funext x
      apply propext
      change R (row x none) ∧ (∀ c, ¬¬R (row x (some c))) ↔ ∀ i, R (row x i)
      exact ⟨fun h i => by cases i with
                | none => exact h.1
                | some c => exact not_not.mp (h.2 c),
        fun h => ⟨h none,fun c => not_not.mpr (h (some c))⟩⟩
    rw [eq]
    exact p.join _

theorem Simple.seed (s : Simple P) (r : Realized P) : ExistsSeed := by
  induction s with
  | done h =>
    obtain ⟨B,hB,f,hf,pr,p⟩ := r
    exact ⟨B,hB,_,p,h.pull f hf pr⟩
  | dual _ ih => exact ih r.dual
  | ghost _ ih => exact ih (r.ghost _)
  | rename e _ ih => exact ih (r.rename e)

end UP
