module

public import UP0693.Model

@[expose] public section

namespace UP
open Set
open scoped Classical
noncomputable section
variable {A : Type} {P : Family A}

/-- The two sets of a pair have the same pivot and the same rank. If x ⊆ y and the
rank of y is not larger, then x and y belong to the same pair. -/
structure Ranking (P : Family A) where
  p : Set A → A
  r : Set A → ℕ
  free : ∀ {x y}, P x → Away (p x) x y → P y ∧ p y = p x ∧ r y = r x
  strict : ∀ {x y}, P x → P y → x ⊆ y → r y ≤ r x → p y = p x ∧ Away (p x) x y

structure Coarse (P : Family A) where
  p : Set A → A
  r : Set A → ℕ
  free : ∀ {x y}, P x → Away (p x) x y → P y ∧ p y = p x ∧ r y = r x
  chain : ∀ {x y}, P x → P y → x ⊆ y → r y ≤ r x → p y = p x ∧ r y = r x

variable [Fintype A]

theorem Cut.coarse [Nonempty A] (c : Cut P) : Nonempty (Coarse P) := by
  induction c with
  | empty h =>
    exact ⟨fun _ => Classical.arbitrary A, fun _ => 0,
      fun a => (h _ a).elim,fun a => (h _ a).elim⟩
  | cone i h =>
    exact ⟨fun _ => i,fun _ => 0,fun a e => ⟨h _ _ a e,rfl,rfl⟩,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | @split P D hd _ _ l r =>
    obtain ⟨u⟩ := l
    obtain ⟨v⟩ := r
    let k := Finset.univ.sup u.r + 1
    have big (x : Set A) : u.r x < k := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ _))
    refine ⟨fun x => if D x then u.p x else v.p x,
      fun x => if D x then u.r x else k + v.r x,?_,?_⟩
    · intro x y a e
      by_cases q : D x
      · simp only [q,if_true] at e
        obtain ⟨⟨b,t⟩,m,n⟩ := u.free ⟨a,q⟩ e
        simp [b,t,q,m,n]
      · simp only [q,if_false] at e
        obtain ⟨⟨b,t⟩,m,n⟩ := v.free ⟨a,q⟩ e
        simp [b,t,q,m,n]
    · intro x y a b e w
      by_cases q : D y
      · have t := hd e q
        simp only [t,q,if_true] at w ⊢
        exact u.chain ⟨a,t⟩ ⟨b,q⟩ e w
      · by_cases t : D x
        · simp only [q,t,if_false,if_true] at w
          have := big x
          omega
        · simp only [q,t,if_false,Nat.add_le_add_iff_left,Nat.add_right_inj] at w ⊢
          exact v.chain ⟨a,t⟩ ⟨b,q⟩ e w

def Coarse.refine (c : Coarse P) : Ranking P := by
  let f (x : Set A) := (x \ {c.p x}).toFinset
  let k := Fintype.card A + 1
  refine ⟨c.p, fun x => k * c.r x + (f x).card, ?_, ?_⟩
  · intro x y a h
    obtain ⟨b,e,g⟩ := c.free a h
    have eq : f x = f y := by
      ext i
      simp only [f,mem_toFinset,mem_diff,mem_singleton_iff,e]
      by_cases q : i = c.p x
      · simp [q]
      · rw [h _ q]
    exact ⟨b,e,by simp only [g,eq]⟩
  · intro x y a b h w
    have le : c.r y ≤ c.r x := by
      apply Nat.le_of_not_gt
      intro q
      have u := Nat.mul_le_mul_left k (Nat.succ_le_of_lt q)
      rw [Nat.mul_succ] at u
      have t : (f x).card < k := Nat.lt_succ_of_le (Finset.card_le_univ _)
      omega
    obtain ⟨e,g⟩ := c.chain a b h le
    rw [g,Nat.add_le_add_iff_left] at w
    have s : f x ⊆ f y := by
      apply toFinset_subset_toFinset.mpr
      rw [e]
      exact fun _ z => ⟨h z.1,z.2⟩
    have eq := Finset.eq_of_subset_of_card_le s w
    refine ⟨e,fun i hi => ?_⟩
    have : i ∈ f x ↔ i ∈ f y := by rw [eq]
    simpa [f,e,hi] using this

variable (R : Ranking P)
def Top {A : Type} {P : Family A} (R : Ranking P) := {x : Set A // P x ∧ R.p x ∈ x}

instance : Fintype (Top R) := inferInstanceAs (Fintype {x : Set A // P x ∧ R.p x ∈ x})

def Ranking.lid {x : Set A} (a : P x) : Top R :=
  let u := R.free (y := insert (R.p x) x) a
    (fun j h => by simp [h])
  ⟨insert (R.p x) x, u.1, by rw [u.2.1]; simp⟩

omit [Fintype A] in
theorem Ranking.lid_rank {x : Set A} (a : P x) : R.r (R.lid a).val = R.r x :=
  (R.free (y := insert (R.p x) x) a (fun j h => by simp [h])).2.2

omit [Fintype A] in
theorem Ranking.lid_sub {x : Set A} (a : P x) : x ⊆ (R.lid a).val :=
  subset_insert _ _

theorem Nice.single (d : Nice P) (x : A) : Cut P → P {x} := by
  intro c
  letI : Nonempty A := ⟨x⟩
  obtain ⟨u⟩ := c.coarse
  let R := u.refine
  obtain ⟨e,he,se⟩ := d.sym (R.p ∅) x
  apply (se _).mp
  apply d.down _ (R.lid d.bot).property.1
  intro i hi
  have eq : i = R.p ∅ := e.injective (Eq.trans hi he.symm)
  exact eq.symm ▸ (show R.p ∅ ∈ insert (R.p ∅) (∅ : Set A) from mem_insert _ _)

end
end UP
