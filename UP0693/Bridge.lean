module

public import UP0693.Model

@[expose] public section

namespace UP
open Set
variable {A B : Type}

def Nerve (r : A → B → Prop) : Family A := fun x => ∃ j, ∀ i ∈ x, r i j
theorem nerveDown (r : A → B → Prop) : Lower (Nerve r) :=
  fun _ _ e ⟨j,h⟩ => ⟨j,fun i hi => h i (e hi)⟩

/-- The family Y in the proof of Lemma 4. It consists of the pairs (S, F) with
S in N and F in X for which every point of S lies in every triangle of F. -/
def Rect (r : A → B → Prop) : Family (A ⊕ B) := fun x =>
  Nerve r (Sum.inl ⁻¹' x) ∧ Nerve (flip r) (Sum.inr ⁻¹' x) ∧
  ∀ i, Sum.inl i ∈ x → ∀ j, Sum.inr j ∈ x → r i j

theorem rectDown (r : A → B → Prop) : Lower (Rect r) :=
  fun _ _ e h => ⟨nerveDown r (preimage_mono e) h.1,
    nerveDown _ (preimage_mono e) h.2.1,fun i a j b => h.2.2 i (e a) j (e b)⟩

theorem toRect [Nonempty A] [Fintype B] (r : A → B → Prop) :
    Step (Ghost B (Nerve r)) (Rect r) := by
  constructor
  · intro x h
    exact ⟨h.1, ⟨Classical.arbitrary A, fun j hj => (h.2 j hj).elim⟩,
      fun _ _ j hj => (h.2 j hj).elim⟩
  apply Cut.fibres (fun x => Sum.inr ⁻¹' x) (fun _ _ h => preimage_mono h)
  intro b
  by_cases ne : ∃ x : Set (A ⊕ B), (Rect r x ∧ ¬Ghost B (Nerve r) x) ∧ Sum.inr ⁻¹' x = b
  · obtain ⟨z,⟨hz,ng⟩,rfl⟩ := ne
    obtain ⟨i,hi⟩ := hz.2.1
    have nz : ∃ j, Sum.inr j ∈ z := by
      by_contra hn
      exact ng ⟨hz.1,fun j h => hn ⟨j,h⟩⟩
    obtain ⟨j,hj⟩ := nz
    refine .cone (.inl i) ?_
    rintro x y ⟨⟨hx,_⟩,e⟩ u
    have ey : Sum.inr ⁻¹' y = Sum.inr ⁻¹' z :=
      Eq.trans (Set.ext fun k => (u (.inr k) (by simp)).symm) e
    have cross : ∀ a, Sum.inl a ∈ y → ∀ k, Sum.inr k ∈ y → r a k := by
      intro a ha k hk
      have kz : k ∈ Sum.inr ⁻¹' z := ey ▸ (show k ∈ Sum.inr ⁻¹' y from hk)
      by_cases q : a = i
      · exact q.symm ▸ hi k kz
      · exact hx.2.2 a ((u _ (by simp [q])).mpr ha) k
          (show k ∈ Sum.inr ⁻¹' x from e.symm ▸ kz)
    have h' : Sum.inr j ∈ y := show j ∈ Sum.inr ⁻¹' y by rw [ey]; exact hj
    exact ⟨⟨⟨⟨j,fun a ha => cross a ha j h'⟩,⟨i,by rw [ey];exact hi⟩,cross⟩,
      fun g => g.2 j h'⟩,ey⟩
  · exact .empty fun x hx => ne ⟨x,hx⟩

theorem dowker [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (r : A → B → Prop) (h : Simple (Ghost B (Nerve r))) :
    Simple (Nerve (flip r)) := by
  have a := h.transfer ((nerveDown r).ghost B) (rectDown r) (.inl (toRect r))
  have b : Simple (Rect (flip r)) := by
    apply Simple.rename (Equiv.sumComm B A)
    apply a.congr
    intro x
    change _ ↔ Nerve (flip r) (Sum.inr ⁻¹' x) ∧ Nerve r (Sum.inl ⁻¹' x) ∧
      ∀ j, Sum.inr j ∈ x → ∀ i, Sum.inl i ∈ x → r i j
    exact ⟨fun p => ⟨p.2.1,p.1,fun _ hj _ hi => p.2.2 _ hi _ hj⟩,
      fun p => ⟨p.2.1,p.1,fun _ hi _ hj => p.2.2 _ hj _ hi⟩⟩
  exact .ghost (B := A) (b.transfer (rectDown _) ((nerveDown _).ghost A)
    (.inr (toRect (flip r))))

def Susp (P : Family A) : Family ((A ⊕ Unit) ⊕ Unit) := fun x =>
  P ((fun i => Sum.inl (Sum.inl i)) ⁻¹' x) ∧
    (Sum.inr () ∉ x ∨ Sum.inl (Sum.inr ()) ∉ x)

theorem unsuspend {P : Family A} (d : Lower P) (h : Simple (Susp P)) : Simple P := by
  let T : Family ((A ⊕ Unit) ⊕ Unit) := fun x =>
    Sum.inr () ∉ x ∨ (Sum.inl (Sum.inr ()) ∉ x ∧ P ((fun i => Sum.inl (Sum.inl i)) ⁻¹' x))
  have ds : Lower (Susp P) := by
    rintro _ _ e ⟨p,a|a⟩
    · exact ⟨d (preimage_mono e) p, .inl (fun u => a (e u))⟩
    · exact ⟨d (preimage_mono e) p, .inr (fun u => a (e u))⟩
  have dt : Lower T := by
    rintro _ _ e (a|⟨a,p⟩)
    · exact .inl fun u => a (e u)
    · exact .inr ⟨fun u => a (e u),d (preimage_mono e) p⟩
  have s : Step (Susp P) T := by
    refine ⟨fun _ h => h.2.imp_right (fun b => ⟨b,h.1⟩),.cone (.inl (.inr ())) ?_⟩
    rintro x y ⟨ht,hs⟩ u
    have eq : (fun i : A => Sum.inl (Sum.inl i)) ⁻¹' y =
        (fun i => Sum.inl (Sum.inl i)) ⁻¹' x := Set.ext fun i => (u _ (by simp)).symm
    rcases ht with a|⟨a,p⟩
    · exact ⟨.inl (fun q => a ((u _ (by simp)).mpr q)),
        fun g => hs ⟨eq ▸ g.1,.inl a⟩⟩
    · exact (hs ⟨p,.inr a⟩).elim
  apply Simple.ghost (B := Unit)
  apply Simple.dual
  apply Simple.ghost (B := Unit)
  apply Simple.dual
  apply (h.transfer ds dt (.inl s)).congr
  intro x
  simp [T,Dual,Ghost,preimage_preimage,preimage_compl]
  tauto

end UP
