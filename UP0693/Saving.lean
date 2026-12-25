module

public import UP0693.Blocks

@[expose] public section

namespace UP.Cover
open Set
open scoped Classical
noncomputable section
variable {A I : Type} (C : Cover A I)
variable {u x y z : Set C.Bit} {s : Block} {v : A} {b : C.Bit}

theorem proj_at (e : ∀ a : C.Bit, a.src = s → a.v = v → (a ∈ y ↔ a ∈ z)) :
    v ∈ C.proj y s ↔ v ∈ C.proj z s := by
  constructor
  · rintro ⟨a,h,p,q⟩
    exact ⟨a,(e a p q).mp h,p,q⟩
  · rintro ⟨a,h,p,q⟩
    exact ⟨a,(e a p q).mpr h,p,q⟩

theorem proj_locked (h : Off u y z) (f : ∀ a : C.Bit, a.src = s → a ∉ u) :
    C.proj y s = C.proj z s :=
  Set.ext fun _ => C.proj_at (fun a e _ => h a (f a e))

theorem proj_other (h : Away b y z) (e : s ≠ b.src) :
    C.proj y s = C.proj z s :=
  Set.ext fun _ => C.proj_at (fun a p _ => h a (fun q => e (p.symm.trans (congrArg Bit.src q))))

theorem proj_away (h : Away b y z) : Away b.v (C.proj y b.src) (C.proj z b.src) :=
  fun _ e => C.proj_at (fun a _ p => h a (fun q => e (p.symm.trans (congrArg Bit.v q))))

/-- If the row of b is present both before and after b is toggled, then the set of
rows that are present does not change. -/
theorem proj_present (h : Away b y z) (a : b.v ∈ C.proj y b.src)
    (c : b.v ∈ C.proj z b.src) : C.proj y b.src = C.proj z b.src := by
  ext i
  by_cases e : i = b.v
  · subst i; exact iff_of_true a c
  · exact C.proj_away h i e

variable [Fintype A] [Fintype I]

/-- A bit can be left unread if its own condition holds and the conditions on its
own block hold for both values of it. The other conditions do not change. -/
theorem saveBit (h : Hard C.accepts u x) (hb : b ∈ u)
    (own : ∀ y, Off u x y → C.accepts y → C.test b (C.proj y b.dst))
    (localOK : ∀ y z, Off u x y → Off u x z → Away b y z → C.accepts y →
      C.P (C.proj z b.src) ∧ ∀ a ∈ y, a.dst = b.src → C.test a (C.proj z b.src)) :
    False := by
  apply h.save hb
  intro y z ey ez e hy
  obtain ⟨p,t⟩ := localOK y z ey ez e hy
  constructor
  · intro j
    by_cases q : j = b.src
    · exact q.symm ▸ p
    · rw [← C.proj_other e q]
      exact hy.1 _
  · intro a ha
    by_cases q : a = b
    · subst a
      rw [← C.proj_other e b.ne.symm]
      exact own y ey hy
    have ay := (e a q).mpr ha
    by_cases r : a.dst = b.src
    · rw [r]
      exact t a ay r
    · rw [← C.proj_other e r]
      exact hy.2 a ay

theorem savePresent (h : Hard C.accepts u x) (hb : b ∈ u)
    (pres : ∀ y, Off u x y → b.v ∈ C.proj y b.src)
    (own : ∀ y, Off u x y → C.accepts y → C.test b (C.proj y b.dst)) : False := by
  apply C.saveBit h hb own
  intro y z ey ez e hy
  rw [← C.proj_present e (pres y ey) (pres z ez)]
  exact ⟨hy.1 _,fun a ha q => q ▸ hy.2 a ha⟩

/-- The same for a row of retained bits. When their target has been read, either
the input is rejected or one of these bits can be left unread. -/
theorem saveRow (h : Hard C.accepts u x) (s : Block) (v : A)
    (ready : ∀ i, C.keep s v i ∈ u)
    (localOK : ∀ y z, Off u x y → Off u x z → Away v (C.proj y s) (C.proj z s) →
      C.accepts y → C.P (C.proj z s) ∧ ∀ a ∈ y, a.dst = s → C.test a (C.proj z s)) :
    False := by
  let r : Set C.Bit := {a | a ∈ u ∧ a.src = s}
  have sub : r ⊆ u := fun _ h => h.1
  obtain ⟨t,et,k⟩ := h.read sub
  have lab : ∃ i, ∀ y, Off r t y → C.accepts y → C.L i (C.proj y (C.dest s v)) := by
    by_cases q : C.P (C.proj t (C.dest s v))
    · obtain ⟨i,a⟩ := C.hit _ q
      refine ⟨i,fun y ey _ => ?_⟩
      rw [←C.proj_locked ey (fun b e hb => C.dest_ne s v (hb.2.symm.trans e))]
      exact a
    · obtain ⟨i⟩ := C.hitIndex
      refine ⟨i,fun y ey hy => (q ?_).elim⟩
      rw [C.proj_locked ey (fun b e hb => C.dest_ne s v (hb.2.symm.trans e))]
      exact hy.1 _
  obtain ⟨i,ok⟩ := lab
  apply C.saveBit k (b := C.keep s v i) ⟨ready i,rfl⟩
  · exact fun y ey hy => (C.keep_test ..).mpr (ok y ey hy)
  · exact fun y z ey ez e => localOK y z (et.trans (ey.mono sub))
      (et.trans (ez.mono sub)) (C.proj_away e)

theorem saveExtras (h : Hard C.accepts u x)
    (ready : ∀ i, C.keep b.src b.v i ∈ u) (seen : b ∈ x) (fixed : b ∉ u) : False := by
  apply C.saveRow h b.src b.v ready
  intro y z ey ez e hy
  have eq : C.proj y b.src = C.proj z b.src := by
    ext v
    by_cases q : v = b.v
    · subst v
      exact iff_of_true ⟨b,(ey b fixed).mp seen,rfl,rfl⟩ ⟨b,(ez b fixed).mp seen,rfl,rfl⟩
    · exact e v q
  rw [←eq]
  exact ⟨hy.1 _,fun a ha q => q ▸ hy.2 a ha⟩

end
end UP.Cover
