module

public import UP0693.Tree

@[expose] public section

namespace UP
open Set
open scoped Classical
noncomputable section
abbrev Block := Fin 3

namespace Cover
variable {A I : Type} (C : Cover A I)

/-- The bit (s, v, t, i, g). The tag i only provides independent copies, so that
two retained bits are distinct even if their automorphisms coincide. -/
@[ext] structure Bit where
  src : Block
  v : A
  dst : Block
  ne : src ≠ dst
  tag : I
  lab : Aut C.P

instance [Fintype A] [Fintype I] : Fintype C.Bit :=
  Fintype.ofInjective
    (fun b => (b.src,b.v,b.dst,b.tag,b.lab))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Bit.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

def proj (x : Set C.Bit) (s : Block) : Set A :=
  {v | ∃ b ∈ x, b.src = s ∧ b.v = v}
def test (b : C.Bit) (x : Set A) := C.core (b.lab.val ⁻¹' x)
def accepts (x : Set C.Bit) :=
  (∀ s, C.P (C.proj x s)) ∧ ∀ b ∈ x, C.test b (C.proj x b.dst)

theorem proj_mono {x y : Set C.Bit} (e : x ⊆ y) (s : Block) :
    C.proj x s ⊆ C.proj y s := by
  rintro v ⟨b,hb,h⟩
  exact ⟨b,e hb,h⟩

theorem down_accept : Lower C.accepts := fun _ _ e h =>
  ⟨fun s => C.nice.down (C.proj_mono e s) (h.1 s),
    fun b hb => C.down (preimage_mono (C.proj_mono e _)) (h.2 b (e hb))⟩

include C in
theorem hitIndex : Nonempty I := by
  obtain ⟨i,_⟩ := C.hit _ C.nice.bot
  exact ⟨i⟩

def dest (s : Block) (v : A) : Block :=
  if s = 0 ∧ v ≠ C.anchor then 1 else if s = 2 then 0 else 2

theorem dest_ne (s : Block) (v : A) : s ≠ C.dest s v := by
  unfold dest
  split
  · next h => rw [h.1]; decide
  · split
    · next h => rw [h]; decide
    · assumption

def keep (s : Block) (v : A) (i : I) : C.Bit :=
  ⟨s,v,C.dest s v,C.dest_ne s v,i,C.g i⟩

theorem keep_test (s : Block) (v : A) (i : I) (x : Set A) :
    C.test (C.keep s v i) x ↔ C.L i x := (C.label i x).symm

theorem acc_bot : C.accepts ∅ := by
  have eq (s : Block) : C.proj ∅ s = ∅ := by ext; simp [proj]
  exact ⟨fun s => by rw [eq]; exact C.nice.bot,fun _ h => h.elim⟩

theorem acc_top : ¬C.accepts univ := by
  obtain ⟨i⟩ := C.hitIndex
  have eq : C.proj univ 0 = univ := Set.eq_univ_of_forall fun v => ⟨C.keep 0 v i,trivial,rfl,rfl⟩
  exact fun h => C.nice.top (eq ▸ h.1 0)

def autId : Aut C.P := ⟨Equiv.refl _,fun _ => Iff.rfl⟩

def autMul (g h : Aut C.P) : Aut C.P :=
  ⟨g.val.trans h.val,fun x => (g.property (h.val ⁻¹' x)).trans (h.property x)⟩

def autInv (g : Aut C.P) : Aut C.P :=
  ⟨g.val.symm,fun x => by
    have q := g.property (g.val.symm ⁻¹' x)
    have e : g.val ⁻¹' (g.val.symm ⁻¹' x) = x := by ext; simp
    rw [e] at q
    exact q.symm⟩

variable (f : Equiv.Perm Block) (g : Block → Aut C.P) (k : Equiv.Perm I)

def move (b : C.Bit) : C.Bit :=
  ⟨f b.src,(g b.src).val b.v,f b.dst,f.injective.ne b.ne,k b.tag,C.autMul b.lab (g b.dst)⟩

theorem move_bij : Function.Bijective (C.move f g k) := by
  let rev := C.move f.symm (fun s => C.autInv (g (f.symm s))) k.symm
  have l : Function.LeftInverse rev (C.move f g k) := by
    intro b
    apply Bit.ext <;> simp [rev,move,autInv,autMul]
    apply Subtype.ext; ext; simp
  have r : Function.RightInverse rev (C.move f g k) := by
    intro b
    apply Bit.ext <;> simp [rev,move,autInv,autMul]
    apply Subtype.ext; ext; simp
  exact ⟨l.injective,r.surjective⟩

theorem proj_move (x : Set C.Bit) (s : Block) :
    C.proj (C.move f g k ⁻¹' x) s = (g s).val ⁻¹' C.proj x (f s) := by
  ext v
  constructor
  · rintro ⟨b,hb,rfl,rfl⟩
    exact ⟨C.move f g k b,hb,rfl,rfl⟩
  · rintro ⟨b,hb,hs,hv⟩
    obtain ⟨a,rfl⟩ := (C.move_bij f g k).2 b
    have he : a.src = s := f.injective hs
    subst s
    exact ⟨a,hb,rfl,(g _).val.injective hv⟩

theorem invariant (x : Set C.Bit) : C.accepts (C.move f g k ⁻¹' x) ↔ C.accepts x := by
  have e (b : C.Bit) : C.test b (C.proj (C.move f g k ⁻¹' x) b.dst) ↔
      C.test (C.move f g k b) (C.proj x (C.move f g k b).dst) := by
    rw [C.proj_move]
    rfl
  constructor
  · rintro ⟨p,t⟩
    constructor
    · intro s
      obtain ⟨s,rfl⟩ := f.surjective s
      exact ((g s).property _).mp (by rw [←C.proj_move f g k];exact p _)
    · intro b hb
      obtain ⟨a,rfl⟩ := (C.move_bij f g k).2 b
      exact (e a).mp (t a hb)
  · rintro ⟨p,t⟩
    exact ⟨fun s => by rw [C.proj_move];exact ((g s).property _).mpr (p _),
      fun b hb => (e b).mpr (t _ hb)⟩

theorem symm_accept : Symmetric C.accepts := by
  intro b c
  let p := Equiv.swap b.src c.src
  have np : p b.dst ≠ c.src := by
    have q : p b.src = c.src := Equiv.swap_apply_left _ _
    exact q ▸ p.injective.ne b.ne.symm
  let f := p.trans (Equiv.swap (p b.dst) c.dst)
  have fs : f b.src = c.src := by
    change Equiv.swap _ _ (p b.src) = _
    rw [show p b.src = c.src from Equiv.swap_apply_left _ _]
    exact Equiv.swap_apply_of_ne_of_ne np.symm c.ne
  have ft : f b.dst = c.dst := Equiv.swap_apply_left _ _
  obtain ⟨e,he,h⟩ := C.nice.sym b.v c.v
  let g : Block → Aut C.P := fun s => if s = b.src then ⟨e,h⟩
    else C.autMul (C.autInv b.lab) c.lab
  let k := Equiv.swap b.tag c.tag
  refine ⟨Equiv.ofBijective _ (C.move_bij f g k),?_,C.invariant f g k⟩
  change C.move f g k b = c
  apply Bit.ext
  · exact fs
  · simp [move,g,he]
  · exact ft
  · exact Equiv.swap_apply_left _ _
  · apply Subtype.ext
    ext a
    simp [move,autMul,autInv,g,b.ne.symm]

theorem nice_accept : Nice C.accepts :=
  ⟨C.down_accept,C.acc_bot,C.acc_top,C.symm_accept⟩
end Cover
end
end UP
