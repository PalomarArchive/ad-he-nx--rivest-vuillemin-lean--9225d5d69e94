module

public import UP0693.Rank

@[expose] public section

/-!
The families Lᵢ with their weights, and the sets Eᵢ of Lemma 5, which are
called 'holes i' here. The label ∗ has the weight 0.
-/
namespace UP
open Set
open scoped Classical
noncomputable section
variable {A I : Type}

abbrev Aut (P : Family A) := {e : Equiv.Perm A // ∀ x, P (e ⁻¹' x) ↔ P x}

def minimalAt (L : I → Family A) (r : I → ℕ) (i : I) (x : Set A) :=
  L i x ∧ ∀ j, r j < r i → ¬L j x

def Off (u x y : Set A) := ∀ j, j ∉ u → (j ∈ x ↔ j ∈ y)

structure Cover (A I : Type) where
  P : Family A
  nice : Nice P
  core : Family A
  down : Lower core
  g : I → Aut P
  L : I → Family A
  label : ∀ i x, L i x ↔ core ((g i).val ⁻¹' x)
  sub : ∀ i x, L i x → P x
  hit : ∀ x, P x → ∃ i, L i x
  anchor : A
  common : ∀ i, L i {anchor}
  r : I → ℕ
  holes : I → Set A
  spare : ∀ i x, ∃ b ∈ holes i, ∀ y z, Off (holes i) x y →
    minimalAt L r i y → Away b y z → ∀ j, r j ≤ r i → (L j y ↔ L j z)

namespace Ranking
variable {P : Family A} (R : Ranking P)
abbrev Idx := Option (Top R)
abbrev Vtx := R.Idx × A
def D (w : A) : R.Idx → Set A
  | none => {w}
  | some a => a.val
def pivot (w : A) : R.Idx → A
  | none => w
  | some a => R.p a.val
theorem pivot_mem (w : A) (j : R.Idx) : R.pivot w j ∈ R.D w j := by
  cases j with
  | none => exact rfl
  | some a => exact a.property.2

def Base (w : A) : Family R.Vtx :=
  fun x => Join R.Idx P x ∧ ∃ j, row x j ⊆ R.D w j

theorem baseDown (d : Nice P) (w : A) : Lower (R.Base w) := by
  rintro x y e ⟨h,j,k⟩
  exact ⟨(d.join _).down e h,j,Subset.trans (preimage_mono e) k⟩

def iso (d : Nice P) (w : A) (a : Top R) : Aut P :=
  let q := d.sym w (R.p a.val)
  ⟨q.choose,q.choose_spec.2⟩

def localMap (d : Nice P) (w : A) (a : Top R) (k : R.Idx) : Equiv.Perm A :=
  if k = none then (R.iso d w a).val else Equiv.refl A

theorem iso_join (d : Nice P) (w : A) (a : Top R) :
    ∀ x, Join R.Idx P ((Equiv.prodShear (Equiv.swap none (some a))
      (R.localMap d w a)) ⁻¹' x) ↔ Join R.Idx P x := by
  have inv (k : R.Idx) (y : Set A) : P (R.localMap d w a k ⁻¹' y) ↔ P y := by
    unfold localMap
    split
    · exact (R.iso d w a).property y
    · rfl
  intro x
  constructor
  · intro h k
    obtain ⟨l,rfl⟩ := (Equiv.swap none (some a)).surjective k
    exact (inv l _).mp (h l)
  · exact fun h k => (inv k _).mpr (h (Equiv.swap none (some a) k))

def rot (d : Nice P) (w : A) : R.Idx → Aut (Join R.Idx P)
  | none => ⟨Equiv.refl _,fun _ => Iff.rfl⟩
  | some a => ⟨Equiv.prodShear (Equiv.swap none (some a)) (R.localMap d w a),
      R.iso_join d w a⟩

def L (d : Nice P) (w : A) (i : R.Idx) (x : Set R.Vtx) :=
  R.Base w ((R.rot d w i).val ⁻¹' x)
def rank : R.Idx → ℕ
  | none => 0
  | some a => R.r a.val + 1
def holes (w : A) : R.Idx → Set R.Vtx
  | none => {z | z.2 = R.pivot w z.1}
  | some a => {(none,R.p a.val)}

variable (d : Nice P) (w : A)
theorem inside (i : R.Idx) (x : Set R.Vtx) (h : R.L d w i x) : Join R.Idx P x :=
  ((R.rot d w i).property x).mp h.1

theorem at_top {x : Set R.Vtx} {a : Top R} (h : Join R.Idx P x)
    (q : row x none ⊆ a.val) : R.L d w (some a) x := by
  refine ⟨((R.rot d w _).property _).mpr h,some a,?_⟩
  change row ((Equiv.prodShear (Equiv.swap none (some a)) (R.localMap d w a)) ⁻¹' x)
      (some a) ⊆ a.val
  rw [row_shear,Equiv.swap_apply_right]
  simpa [localMap] using q

def Clear (x : Set R.Vtx) : Prop := ∀ a : Top R, ¬ row x (some a) ⊆ a.val

theorem only_top {x : Set R.Vtx} {a : Top R} (c : R.Clear x)
    (h : R.L d w (some a) x) : row x none ⊆ a.val := by
  obtain ⟨k,s⟩ := h.2
  change row ((Equiv.prodShear (Equiv.swap none (some a)) (R.localMap d w a)) ⁻¹' x)
      k ⊆ R.D w k at s
  rw [row_shear] at s
  cases k with
  | none =>
    rw [Equiv.swap_apply_left] at s
    apply False.elim
    apply c a
    intro b hb
    let e := (R.iso d w a).val
    have eq : e.symm b = w := by
      apply s
      change e (e.symm b) ∈ row x (some a)
      simpa using hb
    have a1 : e w = R.p a.val := (d.sym w (R.p a.val)).choose_spec.1
    have a2 : b = R.p a.val := by rw [←a1,←eq,Equiv.apply_symm_apply]
    exact a2.symm ▸ a.property.2
  | some b =>
    by_cases q : b = a
    · subst b
      simpa [localMap,D] using s
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [q])] at s
      exact (c b (by simpa [localMap,D] using s)).elim

theorem available (x : Set R.Vtx) (hx : Join R.Idx P x) : ∃ i, R.L d w i x :=
  ⟨some (R.lid (hx none)), R.at_top d w hx (R.lid_sub _)⟩

theorem single [Fintype A] (c : Cut P) (i : R.Idx) : R.L d w i {(none,w)} := by
  have ok : Join R.Idx P {(none,w)} := fun _ =>
    d.down (fun _ h => congrArg Prod.snd h) (d.single w c)
  refine ⟨((R.rot d w i).property _).mpr ok,none,?_⟩
  cases i with
  | none => exact fun _ h => congrArg Prod.snd h
  | some a =>
    intro b hb
    change Equiv.prodShear (Equiv.swap none (some a)) (R.localMap d w a) (none,b) =
      (none,w) at hb
    simp at hb


theorem row_fixed {x y : Set R.Vtx} {i : R.Idx} {b : A}
    (h : Away (i,b) x y) (j : R.Idx) (ne : j ≠ i) : row x j = row y j :=
  Set.ext fun _ => h _ (fun q => ne (congrArg Prod.fst q))

theorem spare_base [Fintype A] (c : Cut P) (x : Set R.Vtx) :
    ∃ b ∈ R.holes w none, ∀ y z, Off (R.holes w none) x y →
      minimalAt (R.L d w) R.rank none y → Away b y z →
      ∀ j, R.rank j ≤ R.rank none → (R.L d w j y ↔ R.L d w j z) := by
  have stable (y : Set R.Vtx) (h : Off (R.holes w none) x y) (i : R.Idx) :
      row x i ⊆ R.D w i ↔ row y i ⊆ R.D w i := by
    constructor
    · intro s a ha
      by_cases q : a = R.pivot w i
      · exact q.symm ▸ R.pivot_mem w i
      · exact s ((h (i,a) q).mpr ha)
    · intro s a ha
      by_cases q : a = R.pivot w i
      · exact q.symm ▸ R.pivot_mem w i
      · exact s ((h (i,a) q).mp ha)
  by_cases q : ∃ i, row x i ⊆ R.D w i
  · obtain ⟨i,hi⟩ := q
    refine ⟨(i,R.pivot w i),rfl,?_⟩
    intro y z h m e j le
    cases j with
    | some a => simp [rank] at le
    | none =>
      have s := (stable y h i).mp hi
      have t : row z i ⊆ R.D w i := by
        intro a ha
        by_cases f : a = R.pivot w i
        · exact f.symm ▸ R.pivot_mem w i
        · exact s ((e (i,a) (by simp [f])).mpr ha)
      have p : P (R.D w i) := by
        cases i with
        | none => exact d.single w c
        | some a => exact a.property.1
      refine iff_of_true m.1 ⟨?_,i,t⟩
      change Join R.Idx P z
      intro k
      by_cases a : k = i
      · subst k; exact d.down t p
      · rw [←R.row_fixed e k a]
        exact R.inside d w _ _ m.1 k
  · refine ⟨(none,w),rfl,?_⟩
    intro y z h m
    obtain ⟨j,hj⟩ := m.1.2
    exact (q ⟨j,(stable y h j).mpr hj⟩).elim

theorem spare_top (hw : R.p ∅ = w) (a : Top R) (y z : Set R.Vtx)
    (m : minimalAt (R.L d w) R.rank (some a) y)
    (e : Away (none,R.p a.val) y z) :
    ∀ j, R.rank j ≤ R.rank (some a) → (R.L d w j y ↔ R.L d w j z) := by
  have jy := R.inside d w _ _ m.1
  have cy : R.Clear y := fun b h => m.2 none (Nat.zero_lt_succ _) ⟨jy,some b,h⟩
  have cz : R.Clear z := by
    intro b s
    rw [←R.row_fixed e (some b) (by simp)] at s
    exact cy b s
  have sy := R.only_top d w cy m.1
  have ra : R.r a.val ≤ R.r (row y none) := by
    apply Nat.le_of_not_gt
    intro lt
    apply m.2 (some (R.lid (jy none)))
    · simpa only [rank,R.lid_rank,Nat.succ_lt_succ_iff] using lt
    · exact R.at_top d w jy (R.lid_sub _)
  have pa := (R.strict (jy none) a.property.1 sy ra).1
  have u : Away (R.p (row y none)) (row y none) (row z none) := by
    rw [←pa]
    exact fun k hk => e (none,k) (by simp [hk])
  obtain ⟨pz,pq,rq⟩ := R.free (jy none) u
  have jz : Join R.Idx P z := by
    intro k
    by_cases q : k = none
    · subst k; exact pz
    · rw [←R.row_fixed e k q]
      exact jy k
  have preserve (b : Top R) (lb : R.r b.val ≤ R.r a.val) :
      row y none ⊆ b.val ↔ row z none ⊆ b.val := by
    constructor
    · intro s k hk
      by_cases q : k = R.p (row y none)
      · have p := (R.strict (jy none) b.property.1 s (lb.trans ra)).1
        rw [q,←p]
        exact b.property.2
      · exact s ((u _ q).mpr hk)
    · intro s k hk
      by_cases q : k = R.p (row y none)
      · have p := (R.strict pz b.property.1 s (by rw [rq];exact lb.trans ra)).1
        rw [q,←pq,←p]
        exact b.property.2
      · exact s ((u _ q).mp hk)
  intro j le
  cases j with
  | none =>
    have h : ¬R.L d w none z := by
      rintro ⟨_,j,hj⟩
      cases j with
      | some b => exact cz b hj
      | none =>
        have sb : row z none ⊆ {w} := hj
        have nb := m.2 none (Nat.zero_lt_succ _)
        have az : Away (R.p ∅) ∅ (row z none) := by
          rw [hw]
          exact fun k kn => iff_of_false (by simp) (fun h => kn (sb h))
        have py : R.p (row y none) = w := pq.symm.trans ((R.free d.bot az).2.1.trans hw)
        apply nb
        refine ⟨jy,none,?_⟩
        change row y none ⊆ {w}
        intro k hk
        by_cases f : k = w
        · exact f
        · exact sb ((u k (by rw [py];exact f)).mp hk)
    exact iff_of_false (m.2 none (Nat.zero_lt_succ _)) h
  | some b =>
    have k := preserve b (Nat.le_of_succ_le_succ le)
    exact ⟨fun h => R.at_top d w jz (k.mp (R.only_top d w cy h)),
      fun h => R.at_top d w jy (k.mpr (R.only_top d w cz h))⟩


def make [Fintype A] (c : Cut P) : Cover R.Vtx R.Idx where
  P := Join R.Idx P
  nice := d.join _
  core := R.Base (R.p ∅)
  down := R.baseDown d _
  g := R.rot d (R.p ∅)
  L := R.L d (R.p ∅)
  label := fun _ _ => Iff.rfl
  sub := R.inside d _
  hit := R.available d _
  anchor := (none,R.p ∅)
  common := R.single d _ c
  r := R.rank
  holes := R.holes (R.p ∅)
  spare := by
    rintro (_|a) x
    · exact R.spare_base d _ c x
    · exact ⟨_,rfl,fun y z _ => R.spare_top d _ rfl a y z⟩

end Ranking
theorem hasCover (s : ExistsSeed) :
    ∃ (A I : Type) (_ : Fintype A) (_ : Fintype I), Nonempty (Cover A I) := by
  obtain ⟨A,f,P,d,c⟩ := s
  letI := d.nonempty
  obtain ⟨u⟩ := c.coarse
  let R := u.refine
  exact ⟨R.Vtx,R.Idx,inferInstance,inferInstance,⟨R.make d c⟩⟩
end
end UP
