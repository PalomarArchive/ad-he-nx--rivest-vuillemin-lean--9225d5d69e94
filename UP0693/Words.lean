module

public import UP0693.Cuts

@[expose] public section

/-!
Bit j of a word is 1 if the subset encoded by j belongs to the family. A box
consists of all subsets between two given ones. The computations are
equalities of natural numbers and are carried out by the kernel.
-/
namespace UP.Words
open Set
abbrev V := Fin 13
def faces (a : ℕ) : Set V := {i | a.testBit i.val}
noncomputable section
open Classical

def code (x : Set V) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^n * (if ∃ i ∈ x, (i : V).val = n then 1 else 0) + code x n

theorem bound (x : Set V) (n : ℕ) : code x n < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code, pow_succ]
    split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega

theorem decode (x : Set V) {n : ℕ} (h : n ≤ 13) (i : V) (hi : i.val < n) :
    (code x n).testBit i.val = true ↔ i ∈ x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [code, Nat.testBit_two_pow_mul_add _ (bound x n)]
    split
    · exact ih (by omega) (by omega)
    · have eq : n = i.val := by omega
      subst n
      simp only [Nat.sub_self, Nat.testBit_zero]
      have e : (∃ j ∈ x, (j : V).val = i.val) ↔ i ∈ x := by simp [Fin.val_inj]
      by_cases q : i ∈ x <;> simp [e,q]

theorem invert (x : Set V) : faces (code x 13) = x :=
  Set.ext fun i => decode x le_rfl i i.isLt

def holds (w : ℕ) : Family V := fun x => w.testBit (code x 13) = true

end
def box (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 =>
    let w := box a b i
    (if a.testBit i then 0 else w) ||| (if b.testBit i then w <<< (2^i) else 0)

theorem boxBound (a b i : ℕ) : box a b i < 2^(2^i) := by
  induction i with
  | zero => simp [box]
  | succ i ih =>
    rw [box, pow_succ (2:ℕ) i, Nat.mul_two]
    apply Nat.or_lt_two_pow <;> rw [pow_add]
    · split
      · exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      · exact lt_of_lt_of_le ih (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · split
      · rw [Nat.shiftLeft_eq]
        exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
      · exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)

theorem boxSpec (a b : ℕ) (x : Set V) {n : ℕ} (h : n ≤ 13) :
    (box a b n).testBit (code x n) = true ↔
      ∀ i : V, i.val < n → (i ∈ faces a → i ∈ x) ∧ (i ∈ x → i ∈ faces b) := by
  induction n with
  | zero => simp [box,code]
  | succ n ih =>
    have hl := bound x n
    have hu := boxBound a b n
    have r := ih (by omega)
    let k : V := ⟨n,by omega⟩
    have eq : (∃ i ∈ x, (i : V).val = n) ↔ k ∈ x := by
      exact ⟨fun ⟨i,hi,e⟩ => (show i = k from Fin.ext e) ▸ hi, fun a => ⟨k,a,rfl⟩⟩
    have aux : (box a b (n+1)).testBit (code x (n+1)) = true ↔
        (box a b n).testBit (code x n) = true ∧
        (k ∈ faces a → k ∈ x) ∧ (k ∈ x → k ∈ faces b) := by
      rw [box, code, Nat.testBit_or]
      have z : (box a b n).testBit (2^n + code x n) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hu
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
      by_cases q : k ∈ x <;> cases ha : a.testBit n <;> cases hb : b.testBit n <;>
        simp [eq,q,faces,k,ha,hb,z, Nat.testBit_shiftLeft, Nat.not_le.mpr hl] at *
    rw [aux,r]
    constructor
    · rintro ⟨p,q⟩ i hi
      by_cases u : i.val < n
      · exact p i u
      · have : i = k := Fin.ext (by show i.val = n; omega)
        exact this.symm ▸ q
    · intro p
      exact ⟨fun i hi => p i (by omega), p k (Nat.lt_succ_self _)⟩

theorem box_iff (a b : ℕ) (x : Set V) :
    holds (box a b 13) x ↔ faces a ⊆ x ∧ x ⊆ faces b := by
  rw [holds,boxSpec _ _ _ (by decide)]
  exact ⟨fun h => ⟨fun i => (h i i.isLt).1,fun i => (h i i.isLt).2⟩,
    fun h i _ => ⟨@h.left i,@h.right i⟩⟩



theorem zeros : faces 0 = ∅ := by ext; simp [faces]
theorem ones : faces 8191 = univ := by
  change faces (2^13-1) = univ
  ext i
  simpa only [faces,mem_setOf_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,
    iff_true,mem_univ] using i.isLt

theorem subword {w u : ℕ} (h : w &&& u = w) (x : Set V) (a : holds w x) : holds u x := by
  have b : holds (w &&& u) x := h.symm ▸ a
  exact (Bool.and_eq_true _ _ |>.mp (by simpa only [holds,Nat.testBit_and] using b)).2

def Solid (P : Family V) := ∀ B : Type, Simple (Ghost B P)
theorem solid_transfer {P Q : Family V} (d : Lower P) (e : Lower Q)
    (s : Step P Q ∨ Step Q P) (g : Solid P) : Solid Q := by
  intro B
  exact (g B).transfer (d.ghost B) (e.ghost B)
    (s.elim (fun a => .inl (a.ghost B)) (fun a => .inr (a.ghost B)))

def flip (w a i : ℕ) := w ^^^ box a (a ||| 2^i) 13

theorem flip_iff (w a i : ℕ) (x : Set V) :
    holds (flip w a i) x ↔
      (holds w x ↔ ¬ (faces a ⊆ x ∧ x ⊆ faces (a ||| 2^i))) := by
  rw [←box_iff]
  unfold holds flip
  rw [Nat.testBit_xor]
  cases w.testBit (code x 13) <;> cases (box a (a ||| 2^i) 13).testBit (code x 13) <;> simp

theorem pairCut (a i : ℕ) (h : i < 13) (z : a.testBit i = false) :
    Cut (fun x => faces a ⊆ x ∧ x ⊆ faces (a ||| 2^i)) := by
  refine .cone ⟨i,h⟩ ?_
  rintro x y ⟨l,r⟩ e
  constructor
  · intro j hj
    have ne : j ≠ ⟨i,h⟩ := by
      rintro rfl
      simp [faces,z] at hj
    exact (e j ne).mp (l hj)
  · intro j hj
    by_cases q : j = ⟨i,h⟩
    · simp [q,faces,Nat.testBit_two_pow]
    · exact r ((e j q).mpr hj)

def checkMove (w a i : ℕ) : Bool :=
  let b := a ||| 2^i
  let v := flip w a i
  let low := box 0 b 13
  (decide (i < 13) && !a.testBit i) &&
    (((w &&& v == w) && (low &&& v == low)) ||
     ((v &&& w == v) && (box a 8191 13 &&& v == 0)))

private theorem add_logic {A B C : Prop} (h : B ↔ (A ↔ ¬C)) (s : A → B) :
    C ↔ B ∧ ¬A := by tauto
private theorem del_logic {A B C : Prop} (h : B ↔ (A ↔ ¬C)) (s : B → A) :
    C ↔ A ∧ ¬B := by tauto
theorem move_ok {w a i : ℕ} (ok : checkMove w a i) (d : Lower (holds w)) :
    Lower (holds (flip w a i)) ∧ (Solid (holds (flip w a i)) → Solid (holds w)) := by
  simp only [checkMove,Bool.and_eq_true, decide_eq_true_eq,Bool.not_eq_true',
    Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨hi,hz⟩,ok⟩ := ok
  have c := pairCut a i hi hz
  let v := flip w a i
  have f := flip_iff w a i
  rcases ok with ⟨inc,low⟩ | ⟨inc,high⟩
  · have sub := subword inc
    have dv : Lower (holds v) := by
      intro x y le hy
      by_cases hw : holds w y
      · exact sub x (d le hw)
      have s : faces a ⊆ y ∧ y ⊆ faces (a ||| 2^i) := by
        exact (add_logic (f y) (sub y)).mpr ⟨hy,hw⟩
      apply subword low
      rw [box_iff,zeros]
      exact ⟨empty_subset _,le.trans s.2⟩
    have st : Step (holds w) (holds v) := by
      refine ⟨sub, c.congr ?_⟩
      intro x
      exact add_logic (f x) (sub x)
    exact ⟨dv, solid_transfer dv d (.inr st)⟩
  · have sub := subword inc
    have dv : Lower (holds v) := by
      intro x y le hy
      have hw := d le (sub y hy)
      apply (f x).mpr
      refine iff_of_true hw ?_
      intro h
      have b : holds (box a 8191 13) y := (box_iff ..).mpr
        ⟨h.1.trans le, by rw [ones]; exact subset_univ y⟩
      have z : holds (box a 8191 13 &&& v) y := by
        simpa only [holds,Nat.testBit_and,Bool.and_eq_true] using And.intro b hy
      change box a 8191 13 &&& v = 0 at high
      rw [high] at z
      simp [holds] at z
    have st : Step (holds v) (holds w) := by
      refine ⟨sub, c.congr ?_⟩
      intro x
      exact del_logic (f x) (sub x)
    exact ⟨dv,solid_transfer dv d (.inl st)⟩

abbrev Moves := List (ℕ × ℕ)
def run : ℕ → Moves → Bool
  | w, [] => w == 0
  | w, (a,i)::t => checkMove w a i && run (flip w a i) t

theorem run_ok {w : ℕ} {t : Moves} (d : Lower (holds w)) (h : run w t) : Solid (holds w) := by
  induction t generalizing w with
  | nil =>
    simp [run] at h
    subst w
    exact fun _ => .done (.empty (fun _ x => by simpa [holds] using x.1))
  | cons m t ih =>
    obtain ⟨a,i⟩ := m
    obtain ⟨ok,r⟩ := Bool.and_eq_true _ _ |>.mp h
    have e := move_ok ok d
    exact e.2 (ih e.1 r)

end UP.Words
