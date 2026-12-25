module

public import UP0693.Algorithm
public import UP0693.Seed

@[expose] public section

namespace UP
open Set
open scoped Classical
noncomputable section
variable {A B : Type}

/-- The set of blocks that are rejected by Q. It is increasing in x if Q is a
lower family. -/
def flags (Q : Family B) (x : Set (A × B)) : Set A := {a | ¬Q (row x a)}

theorem Nice.compose {P : Family A} {Q : Family B} (p : Nice P) (q : Nice Q) :
    Nice (fun x => P (flags Q x)) := by
  constructor
  · intro x y le a
    exact p.down (fun i hn b => hn (q.down (preimage_mono le) b)) a
  · have eq : flags Q (∅ : Set (A × B)) = ∅ :=
      Set.ext fun _ => iff_of_false (fun h => h q.bot) (by simp)
    rw [eq]; exact p.bot
  · have eq : flags Q (univ : Set (A × B)) = univ := eq_univ_of_forall (fun _ => q.top)
    rw [eq]; exact p.top
  · rintro ⟨i,u⟩ ⟨j,v⟩
    obtain ⟨e,he,se⟩ := p.sym i j
    obtain ⟨g,hg,sg⟩ := q.sym u v
    refine ⟨Equiv.prodCongr e g,by simp [he,hg],?_⟩
    intro x
    have eq : flags Q ((Equiv.prodCongr e g) ⁻¹' x) = e ⁻¹' flags Q x :=
      Set.ext fun k => not_congr (sg (row x (e k)))
    dsimp only
    rw [eq]
    exact se _

namespace Tree
/-- Run the inner tree on block i, and go on with l if it accepts and with r if
it rejects. An accepted block gives the value 0 to the outer function. -/
def plug (i : A) (l r : Tree (A × B)) : Tree B → Tree (A × B)
  | leaf b => if b then l else r
  | ask j x y => ask (i,j) (plug i l r x) (plug i l r y)

theorem plug_eval (i : A) (l r : Tree (A × B)) (t : Tree B) (x : Set (A × B)) :
    (plug i l r t).eval x = if t.eval (row x i) then l.eval x else r.eval x := by
  induction t with
  | leaf b => cases b <;> rfl
  | ask j a b p q =>
    simp only [plug,eval,p,q]
    change (if (i,j) ∈ x then _ else _) = (if
      (if (i,j) ∈ x then eval b (row x i) else eval a (row x i)) = true then _ else _)
    split <;> rfl

theorem plug_bound (i : A) (l r : Tree (A × B)) (t : Tree B) :
    (plug i l r t).depth ≤ max l.depth r.depth + t.depth := by
  induction t with
  | leaf b => cases b <;> simp [plug,depth]
  | ask j a b p q =>
    simp only [plug,depth]
    omega

def compose (s : Tree B) : Tree A → Tree (A × B)
  | leaf b => leaf b
  | ask i l r => plug i (compose s l) (compose s r) s

theorem compose_eval (s : Tree B) (t : Tree A) (x : Set (A × B)) :
    (compose s t).eval x = t.eval (flags (fun y => s.eval y = true) x) := by
  induction t with
  | leaf b => rfl
  | ask i l r a b =>
    simp only [compose,plug_eval,eval,a,b]
    by_cases h : s.eval (row x i) = true <;> simp [flags,h]

theorem compose_bound (s : Tree B) (t : Tree A) :
    (compose s t).depth ≤ t.depth * s.depth := by
  induction t with
  | leaf b => simp [compose,depth]
  | ask i l r a b =>
    rw [compose,depth,Nat.succ_mul]
    apply le_trans (plug_bound ..)
    exact Nat.add_le_add_right (max_le
      (le_trans a (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (le_trans b (Nat.mul_le_mul_right _ (le_max_right _ _)))) _
end Tree

def ExampleAt (n d : ℕ) :=
  ∃ (A : Type) (_ : Fintype A), Fintype.card A = n ∧
    ∃ t : Tree A, t.depth ≤ d ∧ Nice (fun x => t.eval x = true)

theorem ExampleAt.mul {n d k b : ℕ} (a : ExampleAt n d) (c : ExampleAt k b) :
    ExampleAt (n*k) (d*b) := by
  obtain ⟨A,fa,ca,t,ht,p⟩ := a
  obtain ⟨B,fb,cb,s,hs,q⟩ := c
  refine ⟨A × B,inferInstance,by rw [Fintype.card_prod,ca,cb],Tree.compose s t,
    le_trans (Tree.compose_bound s t) (Nat.mul_le_mul ht hs),?_⟩
  simp only [Tree.compose_eval]
  exact p.compose q

theorem ExampleAt.iterate {m d : ℕ} (a : ExampleAt m d) (j : ℕ) (hj : 1 ≤ j) :
    ExampleAt (m^j) (d^j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases q : j = 0
    · simpa [q] using a
    · rw [pow_succ,pow_succ]
      exact (ih (by omega)).mul a

theorem construction : ∃ m : ℕ, 1 < m ∧ ExampleAt m (m-1) := by
  obtain ⟨A,I,fa,fi,⟨C⟩⟩ := hasCover Seed.seed
  obtain ⟨t,lt,e⟩ := C.wins
  refine ⟨Fintype.card C.Bit,?_,C.Bit,inferInstance,rfl,t,by omega,?_⟩
  · obtain ⟨i⟩ := C.hitIndex
    exact Fintype.one_lt_card_iff.mpr ⟨C.keep 0 C.anchor i,C.keep 1 C.anchor i,
      fun h => (show (0:Block) ≠ 1 by decide) (congrArg Cover.Bit.src h)⟩
  · rw [show (fun x => t.eval x = true) = C.accepts from funext fun x => propext (e x)]
    exact C.nice_accept

end
end UP
