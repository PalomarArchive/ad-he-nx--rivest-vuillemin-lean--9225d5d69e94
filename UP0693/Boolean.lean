module

public import UP0693.Iteration
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Lattice

@[expose] public section

namespace UP
open Set
open scoped Classical
noncomputable section

abbrev Boolean (m : ℕ) := (Fin m → Bool) → Bool
variable {m : ℕ}
def Nonconstant (f : Boolean m) := ∃ x y, f x ≠ f y

/-- Some group of permutations of the coordinates is transitive and leaves f
invariant. -/
def WeaklySymmetric (f : Boolean m) :=
  ∃ G : Subgroup (Equiv.Perm (Fin m)),
    (∀ i j, ∃ σ ∈ G, σ i = j) ∧ (∀ σ ∈ G, ∀ x, f (x ∘ σ) = f x)

def stabilizer (f : Boolean m) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {σ | ∀ x, f (x ∘ σ) = f x}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    exact (hb (x ∘ a)).trans (ha x)
  inv_mem' := by
    intro a ha x
    have e : (x ∘ ⇑a⁻¹) ∘ a = x := by ext; simp
    exact (ha _).symm.trans (congrArg f e)

namespace Tree
variable {A B : Type}

def run (t : Tree A) (x : A → Bool) : Bool := t.eval {i | x i = true}

@[simp] theorem run_leaf (b : Bool) (x : A → Bool) : (leaf b).run x = b := rfl
@[simp] theorem run_ask (i : A) (l r : Tree A) (x : A → Bool) :
    (ask i l r).run x = if x i then r.run x else l.run x := by
  simp [run,eval]

def reject (e : A → B) : Tree A → Tree B
  | leaf b => leaf (!b)
  | ask i l r => ask (e i) (reject e l) (reject e r)

theorem depth_reject (e : A → B) (t : Tree A) : (t.reject e).depth = t.depth := by
  induction t <;> simp_all [reject,depth]

theorem run_reject (e : A → B) (t : Tree A) (x : B → Bool) :
    (t.reject e).run x = !(t.eval {a | x (e a) = true}) := by
  induction t with
  | leaf b => rfl
  | ask i l r p q =>
    simp only [reject,run_ask,p,q,eval,mem_setOf_eq]
    split <;> rfl

/-- Read all positions of the list and record the answers. -/
def full (f : (A → Bool) → Bool) : List A → (A → Bool) → Tree A
  | [], x => leaf (f x)
  | i::l, x => ask i (full f l (Function.update x i false))
                      (full f l (Function.update x i true))

theorem full_depth (f : (A → Bool) → Bool) (l : List A) (x : A → Bool) :
    (full f l x).depth = l.length := by
  induction l generalizing x <;> simp_all [full,depth]

theorem full_run (f : (A → Bool) → Bool) (l : List A) (x y : A → Bool)
    (h : ∀ i, i ∉ l → x i = y i) : (full f l x).run y = f y := by
  induction l generalizing x with
  | nil =>
    have : x = y := funext fun i => h i (by simp)
    subst x
    rfl
  | cons i l ih =>
    have e : (full f l (Function.update x i (y i))).run y = f y := by
      apply ih
      intro j hj
      by_cases ji : j = i
      · subst j; simp
      · simp [ji,h j (by simp [ji,hj])]
    rw [full,run_ask]
    cases q : y i <;> simp [q] at e ⊢ <;> exact e
end Tree

def Computes (t : Tree (Fin m)) (f : Boolean m) := ∀ x, t.run x = f x
def depths (f : Boolean m) : Set ℕ := {d | ∃ t, Computes t f ∧ t.depth = d}
def D (f : Boolean m) : ℕ := sInf (depths f)

theorem full_tree (f : Boolean m) :
    ∃ t : Tree (Fin m), Computes t f ∧ t.depth = m := by
  refine ⟨Tree.full f (List.finRange m) (fun _ => false),fun y => ?_,by simp [Tree.full_depth]⟩
  apply Tree.full_run
  exact fun i h => (h (List.mem_finRange i)).elim

theorem D_attained (f : Boolean m) : ∃ t, Computes t f ∧ t.depth = D f :=
  Nat.sInf_mem (s := depths f) ⟨m,full_tree f⟩

theorem D_le {t : Tree (Fin m)} {f : Boolean m} (h : Computes t f) : D f ≤ t.depth :=
  Nat.sInf_le (s := depths f) ⟨t,h,rfl⟩

theorem D_le_m (f : Boolean m) : D f ≤ m := Nat.sInf_le (s := depths f) (full_tree f)

def Required (f : Boolean m) := Nonconstant f ∧ Monotone f ∧ WeaklySymmetric f

theorem ExampleAt.asBoolean {n d : ℕ} (a : ExampleAt n d) :
    ∃ f : Boolean n, Required f ∧ D f ≤ d := by
  obtain ⟨A,fa,h,t,ht,p⟩ := a
  let e := Fintype.equivFinOfCardEq h
  let S (x : Fin n → Bool) : Set A := {i | x (e i) = true}
  let f : Boolean n := (t.reject e).run
  have spec (x) : f x = true ↔ ¬t.eval (S x) = true := by
    simp [f,S,Tree.run_reject]
  refine ⟨f,⟨?_,?_,?_⟩,le_trans (D_le (t := t.reject e) (fun _ => rfl)) ?_⟩
  · have zero : S (fun _ => false) = ∅ := by ext; simp [S]
    have one : S (fun _ => true) = univ := by ext; simp [S]
    refine ⟨fun _ => false,fun _ => true,fun q => ?_⟩
    have h1 := (spec (fun _ => true)).mpr (by rw [one];exact p.top)
    exact (spec _).mp (q.trans h1) (by rw [zero];exact p.bot)
  · intro x y le
    apply Bool.le_iff_imp.mpr
    rw [spec,spec]
    exact fun hx hy => hx (p.down (fun i a => Bool.le_iff_imp.mp (le (e i)) a) hy)
  · refine ⟨stabilizer f,?_,fun _ h => h⟩
    intro i j
    obtain ⟨g,hg,k⟩ := p.sym (e.symm i) (e.symm j)
    let σ := (e.symm.trans g).trans e
    refine ⟨σ,?_,by simp [σ,hg]⟩
    intro x
    have eq : S (x ∘ σ) = g ⁻¹' S x := by ext; simp [S,σ]
    rw [Bool.eq_iff_iff,spec,spec,eq]
    exact not_congr (k _)
  · rw [Tree.depth_reject]
    exact ht

/-- The first statement of Theorem 1. -/
theorem UP0693_counterexample :
    ∃ m : ℕ, 1 < m ∧ ∃ f : (Fin m → Bool) → Bool,
      Nonconstant f ∧ Monotone f ∧ WeaklySymmetric f ∧ D f ≤ m - 1 := by
  obtain ⟨m,hm,a⟩ := construction
  obtain ⟨f,⟨n,p,g⟩,d⟩ := a.asBoolean
  exact ⟨m,hm,f,n,p,g,d⟩

theorem not_UP0693 :
    ¬ (∀ (m : ℕ) (f : (Fin m → Bool) → Bool),
      Nonconstant f → Monotone f → WeaklySymmetric f → D f = m) := by
  intro conjecture
  obtain ⟨m,hm,f,n,p,g,d⟩ := UP0693_counterexample
  have := conjecture m f n p g
  omega

end
end UP
