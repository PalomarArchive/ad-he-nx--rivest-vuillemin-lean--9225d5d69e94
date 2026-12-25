module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The Rivest–Vuillemin conjecture for monotone Boolean functions

At a query node the two subtrees correspond to a negative and a positive
answer, respectively. All inputs are allowed, and depth counts queries
in the worst case. The order on inputs is the pointwise order on bits.
-/

@[expose] public section

namespace UP
open Set
open scoped Classical
noncomputable section

/-- Deterministic decision trees. Both branches count towards the depth, even if
one of them cannot be reached. -/
inductive Tree (A : Type)
  | leaf (b : Bool)
  | ask (i : A) (no yes : Tree A)

variable {A : Type}
/-- Evaluate on the set of coordinates with value true. -/
def Tree.eval : Tree A → Set A → Bool
  | .leaf b, _ => b
  | .ask i l r, x => if i ∈ x then r.eval x else l.eval x

/-- Maximum number of queries on a root-to-leaf path. -/
def Tree.depth : Tree A → ℕ
  | .leaf _ => 0
  | .ask _ l r => max l.depth r.depth + 1

/-- A Boolean function on m bits. -/
abbrev Boolean (m : ℕ) := (Fin m → Bool) → Bool
variable {m : ℕ}

/-- The function takes both values. -/
def Nonconstant (f : Boolean m) := ∃ x y, f x ≠ f y

/-- Some group of permutations of the coordinates is transitive and leaves f
invariant. -/
def WeaklySymmetric (f : Boolean m) :=
  ∃ G : Subgroup (Equiv.Perm (Fin m)),
    (∀ i j, ∃ σ ∈ G, σ i = j) ∧ (∀ σ ∈ G, ∀ x, f (x ∘ σ) = f x)

namespace Tree

/-- Run a decision tree on a bit vector. -/
def run (t : Tree A) (x : A → Bool) : Bool := t.eval {i | x i = true}
end Tree

/-- The tree agrees with the function on every input. -/
def Computes (t : Tree (Fin m)) (f : Boolean m) := ∀ x, t.run x = f x

/-- Depths of all trees computing f. -/
def depths (f : Boolean m) : Set ℕ := {d | ∃ t, Computes t f ∧ t.depth = d}

/-- Deterministic decision-tree complexity. Every function has a full query tree. -/
def D (f : Boolean m) : ℕ := sInf (depths f)

/-- Nonconstant monotone functions with a transitive group of symmetries. -/
def Required (f : Boolean m) := Nonconstant f ∧ Monotone f ∧ WeaklySymmetric f

/-- Theorem 1. Iterating one non-evasive function gives a fixed exponent below one. -/
theorem theorem_one :
    ∃ m : ℕ, 1 < m ∧
      (∃ f : Boolean m, Required f ∧ D f ≤ m-1) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 1 ≤ j →
        ∃ f : Boolean (m^j), Required f ∧ D f ≤ (m-1)^j ∧
          (D f : ℝ) ≤ ((m^j : ℕ) : ℝ) ^ (1-ε) := by
  sorry

/-- A non-evasive function satisfying all three hypotheses. -/
theorem UP0693_counterexample :
    ∃ m : ℕ, 1 < m ∧ ∃ f : (Fin m → Bool) → Bool,
      Nonconstant f ∧ Monotone f ∧ WeaklySymmetric f ∧ D f ≤ m - 1 := by
  sorry

/-- The universal evasiveness assertion is false. -/
theorem not_UP0693 :
    ¬ (∀ (m : ℕ) (f : (Fin m → Bool) → Bool),
      Nonconstant f → Monotone f → WeaklySymmetric f → D f = m) := by
  sorry

end
end UP
