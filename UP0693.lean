module

public import UP0693.Boolean
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# UP0693

'UP.UP0693_counterexample' is the first statement of Theorem 1 of the paper,
and 'UP.not_UP0693' says that the conjecture is false. 'UP.theorem_one' is the
whole theorem, with the bound for all powers of m.
-/
namespace UP
open Real

theorem exponent {m : ℕ} (hm : 1 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ,
      (((m-1)^j : ℕ) : ℝ) = ((m^j : ℕ) : ℝ) ^ (1-ε) := by
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hd : (0:ℝ) < ((m-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m-1 by omega)
  have lt : ((m-1 : ℕ) : ℝ) < m := by
    exact_mod_cast (show m-1 < m by omega)
  have lm := Real.log_pos hm'
  have pm := lt_trans zero_lt_one hm'
  let r := Real.log ((m-1 : ℕ) : ℝ) / Real.log m
  have hr : r < 1 := (div_lt_one lm).mpr (Real.log_lt_log hd lt)
  have eq : (m:ℝ) ^ r = ((m-1 : ℕ) : ℝ) := by
    rw [Real.rpow_def_of_pos pm,show Real.log m * r =
      Real.log ((m-1 : ℕ) : ℝ) from mul_div_cancel₀ _ lm.ne',Real.exp_log hd]
  refine ⟨1-r,sub_pos.mpr hr,fun j => ?_⟩
  rw [sub_sub_cancel,Nat.cast_pow,Nat.cast_pow,←Real.rpow_natCast_mul pm.le,
    mul_comm,Real.rpow_mul_natCast pm.le,eq]

theorem theorem_one :
    ∃ m : ℕ, 1 < m ∧
      (∃ f : Boolean m, Required f ∧ D f ≤ m-1) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 1 ≤ j →
        ∃ f : Boolean (m^j), Required f ∧ D f ≤ (m-1)^j ∧
          (D f : ℝ) ≤ ((m^j : ℕ) : ℝ) ^ (1-ε) := by
  obtain ⟨m,hm,a⟩ := construction
  obtain ⟨ε,hε,eq⟩ := exponent hm
  refine ⟨m,hm,a.asBoolean,ε,hε,?_⟩
  intro j hj
  obtain ⟨f,r,d⟩ := (a.iterate j hj).asBoolean
  exact ⟨f,r,d,le_trans (Nat.cast_le.mpr d) (eq j).le⟩

end UP
