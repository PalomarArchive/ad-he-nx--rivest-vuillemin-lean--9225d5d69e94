module

public import Mathlib.Data.Fintype.Sum
public import UP0693.Incidence
public import UP0693.Certificate

@[expose] public section

namespace UP.Seed
open Set Words

def emb (i : U) : V := ⟨i.val,by omega⟩
def pole (x : Set V) := 12 ∉ x ∨ 11 ∉ x
def base (x : Set V) := N (emb ⁻¹' x) ∧ pole x
def facetWord (a : ℕ) := box 0 (a ||| 2^11) 13 ||| box 0 (a ||| 2^12) 13
def tab : List ℕ → ℕ
  | [] => 0
  | a::l => facetWord a ||| tab l

theorem tab_spec (l : List ℕ) (x : Set V) :
    holds (tab l) x ↔ ∃ a ∈ l, holds (facetWord a) x := by
  induction l with
  | nil => simp [tab,holds]
  | cons a l ih =>
    simp only [tab,holds,Nat.testBit_or,Bool.or_eq_true] at *
    simp [ih]

theorem facet_spec (t : T) (x : Set V) :
    holds (facetWord (mask t)) x ↔
      (∀ i ∈ emb ⁻¹' x, inc i t) ∧ pole x := by
  have ht : ∀ t : T, mask t < 2 ^ 11 := by decide +kernel
  have ht' : (mask t).testBit 12 = false := Nat.testBit_lt_two_pow
    (lt_trans (ht t) (by decide))
  have sub (n : ℕ) : x ⊆ faces (mask t ||| 2^n) ↔
      ∀ i ∈ x, (mask t).testBit (i : V).val = true ∨ n = i.val := by
    simp [Set.subset_def,faces,Nat.testBit_two_pow]
  unfold facetWord
  change (_ ||| _ : ℕ).testBit (code x 13) = true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true]
  change holds (box 0 (mask t ||| 2^11) 13) x ∨
    holds (box 0 (mask t ||| 2^12) 13) x ↔ _
  simp only [box_iff,zeros,empty_subset,true_and,sub]
  constructor
  · rintro (a|a)
    · exact ⟨fun i h => (a (emb i) h).resolve_right (by unfold emb; simp; omega),
        .inl fun h => by have z : (mask t).testBit 12 = true ∨ 11 = 12 := a 12 h; simp [ht'] at z⟩
    · exact ⟨fun i h => (a (emb i) h).resolve_right (by unfold emb; simp; omega),
        .inr fun h => by have z : (mask t).testBit 11 = true ∨ 12 = 11 := a 11 h; simp [Nat.testBit_lt_two_pow (ht t)] at z⟩
  · rintro ⟨a,(h|h)⟩
    · left
      intro i hi
      by_cases k : i.val < 11
      · exact .inl (a ⟨i,k⟩ hi)
      · have : i.val ≠ 12 := fun e => h ((show i = 12 from Fin.ext e) ▸ hi)
        exact .inr (by omega)
    · right
      intro i hi
      by_cases k : i.val < 11
      · exact .inl (a ⟨i,k⟩ hi)
      · have : i.val ≠ 11 := fun e => h ((show i = 11 from Fin.ext e) ▸ hi)
        exact .inr (by omega)

theorem initial_spec : holds initial = base := by
  have eq : initial = tab triangles := by decide +kernel
  rw [eq]
  funext x
  apply propext
  rw [tab_spec]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    have q := (facet_spec i x).mp h
    exact ⟨⟨i,q.1⟩,q.2⟩
  · rintro ⟨⟨t,ht⟩,hp⟩
    exact ⟨mask t,List.get_mem triangles t,(facet_spec t x).mpr ⟨ht,hp⟩⟩

theorem solidBase : Solid base := by
  have d : Lower base := by
    rintro x y e ⟨a,h⟩
    exact ⟨nerveDown _ (preimage_mono e) a, h.imp (fun q g => q (e g)) (fun q g => q (e g))⟩
  rw [←initial_spec] at d ⊢
  exact run_ok d checked

abbrev W := ((U ⊕ T) ⊕ Unit) ⊕ Unit
def pack : W → V ⊕ T
  | .inl (.inl (.inl i)) => .inl (emb i)
  | .inl (.inl (.inr t)) => .inr t
  | .inl (.inr _) => .inl 11
  | .inr _ => .inl 12

theorem packInj : Function.Injective pack := by
  rintro (((i|t)|a)|b) (((j|s)|c)|d) h <;> simp [pack,emb, Fin.ext_iff] at * <;> omega

noncomputable def repack : W ≃ V ⊕ T := Equiv.ofBijective pack
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨packInj,by simp [W,U,V,T]⟩)

theorem seed : ExistsSeed := by
  apply Simple.seed _ niceX.realized
  apply dowker inc
  apply unsuspend ((nerveDown inc).ghost T)
  apply Simple.rename repack
  apply (solidBase T).congr
  intro x
  change (N (emb ⁻¹' (Sum.inl ⁻¹' x)) ∧ pole (Sum.inl ⁻¹' x)) ∧
    (∀ t, Sum.inr t ∉ x) ↔
    (N (emb ⁻¹' (Sum.inl ⁻¹' x)) ∧ (∀ t, Sum.inr t ∉ x)) ∧ pole (Sum.inl ⁻¹' x)
  tauto

end UP.Seed
