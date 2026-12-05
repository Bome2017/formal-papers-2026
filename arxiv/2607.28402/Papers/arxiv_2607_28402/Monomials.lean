module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.Primitives
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Normal Form & All-Monomials Circuit (`arXiv:2607.28402`, §4.1)

This module provides shared reversible-circuit helpers (wire-remapping on a single basis ket,
reversing NCT circuits, ancilla padding), the Algebraic Normal Form (ANF) representation over `𝔽₂`,
and the all-monomials circuit:

* `eq_general_polynomial` (`eq:general_polynomial`, `main.tex:249-251`)
* `eq_general_partial` (`eq:general_partial`, `main.tex:302-304`)
* `lem_general_monomial` (`lem:general_monomial`, `main.tex:255-260`)
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

/-! ### Reusable reversible-circuit and `padZero` helpers -/

/-- Construct an embedding `Fin m ↪ Fin n` from a function and an explicit injectivity proof,
preserving definitional reduction under `rw [finEmb_apply]`. -/
def finEmb {m n : ℕ} (f : Fin m → Fin n) (h : ∀ a b, f a = f b → a = b) : Fin m ↪ Fin n :=
  ⟨f, fun _ _ hab => h _ _ hab⟩

/-- Evaluation lemma for `finEmb`. -/
theorem finEmb_apply {m n : ℕ} (f : Fin m → Fin n) (h : ∀ a b, f a = f b → a = b) (x : Fin m) :
    finEmb f h x = f x := by
  unfold finEmb; rfl

/-- Wire-remapping a circuit whose action on a single restricted basis state `x ∘ e` is `ket y'`
maps `ket x` to `ket (glue e y' x)`. -/
theorem eval_mapWires_ket {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m)
    (x : Fin N → Bool) (y' : Fin m → Bool)
    (h : Circuit.eval C (ket (x ∘ e)) = ket y') :
    Circuit.eval (Circuit.mapWires e C) (ket x) = ket (glue e y' x) := by
  ext z
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, ket_apply]
  have hmat : ∀ u : Fin m → Bool,
      (Circuit.matrix C : Matrix _ _ ℂ) u (x ∘ e) = if u = y' then 1 else 0 := fun u => by
    rw [← Circuit.eval_ket_apply, h, ket_apply]
  by_cases hA : AgreeOff e z x
  · rw [ite_eq_left hA, hmat (z ∘ e)]
    have hiff : z ∘ e = y' ↔ z = glue e y' x := by
      constructor
      · intro hze; rw [← hze, glue_comp_of_agreeOff hA]
      · rintro rfl; exact glue_comp e y' x
    exact if_congr hiff rfl rfl
  · rw [ite_eq_right hA]
    have hne : z ≠ glue e y' x := by rintro rfl; exact hA (agreeOff_glue e y' x)
    rw [ite_eq_right hne]

/-- Applying `C.reverse` after `C` over `nctGateSet` restores any quantum state `ψ`. -/
theorem eval_reverse_eval_of_isOver_nct {N : ℕ} {C : Circuit N}
    (hOver : Circuit.IsOver nctGateSet C) (ψ : Qubits N) :
    Circuit.eval C.reverse (Circuit.eval C ψ) = ψ := by
  rw [← Circuit.eval_append, Circuit.eval, Circuit.matrix_append,
    matrix_reverse_of_isOver_nct hOver, unitaryEquiv_one]

/-- Every circuit has depth at most its gate count (`circuitDepth C ≤ C.length`). -/
theorem circuitDepth_le_length {N : ℕ} (C : Circuit N) : circuitDepth C ≤ C.length := by
  refine circuitDepth_le_of_validSchedule C (fun i => i.val) ?_ (fun i => i.isLt)
  rw [isValidSchedule_iff]
  intro i j hij _; exact hij

/-- Indexing an input coordinate of `padZero (n + b) m (Fin.append x t)`. -/
theorem padZero_append_in {n b m : ℕ} (x : Fin n → Bool) (t : Fin b → Bool) (i : Fin n) :
    padZero (n + b) m (Fin.append x t) ⟨i.val, by omega⟩ = x i := by
  rw [padZero_apply]
  simp only [show i.val < n + b by omega, ↓reduceDIte]
  have h1 : (⟨i.val, by omega⟩ : Fin (n + b)) = Fin.castAdd b i := rfl
  rw [h1, Fin.append_left]

/-- Indexing an output coordinate of `padZero (n + b) m (Fin.append x t)`. -/
theorem padZero_append_out {n b m : ℕ} (x : Fin n → Bool) (t : Fin b → Bool) (j : Fin b) :
    padZero (n + b) m (Fin.append x t) ⟨n + j.val, by omega⟩ = t j := by
  rw [padZero_apply]
  simp only [show n + j.val < n + b by omega, ↓reduceDIte]
  have h1 : (⟨n + j.val, by omega⟩ : Fin (n + b)) = Fin.natAdd n j := rfl
  rw [h1, Fin.append_right]

/-- Indexing an ancilla coordinate of `padZero (n + b) m (Fin.append x t)`. -/
theorem padZero_append_anc {n b m : ℕ} (x : Fin n → Bool) (t : Fin b → Bool) (a : Fin m) :
    padZero (n + b) m (Fin.append x t) ⟨n + b + a.val, by omega⟩ = false := by
  rw [padZero_apply]
  simp [show ¬ (n + b + a.val < n + b) by omega]

/-- Padding a Boolean-oracle circuit with additional unused clean ancillas (`m₁ ≤ m₂`) preserves
the gate set, oracle semantics, size, and depth. -/
theorem implementsBooleanOracle_padAncilla {n b m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {G : Set (Σ k, Gate k)} {f : (Fin n → Bool) → (Fin b → Bool)} {C : Circuit (n + b + m₁)}
    (hOver : Circuit.IsOver G C) (hImpl : ImplementsBooleanOracle f C) :
    ∃ C' : Circuit (n + b + m₂),
      Circuit.IsOver G C' ∧ ImplementsBooleanOracle f C' ∧
      C'.length = C.length ∧ circuitDepth C' = circuitDepth C := by
  let e : Fin (n + b + m₁) ↪ Fin (n + b + m₂) :=
    ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩,
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have he_val : ∀ i : Fin (n + b + m₁), (e i).val = i.val := fun _ => rfl
  refine ⟨Circuit.mapWires e C, isOver_mapWires e hOver, ?_,
    by simp [Circuit.mapWires], circuitDepth_mapWires e C⟩
  rw [implementsBooleanOracle_iff] at hImpl ⊢
  intro x t
  have hcomp : padZero (n + b) m₂ (Fin.append x t) ∘ e = padZero (n + b) m₁ (Fin.append x t) := by
    funext i
    by_cases h1 : i.val < n
    · have hi : e i = ⟨i.val, by omega⟩ := Fin.ext (he_val i)
      have hi' : i = ⟨i.val, by omega⟩ := rfl
      simp only [Function.comp_apply, hi]
      conv_rhs => rw [hi']
      rw [padZero_append_in x t ⟨i.val, h1⟩, padZero_append_in x t ⟨i.val, h1⟩]
    · by_cases h2 : i.val < n + b
      · have hi : e i = ⟨n + (i.val - n), by omega⟩ := Fin.ext (by rw [he_val]; dsimp; omega)
        have hi' : i = ⟨n + (i.val - n), by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [Function.comp_apply, hi]
        conv_rhs => rw [hi']
        rw [padZero_append_out x t ⟨i.val - n, by omega⟩,
          padZero_append_out x t ⟨i.val - n, by omega⟩]
      · have hi : e i = ⟨n + b + (i.val - (n + b)), by have := i.isLt; omega⟩ :=
          Fin.ext (by rw [he_val]; dsimp; omega)
        have hi' : i = ⟨n + b + (i.val - (n + b)), by have := i.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [Function.comp_apply, hi]
        conv_rhs => rw [hi']
        rw [padZero_append_anc x t ⟨i.val - (n + b), by have := i.isLt; omega⟩,
          padZero_append_anc x t ⟨i.val - (n + b), by have := i.isLt; omega⟩]
  have hsub := hImpl x t
  rw [← hcomp] at hsub
  rw [eval_mapWires_ket e C _ _ hsub]
  congr 1; funext q
  by_cases hq : q.val < n + b + m₁
  · have hqe : q = e ⟨q.val, hq⟩ := Fin.ext (he_val ⟨q.val, hq⟩).symm
    rw [hqe, glue_apply_emb]
    by_cases h1 : q.val < n
    · have hq1 : (⟨q.val, hq⟩ : Fin (n + b + m₁)) = ⟨q.val, by omega⟩ := rfl
      have hq2 : e ⟨q.val, hq⟩ = ⟨q.val, by omega⟩ := Fin.ext (he_val ⟨q.val, hq⟩)
      rw [hq2, hq1, padZero_append_in x _ ⟨q.val, h1⟩, padZero_append_in x _ ⟨q.val, h1⟩]
    · by_cases h2 : q.val < n + b
      · have hq1 : (⟨q.val, hq⟩ : Fin (n + b + m₁)) = ⟨n + (q.val - n), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hq2 : e ⟨q.val, hq⟩ = ⟨n + (q.val - n), by omega⟩ :=
          Fin.ext (by rw [he_val]; dsimp; omega)
        rw [hq2, hq1, padZero_append_out x _ ⟨q.val - n, by omega⟩,
          padZero_append_out x _ ⟨q.val - n, by omega⟩]
      · have hq1 : (⟨q.val, hq⟩ : Fin (n + b + m₁)) = ⟨n + b + (q.val - (n + b)), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hq2 : e ⟨q.val, hq⟩ = ⟨n + b + (q.val - (n + b)), by omega⟩ :=
          Fin.ext (by rw [he_val]; dsimp; omega)
        rw [hq2, hq1, padZero_append_anc x _ ⟨q.val - (n + b), by omega⟩,
          padZero_append_anc x _ ⟨q.val - (n + b), by omega⟩]
  · have hnot : ∀ i, e i ≠ q := fun i hi => by
      have := congrArg Fin.val hi; rw [he_val] at this; have := i.isLt; omega
    rw [glue_of_not e _ _ hnot]
    have hq' : q = ⟨n + b + (q.val - (n + b)), by have := q.isLt; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hq', padZero_append_anc x t ⟨q.val - (n + b), by have := q.isLt; omega⟩,
      padZero_append_anc x _ ⟨q.val - (n + b), by have := q.isLt; omega⟩]

/-! ### Algebraic Normal Form (`eq:general_polynomial`, `main.tex:249-251`) -/

/-- Subset decoded from the binary expansion of `m : ℕ` on `Fin n`. -/
def natToFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => m.testBit i.val

/-- Integer bitmask encoding a subset `S : Finset (Fin n)`. -/
def finsetToNat {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

/-- Monomial `π_S(x) = ⋀_{i ∈ S} x_i`. -/
def monomial {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∀ i ∈ S, x i = true)

/-- Monomial indexed by integer bitmask `m : ℕ`. -/
def monomialBit (n : ℕ) (x : Fin n → Bool) (m : ℕ) : Bool :=
  monomial (natToFinset n m) x

/-- Algebraic Normal Form (Möbius) coefficient `a_S ∈ Bool` of `f : (Fin n → Bool) → Bool`. -/
def anfCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : Bool :=
  decide ((S.powerset.filter fun T => f (fun i => decide (i ∈ T)) = true).card % 2 = 1)

/-- ANF coefficient indexed by bitmask `m : Fin (2 ^ n)`. -/
def anfCoeffBit {n : ℕ} (f : (Fin n → Bool) → Bool) (m : Fin (2 ^ n)) : Bool :=
  anfCoeff f (natToFinset n m.val)

/-- `monomial S x = true` iff every element of `S` has bit `true`. -/
theorem monomial_eq_true_iff {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    monomial S x = true ↔ ∀ i ∈ S, x i = true := by
  unfold monomial; simp

/-- `monomial ∅ x = true`. -/
@[simp] theorem monomial_empty {n : ℕ} (x : Fin n → Bool) :
    monomial (∅ : Finset (Fin n)) x = true :=
  (monomial_eq_true_iff _ _).mpr fun _ h => by cases h

/-- `monomialBit n x 0 = true`. -/
@[simp] theorem monomialBit_zero (n : ℕ) (x : Fin n → Bool) : monomialBit n x 0 = true := by
  unfold monomialBit natToFinset
  rw [monomial_eq_true_iff]
  intro i hi
  simp at hi

/-- Bitwise helper: adding `2^k` to `m < 2^k` sets bit `k` and preserves all other bits. -/
theorem testBit_two_pow_add {k m i : ℕ} (hm : m < 2 ^ k) :
    (2 ^ k + m).testBit i = (decide (i = k) || m.testBit i) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hik : i = k
  · subst hik
    have hdiv : (2 ^ i + m) / 2 ^ i = 1 := by
      rw [Nat.add_div_left _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hm]
    simp [hdiv]
  · simp only [hik, decide_false, Bool.false_or]
    by_cases hlt : i < k
    · have hk_eq : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      have hdiv : (2 ^ k + m) / 2 ^ i = 2 ^ (k - i) + m / 2 ^ i := by
        rw [hk_eq, Nat.mul_add_div (Nat.two_pow_pos i)]
      have heven : 2 ^ (k - i) % 2 = 0 := by
        obtain ⟨d, hd⟩ : ∃ d, k - i = d + 1 := ⟨k - i - 1, by omega⟩
        rw [hd, pow_succ, Nat.mul_mod_left]
      rw [hdiv]
      simp only [Nat.add_mod, heven, zero_add, Nat.mod_mod]
    · have hpow : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h1 : (2 ^ k + m) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : m / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [h1, h2]

/-- Adding `2^k` to `m < 2^k` multiplies `monomialBit` by `x k`. -/
theorem monomialBit_two_pow_add {n k m : ℕ} (hk : k < n) (hm : m < 2 ^ k) (x : Fin n → Bool) :
    monomialBit n x (2 ^ k + m) = (monomialBit n x m && x ⟨k, hk⟩) := by
  apply Bool.eq_iff_iff.mpr
  unfold monomialBit natToFinset
  rw [monomial_eq_true_iff, Bool.and_eq_true, monomial_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun i hi => h i ?_, h ⟨k, hk⟩ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [testBit_two_pow_add hm, hi, Bool.or_true]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [testBit_two_pow_add hm]; simp
  · rintro ⟨hm_all, hxk⟩ i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [testBit_two_pow_add hm, Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with rfl | hbit
    · exact hxk
    · exact hm_all i (by simp [hbit])

/-- `natToFinset n` is injective on `Fin (2 ^ n)`. -/
theorem natToFinset_injective (n : ℕ) :
    Function.Injective (fun m : Fin (2 ^ n) => natToFinset n m.val) := by
  intro a b hab
  dsimp only at hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have ha : (⟨i, hi⟩ : Fin n) ∈ natToFinset n a.val ↔ a.val.testBit i = true := by
      simp [natToFinset]
    have hb : (⟨i, hi⟩ : Fin n) ∈ natToFinset n b.val ↔ b.val.testBit i = true := by
      simp [natToFinset]
    apply Bool.eq_iff_iff.mpr
    rw [← ha, hab, hb]
  · have h1 : a.val < 2 ^ i := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : b.val < 2 ^ i := lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

/-- `natToFinset n` is a bijection `Fin (2 ^ n) ≃ Finset (Fin n)`. -/
noncomputable def natToFinsetEquiv (n : ℕ) : Fin (2 ^ n) ≃ Finset (Fin n) :=
  Equiv.ofBijective (fun m : Fin (2 ^ n) => natToFinset n m.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨natToFinset_injective n, by simp⟩)

/-- Canonical embedding `Bool → ZMod 2` sending `false ↦ 0`, `true ↦ 1`. -/
def boolZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

theorem boolZ2_injective : Function.Injective boolZ2 := by
  intro a b h; cases a <;> cases b <;> simp [boolZ2] at h ⊢

theorem boolZ2_xor (a b : Bool) : boolZ2 (xor a b) = boolZ2 a + boolZ2 b := by
  cases a <;> cases b <;> decide

theorem boolZ2_and (a b : Bool) : boolZ2 (a && b) = boolZ2 a * boolZ2 b := by
  cases a <;> cases b <;> decide

theorem boolZ2_finXor {N : ℕ} (v : Fin N → Bool) :
    boolZ2 (finXor v) = ∑ i : Fin N, boolZ2 (v i) := by
  induction N with
  | zero => simp [finXor_zero, boolZ2]
  | succ N ih =>
    have hsplit := finXor_add (a := 1) (b := N) (fun k : Fin (1 + N) => v (k.cast (by omega)))
    have hv : finXor v = xor (v 0) (finXor fun i : Fin N => v i.succ) := by
      rw [← finXor_cast (show 1 + N = N + 1 by omega) v, hsplit, finXor_one]
      congr 1; congr 1; funext j; congr 1; ext; simp [Fin.natAdd]; omega
    rw [hv, boolZ2_xor, ih, Fin.sum_univ_succ]

private theorem boolZ2_anfCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    boolZ2 (anfCoeff f S) = ∑ T ∈ S.powerset, boolZ2 (f fun i => decide (i ∈ T)) := by
  have hsum : (∑ T ∈ S.powerset, boolZ2 (f fun i => decide (i ∈ T))) =
      ((S.powerset.filter fun T => f (fun i => decide (i ∈ T)) = true).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    cases f (fun i => decide (i ∈ T)) <;> simp [boolZ2]
  rw [hsum]
  unfold anfCoeff
  set k := (S.powerset.filter fun T => f (fun i => decide (i ∈ T)) = true).card
  have hmod : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [hmod]
  have hlt : k % 2 < 2 := Nat.mod_lt k (by omega)
  interval_cases (k % 2) <;> decide

/-- **Equation (`eq:general_polynomial`, `main.tex:249-251`)**:
Every Boolean function `f : (Fin n → Bool) → Bool` equals the `𝔽₂`-sum (parity) of its ANF
monomials `a_S ∧ π_S(x)`. -/
theorem eq_general_polynomial {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    f x = finXor (fun m : Fin (2 ^ n) => anfCoeffBit f m && monomialBit n x m.val) := by
  apply boolZ2_injective
  rw [boolZ2_finXor]
  have heq_sum : (∑ m : Fin (2 ^ n), boolZ2 (anfCoeffBit f m && monomialBit n x m.val)) =
      ∑ S : Finset (Fin n), boolZ2 (anfCoeff f S) * boolZ2 (monomial S x) := by
    rw [← (natToFinsetEquiv n).sum_comp fun S => boolZ2 (anfCoeff f S) * boolZ2 (monomial S x)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [boolZ2_and]; rfl
  rw [heq_sum]
  let X : Finset (Fin n) := Finset.univ.filter fun i => x i = true
  have hmon : ∀ S : Finset (Fin n),
      boolZ2 (monomial S x) = if S ∈ X.powerset then (1 : ZMod 2) else 0 := by
    intro S
    by_cases hSX : S ⊆ X
    · have hm : monomial S x = true := (monomial_eq_true_iff S x).mpr fun i hi => by
        simpa [X] using hSX hi
      simp [hm, Finset.mem_powerset, hSX, boolZ2]
    · have hm : monomial S x = false := by
        cases h : monomial S x
        · rfl
        · exfalso; apply hSX; intro i hi
          simp [X, (monomial_eq_true_iff S x).mp h i hi]
      simp [hm, Finset.mem_powerset, hSX, boolZ2]
  calc
    boolZ2 (f x) = boolZ2 (f fun i => decide (i ∈ X)) := by
      congr 1; congr 1; funext i; simp [X]
    _ = ∑ T ∈ X.powerset,
          boolZ2 (f fun i => decide (i ∈ T)) * (if T = X then (1 : ZMod 2) else 0) := by
      simp [Finset.mem_powerset]
    _ = ∑ T ∈ X.powerset,
          boolZ2 (f fun i => decide (i ∈ T)) *
            ((X.powerset.filter fun S => T ⊆ S).card : ZMod 2) := by
      refine Finset.sum_congr rfl fun T hTX => ?_
      congr 1
      have hTX' : T ⊆ X := Finset.mem_powerset.mp hTX
      have hcard : (X.powerset.filter fun S => T ⊆ S).card = 2 ^ (X \ T).card := by
        have hbij : (X.powerset.filter fun S => T ⊆ S).card = (X \ T).powerset.card := by
          refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
            exact Finset.sdiff_subset_sdiff hS.1 le_rfl
          · intro S₁ hS₁ S₂ hS₂ heq
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
            have h1 : S₁ = (S₁ \ T) ∪ T := (Finset.sdiff_union_of_subset hS₁.2).symm
            have h2 : S₂ = (S₂ \ T) ∪ T := (Finset.sdiff_union_of_subset hS₂.2).symm
            rw [h1, h2, heq]
          · intro U hU
            simp only [Finset.mem_powerset] at hU
            refine ⟨U ∪ T, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) hTX',
                Finset.subset_union_right⟩
            · ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨hiU | hiT, hniT⟩
                · exact hiU
                · exact absurd hiT hniT
              · intro hiU
                exact ⟨Or.inl hiU, (Finset.mem_sdiff.mp (hU hiU)).2⟩
        rw [hbij, Finset.card_powerset]
      rw [hcard, Nat.cast_pow]
      by_cases hEq : T = X
      · subst hEq; simp
      · have hpos : 0 < (X \ T).card :=
          Finset.card_pos.mpr
            (Finset.sdiff_nonempty.mpr fun h => hEq (Finset.Subset.antisymm hTX' h))
        obtain ⟨d, hd⟩ : ∃ d, (X \ T).card = d + 1 := ⟨(X \ T).card - 1, by omega⟩
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [hEq, hd, pow_succ, h2]
    _ = ∑ T ∈ X.powerset, ∑ S ∈ X.powerset.filter (fun S => T ⊆ S),
          boolZ2 (f fun i => decide (i ∈ T)) := by
      refine Finset.sum_congr rfl fun T _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ S ∈ X.powerset, ∑ T ∈ S.powerset, boolZ2 (f fun i => decide (i ∈ T)) := by
      have h1 : (∑ T ∈ X.powerset, ∑ S ∈ X.powerset.filter (fun S => T ⊆ S),
            boolZ2 (f fun i => decide (i ∈ T))) =
          ∑ T ∈ X.powerset, ∑ S ∈ X.powerset,
            if T ⊆ S then boolZ2 (f fun i => decide (i ∈ T)) else 0 :=
        Finset.sum_congr rfl fun T _ => Finset.sum_filter _ _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSX : S ⊆ X := Finset.mem_powerset.mp hS
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hSX, h⟩⟩
    _ = ∑ S : Finset (Fin n), boolZ2 (anfCoeff f S) * boolZ2 (monomial S x) := by
      simp_rw [hmon, boolZ2_anfCoeff, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp

/-- **Equation (`eq:general_partial`, `main.tex:302-304`)**:
Splitting `n = p + q`, every `f : (Fin (p + q) → Bool) → Bool` decomposes as
`⊕_{S ⊆ [p]} π_S(x_pref) ∧ f_S(x_suff)`. -/
theorem eq_general_partial {p q : ℕ} (f : (Fin (p + q) → Bool) → Bool)
    (x : Fin (p + q) → Bool) :
    let xPref : Fin p → Bool := fun i => x ⟨i.val, by omega⟩
    let xSuff : Fin q → Bool := fun j => x ⟨p + j.val, by omega⟩
    let fSub : Fin (2 ^ p) → (Fin q → Bool) → Bool := fun m y =>
      anfCoeffBit (fun z : Fin p → Bool => f (fun k =>
        if hk : k.val < p then z ⟨k.val, hk⟩ else y ⟨k.val - p, by omega⟩)) m
    f x = finXor (fun m : Fin (2 ^ p) => monomialBit p xPref m.val && fSub m xSuff) := by
  intro xPref xSuff fSub
  let g : (Fin p → Bool) → Bool := fun z =>
    f (fun k => if hk : k.val < p then z ⟨k.val, hk⟩ else xSuff ⟨k.val - p, by omega⟩)
  have hgx : g xPref = f x := by
    dsimp only [g]
    congr 1; funext k
    by_cases hk : k.val < p
    · simp [hk, xPref]
    · simp only [hk, ↓reduceDIte, xSuff]
      congr 1; ext; dsimp; omega
  rw [← hgx, eq_general_polynomial g xPref]
  congr 1; funext m; exact Bool.and_comm _ _

/-! ### Computing all `2^n` monomials (`lem:general_monomial`, `main.tex:255-260`) -/

/-- The depth of a `flatMap` of circuits is at most the sum of their depths. -/
theorem circuitDepth_flatMap_le_sum {N : ℕ} {α : Type*} (l : List α) (f : α → Circuit N) :
    circuitDepth (l.flatMap f) ≤ (l.map fun a => circuitDepth (f a)).sum := by
  induction l with
  | nil => simp [circuitDepth_nil]
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons]
    exact (circuitDepth_append_le (f a) (l.flatMap f)).trans (Nat.add_le_add_left ih _)

/-- Circuit on `n + 2^n + (2^n - 1)` qubits computing all `2^n` monomials of inputs `0 .. n - 1`
into outputs `n .. n + 2^n - 1` while restoring all `2^n - 1` ancillas back to `0`. -/
noncomputable def monomialCircuit (n : ℕ) : Circuit (n + 2 ^ n + (2 ^ n - 1)) :=
  let N := n + 2 ^ n + (2 ^ n - 1)
  have h2pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let fanOne : Fin n → Circuit N := fun k =>
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
    let e : Fin (1 + 2 ^ k.val) ↪ Fin N :=
      ⟨fun i =>
        if h : i.val = 0 then ⟨k.val, by omega⟩
        else ⟨n + 2 ^ n + (2 ^ k.val - 1) + (i.val - 1), by
          have := i.isLt; have := Nat.one_le_two_pow (n := k.val); omega⟩, by
        intro a b hab; dsimp only at hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv
           have := a.isLt; have := b.isLt; have := k.isLt
           have := Nat.one_le_two_pow (n := n); have := Nat.one_le_two_pow (n := k.val)
           exact Fin.ext (by omega))⟩
    Circuit.mapWires e (fanoutCircuit (2 ^ k.val))
  let Cfan : Circuit N := (List.finRange n).flatMap fanOne
  let Cnot0 : Circuit N := [notGate ⟨n, by omega⟩]
  let layer : Fin n → Circuit N := fun k =>
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
    (List.finRange (2 ^ k.val)).map fun r =>
      have hr := r.isLt
      have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
      toffoliGate
        ⟨n + r.val, by omega⟩
        ⟨n + 2 ^ n + (2 ^ k.val - 1) + r.val, by omega⟩
        ⟨n + 2 ^ k.val + r.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  let Ctof : Circuit N := (List.finRange n).flatMap layer
  Cfan ++ Cnot0 ++ Ctof ++ Cfan

/-- `monomialCircuit n` uses only gates from `nctGateSet`. -/
theorem isOver_monomialCircuit (n : ℕ) : Circuit.IsOver nctGateSet (monomialCircuit n) := by
  unfold monomialCircuit
  refine isOver_append (isOver_append (isOver_append ?_ ?_) ?_) ?_
  · exact isOver_flatMap _ _ fun k _ => isOver_mapWires _ (isOver_fanoutCircuit _)
  · exact isOver_notGate _
  · refine isOver_flatMap _ _ fun k _ => ?_
    intro g hg
    rcases List.mem_map.mp hg with ⟨r, _, rfl⟩
    exact toffoliGate_mem_nctGateSet _ _ _ _ _ _
  · exact isOver_flatMap _ _ fun k _ => isOver_mapWires _ (isOver_fanoutCircuit _)

/-- Size and depth bounds for `monomialCircuit n`:
size `≤ 5 * 2^n`, depth `≤ 5 * n + 3`. -/
theorem monomialCircuit_resources (n : ℕ) :
    (monomialCircuit n).length ≤ 5 * 2 ^ n ∧
    circuitDepth (monomialCircuit n) ≤ 5 * n + 3 := by
  have hsum_pow : ∀ m : ℕ, ((List.finRange m).map fun k : Fin m => 2 ^ k.val).sum = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map]
      simp only [Function.comp_def, Fin.val_castSucc, List.map_singleton, List.sum_singleton,
        Fin.val_last, ih]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
  unfold monomialCircuit
  dsimp only
  set N := n + 2 ^ n + (2 ^ n - 1)
  set fanOne : Fin n → Circuit N := fun k =>
    let e : Fin (1 + 2 ^ k.val) ↪ Fin N :=
      ⟨fun i =>
        if h : i.val = 0 then
          ⟨k.val, by have := k.isLt; have := Nat.one_le_two_pow (n := n); dsimp only [N]; omega⟩
        else ⟨n + 2 ^ n + (2 ^ k.val - 1) + (i.val - 1), by
          have := i.isLt
          have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
            calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
          have := Nat.one_le_two_pow (n := k.val)
          dsimp only [N]; omega⟩, by
        intro a b hab; dsimp only at hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv
           have := a.isLt; have := b.isLt; have := k.isLt
           have := Nat.one_le_two_pow (n := n); have := Nat.one_le_two_pow (n := k.val)
           exact Fin.ext (by omega))⟩
    Circuit.mapWires e (fanoutCircuit (2 ^ k.val))
  set Cfan : Circuit N := (List.finRange n).flatMap fanOne
  set Cnot0 : Circuit N := [notGate ⟨n, by have := Nat.one_le_two_pow (n := n); omega⟩]
  set layer : Fin n → Circuit N := fun k =>
    (List.finRange (2 ^ k.val)).map fun r =>
      have hr := r.isLt
      have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
      have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
        calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
      toffoliGate
        ⟨n + r.val, by omega⟩
        ⟨n + 2 ^ n + (2 ^ k.val - 1) + r.val, by omega⟩
        ⟨n + 2 ^ k.val + r.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  set Ctof : Circuit N := (List.finRange n).flatMap layer
  have hLenFan : Cfan.length ≤ 2 * (2 ^ n - 1) := by
    rw [List.length_flatMap]
    calc ((List.finRange n).map fun k => (fanOne k).length).sum
        ≤ ((List.finRange n).map fun k : Fin n => 2 * 2 ^ k.val).sum := by
          refine List.sum_le_sum fun k _ => ?_
          simpa [fanOne, Circuit.mapWires] using (fanoutCircuit_resources (2 ^ k.val)).1
      _ = 2 * ((List.finRange n).map fun k : Fin n => 2 ^ k.val).sum := by
          rw [← List.sum_map_mul_left]
      _ = 2 * (2 ^ n - 1) := by rw [hsum_pow n]
  have hLenTof : Ctof.length = 2 ^ n - 1 := by
    rw [List.length_flatMap]
    have heq : ((List.finRange n).map fun k => (layer k).length) =
        (List.finRange n).map fun k : Fin n => 2 ^ k.val := by
      refine List.map_congr_left fun k _ => ?_
      simp [layer]
    rw [heq, hsum_pow n]
  have hDepFan : circuitDepth Cfan ≤ 2 * n + 1 := by
    refine circuitDepth_flatMap_le_of_pairwise_disjoint (List.finRange n) fanOne ?_ ?_
    · intro k _
      have hd : circuitDepth (fanOne k) ≤ 2 * Nat.clog 2 (2 ^ k.val) + 1 := by
        dsimp only [fanOne]
        rw [circuitDepth_mapWires]
        exact (fanoutCircuit_resources (2 ^ k.val)).2
      have hclog : Nat.clog 2 (2 ^ k.val) = k.val := Nat.clog_pow 2 k.val (by omega)
      have := k.isLt; omega
    · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_finRange n)
      intro a b _ _ hab
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro q hqa hqb
      have hmem_fan : ∀ (k : Fin n), q ∈ circuitWires (fanOne k) →
          q.val = k.val ∨
            (n + 2 ^ n + (2 ^ k.val - 1) ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ (k.val + 1) - 1)) := by
        intro k hqk
        rcases mem_circuitWires.mp hqk with ⟨g, hg, hqg⟩
        rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
        rw [wireSet_mapWires] at hqg
        rcases Finset.mem_map.mp hqg with ⟨i, _, rfl⟩
        have hval : (if h : i.val = 0 then
              (⟨k.val, by
                have := k.isLt; have := Nat.one_le_two_pow (n := n); dsimp only [N]; omega⟩ : Fin N)
            else ⟨n + 2 ^ n + (2 ^ k.val - 1) + (i.val - 1), by
              have := i.isLt
              have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
                calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
              have := Nat.one_le_two_pow (n := k.val); dsimp only [N]; omega⟩).val =
            if i.val = 0 then k.val else n + 2 ^ n + (2 ^ k.val - 1) + (i.val - 1) := by
          split_ifs <;> rfl
        have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
        have hpow2 : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by ring
        have hi := i.isLt
        by_cases hi0 : i.val = 0
        · left; change (if h : i.val = 0 then _ else _ : Fin N).val = k.val
          rw [hval, ite_eq_left hi0]
        · right
          change n + 2 ^ n + (2 ^ k.val - 1) ≤ (if h : i.val = 0 then _ else _ : Fin N).val ∧
            (if h : i.val = 0 then _ else _ : Fin N).val < n + 2 ^ n + (2 ^ (k.val + 1) - 1)
          rw [hval, ite_eq_right hi0]; omega
      have ha_lt : a.val < b.val := hab
      have hpow_ab : 2 ^ (a.val + 1) ≤ 2 ^ b.val := Nat.pow_le_pow_right (by omega) ha_lt
      have h1a : 1 ≤ 2 ^ a.val := Nat.one_le_two_pow
      have h1b : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
      have h1a1 : 1 ≤ 2 ^ (a.val + 1) := Nat.one_le_two_pow
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rcases hmem_fan a hqa with h1 | ⟨h1lo, h1hi⟩ <;> rcases hmem_fan b hqb with h2 | ⟨h2lo, h2hi⟩
      · omega
      · have := a.isLt; omega
      · have := b.isLt; omega
      · omega
  have hDepLayer : ∀ k : Fin n, circuitDepth (layer k) ≤ 1 := by
    intro k
    have hflat : layer k = (List.finRange (2 ^ k.val)).flatMap fun r =>
        [toffoliGate
          ⟨n + r.val, by
            have := r.isLt
            have : 2 ^ k.val ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (le_of_lt k.isLt)
            omega⟩
          ⟨n + 2 ^ n + (2 ^ k.val - 1) + r.val, by
            have := r.isLt; have := Nat.one_le_two_pow (n := k.val)
            have : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
              calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
                _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
            omega⟩
          ⟨n + 2 ^ k.val + r.val, by
            have := r.isLt
            have : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
              calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
                _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
            omega⟩
          (by
            intro h; have := congrArg Fin.val h; dsimp at this
            have := r.isLt; have := Nat.one_le_two_pow (n := k.val)
            have : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
              calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
                _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
            omega)
          (by
            intro h; have := congrArg Fin.val h; dsimp at this
            have := r.isLt; have := Nat.one_le_two_pow (n := k.val)
            omega)
          (by
            intro h; have := congrArg Fin.val h; dsimp at this
            have := r.isLt; have := Nat.one_le_two_pow (n := k.val)
            have : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
              calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
                _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
            omega)] := by
      dsimp only [layer]
      induction (List.finRange (2 ^ k.val)) with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [hflat]
    refine circuitDepth_flatMap_le_of_pairwise_disjoint (List.finRange (2 ^ k.val)) _ ?_ ?_
    · intro r _; exact le_of_eq (circuitDepth_singleton _ (by simp))
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (2 ^ k.val))
      intro r₁ r₂ _ _ hne
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro q hq1 hq2
      rcases mem_circuitWires.mp hq1 with ⟨g₁, hg₁, hq1⟩
      rcases mem_circuitWires.mp hq2 with ⟨g₂, hg₂, hq2⟩
      rw [List.mem_singleton] at hg₁ hg₂; subst hg₁; subst hg₂
      rw [wireSet_toffoliGate] at hq1 hq2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
      have hr1 := r₁.isLt; have hr2 := r₂.isLt
      have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
        calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
      have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
      rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with h | h | h <;>
        (have hv := congrArg Fin.val h; dsimp at hv; exact hne (Fin.ext (by omega)))
  have hDepTof : circuitDepth Ctof ≤ n := by
    have hsum := circuitDepth_flatMap_le_sum (List.finRange n) layer
    refine hsum.trans ?_
    calc ((List.finRange n).map fun k => circuitDepth (layer k)).sum
        ≤ ((List.finRange n).map fun _ : Fin n => 1).sum := List.sum_le_sum fun k _ => hDepLayer k
      _ = n := by simp
  constructor
  · simp only [List.length_append, List.length_singleton, Cnot0]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  · have h1 := circuitDepth_append_le (Cfan ++ Cnot0 ++ Ctof) Cfan
    have h2 := circuitDepth_append_le (Cfan ++ Cnot0) Ctof
    have h3 := circuitDepth_append_le Cfan Cnot0
    have hnot : circuitDepth Cnot0 = 1 := circuitDepth_singleton _ (by simp)
    omega

/-- Exact classical action of `monomialCircuit n`:
when output wires `n .. n + 2^n - 1` and ancillas `n + 2^n .. n + 2 * 2^n - 2` start at `false`,
every output wire `n + m` ends at `monomialBit n x m` and every input and ancilla is unchanged. -/
theorem eval_monomialCircuit (n : ℕ) (x : Fin (n + 2 ^ n + (2 ^ n - 1)) → Bool)
    (hout0 : ∀ m : Fin (2 ^ n), x ⟨n + m.val, by omega⟩ = false)
    (hanc0 : ∀ a : Fin (2 ^ n - 1), x ⟨n + 2 ^ n + a.val, by omega⟩ = false) :
    Circuit.eval (monomialCircuit n) (ket x) =
      ket (fun q =>
        if h1 : q.val < n then x q
        else if q.val < n + 2 ^ n then
          monomialBit n (fun i => x ⟨i.val, by omega⟩) (q.val - n)
        else false) := by
  unfold monomialCircuit
  dsimp only
  let N := n + 2 ^ n + (2 ^ n - 1)
  have h2pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  set fanOne : Fin n → Circuit N := fun k =>
    let e : Fin (1 + 2 ^ k.val) ↪ Fin N :=
      ⟨fun i =>
        if h : i.val = 0 then
          ⟨k.val, by have := k.isLt; have := Nat.one_le_two_pow (n := n); dsimp only [N]; omega⟩
        else ⟨n + 2 ^ n + (2 ^ k.val - 1) + (i.val - 1), by
          have := i.isLt
          have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
            calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
          have := Nat.one_le_two_pow (n := k.val)
          dsimp only [N]; omega⟩, by
        intro a b hab; dsimp only at hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv
           have := a.isLt; have := b.isLt; have := k.isLt
           have := Nat.one_le_two_pow (n := n); have := Nat.one_le_two_pow (n := k.val)
           exact Fin.ext (by omega))⟩
    Circuit.mapWires e (fanoutCircuit (2 ^ k.val))
  set Cfan : Circuit N := (List.finRange n).flatMap fanOne
  set Cnot0 : Circuit N := [notGate ⟨n, by omega⟩]
  set layer : Fin n → Circuit N := fun k =>
    (List.finRange (2 ^ k.val)).map fun r =>
      have hr := r.isLt
      have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
      have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
        calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
      toffoliGate
        ⟨n + r.val, by omega⟩
        ⟨n + 2 ^ n + (2 ^ k.val - 1) + r.val, by omega⟩
        ⟨n + 2 ^ k.val + r.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  set Ctof : Circuit N := (List.finRange n).flatMap layer
  let φFanOne : Fin n → (Fin N → Bool) → Fin N → Bool := fun k z q =>
    if n + 2 ^ n + (2 ^ k.val - 1) ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ (k.val + 1) - 1) then
      xor (z q) (z ⟨k.val, by omega⟩)
    else z q
  have hFanOne : ∀ k : Fin n, ComputesClassical (fanOne k) (φFanOne k) := by
    intro k
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    have hpow2 : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by ring
    let e : Fin (1 + 2 ^ k.val) ↪ Fin N :=
      ⟨fun i =>
        if h : i.val = 0 then ⟨k.val, by omega⟩
        else ⟨n + 2 ^ n + (2 ^ k.val - 1) + (i.val - 1), by have := i.isLt; omega⟩, by
        intro a b hab; dsimp only at hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv
           have := a.isLt; have := b.isLt; have := k.isLt
           have := Nat.one_le_two_pow (n := n); have := Nat.one_le_two_pow (n := k.val)
           exact Fin.ext (by omega))⟩
    have he_val : ∀ i : Fin (1 + 2 ^ k.val),
        (e i).val = if i.val = 0 then k.val else n + 2 ^ n + (2 ^ k.val - 1) + (i.val - 1) := by
      intro i; change (if h : i.val = 0 then _ else _ : Fin N).val = _; split_ifs <;> rfl
    rw [computesClassical_iff]
    intro z
    have hmap := (computesClassical_mapWires e (computesClassical_fanoutCircuit (2 ^ k.val))).eval z
    change Circuit.eval (fanOne k) (ket z) = _
    rw [hmap]; congr 1; funext q
    have he0 : e ⟨0, by omega⟩ = ⟨k.val, by omega⟩ := by
      ext; rw [he_val]; simp
    by_cases hq : n + 2 ^ n + (2 ^ k.val - 1) ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ (k.val + 1) - 1)
    · have hi_lt : q.val - (n + 2 ^ n + (2 ^ k.val - 1)) + 1 < 1 + 2 ^ k.val := by omega
      have hqe : q = e ⟨q.val - (n + 2 ^ n + (2 ^ k.val - 1)) + 1, hi_lt⟩ := by
        ext; rw [he_val]
        simp only [show q.val - (n + 2 ^ n + (2 ^ k.val - 1)) + 1 ≠ 0 by omega, ↓reduceIte]
        omega
      simp only [φFanOne, hq, and_self, ↓reduceIte]
      rw [hqe, glue_apply_emb]
      have hne : ¬ (q.val - (n + 2 ^ n + (2 ^ k.val - 1)) + 1 = 0) := by omega
      simp only [Function.comp_apply, hne, ↓reduceIte, he0]
    · simp only [φFanOne, hq, ↓reduceIte]
      by_cases hqk : q = ⟨k.val, by omega⟩
      · subst hqk; rw [← he0, glue_apply_emb]; simp
      · refine glue_of_not e _ z fun i hi => ?_
        have hv := congrArg Fin.val hi
        rw [he_val] at hv
        split_ifs at hv with hi0
        · exact hqk (Fin.ext (by dsimp at hv ⊢; omega))
        · have := i.isLt; exact hq ⟨by omega, by omega⟩
  have hFanPref : ∀ (m : ℕ) (hm : m ≤ n),
      ComputesClassical ((List.finRange m).flatMap fun k => fanOne ⟨k.val, by omega⟩)
        (fun z q =>
          if hq : n + 2 ^ n ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ m - 1) then
            xor (z q) (z ⟨Nat.log 2 (q.val - (n + 2 ^ n) + 1), by
              have hlt : q.val - (n + 2 ^ n) + 1 < 2 ^ m := by
                have := Nat.one_le_two_pow (n := m); omega
              have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
              omega⟩)
          else z q) := by
    intro m hm
    induction m with
    | zero =>
      rw [computesClassical_iff]; intro z
      have : (fun q : Fin N =>
          if hq : n + 2 ^ n ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ 0 - 1) then
            xor (z q) (z ⟨Nat.log 2 (q.val - (n + 2 ^ n) + 1), by omega⟩)
          else z q) = z := by
        funext q; split_ifs with hq
        · exfalso; omega
        · rfl
      rw [this]; exact computesClassical_nil.eval z
    | succ m ih =>
      have hflat : ((List.finRange (m + 1)).flatMap fun k => fanOne ⟨k.val, by omega⟩) =
          ((List.finRange m).flatMap fun k => fanOne ⟨k.val, by omega⟩) ++
          fanOne ⟨m, by omega⟩ := by
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        congr 1; rw [List.flatMap_map]; rfl
      have hcomp := computesClassical_append (ih (by omega)) (hFanOne ⟨m, by omega⟩)
      rw [computesClassical_iff]; intro z
      rw [hflat, hcomp.eval z]; congr 1; funext q
      simp only [Function.comp_apply, φFanOne]
      have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      have hzm : (if hq : n + 2 ^ n ≤ m ∧ m < n + 2 ^ n + (2 ^ m - 1) then
          xor (z ⟨m, by omega⟩) (z ⟨Nat.log 2 (m - (n + 2 ^ n) + 1), by omega⟩)
          else z ⟨m, by omega⟩) = z ⟨m, by omega⟩ := by
        split_ifs with h; · omega
        · rfl
      by_cases hband : n + 2 ^ n + (2 ^ m - 1) ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ (m + 1) - 1)
      · have hnot_prev : ¬ (n + 2 ^ n ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ m - 1)) := by omega
        have hin_new : n + 2 ^ n ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ (m + 1) - 1) := by omega
        have hlog : Nat.log 2 (q.val - (n + 2 ^ n) + 1) = m := by
          apply Nat.log_eq_of_pow_le_of_lt_pow <;> omega
        rw [ite_eq_left hband, dite_eq_right hnot_prev, dite_eq_left hin_new, hzm]
        congr 2; exact Fin.ext hlog.symm
      · rw [ite_eq_right hband]
        by_cases hprev : n + 2 ^ n ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ m - 1)
        · have hin_new : n + 2 ^ n ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ (m + 1) - 1) := by omega
          rw [dite_eq_left hprev, dite_eq_left hin_new]
        · have hnot_new : ¬ (n + 2 ^ n ≤ q.val ∧ q.val < n + 2 ^ n + (2 ^ (m + 1) - 1)) := by omega
          rw [dite_eq_right hprev, dite_eq_right hnot_new]
  have hFanAll : ComputesClassical Cfan
      (fun z q =>
        if hq : n + 2 ^ n ≤ q.val then
          xor (z q) (z ⟨Nat.log 2 (q.val - (n + 2 ^ n) + 1), by
            have hlt : q.val - (n + 2 ^ n) + 1 < 2 ^ n := by have := q.isLt; omega
            have hlg : Nat.log 2 (q.val - (n + 2 ^ n) + 1) < n :=
              (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
            omega⟩)
        else z q) := by
    have h := hFanPref n le_rfl
    rw [computesClassical_iff]; intro z
    have hcf : Cfan = (List.finRange n).flatMap fun k => fanOne ⟨k.val, k.isLt⟩ := rfl
    rw [hcf, h.eval z]; congr 1; funext q
    have hqlt : q.val < n + 2 ^ n + (2 ^ n - 1) := q.isLt
    by_cases hq : n + 2 ^ n ≤ q.val
    · simp [hq, hqlt]
    · simp [hq]
  have hLayerAct : ∀ k : Fin n,
      ComputesClassical (layer k)
        (fun z q =>
          if hq : n + 2 ^ k.val ≤ q.val ∧ q.val < n + 2 ^ (k.val + 1) then
            xor (z q)
              (z ⟨n + (q.val - (n + 2 ^ k.val)), by
                have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
                  calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
                    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
                have hpow2 : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by ring
                omega⟩ &&
               z ⟨n + 2 ^ n + (2 ^ k.val - 1) + (q.val - (n + 2 ^ k.val)), by
                have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
                have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
                  calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
                    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
                have hpow2 : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by ring
                omega⟩)
          else z q) := by
    intro k
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ 2 ^ n := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) k.isLt
    have hpow2 : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by ring
    suffices hlist : ∀ (l : List (Fin (2 ^ k.val))), l.Nodup →
        ComputesClassical
          (l.map fun r => toffoliGate (N := N)
            ⟨n + r.val, by have := r.isLt; omega⟩
            ⟨n + 2 ^ n + (2 ^ k.val - 1) + r.val, by have := r.isLt; omega⟩
            ⟨n + 2 ^ k.val + r.val, by have := r.isLt; omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
          (fun z q =>
            if hq : n + 2 ^ k.val ≤ q.val ∧ q.val < n + 2 ^ (k.val + 1) then
              if (⟨q.val - (n + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈ l then
                xor (z q)
                  (z ⟨n + (q.val - (n + 2 ^ k.val)), by omega⟩ &&
                   z ⟨n + 2 ^ n + (2 ^ k.val - 1) + (q.val - (n + 2 ^ k.val)), by omega⟩)
              else z q
            else z q) by
      rw [computesClassical_iff]; intro z
      rw [(hlist (List.finRange (2 ^ k.val)) (List.nodup_finRange _)).eval z]
      congr 1; funext q
      by_cases hq : n + 2 ^ k.val ≤ q.val ∧ q.val < n + 2 ^ (k.val + 1)
      · rw [dite_eq_left hq, dite_eq_left hq, ite_eq_left (List.mem_finRange _)]
      · rw [dite_eq_right hq, dite_eq_right hq]
    intro l hl
    induction l with
    | nil =>
      rw [computesClassical_iff]; intro z
      have : (fun q : Fin N =>
          if hq : n + 2 ^ k.val ≤ q.val ∧ q.val < n + 2 ^ (k.val + 1) then
            if (⟨q.val - (n + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈
                ([] : List (Fin (2 ^ k.val)))
            then xor (z q)
              (z ⟨n + (q.val - (n + 2 ^ k.val)), by omega⟩ &&
               z ⟨n + 2 ^ n + (2 ^ k.val - 1) + (q.val - (n + 2 ^ k.val)), by omega⟩)
            else z q
          else z q) = z := by
        funext q
        by_cases hq : n + 2 ^ k.val ≤ q.val ∧ q.val < n + 2 ^ (k.val + 1) <;> simp [hq]
      rw [this]; exact computesClassical_nil.eval z
    | cons a l ih =>
      obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
      have h1 := computesClassical_toffoliGate (N := N)
        ⟨n + a.val, by have := a.isLt; omega⟩
        ⟨n + 2 ^ n + (2 ^ k.val - 1) + a.val, by have := a.isLt; omega⟩
        ⟨n + 2 ^ k.val + a.val, by have := a.isLt; omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have h2 := ih hl'
      rw [computesClassical_iff]; intro z
      have hcomp := (computesClassical_append h1 h2).eval z
      change Circuit.eval _ (ket z) = _ at hcomp
      rw [List.map_cons, ← List.singleton_append, hcomp]
      congr 1; funext q
      simp only [Function.comp_apply]
      have hne_c1 : ∀ (r : ℕ) (hr : r < 2 ^ k.val),
          (⟨n + r, by omega⟩ : Fin N) ≠ ⟨n + 2 ^ k.val + a.val, by have := a.isLt; omega⟩ := by
        intro r hr h; have := congrArg Fin.val h; dsimp at this; omega
      have hne_c2 : ∀ (r : ℕ) (hr : r < 2 ^ k.val),
          (⟨n + 2 ^ n + (2 ^ k.val - 1) + r, by omega⟩ : Fin N) ≠
          ⟨n + 2 ^ k.val + a.val, by have := a.isLt; omega⟩ := by
        intro r hr h; have := congrArg Fin.val h; dsimp at this; omega
      by_cases hq : n + 2 ^ k.val ≤ q.val ∧ q.val < n + 2 ^ (k.val + 1)
      · rw [dite_eq_left hq, dite_eq_left hq]
        by_cases hqa : q = ⟨n + 2 ^ k.val + a.val, by have := a.isLt; omega⟩
        · have hqv : q.val = n + 2 ^ k.val + a.val := congrArg Fin.val hqa
          have hfin : (⟨q.val - (n + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) = a :=
            Fin.ext (by dsimp; omega)
          have hnotl : ¬ a ∈ l := ha
          simp only [hfin, hnotl, ↓reduceIte, List.mem_cons_self]
          have hupd : Function.update z ⟨n + 2 ^ k.val + a.val, by have := a.isLt; omega⟩
              (xor (z ⟨n + 2 ^ k.val + a.val, by have := a.isLt; omega⟩)
                (z ⟨n + a.val, by have := a.isLt; omega⟩ &&
                 z ⟨n + 2 ^ n + (2 ^ k.val - 1) + a.val, by have := a.isLt; omega⟩)) q =
              xor (z ⟨n + 2 ^ k.val + a.val, by have := a.isLt; omega⟩)
                (z ⟨n + a.val, by have := a.isLt; omega⟩ &&
                 z ⟨n + 2 ^ n + (2 ^ k.val - 1) + a.val, by have := a.isLt; omega⟩) :=
            (congrArg (Function.update z _ _) hqa).trans (Function.update_self _ _ _)
          rw [hupd]
          congr 1
          · exact congrArg z hqa.symm
          · congr 1
            · congr 1; ext; dsimp; omega
            · congr 1; ext; dsimp; omega
        · rw [Function.update_of_ne hqa]
          have hne_idx : (⟨q.val - (n + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ≠ a := by
            intro h; apply hqa; ext; have := congrArg Fin.val h; dsimp at this ⊢
            have := a.isLt; have := q.isLt; omega
          by_cases hmem : (⟨q.val - (n + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈ l
          · have hmem' : (⟨q.val - (n + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈ a :: l :=
              List.mem_cons_of_mem a hmem
            have hlt_sub : q.val - (n + 2 ^ k.val) < 2 ^ k.val := by omega
            simp only [hmem, hmem', ↓reduceIte,
              Function.update_of_ne (hne_c1 _ hlt_sub),
              Function.update_of_ne (hne_c2 _ hlt_sub)]
          · have hnot' : ¬ (⟨q.val - (n + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈ a :: l := by
              intro h; rcases List.mem_cons.mp h with h1 | h2
              · exact hne_idx h1
              · exact hmem h2
            simp only [hmem, hnot', ↓reduceIte]
      · simp only [hq, ↓reduceDIte]
        have hqa : q ≠ ⟨n + 2 ^ k.val + a.val, by have := a.isLt; omega⟩ := by
          intro h; rw [h] at hq; dsimp at hq; have := a.isLt; omega
        exact Function.update_of_ne hqa _ _
  rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, hFanAll.eval x]
  let xIn : Fin n → Bool := fun i => x ⟨i.val, by omega⟩
  let state : (m : ℕ) → m ≤ n → Fin N → Bool := fun m hm q =>
    if h1 : q.val < n then x q
    else if h2 : q.val < n + 2 ^ m then monomialBit n xIn (q.val - n)
    else if h3 : q.val < n + 2 ^ n then false
    else xIn ⟨Nat.log 2 (q.val - (n + 2 ^ n) + 1), by
      have hlt : q.val - (n + 2 ^ n) + 1 < 2 ^ n := by have := q.isLt; omega
      exact (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt⟩
  have hAfterNot : Circuit.eval Cnot0 (ket (fun q =>
      if hq : n + 2 ^ n ≤ q.val then
        xor (x q) (x ⟨Nat.log 2 (q.val - (n + 2 ^ n) + 1), by
          have hlt : q.val - (n + 2 ^ n) + 1 < 2 ^ n := by have := q.isLt; omega
          have hlg : Nat.log 2 (q.val - (n + 2 ^ n) + 1) < n :=
            (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
          omega⟩)
      else x q)) = ket (state 0 (Nat.zero_le n)) := by
    rw [(computesClassical_notGate (N := N) ⟨n, by omega⟩).eval _]
    congr 1; funext q
    by_cases hq0 : q = ⟨n, by omega⟩
    · subst hq0
      have hx0 : x ⟨n, by omega⟩ = false := hout0 ⟨0, by omega⟩
      simp [Function.update_self, state, show ¬ (n + 2 ^ n ≤ n) by omega, hx0, monomialBit_zero]
    · rw [Function.update_of_ne hq0]
      by_cases h1 : q.val < n
      · simp [state, h1, show ¬ (n + 2 ^ n ≤ q.val) by omega]
      · by_cases h2 : q.val < n + 2 ^ n
        · have hnot0 : ¬ (q.val < n + 1) := by
            intro h; apply hq0; ext; dsimp; omega
          have hxout : x q = false := hout0 ⟨q.val - n, by omega⟩ |> fun h => by
            convert h using 2; ext; dsimp; omega
          simp [state, h1, h2, hnot0, show ¬ (n + 2 ^ n ≤ q.val) by omega, hxout]
        · have hge : n + 2 ^ n ≤ q.val := by omega
          have hxa : x q = false :=
            hanc0 ⟨q.val - (n + 2 ^ n), by have := q.isLt; omega⟩ |> fun h => by
              convert h using 2; ext; dsimp; omega
          simp [state, h1, h2, hge, show ¬ (q.val < n + 1) by omega, hxa, xIn]
  rw [hAfterNot]
  have hTofStep : ∀ (m : ℕ) (hm : m ≤ n),
      Circuit.eval ((List.finRange m).flatMap fun k => layer ⟨k.val, by omega⟩)
        (ket (state 0 (Nat.zero_le n))) = ket (state m hm) := by
    intro m hm
    induction m with
    | zero => simp [Circuit.eval_nil]
    | succ m ih =>
      have hflat : ((List.finRange (m + 1)).flatMap fun k => layer ⟨k.val, by omega⟩) =
          ((List.finRange m).flatMap fun k => layer ⟨k.val, by omega⟩) ++ layer ⟨m, by omega⟩ := by
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        congr 1; rw [List.flatMap_map]; rfl
      rw [hflat, Circuit.eval_append, ih (by omega), (hLayerAct ⟨m, by omega⟩).eval _]
      congr 1; funext q
      have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow : 2 ^ m + 2 ^ m ≤ 2 ^ n := by
        calc 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by ring
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hm
      have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      by_cases hband : n + 2 ^ m ≤ q.val ∧ q.val < n + 2 ^ (m + 1)
      · simp only [hband, and_self, ↓reduceDIte]
        have hst_q : state m (by omega) q = false := by
          simp [state, show ¬ q.val < n by omega, show ¬ q.val < n + 2 ^ m by omega,
            show q.val < n + 2 ^ n by omega]
        have hst_prev : state m (by omega) ⟨n + (q.val - (n + 2 ^ m)), by omega⟩ =
            monomialBit n xIn (q.val - (n + 2 ^ m)) := by
          simp only [state, show ¬ (n + (q.val - (n + 2 ^ m)) < n) by omega, ↓reduceDIte,
            show n + (q.val - (n + 2 ^ m)) < n + 2 ^ m by omega]
          congr 1; omega
        have hst_copy : state m (by omega)
            ⟨n + 2 ^ n + (2 ^ m - 1) + (q.val - (n + 2 ^ m)), by omega⟩ = xIn ⟨m, by omega⟩ := by
          have hlog :
              Nat.log 2 (n + 2 ^ n + (2 ^ m - 1) + (q.val - (n + 2 ^ m)) - (n + 2 ^ n) + 1) = m :=
            Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
          simp only [state,
            show ¬ (n + 2 ^ n + (2 ^ m - 1) + (q.val - (n + 2 ^ m)) < n) by omega,
            show ¬ (n + 2 ^ n + (2 ^ m - 1) + (q.val - (n + 2 ^ m)) < n + 2 ^ m) by omega,
            show ¬ (n + 2 ^ n + (2 ^ m - 1) + (q.val - (n + 2 ^ m)) < n + 2 ^ n) by omega,
            ↓reduceDIte]
          congr 1; exact Fin.ext hlog
        rw [hst_q, Bool.false_xor, hst_prev, hst_copy]
        simp only [state, show ¬ q.val < n by omega, show q.val < n + 2 ^ (m + 1) by omega,
          ↓reduceDIte]
        have hsub : q.val - n = 2 ^ m + (q.val - (n + 2 ^ m)) := by omega
        rw [hsub, monomialBit_two_pow_add (by omega) (by omega) xIn]
      · simp only [hband, ↓reduceDIte]
        by_cases h1 : q.val < n
        · simp [state, h1]
        · by_cases h2 : q.val < n + 2 ^ m
          · simp [state, h1, h2, show q.val < n + 2 ^ (m + 1) by omega]
          · have hnot : ¬ (q.val < n + 2 ^ (m + 1)) := by omega
            simp [state, h1, h2, hnot]
  have hctof_eq : Ctof = (List.finRange n).flatMap fun k => layer ⟨k.val, k.isLt⟩ := rfl
  rw [hctof_eq, hTofStep n le_rfl, hFanAll.eval _]
  congr 1; funext q
  by_cases h1 : q.val < n
  · simp [state, h1, show ¬ (n + 2 ^ n ≤ q.val) by omega]
  · by_cases h2 : q.val < n + 2 ^ n
    · simp [state, h1, h2, show ¬ (n + 2 ^ n ≤ q.val) by omega, xIn]
    · have hge : n + 2 ^ n ≤ q.val := by omega
      simp only [h1, h2, hge, ↓reduceDIte, ↓reduceIte]
      have hst_in : state n le_rfl ⟨Nat.log 2 (q.val - (n + 2 ^ n) + 1), by
          have hlt : q.val - (n + 2 ^ n) + 1 < 2 ^ n := by have := q.isLt; omega
          have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
          omega⟩ = xIn ⟨Nat.log 2 (q.val - (n + 2 ^ n) + 1), by
          have hlt : q.val - (n + 2 ^ n) + 1 < 2 ^ n := by have := q.isLt; omega
          exact (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt⟩ := by
        have hlt : q.val - (n + 2 ^ n) + 1 < 2 ^ n := by have := q.isLt; omega
        have hlg : Nat.log 2 (q.val - (n + 2 ^ n) + 1) < n :=
          (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
        simp [state, hlg, xIn]
      rw [hst_in]
      simp [state, h1, h2]

/-- **Lemma (`lem:general_monomial`, `main.tex:255-260`)**:
There is a quantum circuit over `nctGateSet` computing all `{π_S : S ⊆ [n]}` in `O(2^n)` size,
`O(n)` depth, with `2^n` clean ancillas (all restored to `0`). -/
theorem lem_general_monomial :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ C : Circuit (n + 2 ^ n + 2 ^ n),
        Circuit.IsOver nctGateSet C ∧
        (∀ x : Fin (n + 2 ^ n + 2 ^ n) → Bool,
          (∀ m : Fin (2 ^ n), x ⟨n + m.val, by omega⟩ = false) →
          (∀ a : Fin (2 ^ n), x ⟨n + 2 ^ n + a.val, by omega⟩ = false) →
          Circuit.eval C (ket x) =
            ket (fun q =>
              if h1 : q.val < n then x q
              else if q.val < n + 2 ^ n then
                monomialBit n (fun i => x ⟨i.val, by omega⟩) (q.val - n)
              else false)) ∧
        (C.length : ℝ) ≤ C_s * (2 : ℝ) ^ n ∧
        (circuitDepth C : ℝ) ≤ C_d * n := by
  refine ⟨5, 8, by norm_num, by norm_num, fun n hn => ?_⟩
  have h2pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let e : Fin (n + 2 ^ n + (2 ^ n - 1)) ↪ Fin (n + 2 ^ n + 2 ^ n) :=
    ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩,
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have he_val : ∀ i : Fin (n + 2 ^ n + (2 ^ n - 1)), (e i).val = i.val := fun _ => rfl
  let C := Circuit.mapWires e (monomialCircuit n)
  refine ⟨C, isOver_mapWires e (isOver_monomialCircuit n), ?_, ?_, ?_⟩
  · intro x hout0 hanc0
    have hsub := eval_monomialCircuit n (x ∘ e)
      (fun m => by
        have he : e ⟨n + m.val, by omega⟩ = ⟨n + m.val, by omega⟩ := Fin.ext (he_val _)
        simpa only [Function.comp_apply, he] using hout0 m)
      (fun a => by
        have he : e ⟨n + 2 ^ n + a.val, by have := a.isLt; omega⟩ =
            ⟨n + 2 ^ n + a.val, by have := a.isLt; omega⟩ := Fin.ext (he_val _)
        simpa only [Function.comp_apply, he] using hanc0 ⟨a.val, by have := a.isLt; omega⟩)
    rw [eval_mapWires_ket e (monomialCircuit n) x _ hsub]
    congr 1; funext q
    by_cases hql : q.val < n + 2 ^ n + (2 ^ n - 1)
    · have hqe : q = e ⟨q.val, hql⟩ := Fin.ext (he_val ⟨q.val, hql⟩).symm
      rw [hqe, glue_apply_emb]
      by_cases h1 : q.val < n
      · have h1' : (e ⟨q.val, hql⟩).val < n := by rw [he_val]; exact h1
        simp only [h1, h1', ↓reduceDIte, Function.comp_apply]
      · by_cases h2 : q.val < n + 2 ^ n
        · simp only [he_val, h1, h2, ↓reduceDIte, ↓reduceIte]; rfl
        · have h1' : ¬ (e ⟨q.val, hql⟩).val < n := by rw [he_val]; exact h1
          have h2' : ¬ (e ⟨q.val, hql⟩).val < n + 2 ^ n := by rw [he_val]; exact h2
          simp only [h1, h2, h1', h2', ↓reduceDIte, ↓reduceIte]
    · have hnot : ∀ i, e i ≠ q := fun i hi => by
        have := congrArg Fin.val hi; rw [he_val] at this; have := i.isLt; omega
      rw [glue_of_not e _ x hnot]
      have h1 : ¬ q.val < n := by omega
      have h2 : ¬ q.val < n + 2 ^ n := by omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
      have := hanc0 ⟨q.val - (n + 2 ^ n), by have := q.isLt; omega⟩
      convert this using 2; ext; dsimp; omega
  · have h := (monomialCircuit_resources n).1
    have hlen : C.length = (monomialCircuit n).length := by simp [C, Circuit.mapWires]
    rw [hlen]; exact_mod_cast h
  · have h := (monomialCircuit_resources n).2
    have hdep : circuitDepth C = circuitDepth (monomialCircuit n) := circuitDepth_mapWires e _
    rw [hdep]
    have hR : (circuitDepth (monomialCircuit n) : ℝ) ≤ 5 * (n : ℝ) + 3 := by exact_mod_cast h
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

end Papers.arxiv_2607_28402
