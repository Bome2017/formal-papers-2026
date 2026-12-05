module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2608_00741.QuantumOracle

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressed-Oracle Primitives: Fourier Conjugation, Walsh–Hadamard, and Standard Decomposition

This module provides the exact unitary building blocks for the compressed-oracle coupling used to
prove the `Ω(n^{1/3})` and `Ω(m^{1/3})` lower bounds in **Lemma 4.3** and **Theorem 4.4** of
Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar Means"* (`arXiv:2608.00741`):

1. `addOracle g h` and its exact Fourier conjugation (`exists_phase_circuit_eq`) to the phase
   oracle `phaseOracle g h`.
2. `walshHadamard` on `ι → Bool` with exact phase-to-bitflip conjugation
   (`walshHadamard_phase_conj`).
3. Zhandry's standard decomposition `stdDecomp m` on `Option (ZMod m)` as a Householder reflection,
   and product-of-involutions `tensorAll` with single-site conjugation
   (`tensorAll_single_site_conj`).
4. The global compressed query unitaries `oracleY` (conditioned on `D_b z = false`) and `oracleN`
   (unconditional `stdDecomp`), together with exact average-acceptance identities connecting
   compressed runs to `𝔼_𝒴[C.acceptProb]` and `𝔼_𝒩[C.acceptProb]`.
-/

public section

namespace Papers.arxiv_2608_00741

open Cslib.Quantum
open scoped BigOperators ComplexConjugate

/-! ### Reversible Addition/XOR Oracle and Additive Characters on `ZMod m` -/

/-- Underlying bijection `((a, c), z) ↦ ((a + g z, xor c (h z)), z)` of the standard reversible
function oracle for `(g, h) : (Fin L → ZMod m) × (Fin L → Bool)`. -/
def addOracleEquiv {m L : ℕ} (g : Fin L → ZMod m) (h : Fin L → Bool) :
    ((ZMod m × Bool) × Fin L) ≃ ((ZMod m × Bool) × Fin L) where
  toFun := fun ⟨⟨a, c⟩, z⟩ ↦ ((a + g z, xor c (h z)), z)
  invFun := fun ⟨⟨a, c⟩, z⟩ ↦ ((a - g z, xor c (h z)), z)
  left_inv := fun ⟨⟨a, c⟩, z⟩ ↦ by ext <;> simp
  right_inv := fun ⟨⟨a, c⟩, z⟩ ↦ by ext <;> simp

/-- Reversible function oracle `addOracle g h |((a, c), z)⟩ = |((a + g z, xor c (h z)), z)⟩`. -/
noncomputable def addOracle {m L : ℕ} [NeZero m] (g : Fin L → ZMod m) (h : Fin L → Bool) :
    EuclideanSpace ℂ ((ZMod m × Bool) × Fin L) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((ZMod m × Bool) × Fin L) :=
  reindexUnitary (addOracleEquiv g h)

/-- Action of `addOracle g h` on computational basis states. -/
theorem addOracle_ket {m L : ℕ} [NeZero m] (g : Fin L → ZMod m) (h : Fin L → Bool)
    (a : ZMod m) (c : Bool) (z : Fin L) :
    addOracle g h (ket ((a, c), z)) = ket ((a + g z, xor c (h z)), z) := by
  ext ⟨⟨a', c'⟩, z'⟩
  simp only [addOracle, reindexUnitary_apply, ket_apply, addOracleEquiv, Equiv.coe_fn_symm_mk,
    Prod.mk.injEq]
  by_cases hz : z' = z
  · subst hz
    have ha : (a' - g z' = a) ↔ (a' = a + g z') := sub_eq_iff_eq_add
    have hc : (xor c' (h z') = c) ↔ (c' = xor c (h z')) := by
      cases c <;> cases c' <;> cases h z' <;> decide
    simp [ha, hc]
  · simp [hz]

/-- Additive character `χ_m(u, y) = exp(2 π i · (u * y).val / m)` on `ZMod m`. -/
noncomputable def zmodChar (m : ℕ) (u y : ZMod m) : ℂ :=
  Complex.exp (((2 * Real.pi * ((u * y).val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)

theorem zmodChar_norm (m : ℕ) (u y : ZMod m) : ‖zmodChar m u y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem zmodChar_zero_right (m : ℕ) (u : ZMod m) : zmodChar m u 0 = 1 := by
  simp [zmodChar]

theorem zmodChar_zero_left (m : ℕ) (y : ZMod m) : zmodChar m 0 y = 1 := by
  simp [zmodChar]

theorem zmodChar_add_right (m : ℕ) [NeZero m] (u a b : ZMod m) :
    zmodChar m u (a + b) = zmodChar m u a * zmodChar m u b := by
  simp only [zmodChar, ← Complex.exp_add, mul_add]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmod := Nat.div_add_mod ((u * a).val + (u * b).val) m
  have hval : (u * a + u * b).val = ((u * a).val + (u * b).val) % m := ZMod.val_add (u * a) (u * b)
  set q : ℕ := ((u * a).val + (u * b).val) / m
  have hdiff : ((u * a + u * b).val : ℝ) =
      ((u * a).val : ℝ) + ((u * b).val : ℝ) - (q : ℝ) * (m : ℝ) := by
    have hnat : (u * a + u * b).val + q * m = (u * a).val + (u * b).val := by
      rw [hval]; linarith [mul_comm m q]
    have hcast : ((u * a + u * b).val : ℝ) + (q : ℝ) * (m : ℝ) =
        ((u * a).val : ℝ) + ((u * b).val : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp : (((2 * Real.pi * ((u * a + u * b).val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((u * a).val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I +
       ((2 * Real.pi * ((u * b).val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) +
      ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [hdiff]; push_cast; field_simp [hmc]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem zmodChar_neg_right (m : ℕ) [NeZero m] (u y : ZMod m) :
    zmodChar m u (-y) = star (zmodChar m u y) := by
  have h1 : zmodChar m u y * zmodChar m u (-y) = 1 := by
    rw [← zmodChar_add_right, add_neg_cancel, zmodChar_zero_right]
  have h2 : zmodChar m u y * star (zmodChar m u y) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', zmodChar_norm]; simp
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

theorem zmodChar_comm (m : ℕ) (u y : ZMod m) :
    zmodChar m u y = zmodChar m y u := by
  simp only [zmodChar, mul_comm u y]

theorem zmodChar_neg_left (m : ℕ) [NeZero m] (u y : ZMod m) :
    zmodChar m (-u) y = star (zmodChar m u y) := by
  rw [zmodChar_comm, zmodChar_neg_right, zmodChar_comm]

theorem sum_zmodChar (m : ℕ) [NeZero m] (u : ZMod m) :
    ∑ y : ZMod m, zmodChar m u y = if u = 0 then (m : ℂ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [ite_true, zmodChar_zero_left, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · simp only [hu, ite_false]
    have hshift : zmodChar m u 1 * ∑ y : ZMod m, zmodChar m u y =
        ∑ y : ZMod m, zmodChar m u y := by
      rw [Finset.mul_sum]
      calc ∑ y : ZMod m, zmodChar m u 1 * zmodChar m u y
          = ∑ y : ZMod m, zmodChar m u (1 + y) :=
            Finset.sum_congr rfl fun y _ ↦ (zmodChar_add_right m u 1 y).symm
        _ = ∑ y : ZMod m, zmodChar m u y :=
            Fintype.sum_equiv (Equiv.addLeft (1 : ZMod m)) _ _ (fun _ ↦ rfl)
    have hne1 : zmodChar m u 1 ≠ 1 := by
      intro heq
      simp only [zmodChar, mul_one] at heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨k, hk⟩
      have hreal : 2 * Real.pi * (u.val : ℝ) / (m : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hk
        simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero] at h1
        have hL : ((((2 * Real.pi * (u.val : ℝ) / (m : ℝ) : ℝ) : ℂ))).re =
            2 * Real.pi * (u.val : ℝ) / (m : ℝ) := Complex.ofReal_re _
        have hR : (((k : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I).re =
            (k : ℝ) * (2 * Real.pi) := by
          have : (k : ℂ) * (2 * Real.pi * Complex.I) / Complex.I =
              (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
            push_cast; field_simp [Complex.I_ne_zero]
          rw [this, Complex.ofReal_re]
        linarith
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
      have hpi := Real.pi_ne_zero
      have hu_eq : (u.val : ℝ) = (k : ℝ) * (m : ℝ) := by
        field_simp [hmpos.ne', hpi] at hreal; linarith
      have hu_lt : u.val < m := ZMod.val_lt u
      have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hu ((ZMod.val_eq_zero u).mp h0)
      have hu_int : (u.val : ℤ) = k * (m : ℤ) := by exact_mod_cast hu_eq
      have hk_pos : 0 < k := by nlinarith
      have : (m : ℤ) ≤ (u.val : ℤ) := by nlinarith
      omega
    have hmul0 : (zmodChar m u 1 - 1) * ∑ y : ZMod m, zmodChar m u y = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

/-- Single-qubit Hadamard gate on `EuclideanSpace ℂ Bool`. -/
private noncomputable def boolHadamard :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool where
  toFun ψ := WithLp.toLp 2 fun b ↦
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (ψ.ofLp false + (if b then (-1 : ℂ) else 1) * ψ.ofLp true)
  map_add' ψ₁ ψ₂ := by ext b; cases b <;> simp <;> ring
  map_smul' c ψ := by ext b; cases b <;> simp <;> ring
  invFun ψ := WithLp.toLp 2 fun b ↦
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (ψ.ofLp false + (if b then (-1 : ℂ) else 1) * ψ.ofLp true)
  left_inv ψ := by
    have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    ext b; cases b
    · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * _ = _
      simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, neg_mul]
      linear_combination (2 * ψ.ofLp false) * h2
    · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * _ = _
      simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, neg_mul]
      linear_combination (2 * ψ.ofLp true) * h2
  right_inv ψ := by
    have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    ext b; cases b
    · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * _ = _
      simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, neg_mul]
      linear_combination (2 * ψ.ofLp false) * h2
    · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * _ = _
      simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, neg_mul]
      linear_combination (2 * ψ.ofLp true) * h2
  norm_map' ψ := by
    have h2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : ‖WithLp.toLp 2 (fun b : Bool ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (ψ.ofLp false + (if b then (-1 : ℂ) else 1) * ψ.ofLp true))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, Fintype.sum_bool]
      simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, neg_mul, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, h2]
      have hpar := parallelogram_law_with_norm ℂ (ψ.ofLp false) (ψ.ofLp true)
      have hsub : ψ.ofLp false + -ψ.ofLp true = ψ.ofLp false - ψ.ofLp true :=
        (sub_eq_add_neg _ _).symm
      rw [hsub]; nlinarith [sq (‖ψ.ofLp false + ψ.ofLp true‖), sq (‖ψ.ofLp false - ψ.ofLp true‖),
        sq ‖ψ.ofLp false‖, sq ‖ψ.ofLp true‖]
    change ‖WithLp.toLp 2 (fun b : Bool ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (ψ.ofLp false + (if b then (-1 : ℂ) else 1) * ψ.ofLp true))‖ = ‖ψ‖
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 (fun b : Bool ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (ψ.ofLp false + (if b then (-1 : ℂ) else 1) * ψ.ofLp true)))]

/-- Quantum Fourier Transform on `EuclideanSpace ℂ (ZMod m)`. -/
private noncomputable def zmodQFT (m : ℕ) [NeZero m] :
    EuclideanSpace ℂ (ZMod m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod m) where
  toFun ψ := WithLp.toLp 2 fun u ↦
    ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ a : ZMod m, zmodChar m u a * ψ.ofLp a
  map_add' ψ₁ ψ₂ := by ext u; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext u; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  invFun ψ := WithLp.toLp 2 fun a ↦
    ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ u : ZMod m, zmodChar m (-u) a * ψ.ofLp u
  left_inv ψ := by
    ext a
    simp only [Finset.mul_sum, ← mul_assoc]
    have hswap : ∑ u : ZMod m, ∑ a' : ZMod m,
          ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * zmodChar m (-u) a *
            ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * zmodChar m u a' * ψ.ofLp a' =
        ∑ a' : ZMod m, ((1 / (m : ℝ) : ℝ) : ℂ) *
          (∑ u : ZMod m, zmodChar m u (a' - a)) * ψ.ofLp a' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsq : ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) =
          ((1 / (m : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg m)]
      have hch : zmodChar m (-u) a * zmodChar m u a' = zmodChar m u (a' - a) := by
        rw [zmodChar_neg_left, ← zmodChar_neg_right, mul_comm, ← zmodChar_add_right, sub_eq_add_neg]
      linear_combination (zmodChar m u (a' - a) * ψ.ofLp a') * hsq +
        (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ψ.ofLp a') * hch
    rw [hswap, Finset.sum_eq_single a]
    · simp only [sub_self, zmodChar_zero_right, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      push_cast; field_simp [hm]
    · intro a' _ hne
      have hsub : a' - a ≠ 0 := sub_ne_zero.mpr hne
      have h0 : ∑ u : ZMod m, zmodChar m u (a' - a) = 0 := by
        simp_rw [zmodChar_comm m _ (a' - a)]; rw [sum_zmodChar]; simp [hsub]
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  right_inv ψ := by
    ext u
    simp only [Finset.mul_sum, ← mul_assoc]
    have hswap : ∑ a : ZMod m, ∑ u' : ZMod m,
          ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * zmodChar m u a *
            ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * zmodChar m (-u') a * ψ.ofLp u' =
        ∑ u' : ZMod m, ((1 / (m : ℝ) : ℝ) : ℂ) *
          (∑ a : ZMod m, zmodChar m (u - u') a) * ψ.ofLp u' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsq : ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) =
          ((1 / (m : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg m)]
      have hch : zmodChar m u a * zmodChar m (-u') a = zmodChar m (u - u') a := by
        rw [zmodChar_comm m u a, zmodChar_comm m (-u') a, ← zmodChar_add_right,
          zmodChar_comm m a, sub_eq_add_neg]
      linear_combination (zmodChar m (u - u') a * ψ.ofLp u') * hsq +
        (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ψ.ofLp u') * hch
    rw [hswap, Finset.sum_eq_single u]
    · simp only [sub_self, sum_zmodChar, ite_true]
      have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      push_cast; field_simp [hm]
    · intro u' _ hne
      have hsub : u - u' ≠ 0 := sub_ne_zero.mpr hne.symm
      rw [sum_zmodChar]; simp [hsub]
    · intro h; exact absurd (Finset.mem_univ _) h
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun u : ZMod m ↦
        ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ a : ZMod m, zmodChar m u a * ψ.ofLp a)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      have hinner : ∀ φ : EuclideanSpace ℂ (ZMod m),
          ((‖φ‖ ^ 2 : ℝ) : ℂ) = ∑ i : ZMod m, φ.ofLp i * star (φ.ofLp i) := fun φ ↦ by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      apply Complex.ofReal_injective
      rw [hinner, hinner]
      have h1 : ∀ u : ZMod m,
          (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ a : ZMod m, zmodChar m u a * ψ.ofLp a) *
            star (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ b : ZMod m, zmodChar m u b * ψ.ofLp b) =
          ∑ a : ZMod m, ∑ b : ZMod m,
            ((1 / (m : ℝ) : ℝ) : ℂ) * zmodChar m u (a - b) * (ψ.ofLp a * star (ψ.ofLp b)) :=
        fun u ↦ by
          rw [star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
          rw [show (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ a : ZMod m, zmodChar m u a * ψ.ofLp a) *
              ((∑ b : ZMod m, (starRingEnd ℂ) (zmodChar m u b * ψ.ofLp b)) *
                ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ)) =
              (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ)) *
                ((∑ a : ZMod m, zmodChar m u a * ψ.ofLp a) *
                  ∑ b : ZMod m, (starRingEnd ℂ) (zmodChar m u b * ψ.ofLp b)) by ring]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [map_mul, Complex.star_def]
          have hsq : ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) =
              ((1 / (m : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
              Real.mul_self_sqrt (Nat.cast_nonneg m)]
          have hch : zmodChar m u a * (starRingEnd ℂ) (zmodChar m u b) =
              zmodChar m u (a - b) := by
            rw [← Complex.star_def, ← zmodChar_neg_right, ← zmodChar_add_right, sub_eq_add_neg]
          linear_combination (zmodChar m u (a - b) * (ψ.ofLp a * (starRingEnd ℂ) (ψ.ofLp b))) *
              hsq +
            (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
              (ψ.ofLp a * (starRingEnd ℂ) (ψ.ofLp b))) * hch
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_eq_single a]
      · simp only [sub_self, zmodChar_zero_right, mul_one, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul]
        have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
        push_cast; field_simp [hm]
      · intro b _ hba
        have hsub : a - b ≠ 0 := sub_ne_zero.mpr hba.symm
        have hfac : ∑ u : ZMod m,
              ((1 / (m : ℝ) : ℝ) : ℂ) * zmodChar m u (a - b) * (ψ.ofLp a * star (ψ.ofLp b)) =
            ((1 / (m : ℝ) : ℝ) : ℂ) * (∑ u : ZMod m, zmodChar m (a - b) u) *
              (ψ.ofLp a * star (ψ.ofLp b)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ by rw [zmodChar_comm]
        rw [hfac, sum_zmodChar]; simp [hsub]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ‖WithLp.toLp 2 (fun u : ZMod m ↦
      ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ a : ZMod m, zmodChar m u a * ψ.ofLp a)‖ = ‖ψ‖
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 (fun u : ZMod m ↦
      ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ a : ZMod m, zmodChar m u a * ψ.ofLp a))]

/-- Phase oracle `phaseOracle g h |((u, v), z)⟩ = χ_m(u, g z) (-1)^{v ∧ h z} |((u, v), z)⟩`. -/
noncomputable def phaseOracle {m L : ℕ} [NeZero m]
    (g : Fin L → ZMod m) (h : Fin L → Bool) :
    EuclideanSpace ℂ ((ZMod m × Bool) × Fin L) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((ZMod m × Bool) × Fin L) where
  toFun ψ := WithLp.toLp 2 fun ⟨⟨u, v⟩, z⟩ ↦
    zmodChar m u (g z) * (if v && h z then (-1 : ℂ) else 1) * ψ.ofLp ((u, v), z)
  map_add' ψ₁ ψ₂ := by ext ⟨⟨u, v⟩, z⟩; simp [mul_add]
  map_smul' c ψ := by
    ext ⟨⟨u, v⟩, z⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun ψ := WithLp.toLp 2 fun ⟨⟨u, v⟩, z⟩ ↦
    zmodChar m (-u) (g z) * (if v && h z then (-1 : ℂ) else 1) * ψ.ofLp ((u, v), z)
  left_inv ψ := by
    ext ⟨⟨u, v⟩, z⟩
    have hch : zmodChar m (-u) (g z) * zmodChar m u (g z) = 1 := by
      rw [mul_comm, zmodChar_neg_left, Complex.star_def, Complex.mul_conj', zmodChar_norm]
      simp
    have hb : (if v && h z then (-1 : ℂ) else 1) * (if v && h z then (-1 : ℂ) else 1) = 1 := by
      cases v <;> cases h z <;> norm_num
    change (zmodChar m (-u) (g z) * (if v && h z then (-1 : ℂ) else 1)) *
      ((zmodChar m u (g z) * (if v && h z then (-1 : ℂ) else 1)) * ψ.ofLp ((u, v), z)) = _
    linear_combination ψ.ofLp ((u, v), z) * (if v && h z then (-1 : ℂ) else 1) ^ 2 * hch +
      ψ.ofLp ((u, v), z) * hb
  right_inv ψ := by
    ext ⟨⟨u, v⟩, z⟩
    have hch : zmodChar m u (g z) * zmodChar m (-u) (g z) = 1 := by
      rw [zmodChar_neg_left, Complex.star_def, Complex.mul_conj', zmodChar_norm]; simp
    have hb : (if v && h z then (-1 : ℂ) else 1) * (if v && h z then (-1 : ℂ) else 1) = 1 := by
      cases v <;> cases h z <;> norm_num
    change (zmodChar m u (g z) * (if v && h z then (-1 : ℂ) else 1)) *
      ((zmodChar m (-u) (g z) * (if v && h z then (-1 : ℂ) else 1)) * ψ.ofLp ((u, v), z)) = _
    linear_combination ψ.ofLp ((u, v), z) * (if v && h z then (-1 : ℂ) else 1) ^ 2 * hch +
      ψ.ofLp ((u, v), z) * hb
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun ⟨⟨u, v⟩, z⟩ _ ↦ ?_
    change ‖zmodChar m u (g z) * (if v && h z then (-1 : ℂ) else 1) * ψ.ofLp ((u, v), z)‖ ^ 2 = _
    have hb : ‖if v && h z then (-1 : ℂ) else 1‖ = 1 := by cases v <;> cases h z <;> simp
    rw [norm_mul, norm_mul, zmodChar_norm, hb, one_mul, one_mul]

/-- Coordinate action of `phaseOracle g h`. -/
theorem phaseOracle_apply {m L : ℕ} [NeZero m] (g : Fin L → ZMod m) (h : Fin L → Bool)
    (ψ : EuclideanSpace ℂ ((ZMod m × Bool) × Fin L)) (u : ZMod m) (v : Bool) (z : Fin L) :
    (phaseOracle g h ψ).ofLp ((u, v), z) =
      zmodChar m u (g z) * (if v && h z then (-1 : ℂ) else 1) * ψ.ofLp ((u, v), z) := by
  rfl

/-- Coordinate action of `(phaseOracle g h).symm`. -/
theorem phaseOracle_symm_apply {m L : ℕ} [NeZero m] (g : Fin L → ZMod m) (h : Fin L → Bool)
    (ψ : EuclideanSpace ℂ ((ZMod m × Bool) × Fin L)) (u : ZMod m) (v : Bool) (z : Fin L) :
    ((phaseOracle g h).symm ψ).ofLp ((u, v), z) =
      zmodChar m (-u) (g z) * (if v && h z then (-1 : ℂ) else 1) * ψ.ofLp ((u, v), z) := by
  rfl

/-- Exact zero-overhead Fourier conjugation turning any `addOracle`-querying circuit `C` into an
equivalent `phaseOracle`-querying circuit `C'` with identical `queries` and `run` vector. -/
theorem exists_phase_circuit_eq {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (C : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W) :
    ∃ C' : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W,
      C'.queries = C.queries ∧
      ∀ (g : Fin L → ZMod m) (h : Fin L → Bool),
        C'.run (phaseOracle g h) = C.run (addOracle g h) := by
  classical
  let F : EuclideanSpace ℂ ((ZMod m × Bool) × Fin L) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((ZMod m × Bool) × Fin L) :=
    tensorUnitary (tensorUnitary (zmodQFT m) boolHadamard)
      (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin L)))
  have hconj : ∀ (g : Fin L → ZMod m) (h : Fin L → Bool) (ψ : _),
      F (addOracle g h ψ) = phaseOracle g h (F ψ) := by
    intro g h ψ
    have hbasis : ∀ (a : ZMod m) (c : Bool) (z : Fin L),
        F (addOracle g h (ket ((a, c), z))) = phaseOracle g h (F (ket ((a, c), z))) := by
      intro a c z
      rw [addOracle_ket]
      have hFket : ∀ (a' : ZMod m) (c' : Bool),
          F (ket ((a', c'), z)) =
            prodState (prodState (zmodQFT m (ket a')) (boolHadamard (ket c'))) (ket z) := by
        intro a' c'
        simp only [F, ← prodState_ket, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl,
          id_eq]
      rw [hFket, hFket]
      ext ⟨⟨u, v⟩, z'⟩
      change (prodState (prodState (zmodQFT m (ket (a + g z)))
          (boolHadamard (ket (xor c (h z))))) (ket z)).ofLp ((u, v), z') =
        zmodChar m u (g z') * (if v && h z' then (-1 : ℂ) else 1) *
          (prodState (prodState (zmodQFT m (ket a)) (boolHadamard (ket c))) (ket z)).ofLp
            ((u, v), z')
      by_cases hz : z' = z
      · subst hz
        simp only [prodState_apply, ket_apply, ite_true, mul_one]
        have hqft : (zmodQFT m (ket (a + g z'))).ofLp u =
            zmodChar m u (g z') * (zmodQFT m (ket a)).ofLp u := by
          change ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
              ∑ x : ZMod m, zmodChar m u x * (ket (a + g z')).ofLp x =
            zmodChar m u (g z') * (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
              ∑ x : ZMod m, zmodChar m u x * (ket a).ofLp x)
          rw [Finset.sum_eq_single (a + g z'), Finset.sum_eq_single a]
          · simp only [ket_apply, ite_true, mul_one, zmodChar_add_right]; ring
          · intro x _ hx; simp [ket_apply, hx]
          · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro x _ hx; simp [ket_apply, hx]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have hhad : (boolHadamard (ket (xor c (h z')))).ofLp v =
            (if v && h z' then (-1 : ℂ) else 1) * (boolHadamard (ket c)).ofLp v := by
          cases c <;> cases h z' <;> cases v <;> simp [boolHadamard, ket_apply]
        rw [hqft, hhad]; ring
      · simp [prodState_apply, ket_apply, hz]
    conv_lhs => rw [← sum_smul_ket ψ]
    conv_rhs => rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun ⟨⟨a, c⟩, z⟩ _ ↦ by rw [hbasis a c z]
  have hconj_symm : ∀ (g : Fin L → ZMod m) (h : Fin L → Bool) (ψ : _),
      F ((addOracle g h).symm ψ) = (phaseOracle g h).symm (F ψ) := by
    intro g h ψ
    have h1 := congrArg (phaseOracle g h).symm (hconj g h ((addOracle g h).symm ψ))
    simpa only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
      using h1.symm
  let Fext : EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W) :=
    tensorUnitary F (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (OracleMode × W)))
  have hcall : ∀ (g : Fin L → ZMod m) (h : Fin L → Bool) (ψ : _),
      oracleCall (W := W) (phaseOracle g h) (Fext ψ) = Fext (oracleCall (addOracle g h) ψ) := by
    intro g h ψ
    have hbasis : ∀ (s : (ZMod m × Bool) × Fin L) (mw : OracleMode × W),
        oracleCall (phaseOracle g h) (Fext (ket (s, mw))) =
          Fext (oracleCall (addOracle g h) (ket (s, mw))) := by
      intro s ⟨mode, w⟩
      rw [← prodState_ket, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq,
        oracleCall_prodState_ket, oracleCall_prodState_ket]
      cases mode <;>
        simp [Fext, tensorUnitary_prodState, hconj, hconj_symm]
    conv_lhs => rw [← sum_smul_ket ψ]
    conv_rhs => rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun ⟨s, mw⟩ _ ↦ by rw [hbasis s mw]
  let C' : QuantumOracleCircuit ((ZMod m × Bool) × Fin L) W :=
    { queries := C.queries
      init := Fext C.init
      init_norm := by rw [LinearIsometryEquiv.norm_map, C.init_norm]
      step := fun t ↦ Fext.symm.trans ((C.step t).trans Fext)
      final := Fext.symm.trans C.final }
  refine ⟨C', rfl, fun g h ↦ ?_⟩
  have hpref : ∀ (t : ℕ) (ht : t ≤ C.queries),
      C'.runPrefix (phaseOracle g h) t ht = Fext (C.runPrefix (addOracle g h) t ht) := by
    intro t
    induction t with
    | zero => intro _; simp [C', QuantumOracleCircuit.runPrefix_zero]
    | succ t ih =>
      intro ht
      rw [C'.runPrefix_succ _ t ht, C.runPrefix_succ _ t ht, ih (Nat.le_of_succ_le ht)]
      simp only [C', LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
      exact hcall g h _
  rw [C'.run_eq, C.run_eq, hpref C.queries le_rfl]
  simp [C']

/-! ### Global Walsh–Hadamard on `ι → Bool` -/

/-- Global Walsh–Hadamard transform on `EuclideanSpace ℂ (ι → Bool)`. -/
noncomputable def walshHadamard (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (ι → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) where
  toFun ψ := WithLp.toLp 2 fun d ↦
    ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
      ∑ b : ι → Bool, (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * ψ.ofLp b
  map_add' ψ₁ ψ₂ := by ext d; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext d; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  invFun ψ := WithLp.toLp 2 fun d ↦
    ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
      ∑ b : ι → Bool, (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * ψ.ofLp b
  left_inv ψ := by
    have hsq : ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
        ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) =
        ((1 / ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    ext a
    simp only [Finset.mul_sum, ← mul_assoc]
    have hswap : ∑ d : ι → Bool, ∑ b : ι → Bool,
          ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
            (∏ i : ι, if a i && d i then (-1 : ℂ) else 1) *
            ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
            (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * ψ.ofLp b =
        ∑ b : ι → Bool, ((1 / ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
          (∑ d : ι → Bool, ∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1) * ψ.ofLp b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hprod : (∏ i : ι, if a i && d i then (-1 : ℂ) else 1) *
            (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) =
          ∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ by cases a i <;> cases b i <;> cases d i <;> norm_num
      linear_combination ((∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1) * ψ.ofLp b) *
          hsq +
        (((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
          ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) * ψ.ofLp b) * hprod
    rw [hswap, Finset.sum_eq_single a]
    · simp only [Bool.xor_self, Bool.false_and, Bool.false_eq_true, ite_false,
        Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast; field_simp
    · intro b _ hba
      have h0 : (∑ d : ι → Bool,
          ∏ i : ι, (if xor (a i) (b i) && d i then (-1 : ℂ) else 1)) = 0 := by
        rw [← Fintype.prod_sum (fun (i : ι) (x : Bool) ↦
          if xor (a i) (b i) && x then (-1 : ℂ) else 1)]
        have hex : ∃ i : ι, a i ≠ b i := by
          by_contra hall; push Not at hall; exact hba (funext hall).symm
        rcases hex with ⟨i₀, hi₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [Fintype.sum_bool]
        cases ha : a i₀ <;> cases hb : b i₀ <;> simp_all
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  right_inv ψ := by
    have hsq : ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
        ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) =
        ((1 / ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    ext a
    simp only [Finset.mul_sum, ← mul_assoc]
    have hswap : ∑ d : ι → Bool, ∑ b : ι → Bool,
          ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
            (∏ i : ι, if a i && d i then (-1 : ℂ) else 1) *
            ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
            (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * ψ.ofLp b =
        ∑ b : ι → Bool, ((1 / ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
          (∑ d : ι → Bool, ∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1) * ψ.ofLp b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hprod : (∏ i : ι, if a i && d i then (-1 : ℂ) else 1) *
            (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) =
          ∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ by cases a i <;> cases b i <;> cases d i <;> norm_num
      linear_combination ((∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1) * ψ.ofLp b) *
          hsq +
        (((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
          ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) * ψ.ofLp b) * hprod
    rw [hswap, Finset.sum_eq_single a]
    · simp only [Bool.xor_self, Bool.false_and, Bool.false_eq_true, ite_false,
        Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast; field_simp
    · intro b _ hba
      have h0 : (∑ d : ι → Bool,
          ∏ i : ι, (if xor (a i) (b i) && d i then (-1 : ℂ) else 1)) = 0 := by
        rw [← Fintype.prod_sum (fun (i : ι) (x : Bool) ↦
          if xor (a i) (b i) && x then (-1 : ℂ) else 1)]
        have hex : ∃ i : ι, a i ≠ b i := by
          by_contra hall; push Not at hall; exact hba (funext hall).symm
        rcases hex with ⟨i₀, hi₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [Fintype.sum_bool]
        cases ha : a i₀ <;> cases hb : b i₀ <;> simp_all
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  norm_map' ψ := by
    have hsq_c : ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
        ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) =
        ((1 / ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    have hsq : ‖WithLp.toLp 2 (fun d : ι → Bool ↦
        ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
          ∑ b : ι → Bool, (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * ψ.ofLp b)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      have hinner : ∀ φ : EuclideanSpace ℂ (ι → Bool),
          ((‖φ‖ ^ 2 : ℝ) : ℂ) = ∑ d : ι → Bool, φ.ofLp d * star (φ.ofLp d) := fun φ ↦ by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      apply Complex.ofReal_injective
      rw [hinner, hinner]
      have h1 : ∀ d : ι → Bool,
          (((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
            ∑ a : ι → Bool, (∏ i : ι, if d i && a i then (-1 : ℂ) else 1) * ψ.ofLp a) *
          star (((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
            ∑ b : ι → Bool, (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * ψ.ofLp b) =
          ∑ a : ι → Bool, ∑ b : ι → Bool,
            ((1 / ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
              (∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1) *
              (ψ.ofLp a * star (ψ.ofLp b)) := fun d ↦ by
        rw [star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
        rw [show (((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
              ∑ a : ι → Bool, (∏ i : ι, if d i && a i then (-1 : ℂ) else 1) * ψ.ofLp a) *
            ((∑ b : ι → Bool, (starRingEnd ℂ) ((∏ i : ι, if d i && b i then (-1 : ℂ) else 1) *
                ψ.ofLp b)) * ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)) =
            (((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
              ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)) *
              ((∑ a : ι → Bool, (∏ i : ι, if d i && a i then (-1 : ℂ) else 1) * ψ.ofLp a) *
                ∑ b : ι → Bool, (starRingEnd ℂ) ((∏ i : ι, if d i && b i then (-1 : ℂ) else 1) *
                  ψ.ofLp b)) by ring]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [map_mul, map_prod, Complex.star_def]
        have hprod : (∏ i : ι, if d i && a i then (-1 : ℂ) else 1) *
              (∏ i : ι, (starRingEnd ℂ) (if d i && b i then (-1 : ℂ) else 1)) =
            ∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ by
            cases a i <;> cases b i <;> cases d i <;> simp
        linear_combination ((∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1) *
            (ψ.ofLp a * (starRingEnd ℂ) (ψ.ofLp b))) * hsq_c +
          (((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
            ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
            (ψ.ofLp a * (starRingEnd ℂ) (ψ.ofLp b))) * hprod
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_eq_single a]
      · simp only [Bool.xor_self, Bool.false_and, Bool.false_eq_true, ite_false,
          Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast; field_simp
      · intro b _ hba
        have h0 : (∑ d : ι → Bool,
            ∏ i : ι, (if xor (a i) (b i) && d i then (-1 : ℂ) else 1)) = 0 := by
          rw [← Fintype.prod_sum (fun (i : ι) (x : Bool) ↦
            if xor (a i) (b i) && x then (-1 : ℂ) else 1)]
          have hex : ∃ i : ι, a i ≠ b i := by
            by_contra hall; push Not at hall; exact hba (funext hall).symm
          rcases hex with ⟨i₀, hi₀⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [Fintype.sum_bool]
          cases ha : a i₀ <;> cases hb : b i₀ <;> simp_all
        have hfac : ∑ d : ι → Bool, ((1 / ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
              (∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1) *
              (ψ.ofLp a * star (ψ.ofLp b)) =
            ((1 / ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
              (∑ d : ι → Bool, ∏ i : ι, if xor (a i) (b i) && d i then (-1 : ℂ) else 1) *
              (ψ.ofLp a * star (ψ.ofLp b)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, h0, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ‖WithLp.toLp 2 (fun d : ι → Bool ↦
      ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
        ∑ b : ι → Bool, (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * ψ.ofLp b)‖ = ‖ψ‖
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 (fun d : ι → Bool ↦
      ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
        ∑ b : ι → Bool, (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * ψ.ofLp b))]

theorem walshHadamard_symm (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (walshHadamard ι).symm = walshHadamard ι := by
  rfl

theorem walshHadamard_apply (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ (ι → Bool)) (d : ι → Bool) :
    (walshHadamard ι ψ).ofLp d =
      ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
        ∑ b : ι → Bool, (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * ψ.ofLp b := by
  rfl

theorem walshHadamard_invol (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ (ι → Bool)) :
    walshHadamard ι (walshHadamard ι ψ) = ψ := by
  rw [← walshHadamard_symm]
  exact (walshHadamard ι).symm_apply_apply ψ

theorem walshHadamard_ket_false (ι : Type*) [Fintype ι] [DecidableEq ι] :
    walshHadamard ι (ket (fun _ : ι ↦ false)) =
      WithLp.toLp 2 (fun _ : ι → Bool ↦ ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)) := by
  ext d
  change ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
    ∑ b : ι → Bool, (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) *
      (ket (fun _ : ι ↦ false)).ofLp b = _
  rw [Finset.sum_eq_single (fun _ : ι ↦ false)]
  · simp [ket_apply]
  · intro b _ hb; simp [ket_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact phase-to-bitflip conjugation for `walshHadamard`: conjugating phase `(-1)^{v ∧ b i₀}`
by `walshHadamard` flips bit `i₀` in the Fourier register `d` when `v = true`. -/
theorem walshHadamard_phase_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (v : Bool) (ψ : EuclideanSpace ℂ (ι → Bool)) (d : ι → Bool) :
    (walshHadamard ι (WithLp.toLp 2 fun b ↦
        (if v && b i₀ then (-1 : ℂ) else 1) * (walshHadamard ι ψ).ofLp b)).ofLp d =
      ψ.ofLp (if v then Function.update d i₀ (!d i₀) else d) := by
  let d' : ι → Bool := if v then Function.update d i₀ (!d i₀) else d
  have hsign : ∀ b : ι → Bool,
      (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) * (if v && b i₀ then (-1 : ℂ) else 1) =
        ∏ i : ι, if d' i && b i then (-1 : ℂ) else 1 := fun b ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, (if d i && b i then (-1 : ℂ) else 1) =
        ∏ i ∈ Finset.univ.erase i₀, (if d' i && b i then (-1 : ℂ) else 1) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne := Finset.ne_of_mem_erase hi
      cases v <;> simp [d', Function.update_of_ne hne]
    rw [hrest]
    have h0 : (if d i₀ && b i₀ then (-1 : ℂ) else 1) * (if v && b i₀ then (-1 : ℂ) else 1) =
        if d' i₀ && b i₀ then (-1 : ℂ) else 1 := by
      cases v <;> cases hd : d i₀ <;> cases b i₀ <;> simp [d', hd]
    linear_combination (∏ i ∈ Finset.univ.erase i₀, if d' i && b i then (-1 : ℂ) else 1) * h0
  have heq : (walshHadamard ι (WithLp.toLp 2 fun b ↦
        (if v && b i₀ then (-1 : ℂ) else 1) * (walshHadamard ι ψ).ofLp b)).ofLp d =
      (walshHadamard ι (walshHadamard ι ψ)).ofLp d' := by
    change ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
        ∑ b : ι → Bool, (∏ i : ι, if d i && b i then (-1 : ℂ) else 1) *
          ((if v && b i₀ then (-1 : ℂ) else 1) * (walshHadamard ι ψ).ofLp b) =
      ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) *
        ∑ b : ι → Bool, (∏ i : ι, if d' i && b i then (-1 : ℂ) else 1) * (walshHadamard ι ψ).ofLp b
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ by rw [← mul_assoc, hsign b]
  rw [heq]
  have hinv := (walshHadamard ι).left_inv ψ
  exact congrArg (fun φ : EuclideanSpace ℂ (ι → Bool) ↦ φ.ofLp d') hinv

/-! ### Standard Decomposition `stdDecomp` on `Option (ZMod m)` and `tensorAll` -/

/-- Uniform superposition `(1/√m) ∑_{y : ZMod m} |some y⟩` in
`EuclideanSpace ℂ (Option (ZMod m))`. -/
noncomputable def unifOptVec (m : ℕ) : EuclideanSpace ℂ (Option (ZMod m)) :=
  WithLp.toLp 2 fun o ↦ match o with
    | none => 0
    | some _ => ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ)

@[simp]
theorem unifOptVec_apply_none (m : ℕ) :
    (unifOptVec m).ofLp none = 0 := by
  rfl

@[simp]
theorem unifOptVec_apply_some (m : ℕ) (y : ZMod m) :
    (unifOptVec m).ofLp (some y) = ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := by
  rfl

theorem unifOptVec_norm (m : ℕ) [NeZero m] : ‖unifOptVec m‖ = 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsq : ‖unifOptVec m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp only [unifOptVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt hm.le, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hm.ne']
  nlinarith [norm_nonneg (unifOptVec m)]

private noncomputable def stdDecompAxis (m : ℕ) : EuclideanSpace ℂ (Option (ZMod m)) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket (none : Option (ZMod m)) - unifOptVec m)

private theorem stdDecompAxis_norm (m : ℕ) [NeZero m] : ‖stdDecompAxis m‖ = 1 := by
  have horth : inner ℂ (ket (none : Option (ZMod m))) (unifOptVec m) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ o : Option (ZMod m), (unifOptVec m).ofLp o *
      star ((ket (none : Option (ZMod m))).ofLp o) = 0
    rw [Fintype.sum_option]
    simp [unifOptVec, ket_apply]
  have hsub : ‖ket (none : Option (ZMod m)) - unifOptVec m‖ ^ 2 = 2 := by
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (ket (none : Option (ZMod m))) (-unifOptVec m) (by rw [inner_neg_right, horth, neg_zero])
    rw [← sub_eq_add_neg, norm_neg, norm_ket, unifOptVec_norm] at h1
    linarith
  have hsq : ‖stdDecompAxis m‖ ^ 2 = 1 := by
    rw [stdDecompAxis, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsub]
    norm_num
  nlinarith [norm_nonneg (stdDecompAxis m)]

/-- Zhandry's standard decomposition `StdDecomp` on `Option (ZMod m)`: unitary self-adjoint
involution swapping `|none⟩ ↔ |unifOptVec m⟩` and fixing their orthogonal complement. -/
noncomputable def stdDecomp (m : ℕ) [NeZero m] :
    EuclideanSpace ℂ (Option (ZMod m)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option (ZMod m)) :=
  householderRefl (stdDecompAxis m) (stdDecompAxis_norm m)

theorem stdDecomp_symm (m : ℕ) [NeZero m] : (stdDecomp m).symm = stdDecomp m :=
  householderRefl_symm _ _

theorem stdDecomp_apply_none (m : ℕ) [NeZero m] (v : EuclideanSpace ℂ (Option (ZMod m))) :
    (stdDecomp m v).ofLp none =
      ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y : ZMod m, v.ofLp (some y) := by
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hinner : inner ℂ (stdDecompAxis m) v =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (v.ofLp none - ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y : ZMod m, v.ofLp (some y)) := by
    rw [stdDecompAxis, inner_smul_left, Complex.conj_ofReal, inner_sub_left,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((∑ o : Option (ZMod m), v.ofLp o * star ((ket (none : Option (ZMod m))).ofLp o)) -
       (∑ o : Option (ZMod m), v.ofLp o * star ((unifOptVec m).ofLp o))) = _
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [ket_apply, ite_true, reduceCtorEq, ite_false, star_one, mul_one, star_zero,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, unifOptVec, Complex.star_def,
      Complex.conj_ofReal, ← Finset.sum_mul]
    ring
  rw [stdDecomp, householderRefl_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hinner]
  have hax : (stdDecompAxis m).ofLp none = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [stdDecompAxis, unifOptVec, ket_apply]
  rw [hax]
  linear_combination (-2 * (v.ofLp none -
    ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y : ZMod m, v.ofLp (some y))) * h2

theorem stdDecomp_apply_some (m : ℕ) [NeZero m] (v : EuclideanSpace ℂ (Option (ZMod m)))
    (y : ZMod m) :
    (stdDecomp m v).ofLp (some y) =
      v.ofLp (some y) + ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
        (v.ofLp none - ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, v.ofLp (some y')) := by
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hinner : inner ℂ (stdDecompAxis m) v =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (v.ofLp none - ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, v.ofLp (some y')) := by
    rw [stdDecompAxis, inner_smul_left, Complex.conj_ofReal, inner_sub_left,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((∑ o : Option (ZMod m), v.ofLp o * star ((ket (none : Option (ZMod m))).ofLp o)) -
       (∑ o : Option (ZMod m), v.ofLp o * star ((unifOptVec m).ofLp o))) = _
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [ket_apply, ite_true, reduceCtorEq, ite_false, star_one, mul_one, star_zero,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, unifOptVec, Complex.star_def,
      Complex.conj_ofReal, ← Finset.sum_mul]
    ring
  rw [stdDecomp, householderRefl_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hinner]
  have hax : (stdDecompAxis m).ofLp (some y) =
      -((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := by
    simp [stdDecompAxis, unifOptVec, ket_apply]
  rw [hax]
  linear_combination (2 * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
    (v.ofLp none - ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, v.ofLp (some y'))) * h2

theorem stdDecomp_ket_none (m : ℕ) [NeZero m] :
    stdDecomp m (ket none) = unifOptVec m := by
  ext o
  cases o with
  | none =>
    rw [stdDecomp_apply_none]
    simp [ket_apply, unifOptVec]
  | some y =>
    rw [stdDecomp_apply_some]
    simp [ket_apply, unifOptVec]

theorem stdDecomp_herm (m : ℕ) [NeZero m] (a b : Option (ZMod m)) :
    (stdDecomp m (ket a)).ofLp b = star ((stdDecomp m (ket b)).ofLp a) := by
  cases a with
  | none =>
    cases b with
    | none => rw [stdDecomp_apply_none]; simp [ket_apply]
    | some y => rw [stdDecomp_apply_some, stdDecomp_apply_none]; simp [ket_apply]
  | some y =>
    cases b with
    | none => rw [stdDecomp_apply_none, stdDecomp_apply_some]; simp [ket_apply]
    | some y' =>
      rw [stdDecomp_apply_some, stdDecomp_apply_some]
      by_cases h : y = y' <;> simp [ket_apply, h, eq_comm]

/-- Product of site-wise self-adjoint involutions `U : Fin L → (ℂ^α ≃ₗᵢ ℂ^α)` on `Fin L → α`. -/
noncomputable def tensorAll {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Fin L → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (hsym : ∀ z, (U z).symm = U z)
    (hherm : ∀ z a b, (U z (ket a)).ofLp b = star ((U z (ket b)).ofLp a)) :
    EuclideanSpace ℂ (Fin L → α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin L → α) where
  toFun ψ := WithLp.toLp 2 fun D ↦
    ∑ D' : Fin L → α, (∏ z : Fin L, (U z (ket (D' z))).ofLp (D z)) * ψ.ofLp D'
  map_add' ψ₁ ψ₂ := by ext D; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext D; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D' _ ↦ by ring
  invFun ψ := WithLp.toLp 2 fun D ↦
    ∑ D' : Fin L → α, (∏ z : Fin L, (U z (ket (D' z))).ofLp (D z)) * ψ.ofLp D'
  left_inv ψ := by
    have horth : ∀ (z : Fin L) (a b : α),
        ∑ c : α, (U z (ket c)).ofLp a * (U z (ket b)).ofLp c = if a = b then 1 else 0 := by
      intro z a b
      have h1 : ∑ c : α, (U z (ket c)).ofLp a * (U z (ket b)).ofLp c =
          inner ℂ (U z (ket a)) (U z (ket b)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change _ = ∑ c : α, (U z (ket b)).ofLp c * star ((U z (ket a)).ofLp c)
        refine Finset.sum_congr rfl fun c _ ↦ by rw [hherm z c a, mul_comm]
      rw [h1, (U z).inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ c : α, (ket b).ofLp c * star ((ket a).ofLp c) = _
      rw [Finset.sum_eq_single b]
      · by_cases hab : a = b
        · subst hab; simp [ket_apply]
        · simp [ket_apply, Ne.symm hab, hab]
      · intro c _ hc; simp [ket_apply, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext D
    change ∑ D₁ : Fin L → α, (∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z)) *
        ∑ D₂ : Fin L → α, (∏ z : Fin L, (U z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂ = ψ.ofLp D
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hfac : ∀ D₂ : Fin L → α,
        ∑ D₁ : Fin L → α, (∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z)) *
            ((∏ z : Fin L, (U z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂) =
          (if D = D₂ then 1 else 0) * ψ.ofLp D₂ := fun D₂ ↦ by
      have h1 : ∑ D₁ : Fin L → α, (∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z)) *
            ((∏ z : Fin L, (U z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂) =
          (∑ D₁ : Fin L → α, ∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z) *
            (U z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun D₁ _ ↦ by rw [Finset.prod_mul_distrib, mul_assoc]
      rw [h1]
      congr 1
      rw [← Fintype.prod_sum (fun (z : Fin L) (c : α) ↦
        (U z (ket c)).ofLp (D z) * (U z (ket (D₂ z))).ofLp c)]
      simp_rw [horth]
      by_cases hD : D = D₂
      · subst hD; simp
      · simp only [hD, ite_false]
        have hex : ∃ z : Fin L, D z ≠ D₂ z := by
          by_contra hall; push Not at hall; exact hD (funext hall)
        rcases hex with ⟨z₀, hz₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ z₀) (by simp [hz₀])
    simp_rw [hfac]
    rw [Finset.sum_eq_single D]
    · simp
    · intro D₂ _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  right_inv ψ := by
    -- Identical to `left_inv` since `toFun = invFun`
    have horth : ∀ (z : Fin L) (a b : α),
        ∑ c : α, (U z (ket c)).ofLp a * (U z (ket b)).ofLp c = if a = b then 1 else 0 := by
      intro z a b
      have h1 : ∑ c : α, (U z (ket c)).ofLp a * (U z (ket b)).ofLp c =
          inner ℂ (U z (ket a)) (U z (ket b)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change _ = ∑ c : α, (U z (ket b)).ofLp c * star ((U z (ket a)).ofLp c)
        refine Finset.sum_congr rfl fun c _ ↦ by rw [hherm z c a, mul_comm]
      rw [h1, (U z).inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ c : α, (ket b).ofLp c * star ((ket a).ofLp c) = _
      rw [Finset.sum_eq_single b]
      · by_cases hab : a = b
        · subst hab; simp [ket_apply]
        · simp [ket_apply, Ne.symm hab, hab]
      · intro c _ hc; simp [ket_apply, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext D
    change ∑ D₁ : Fin L → α, (∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z)) *
        ∑ D₂ : Fin L → α, (∏ z : Fin L, (U z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂ = ψ.ofLp D
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hfac : ∀ D₂ : Fin L → α,
        ∑ D₁ : Fin L → α, (∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z)) *
            ((∏ z : Fin L, (U z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂) =
          (if D = D₂ then 1 else 0) * ψ.ofLp D₂ := fun D₂ ↦ by
      have h1 : ∑ D₁ : Fin L → α, (∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z)) *
            ((∏ z : Fin L, (U z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂) =
          (∑ D₁ : Fin L → α, ∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z) *
            (U z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun D₁ _ ↦ by rw [Finset.prod_mul_distrib, mul_assoc]
      rw [h1]; congr 1
      rw [← Fintype.prod_sum (fun (z : Fin L) (c : α) ↦
        (U z (ket c)).ofLp (D z) * (U z (ket (D₂ z))).ofLp c)]
      simp_rw [horth]
      by_cases hD : D = D₂
      · subst hD; simp
      · simp only [hD, ite_false]
        have hex : ∃ z : Fin L, D z ≠ D₂ z := by
          by_contra hall; push Not at hall; exact hD (funext hall)
        rcases hex with ⟨z₀, hz₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ z₀) (by simp [hz₀])
    simp_rw [hfac]
    rw [Finset.sum_eq_single D]
    · simp
    · intro D₂ _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  norm_map' ψ := by
    have _ := hsym
    have horth : ∀ (z : Fin L) (a b : α),
        ∑ c : α, (U z (ket a)).ofLp c * star ((U z (ket b)).ofLp c) = if a = b then 1 else 0 := by
      intro z a b
      have h1 : ∑ c : α, (U z (ket a)).ofLp c * star ((U z (ket b)).ofLp c) =
          inner ℂ (U z (ket b)) (U z (ket a)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
      rw [h1, (U z).inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ c : α, (ket a).ofLp c * star ((ket b).ofLp c) = _
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp [ket_apply]
        · simp [ket_apply, hab]
      · intro c _ hc; simp [ket_apply, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsq : ‖WithLp.toLp 2 (fun D : Fin L → α ↦
        ∑ D' : Fin L → α, (∏ z : Fin L, (U z (ket (D' z))).ofLp (D z)) * ψ.ofLp D')‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      have hinner : ∀ φ : EuclideanSpace ℂ (Fin L → α),
          ((‖φ‖ ^ 2 : ℝ) : ℂ) = ∑ D : Fin L → α, φ.ofLp D * star (φ.ofLp D) := fun φ ↦ by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      apply Complex.ofReal_injective
      rw [hinner, hinner]
      have h1 : ∀ D : Fin L → α,
          (∑ D₁ : Fin L → α, (∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z)) * ψ.ofLp D₁) *
          star (∑ D₂ : Fin L → α, (∏ z : Fin L, (U z (ket (D₂ z))).ofLp (D z)) * ψ.ofLp D₂) =
          ∑ D₁ : Fin L → α, ∑ D₂ : Fin L → α,
            (∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z) * star ((U z (ket (D₂ z))).ofLp (D z))) *
              (ψ.ofLp D₁ * star (ψ.ofLp D₂)) := fun D ↦ by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D₂ _ ↦ ?_
        rw [star_mul, star_prod, Finset.prod_mul_distrib]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
      rw [Finset.sum_comm]
      have hfac : ∀ D₂ : Fin L → α,
          ∑ D : Fin L → α, (∏ z : Fin L, (U z (ket (D₁ z))).ofLp (D z) *
              star ((U z (ket (D₂ z))).ofLp (D z))) * (ψ.ofLp D₁ * star (ψ.ofLp D₂)) =
            (if D₁ = D₂ then 1 else 0) * (ψ.ofLp D₁ * star (ψ.ofLp D₂)) := fun D₂ ↦ by
        rw [← Finset.sum_mul]
        congr 1
        rw [← Fintype.prod_sum (fun (z : Fin L) (c : α) ↦
          (U z (ket (D₁ z))).ofLp c * star ((U z (ket (D₂ z))).ofLp c))]
        simp_rw [horth]
        by_cases hD : D₁ = D₂
        · subst hD; simp
        · simp only [hD, ite_false]
          have hex : ∃ z : Fin L, D₁ z ≠ D₂ z := by
            by_contra hall; push Not at hall; exact hD (funext hall)
          rcases hex with ⟨z₀, hz₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ z₀) (by simp [hz₀])
      simp_rw [hfac]
      rw [Finset.sum_eq_single D₁]
      · simp
      · intro D₂ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ‖WithLp.toLp 2 (fun D : Fin L → α ↦
      ∑ D' : Fin L → α, (∏ z : Fin L, (U z (ket (D' z))).ofLp (D z)) * ψ.ofLp D')‖ = ‖ψ‖
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 (fun D : Fin L → α ↦
      ∑ D' : Fin L → α, (∏ z : Fin L, (U z (ket (D' z))).ofLp (D z)) * ψ.ofLp D'))]

theorem tensorAll_apply {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Fin L → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (hsym : ∀ z, (U z).symm = U z)
    (hherm : ∀ z a b, (U z (ket a)).ofLp b = star ((U z (ket b)).ofLp a))
    (ψ : EuclideanSpace ℂ (Fin L → α)) (D : Fin L → α) :
    (tensorAll U hsym hherm ψ).ofLp D =
      ∑ D' : Fin L → α, (∏ z : Fin L, (U z (ket (D' z))).ofLp (D z)) * ψ.ofLp D' := by
  rfl

theorem tensorAll_symm {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Fin L → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (hsym : ∀ z, (U z).symm = U z)
    (hherm : ∀ z a b, (U z (ket a)).ofLp b = star ((U z (ket b)).ofLp a)) :
    (tensorAll U hsym hherm).symm = tensorAll U hsym hherm := by
  rfl

theorem tensorAll_invol {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Fin L → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (hsym : ∀ z, (U z).symm = U z)
    (hherm : ∀ z a b, (U z (ket a)).ofLp b = star ((U z (ket b)).ofLp a))
    (ψ : EuclideanSpace ℂ (Fin L → α)) :
    tensorAll U hsym hherm (tensorAll U hsym hherm ψ) = ψ := by
  rw [← tensorAll_symm]
  exact (tensorAll U hsym hherm).symm_apply_apply ψ

/-- Action of `tensorAll` on a product vector `fun D ↦ ∏ z, (v z).ofLp (D z)`. -/
theorem tensorAll_prod {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Fin L → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (hsym : ∀ z, (U z).symm = U z)
    (hherm : ∀ z a b, (U z (ket a)).ofLp b = star ((U z (ket b)).ofLp a))
    (v : Fin L → EuclideanSpace ℂ α) (D : Fin L → α) :
    (tensorAll U hsym hherm (WithLp.toLp 2 fun D' ↦ ∏ z : Fin L, (v z).ofLp (D' z))).ofLp D =
      ∏ z : Fin L, (U z (v z)).ofLp (D z) := by
  change ∑ D' : Fin L → α, (∏ z : Fin L, (U z (ket (D' z))).ofLp (D z)) *
      (∏ z : Fin L, (v z).ofLp (D' z)) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (z : Fin L) (a : α) ↦ (U z (ket a)).ofLp (D z) * (v z).ofLp a)]
  refine Finset.prod_congr rfl fun z _ ↦ ?_
  have hv : U z (v z) = ∑ a : α, (v z).ofLp a • U z (ket a) := by
    conv_lhs => rw [← sum_smul_ket (v z)]
    simp only [map_sum, map_smul]
  rw [hv, ofLp_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by rw [ofLp_smul, mul_comm]

/-- **Single-site conjugation for `tensorAll`**: if `U₁` and `U₂` agree at every `z ≠ z₀`, then
conjugating a site-`z₀` diagonal multiplier `f (D z₀)` by `tensorAll U₁` and `tensorAll U₂` acts
purely locally on coordinate `z₀`. -/
theorem tensorAll_single_site_conj {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U₁ U₂ : Fin L → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (hsym₁ : ∀ z, (U₁ z).symm = U₁ z)
    (hherm₁ : ∀ z a b, (U₁ z (ket a)).ofLp b = star ((U₁ z (ket b)).ofLp a))
    (hsym₂ : ∀ z, (U₂ z).symm = U₂ z)
    (hherm₂ : ∀ z a b, (U₂ z (ket a)).ofLp b = star ((U₂ z (ket b)).ofLp a))
    (z₀ : Fin L) (hagree : ∀ z, z ≠ z₀ → U₁ z = U₂ z)
    (f : α → ℂ) (ψ : EuclideanSpace ℂ (Fin L → α)) (D : Fin L → α) :
    (tensorAll U₁ hsym₁ hherm₁ (WithLp.toLp 2 fun D₁ ↦
        f (D₁ z₀) * (tensorAll U₂ hsym₂ hherm₂ ψ).ofLp D₁)).ofLp D =
      ∑ a : α, (∑ c : α, (U₁ z₀ (ket c)).ofLp (D z₀) * f c * (U₂ z₀ (ket a)).ofLp c) *
        ψ.ofLp (Function.update D z₀ a) := by
  have horth : ∀ (z : Fin L), z ≠ z₀ → ∀ (a b : α),
      ∑ c : α, (U₁ z (ket c)).ofLp a * (U₂ z (ket b)).ofLp c = if a = b then 1 else 0 := by
    intro z hz a b
    rw [hagree z hz]
    have h1 : ∑ c : α, (U₂ z (ket c)).ofLp a * (U₂ z (ket b)).ofLp c =
        inner ℂ (U₂ z (ket a)) (U₂ z (ket b)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change _ = ∑ c : α, (U₂ z (ket b)).ofLp c * star ((U₂ z (ket a)).ofLp c)
      refine Finset.sum_congr rfl fun c _ ↦ by rw [hherm₂ z c a, mul_comm]
    rw [h1, (U₂ z).inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ c : α, (ket b).ofLp c * star ((ket a).ofLp c) = _
    rw [Finset.sum_eq_single b]
    · by_cases hab : a = b
      · subst hab; simp [ket_apply]
      · simp [ket_apply, Ne.symm hab, hab]
    · intro c _ hc; simp [ket_apply, hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ∑ D₁ : Fin L → α, (∏ z : Fin L, (U₁ z (ket (D₁ z))).ofLp (D z)) *
      (f (D₁ z₀) * ∑ D₂ : Fin L → α, (∏ z : Fin L, (U₂ z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hfac : ∀ D₂ : Fin L → α,
      ∑ D₁ : Fin L → α, (∏ z : Fin L, (U₁ z (ket (D₁ z))).ofLp (D z)) *
          (f (D₁ z₀) * ((∏ z : Fin L, (U₂ z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂)) =
        (if ∀ z, z ≠ z₀ → D z = D₂ z then
          ∑ c : α, (U₁ z₀ (ket c)).ofLp (D z₀) * f c * (U₂ z₀ (ket (D₂ z₀))).ofLp c
        else 0) * ψ.ofLp D₂ := fun D₂ ↦ by
    have h1 : ∑ D₁ : Fin L → α, (∏ z : Fin L, (U₁ z (ket (D₁ z))).ofLp (D z)) *
          (f (D₁ z₀) * ((∏ z : Fin L, (U₂ z (ket (D₂ z))).ofLp (D₁ z)) * ψ.ofLp D₂)) =
        (∑ D₁ : Fin L → α, ∏ z : Fin L,
          (if z = z₀ then
            (U₁ z (ket (D₁ z))).ofLp (D z) * f (D₁ z) * (U₂ z (ket (D₂ z))).ofLp (D₁ z)
           else (U₁ z (ket (D₁ z))).ofLp (D z) * (U₂ z (ket (D₂ z))).ofLp (D₁ z))) * ψ.ofLp D₂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
      have hprod : ∏ z : Fin L,
            (if z = z₀ then
              (U₁ z (ket (D₁ z))).ofLp (D z) * f (D₁ z) * (U₂ z (ket (D₂ z))).ofLp (D₁ z)
             else (U₁ z (ket (D₁ z))).ofLp (D z) * (U₂ z (ket (D₂ z))).ofLp (D₁ z)) =
          f (D₁ z₀) * (∏ z : Fin L, (U₁ z (ket (D₁ z))).ofLp (D z)) *
            (∏ z : Fin L, (U₂ z (ket (D₂ z))).ofLp (D₁ z)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ z₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ z₀)]
        simp only [ite_true]
        have hrest : ∏ z ∈ Finset.univ.erase z₀,
              (if z = z₀ then
                (U₁ z (ket (D₁ z))).ofLp (D z) * f (D₁ z) * (U₂ z (ket (D₂ z))).ofLp (D₁ z)
               else (U₁ z (ket (D₁ z))).ofLp (D z) * (U₂ z (ket (D₂ z))).ofLp (D₁ z)) =
            (∏ z ∈ Finset.univ.erase z₀, (U₁ z (ket (D₁ z))).ofLp (D z)) *
              (∏ z ∈ Finset.univ.erase z₀, (U₂ z (ket (D₂ z))).ofLp (D₁ z)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
        rw [hrest]; ring
      rw [hprod]; ring
    rw [h1]; congr 1
    rw [← Fintype.prod_sum (fun (z : Fin L) (c : α) ↦
      if z = z₀ then (U₁ z (ket c)).ofLp (D z) * f c * (U₂ z (ket (D₂ z))).ofLp c
      else (U₁ z (ket c)).ofLp (D z) * (U₂ z (ket (D₂ z))).ofLp c)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z₀)]
    simp only [ite_true]
    have hrest : ∏ z ∈ Finset.univ.erase z₀, ∑ c : α,
          (if z = z₀ then (U₁ z (ket c)).ofLp (D z) * f c * (U₂ z (ket (D₂ z))).ofLp c
           else (U₁ z (ket c)).ofLp (D z) * (U₂ z (ket (D₂ z))).ofLp c) =
        if ∀ z, z ≠ z₀ → D z = D₂ z then 1 else 0 := by
      have hterm : ∀ z ∈ Finset.univ.erase z₀,
          ∑ c : α, (if z = z₀ then (U₁ z (ket c)).ofLp (D z) * f c * (U₂ z (ket (D₂ z))).ofLp c
           else (U₁ z (ket c)).ofLp (D z) * (U₂ z (ket (D₂ z))).ofLp c) =
          if D z = D₂ z then 1 else 0 := fun z hz ↦ by
        have hne := Finset.ne_of_mem_erase hz
        simp only [hne, ite_false]
        exact horth z hne (D z) (D₂ z)
      rw [Finset.prod_congr rfl hterm]
      by_cases hall : ∀ z, z ≠ z₀ → D z = D₂ z
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
        exact Finset.prod_eq_one fun z hz ↦ by simp [hall z (Finset.ne_of_mem_erase hz)]
      · simp only [hall, ite_false]
        push Not at hall
        rcases hall with ⟨z₁, hz₁, hne⟩
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hz₁, Finset.mem_univ _⟩) (by simp [hne])
    rw [hrest]; split_ifs <;> simp
  simp_rw [hfac, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  let upd : α → (Fin L → α) := fun a ↦ Function.update D z₀ a
  have hflt : (Finset.univ.filter fun D₂ : Fin L → α ↦ ∀ z, z ≠ z₀ → D z = D₂ z) =
      Finset.univ.image upd := by
    ext D₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨D₂ z₀, funext fun z ↦ ?_⟩
      by_cases hz : z = z₀
      · subst hz; simp [upd]
      · simp [upd, Function.update_of_ne hz, h z hz]
    · rintro ⟨a, rfl⟩ z hz
      simp [upd, Function.update_of_ne hz]
  have hinj : Function.Injective upd := fun a₁ a₂ h ↦ by
    have := congrFun h z₀; simpa [upd] using this
  rw [hflt, Finset.sum_image (fun a₁ _ a₂ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun a _ ↦ by simp [upd]

end Papers.arxiv_2608_00741
