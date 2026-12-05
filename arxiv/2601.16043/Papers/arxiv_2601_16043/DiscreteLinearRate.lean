module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "A Second-Order Dynamical
   System for Solving Generalized Inverse Mixed Variational Inequality problems",
   arXiv:2601.16043, https://arxiv.org/abs/2601.16043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16043.PrelimAndFProj

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete Inertial System and Linear Convergence Rate

Formalization of Section 5 of Nam Van Tran, *"A Second-Order Dynamical
System for Solving Generalized Inverse Mixed Variational Inequality problems"*
(`arXiv:2601.16043`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Forward and backward discrete difference operators `fwdDiff`, `bwdDiff`, `bwdFwdDiff`, and
  `fwdBwdDiff` on `ℕ → E`, together with repaired discrete product rules (`fwdDiff_inner`,
  `bwdDiff_inner`, `fwdDiff_mul`, `bwdDiff_mul`) and second-order commutativity
  (`bwdFwdDiff_eq_fwdBwdDiff`, Lemma 5.1 / `\label{lm4.1}`).
- The inertial discrete projection scheme `\eqref{pt25v}` (`IsInertialDiscreteScheme`), its
  recursive realization `inertialSeq`, its second-order difference equation reformulation
  `\eqref{pt27v}` (`IsInertialDiscreteScheme.iff_diffEq`, `varyingStep_diffEq_iff`,
  `unitStep_diffEq_iff`), and collapse to the non-inertial projection scheme `\eqref{pt26v}`
  (`IsNonInertialDiscreteScheme`) at `κ = 1`.
- Linear convergence `‖w n - w_star‖ ≤ C * r ^ n` (`r ∈ (0, 1)`), strong convergence
  `w n → w_star`, and combined unique existence for the discrete inertial scheme
  (`isInertialDiscreteScheme_linear_rate`, `isInertialDiscreteScheme_tendsto`,
  `existsUnique_isInertialDiscreteScheme_linear_convergence`, Theorem 5.2).

## Source correspondence & formalization notes

- Section 5: Lemma 5.1, schemes `\eqref{pt25v}`,
  `\eqref{pt26v}`, `\eqref{pt27v}`, and Theorem 5.2.
- Formalization notes: Lemma 5.1 misprints `z_n` for `f_n` in the middle inner-product terms
  `\langle z_n, g^\Delta(n) \rangle` and `\langle z_n, g^\nabla(n) \rangle`, and requires `1 ≤ n`
  for `bwdFwdDiff w n = fwdBwdDiff w n`; Theorem 5.2 inherits the repaired residual strong
  monotonicity constant `aCorr` (`β ^ 2` in place of `β`) and global (`Set.univ`) regularity
  hypotheses from Lemma 2.6.
-/

public section

namespace Papers.arxiv_2601_16043

open Filter Set
open scoped InnerProductSpace Topology

section DifferenceOperators

/-- Forward difference operator `wΔ(n) = w(n + 1) - w(n)` on `ℕ → E`. -/
@[expose] def fwdDiff {E : Type*} [AddCommGroup E] (w : ℕ → E) (n : ℕ) : E :=
  w (n + 1) - w n

/-- Definitional unfolding of `fwdDiff`. -/
theorem fwdDiff_def {E : Type*} [AddCommGroup E] (w : ℕ → E) :
    fwdDiff w = fun n ↦ w (n + 1) - w n := rfl

/-- Pointwise evaluation of `fwdDiff`. -/
@[simp, grind =]
theorem fwdDiff_apply {E : Type*} [AddCommGroup E] (w : ℕ → E) (n : ℕ) :
    fwdDiff w n = w (n + 1) - w n := rfl

/-- Backward difference operator `w∇(n) = w(n) - w(n - 1)` on `ℕ → E`. -/
@[expose] def bwdDiff {E : Type*} [AddCommGroup E] (w : ℕ → E) (n : ℕ) : E :=
  w n - w (n - 1)

/-- Definitional unfolding of `bwdDiff`. -/
theorem bwdDiff_def {E : Type*} [AddCommGroup E] (w : ℕ → E) :
    bwdDiff w = fun n ↦ w n - w (n - 1) := rfl

/-- Pointwise evaluation of `bwdDiff`. -/
@[simp, grind =]
theorem bwdDiff_apply {E : Type*} [AddCommGroup E] (w : ℕ → E) (n : ℕ) :
    bwdDiff w n = w n - w (n - 1) := rfl

/-- Backward difference at `n + 1` equals forward difference at `n`. -/
@[simp]
theorem bwdDiff_succ {E : Type*} [AddCommGroup E] (w : ℕ → E) (n : ℕ) :
    bwdDiff w (n + 1) = fwdDiff w n := rfl

/-- Mixed second-order difference `wΔ∇(n) = (wΔ)∇(n)`. -/
@[expose] def bwdFwdDiff {E : Type*} [AddCommGroup E] (w : ℕ → E) (n : ℕ) : E :=
  bwdDiff (fwdDiff w) n

/-- Definitional unfolding of `bwdFwdDiff`. -/
theorem bwdFwdDiff_def {E : Type*} [AddCommGroup E] (w : ℕ → E) :
    bwdFwdDiff w = fun n ↦ bwdDiff (fwdDiff w) n := rfl

/-- Pointwise evaluation of `bwdFwdDiff`. -/
@[simp, grind =]
theorem bwdFwdDiff_apply {E : Type*} [AddCommGroup E] (w : ℕ → E) (n : ℕ) :
    bwdFwdDiff w n = bwdDiff (fwdDiff w) n := rfl

/-- Mixed second-order difference `w∇Δ(n) = (w∇)Δ(n)`. -/
@[expose] def fwdBwdDiff {E : Type*} [AddCommGroup E] (w : ℕ → E) (n : ℕ) : E :=
  fwdDiff (bwdDiff w) n

/-- Definitional unfolding of `fwdBwdDiff`. -/
theorem fwdBwdDiff_def {E : Type*} [AddCommGroup E] (w : ℕ → E) :
    fwdBwdDiff w = fun n ↦ fwdDiff (bwdDiff w) n := rfl

/-- Pointwise evaluation of `fwdBwdDiff`. -/
@[simp, grind =]
theorem fwdBwdDiff_apply {E : Type*} [AddCommGroup E] (w : ℕ → E) (n : ℕ) :
    fwdBwdDiff w n = fwdDiff (bwdDiff w) n := rfl

/-- Repaired discrete forward product rule for inner products (Lemma 5.1, first identity). -/
theorem fwdDiff_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : ℕ → H) (n : ℕ) :
    fwdDiff (fun k ↦ ⟪f k, g k⟫_ℝ) n =
      ⟪fwdDiff f n, g n⟫_ℝ + ⟪f n, fwdDiff g n⟫_ℝ + ⟪fwdDiff f n, fwdDiff g n⟫_ℝ := by
  simp only [fwdDiff_apply]
  have hf : f (n + 1) = f n + (f (n + 1) - f n) := by abel
  have hg : g (n + 1) = g n + (g (n + 1) - g n) := by abel
  conv_lhs => rw [hf, hg]
  rw [inner_add_left, inner_add_right, inner_add_right]
  ring

/-- Repaired discrete backward product rule for inner products (Lemma 5.1, second identity). -/
theorem bwdDiff_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : ℕ → H) (n : ℕ) :
    bwdDiff (fun k ↦ ⟪f k, g k⟫_ℝ) n =
      ⟪bwdDiff f n, g n⟫_ℝ + ⟪f n, bwdDiff g n⟫_ℝ - ⟪bwdDiff f n, bwdDiff g n⟫_ℝ := by
  simp only [bwdDiff_apply, inner_sub_left, inner_sub_right]
  ring

/-- Discrete forward product rule for scalar sequences `a b : ℕ → ℝ`. -/
theorem fwdDiff_mul (a b : ℕ → ℝ) (n : ℕ) :
    fwdDiff (fun k ↦ a k * b k) n =
      fwdDiff a n * b n + a n * fwdDiff b n + fwdDiff a n * fwdDiff b n := by
  simp only [fwdDiff_apply]; ring

/-- Discrete backward product rule for scalar sequences `a b : ℕ → ℝ`. -/
theorem bwdDiff_mul (a b : ℕ → ℝ) (n : ℕ) :
    bwdDiff (fun k ↦ a k * b k) n =
      bwdDiff a n * b n + a n * bwdDiff b n - bwdDiff a n * bwdDiff b n := by
  simp only [bwdDiff_apply]; ring

/-- Commutativity and expansion of second-order differences for `1 ≤ n` (Lemma 5.1, third
identity). -/
theorem bwdFwdDiff_eq_fwdBwdDiff {E : Type*} [AddCommGroup E] (w : ℕ → E) {n : ℕ} (hn : 1 ≤ n) :
    bwdFwdDiff w n = fwdBwdDiff w n ∧
      fwdBwdDiff w n = w (n + 1) - w n - w n + w (n - 1) ∧
      w (n + 1) - w n - w n + w (n - 1) = fwdDiff w n - bwdDiff w n := by
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simp only [bwdFwdDiff_apply, fwdBwdDiff_apply, bwdDiff_apply, fwdDiff_apply, hn1,
    Nat.succ_sub_one]
  refine ⟨trivial, by abel_nf, by abel_nf⟩

/-- Second-order difference expansion with scalar multiplication `(2 : ℝ) • w n` for `1 ≤ n`. -/
theorem bwdFwdDiff_eq_sub_two_smul_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → E) {n : ℕ} (hn : 1 ≤ n) :
    bwdFwdDiff w n = w (n + 1) - (2 : ℝ) • w n + w (n - 1) := by
  rw [(bwdFwdDiff_eq_fwdBwdDiff w hn).1, (bwdFwdDiff_eq_fwdBwdDiff w hn).2.1, two_smul]
  abel

end DifferenceOperators

section DiscreteSchemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate for the inertial discrete projection algorithm `\eqref{pt25v}` with
damping `κ`, relaxation `ρ`, and initial points `w₀, w₁`. -/
@[expose] def IsInertialDiscreteScheme (K : Set H) (T g : H → H) (f : H → EReal)
    (γ κ ρ : ℝ) (w₀ w₁ : H) (w : ℕ → H) : Prop :=
  w 0 = w₀ ∧ w 1 = w₁ ∧
    ∀ n ≥ 1, w (n + 1) = (w n + (1 - κ) • (w n - w (n - 1))) - ρ • residualOpA K T g f γ (w n)

/-- Definitional unfolding of `IsInertialDiscreteScheme`. -/
theorem isInertialDiscreteScheme_def (K : Set H) (T g : H → H) (f : H → EReal)
    (γ κ ρ : ℝ) (w₀ w₁ : H) :
    IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ = fun w ↦
      w 0 = w₀ ∧ w 1 = w₁ ∧
        ∀ n ≥ 1,
          w (n + 1) = (w n + (1 - κ) • (w n - w (n - 1))) - ρ • residualOpA K T g f γ (w n) :=
  rfl

/-- Equivalence characterizing `IsInertialDiscreteScheme`. -/
@[simp, grind =]
theorem isInertialDiscreteScheme_iff {K : Set H} {T g : H → H} {f : H → EReal}
    {γ κ ρ : ℝ} {w₀ w₁ : H} {w : ℕ → H} :
    IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ w ↔
      w 0 = w₀ ∧ w 1 = w₁ ∧
        ∀ n ≥ 1,
          w (n + 1) = (w n + (1 - κ) • (w n - w (n - 1))) - ρ • residualOpA K T g f γ (w n) :=
  Iff.rfl

/-- Canonical sequence generated recursively by the inertial discrete projection scheme
`\eqref{pt25v}`. -/
@[expose] noncomputable def inertialSeq (K : Set H) (T g : H → H) (f : H → EReal)
    (γ κ ρ : ℝ) (w₀ w₁ : H) : ℕ → H
  | 0 => w₀
  | 1 => w₁
  | n + 2 =>
      let wn := inertialSeq K T g f γ κ ρ w₀ w₁ (n + 1)
      let wnm1 := inertialSeq K T g f γ κ ρ w₀ w₁ n
      (wn + (1 - κ) • (wn - wnm1)) - ρ • residualOpA K T g f γ wn

/-- Initial value `inertialSeq ... 0 = w₀`. -/
@[simp]
theorem inertialSeq_zero (K : Set H) (T g : H → H) (f : H → EReal) (γ κ ρ : ℝ) (w₀ w₁ : H) :
    inertialSeq K T g f γ κ ρ w₀ w₁ 0 = w₀ := rfl

/-- Second initial value `inertialSeq ... 1 = w₁`. -/
@[simp]
theorem inertialSeq_one (K : Set H) (T g : H → H) (f : H → EReal) (γ κ ρ : ℝ) (w₀ w₁ : H) :
    inertialSeq K T g f γ κ ρ w₀ w₁ 1 = w₁ := rfl

/-- Recursive step `inertialSeq ... (n + 2)`. -/
@[simp]
theorem inertialSeq_succ_succ (K : Set H) (T g : H → H) (f : H → EReal) (γ κ ρ : ℝ)
    (w₀ w₁ : H) (n : ℕ) :
    inertialSeq K T g f γ κ ρ w₀ w₁ (n + 2) =
      (inertialSeq K T g f γ κ ρ w₀ w₁ (n + 1) +
        (1 - κ) • (inertialSeq K T g f γ κ ρ w₀ w₁ (n + 1) -
          inertialSeq K T g f γ κ ρ w₀ w₁ n)) -
        ρ • residualOpA K T g f γ (inertialSeq K T g f γ κ ρ w₀ w₁ (n + 1)) := rfl

/-- `inertialSeq` satisfies `IsInertialDiscreteScheme`. -/
theorem isInertialDiscreteScheme_inertialSeq (K : Set H) (T g : H → H) (f : H → EReal)
    (γ κ ρ : ℝ) (w₀ w₁ : H) :
    IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ (inertialSeq K T g f γ κ ρ w₀ w₁) := by
  refine ⟨rfl, rfl, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

/-- Uniqueness of sequences satisfying `IsInertialDiscreteScheme`. -/
theorem IsInertialDiscreteScheme.eq_inertialSeq {K : Set H} {T g : H → H} {f : H → EReal}
    {γ κ ρ : ℝ} {w₀ w₁ : H} {w : ℕ → H}
    (hw : IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ w) :
    w = inertialSeq K T g f γ κ ρ w₀ w₁ := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact hw.1
    · exact hw.2.1
    · rw [hw.2.2 (k + 1) (by omega), inertialSeq_succ_succ, Nat.add_sub_cancel,
        ih (k + 1) (by omega), ih k (by omega)]

/-- Equivalence between `\eqref{pt25v}` and the second-order difference equation
`\eqref{pt27v}`. -/
theorem IsInertialDiscreteScheme.iff_diffEq {K : Set H} {T g : H → H} {f : H → EReal}
    {γ κ ρ : ℝ} {w₀ w₁ : H} {w : ℕ → H} :
    IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ w ↔
      w 0 = w₀ ∧ w 1 = w₁ ∧
        ∀ n ≥ 1, bwdFwdDiff w n + κ • bwdDiff w n = -ρ • residualOpA K T g f γ (w n) := by
  rw [isInertialDiscreteScheme_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ forall_congr' fun hn ↦ ?_
  have h2 := (bwdFwdDiff_eq_fwdBwdDiff w hn).1.trans (bwdFwdDiff_eq_fwdBwdDiff w hn).2.1
  rw [h2, bwdDiff_apply, sub_smul, one_smul, neg_smul]
  constructor
  · intro h; rw [h]; abel
  · intro h
    have h' := congrArg (fun z ↦ z + (w n + (w n - w (n - 1)) - κ • (w n - w (n - 1)))) h
    calc w (n + 1)
        = (w (n + 1) - w n - w n + w (n - 1) + κ • (w n - w (n - 1))) +
            (w n + (w n - w (n - 1)) - κ • (w n - w (n - 1))) := by abel
      _ = -(ρ • residualOpA K T g f γ (w n)) +
            (w n + (w n - w (n - 1)) - κ • (w n - w (n - 1))) := h'
      _ = (w n + (w n - w (n - 1) - κ • (w n - w (n - 1)))) -
            ρ • residualOpA K T g f γ (w n) := by abel

/-- Equivalence between the varying-step-size second-order difference equation and the explicit
inertial update step with step size `z ≠ 0` at index `1 ≤ n` (Section 5). -/
theorem varyingStep_diffEq_iff {K : Set H} {T g : H → H} {f : H → EReal}
    {γ κ ρ z : ℝ} {w : ℕ → H} {n : ℕ} (hn : 1 ≤ n) (hz : z ≠ 0) :
    (z ^ 2)⁻¹ • bwdFwdDiff w n + (κ / z) • bwdDiff w n + ρ • residualOpA K T g f γ (w n) = 0 ↔
      w (n + 1) =
        w n + (1 - κ * z) • (w n - w (n - 1)) - (ρ * z ^ 2) • residualOpA K T g f γ (w n) := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  rw [(smul_eq_zero.trans (or_iff_right hz2)).symm, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, mul_inv_cancel₀ hz2, one_smul]
  have hkz : z ^ 2 * (κ / z) = κ * z := by field_simp [hz]
  have hrz : z ^ 2 * ρ = ρ * z ^ 2 := mul_comm _ _
  have h2 := (bwdFwdDiff_eq_fwdBwdDiff w hn).1.trans (bwdFwdDiff_eq_fwdBwdDiff w hn).2.1
  rw [hkz, hrz, h2, bwdDiff_apply, sub_smul, one_smul]
  constructor
  · intro h
    have h' := congrArg (fun u ↦ u + (w n + (w n - w (n - 1) - (κ * z) • (w n - w (n - 1))) -
      (ρ * z ^ 2) • residualOpA K T g f γ (w n))) h
    rw [zero_add] at h'
    calc w (n + 1)
        = (w (n + 1) - w n - w n + w (n - 1) + (κ * z) • (w n - w (n - 1)) +
            (ρ * z ^ 2) • residualOpA K T g f γ (w n)) +
            (w n + (w n - w (n - 1) - (κ * z) • (w n - w (n - 1))) -
              (ρ * z ^ 2) • residualOpA K T g f γ (w n)) := by abel
      _ = w n + (w n - w (n - 1) - (κ * z) • (w n - w (n - 1))) -
            (ρ * z ^ 2) • residualOpA K T g f γ (w n) := h'
  · intro h
    rw [h]
    abel

/-- Unit-step (`z = 1`) specialization of `varyingStep_diffEq_iff` matching `\eqref{pt25v}` and
`\eqref{pt27v}`. -/
theorem unitStep_diffEq_iff {K : Set H} {T g : H → H} {f : H → EReal}
    {γ κ ρ : ℝ} {w : ℕ → H} {n : ℕ} (hn : 1 ≤ n) :
    bwdFwdDiff w n + κ • bwdDiff w n + ρ • residualOpA K T g f γ (w n) = 0 ↔
      w (n + 1) = w n + (1 - κ) • (w n - w (n - 1)) - ρ • residualOpA K T g f γ (w n) := by
  simpa only [one_pow, inv_one, one_smul, div_one, mul_one] using
    varyingStep_diffEq_iff (K := K) (T := T) (g := g) (f := f) (γ := γ) (κ := κ) (ρ := ρ)
      (z := 1) hn one_ne_zero

/-- Solution predicate for the non-inertial projection algorithm `\eqref{pt26v}`. -/
@[expose] def IsNonInertialDiscreteScheme (K : Set H) (T g : H → H) (f : H → EReal)
    (γ ρ : ℝ) (w₀ : H) (w : ℕ → H) : Prop :=
  w 0 = w₀ ∧ ∀ n : ℕ, w (n + 1) = w n - ρ • residualOpA K T g f γ (w n)

/-- Definitional unfolding of `IsNonInertialDiscreteScheme`. -/
theorem isNonInertialDiscreteScheme_def (K : Set H) (T g : H → H) (f : H → EReal)
    (γ ρ : ℝ) (w₀ : H) :
    IsNonInertialDiscreteScheme K T g f γ ρ w₀ = fun w ↦
      w 0 = w₀ ∧ ∀ n : ℕ, w (n + 1) = w n - ρ • residualOpA K T g f γ (w n) := rfl

/-- Equivalence characterizing `IsNonInertialDiscreteScheme`. -/
@[simp, grind =]
theorem isNonInertialDiscreteScheme_iff {K : Set H} {T g : H → H} {f : H → EReal}
    {γ ρ : ℝ} {w₀ : H} {w : ℕ → H} :
    IsNonInertialDiscreteScheme K T g f γ ρ w₀ w ↔
      w 0 = w₀ ∧ ∀ n : ℕ, w (n + 1) = w n - ρ • residualOpA K T g f γ (w n) := Iff.rfl

/-- Collapse of the inertial scheme `\eqref{pt25v}` to the non-inertial projection algorithm
`\eqref{pt26v}` when `κ = 1` and `w₁ = w₀ - ρ • A w₀`. -/
theorem isInertialDiscreteScheme_kappa_one_iff {K : Set H} {T g : H → H} {f : H → EReal}
    {γ ρ : ℝ} {w₀ : H} {w : ℕ → H} :
    IsInertialDiscreteScheme K T g f γ 1 ρ w₀ (w₀ - ρ • residualOpA K T g f γ w₀) w ↔
      IsNonInertialDiscreteScheme K T g f γ ρ w₀ w := by
  rw [isInertialDiscreteScheme_iff, isNonInertialDiscreteScheme_iff]
  simp only [sub_self, zero_smul, add_zero]
  refine ⟨fun ⟨h0, h1, hrec⟩ ↦ ⟨h0, fun n ↦ ?_⟩, fun ⟨h0, hrec⟩ ↦ ⟨h0, ?_, fun n _ ↦ hrec n⟩⟩
  · cases n with
    | zero => simpa [h0] using h1
    | succ m => exact hrec (m + 1) (by omega)
  · rw [← h0]; exact hrec 0

end DiscreteSchemes

section LinearConvergence

private theorem aOneCorr_pos_and_coeff_bounds {aOne κ ρ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ < aOne * min ((1 - κ) / 4) (κ ^ 2 / (4 - κ))) :
    0 < aOne ∧ 4 ≤ aOne * (1 - κ) / ρ ∧ 0 < κ * (aOne * κ / ρ + 1) - 4 ∧
      0 < aOne * κ / ρ + 1 := by
  have hmin_pos : 0 < min ((1 - κ) / 4) (κ ^ 2 / (4 - κ)) :=
    lt_min (by linarith) (div_pos (sq_pos_of_pos hκ0) (by linarith))
  have haOne : 0 < aOne := by
    by_contra hle; push Not at hle
    have : aOne * min ((1 - κ) / 4) (κ ^ 2 / (4 - κ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hmin_pos.le
    linarith
  have hρ_le1 : ρ ≤ aOne * ((1 - κ) / 4) :=
    hρ1.le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) haOne.le)
  have h4_le : 4 ≤ aOne * (1 - κ) / ρ := by
    rw [le_div_iff₀ hρ0]; linarith
  have hρ_lt2 : ρ < aOne * (κ ^ 2 / (4 - κ)) :=
    hρ1.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) haOne.le)
  have hρ_div : ρ < aOne * κ ^ 2 / (4 - κ) := by
    linarith [show aOne * (κ ^ 2 / (4 - κ)) = aOne * κ ^ 2 / (4 - κ) by ring]
  have h4κ : 4 * ρ < κ * (aOne * κ + ρ) := by
    have hmul := (lt_div_iff₀ (by linarith : 0 < 4 - κ)).mp hρ_div
    nlinarith
  have hC₀ : 0 < κ * (aOne * κ / ρ + 1) - 4 := by
    have hdiv : 4 < κ * (aOne * κ + ρ) / ρ := (lt_div_iff₀ hρ0).mpr h4κ
    have heq : κ * (aOne * κ + ρ) / ρ = κ * (aOne * κ / ρ + 1) := by field_simp [hρ0.ne']
    linarith
  have hC₁ : 0 < aOne * κ / ρ + 1 := by positivity
  exact ⟨haOne, h4_le, hC₀, hC₁⟩

private theorem exists_eps_gt_one {a κ ρ C₀ C₁ : ℝ}
    (ha : 0 < a) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 < ρ)
    (hC₀ : 0 < C₀) (hC₀_def : C₀ = κ * C₁ - 4) :
    ∃ ε > 1,
      0 < ε * C₀ - (ε - 1) * C₁ ∧
      0 < ε * a * ρ - κ * ε * (ε - 1) + (ε - 1) ^ 2 ∧
      0 < 1 - ε ^ 2 * (1 - κ) := by
  have hC₁_sub : 0 < C₁ - C₀ := by nlinarith
  set δ := min (1 / 2)
    (min (C₀ / (2 * (C₁ - C₀))) (min (a * ρ / (2 * κ)) (κ / (6 * (1 - κ)))))
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ ?_))
    · positivity
    · positivity
    · have : 0 < 1 - κ := by linarith
      positivity
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_C : δ ≤ C₀ / (2 * (C₁ - C₀)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_a : δ ≤ a * ρ / (2 * κ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_κ : δ ≤ κ / (6 * (1 - κ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨1 + δ, by linarith, ?_, ?_, ?_⟩
  · have hmul : δ * (2 * (C₁ - C₀)) ≤ C₀ := (le_div_iff₀ (by positivity)).mp hδ_C
    nlinarith
  · have hmul : δ * (2 * κ) ≤ a * ρ := (le_div_iff₀ (by positivity)).mp hδ_a
    have h1 : 0 < a * ρ - κ * δ := by nlinarith
    have h2 : 0 < δ * a * ρ := by positivity
    have h3 : 0 < δ ^ 2 * (1 - κ) := mul_pos (sq_pos_of_pos hδ_pos) (by linarith)
    nlinarith
  · have hmul : δ * (6 * (1 - κ)) ≤ κ := (le_div_iff₀ (by linarith : 0 < 6 * (1 - κ))).mp hδ_κ
    have hsq : δ ^ 2 ≤ δ := by nlinarith
    have h1κ : 0 < 1 - κ := by linarith
    nlinarith

private theorem lyapunov_second_diff_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {T g : H → H} {f : H → EReal}
    {γ κ ρ : ℝ} {w_star : H} {w : ℕ → H} {n : ℕ} (hn : 1 ≤ n)
    (heq : bwdFwdDiff w n + κ • bwdDiff w n = -ρ • residualOpA K T g f γ (w n)) :
    let x := fun k ↦ ‖w k - w_star‖ ^ 2
    let y := fun k ↦ ‖bwdDiff w k‖ ^ 2
    let μ := fun k ↦ ‖fwdDiff w k‖ ^ 2
    bwdFwdDiff x n + κ * bwdDiff x n =
      -2 * ρ * ⟪residualOpA K T g f γ (w n), w n - w_star⟫_ℝ +
        2 * μ n - κ * y n - fwdDiff y n := by
  intro x y μ
  set u := w n - w_star
  set d₁ := fwdDiff w n
  set d₀ := bwdDiff w n
  have hw_succ : w (n + 1) - w_star = u + d₁ := by
    simp only [u, d₁, fwdDiff_apply]; abel
  have hw_pred : w (n - 1) - w_star = u - d₀ := by
    simp only [u, d₀, bwdDiff_apply]; abel
  have hx_succ : x (n + 1) = x n + 2 * ⟪u, d₁⟫_ℝ + μ n := by
    change ‖w (n + 1) - w_star‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, d₁⟫_ℝ + ‖d₁‖ ^ 2
    rw [hw_succ, norm_add_sq_real]
  have hx_pred : x (n - 1) = x n - 2 * ⟪u, d₀⟫_ℝ + y n := by
    change ‖w (n - 1) - w_star‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, d₀⟫_ℝ + ‖d₀‖ ^ 2
    rw [hw_pred, norm_sub_sq_real]
  have hx2 : bwdFwdDiff x n = 2 * ⟪u, d₁ - d₀⟫_ℝ + μ n + y n := by
    rw [(bwdFwdDiff_eq_fwdBwdDiff x hn).1, (bwdFwdDiff_eq_fwdBwdDiff x hn).2.1,
      hx_succ, hx_pred, inner_sub_right]
    ring
  have hx1 : bwdDiff x n = 2 * ⟪u, d₀⟫_ℝ - y n := by
    rw [bwdDiff_apply, hx_pred]; ring
  have hy_succ : fwdDiff y n = μ n - y n := by
    rw [fwdDiff_apply]
    change ‖bwdDiff w (n + 1)‖ ^ 2 - y n = μ n - y n
    rw [bwdDiff_succ]
  have hd_eq : (d₁ - d₀) + κ • d₀ = -ρ • residualOpA K T g f γ (w n) := by
    have hdiff := (bwdFwdDiff_eq_fwdBwdDiff w hn).1.trans
      ((bwdFwdDiff_eq_fwdBwdDiff w hn).2.1.trans (bwdFwdDiff_eq_fwdBwdDiff w hn).2.2)
    simpa only [hdiff, d₁, d₀] using heq
  have hinner : ⟪u, (d₁ - d₀) + κ • d₀⟫_ℝ =
      -ρ * ⟪residualOpA K T g f γ (w n), u⟫_ℝ := by
    rw [hd_eq, neg_smul, inner_neg_right, real_inner_smul_right, real_inner_comm]
    ring
  have hlin : ⟪u, (d₁ - d₀) + κ • d₀⟫_ℝ = ⟪u, d₁ - d₀⟫_ℝ + κ * ⟪u, d₀⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right]
  rw [hx2, hx1, hy_succ]
  have hsum : 2 * ⟪u, d₁ - d₀⟫_ℝ + μ n + y n + κ * (2 * ⟪u, d₀⟫_ℝ - y n) =
      2 * ⟪u, (d₁ - d₀) + κ • d₀⟫_ℝ + μ n + y n - κ * y n := by
    rw [hlin]; ring
  rw [hsum, hinner]; ring

private theorem lyapunov_diff_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f)
    {lam α η β γ κ ρ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) (hρ0 : 0 < ρ)
    (h4 : 4 ≤ aOneCorr lam α η β γ * (1 - κ) / ρ)
    {w_star : H} (hw_star : IsGIMVIPSol K T g f w_star)
    {w : ℕ → H} {n : ℕ} (hn : 1 ≤ n)
    (heq : bwdFwdDiff w n + κ • bwdDiff w n = -ρ • residualOpA K T g f γ (w n)) :
    let a := aCorr lam α η β γ
    let aOne := aOneCorr lam α η β γ
    let C₀ := κ * (aOne * κ / ρ + 1) - 4
    let C₁ := aOne * κ / ρ + 1
    let x := fun k ↦ ‖w k - w_star‖ ^ 2
    let y := fun k ↦ ‖bwdDiff w k‖ ^ 2
    bwdFwdDiff x n + κ * bwdDiff x n + a * ρ * x n + C₀ * y n + C₁ * fwdDiff y n ≤ 0 := by
  intro a aOne C₀ C₁ x y
  set μ := fun k ↦ ‖fwdDiff w k‖ ^ 2
  set A := residualOpA K T g f γ
  have hlyap : bwdFwdDiff x n + κ * bwdDiff x n =
      -2 * ρ * ⟪A (w n), w n - w_star⟫_ℝ + 2 * μ n - κ * y n - fwdDiff y n :=
    lyapunov_second_diff_eq hn heq
  have hcoco : aOne * ‖A (w n)‖ ^ 2 ≤ ⟪w n - w_star, A (w n)⟫_ℝ :=
    inner_sub_residualOpA_ge hKcl hf hγ hT_lip hT_sm hg_lip hTg ha hw_star (w n)
  have hsm : a * x n ≤ ⟪w n - w_star, A (w n)⟫_ℝ := by
    have hneg := inner_neg_residualOpA_le hKcl hf hγ hT_lip hT_sm hg_lip hTg hw_star (w n)
    rw [inner_neg_left, neg_mul, real_inner_comm] at hneg
    change aCorr lam α η β γ * ‖w n - w_star‖ ^ 2 ≤ ⟪w n - w_star, residualOpA K T g f γ (w n)⟫_ℝ
    linarith
  have hinner_comm : ⟪A (w n), w n - w_star⟫_ℝ = ⟪w n - w_star, A (w n)⟫_ℝ := real_inner_comm _ _
  have hstep1 : bwdFwdDiff x n + κ * bwdDiff x n + a * ρ * x n + κ * y n + fwdDiff y n ≤
      -aOne * ρ * ‖A (w n)‖ ^ 2 + 2 * μ n := by
    rw [hinner_comm] at hlyap
    nlinarith
  have hA_norm : ρ ^ 2 * ‖A (w n)‖ ^ 2 = ‖bwdFwdDiff w n + κ • bwdDiff w n‖ ^ 2 := by
    rw [heq, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hρ0.le, mul_pow]
  have hd2_diff : bwdFwdDiff w n = fwdDiff w n - bwdDiff w n :=
    (bwdFwdDiff_eq_fwdBwdDiff w hn).1.trans
      ((bwdFwdDiff_eq_fwdBwdDiff w hn).2.1.trans (bwdFwdDiff_eq_fwdBwdDiff w hn).2.2)
  have hinner_d : 2 * ⟪bwdFwdDiff w n, bwdDiff w n⟫_ℝ = fwdDiff y n - ‖bwdFwdDiff w n‖ ^ 2 := by
    have hnorm1 : ‖bwdFwdDiff w n‖ ^ 2 =
        μ n - 2 * ⟪fwdDiff w n, bwdDiff w n⟫_ℝ + y n := by
      rw [hd2_diff, norm_sub_sq_real]
    have hinner1 : ⟪bwdFwdDiff w n, bwdDiff w n⟫_ℝ =
        ⟪fwdDiff w n, bwdDiff w n⟫_ℝ - y n := by
      rw [hd2_diff, inner_sub_left, real_inner_self_eq_norm_sq]
    have hy1 : fwdDiff y n = μ n - y n := by
      rw [fwdDiff_apply]; change ‖bwdDiff w (n + 1)‖ ^ 2 - y n = μ n - y n; rw [bwdDiff_succ]
    linarith
  have hexp_d : ‖bwdFwdDiff w n + κ • bwdDiff w n‖ ^ 2 =
      (1 - κ) * ‖bwdFwdDiff w n‖ ^ 2 + κ ^ 2 * y n + κ * fwdDiff y n := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hmul_k : 2 * (κ * ⟪bwdFwdDiff w n, bwdDiff w n⟫_ℝ) =
        κ * (2 * ⟪bwdFwdDiff w n, bwdDiff w n⟫_ℝ) := by ring
    change ‖bwdFwdDiff w n‖ ^ 2 + 2 * (κ * ⟪bwdFwdDiff w n, bwdDiff w n⟫_ℝ) + κ ^ 2 * y n = _
    rw [hmul_k, hinner_d]
    ring
  have hstep2 : -aOne * ρ * ‖A (w n)‖ ^ 2 =
      -(aOne * (1 - κ) / ρ) * ‖bwdFwdDiff w n‖ ^ 2 -
        (aOne * κ ^ 2 / ρ) * y n - (aOne * κ / ρ) * fwdDiff y n := by
    have hdiv : -aOne * ρ * ‖A (w n)‖ ^ 2 = -(aOne / ρ) * (ρ ^ 2 * ‖A (w n)‖ ^ 2) := by
      field_simp [hρ0.ne']
    rw [hdiv, hA_norm, hexp_d]
    ring
  have hμ_le : μ n ≤ 2 * (‖bwdFwdDiff w n‖ ^ 2 + y n) := by
    have hsum : fwdDiff w n = bwdFwdDiff w n + bwdDiff w n := by rw [hd2_diff]; abel
    change ‖fwdDiff w n‖ ^ 2 ≤ 2 * (‖bwdFwdDiff w n‖ ^ 2 + ‖bwdDiff w n‖ ^ 2)
    rw [hsum]
    nlinarith [norm_add_le (bwdFwdDiff w n) (bwdDiff w n),
      sq_nonneg (‖bwdFwdDiff w n‖ - ‖bwdDiff w n‖), norm_nonneg (bwdFwdDiff w n + bwdDiff w n)]
  have hC₀_eq : C₀ = κ + aOne * κ ^ 2 / ρ - 4 := by
    dsimp only [C₀]; ring
  have hC₁_eq : C₁ = 1 + aOne * κ / ρ := by
    dsimp only [C₁]; ring
  have hrhs_le : (4 - aOne * (1 - κ) / ρ) * ‖bwdFwdDiff w n‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  rw [hC₀_eq, hC₁_eq]
  linarith

private theorem weighted_lyapunov_identity (x y : ℕ → ℝ) (ε κ a ρ C₀ C₁ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    ε ^ (n + 1) * (bwdFwdDiff x n + κ * bwdDiff x n + a * ρ * x n + C₀ * y n + C₁ * fwdDiff y n) =
      fwdDiff (fun k ↦ ε ^ k * bwdDiff x k) n +
        (ε * κ - ε + 1) * bwdDiff (fun k ↦ ε ^ (k + 1) * x k) n +
        ε ^ n * x n * (ε * a * ρ - κ * ε * (ε - 1) + (ε - 1) ^ 2) +
        C₁ * fwdDiff (fun k ↦ ε ^ k * y k) n +
        ε ^ n * y n * (ε * C₀ - (ε - 1) * C₁) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h2 := (bwdFwdDiff_eq_fwdBwdDiff x (by omega : 1 ≤ m + 1)).1.trans
    (bwdFwdDiff_eq_fwdBwdDiff x (by omega : 1 ≤ m + 1)).2.1
  rw [h2]
  simp only [fwdDiff_apply, bwdDiff_apply, Nat.succ_sub_one, pow_succ]
  ring

private theorem weighted_sum_bound (x y : ℕ → ℝ) {ε κ a ρ C₀ C₁ : ℝ}
    (hε : 1 < ε) (hC₁ : 0 < C₁)
    (h29 : 0 < ε * C₀ - (ε - 1) * C₁)
    (h30 : 0 < ε * a * ρ - κ * ε * (ε - 1) + (ε - 1) ^ 2)
    (h31 : 0 < 1 - ε ^ 2 * (1 - κ))
    (hx_nonneg : ∀ k : ℕ, 0 ≤ x k) (hy_nonneg : ∀ k : ℕ, 0 ≤ y k)
    (hlyap : ∀ n ≥ 1,
      bwdFwdDiff x n + κ * bwdDiff x n + a * ρ * x n + C₀ * y n + C₁ * fwdDiff y n ≤ 0) :
    ∃ M₁ > 0, ∀ k : ℕ, ε ^ k * x k ≤ x 0 + k * M₁ := by
  have hε0 : 0 < ε := by linarith
  have hstep_tele : ∀ n ≥ 1,
      fwdDiff (fun k ↦ ε ^ k * bwdDiff x k) n +
        (ε * κ - ε + 1) * bwdDiff (fun k ↦ ε ^ (k + 1) * x k) n +
        C₁ * fwdDiff (fun k ↦ ε ^ k * y k) n ≤ 0 := by
    intro n hn
    have hmul : ε ^ (n + 1) *
        (bwdFwdDiff x n + κ * bwdDiff x n + a * ρ * x n + C₀ * y n + C₁ * fwdDiff y n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hε0.le _) (hlyap n hn)
    rw [weighted_lyapunov_identity x y ε κ a ρ C₀ C₁ hn] at hmul
    have hx_term : 0 ≤ ε ^ n * x n * (ε * a * ρ - κ * ε * (ε - 1) + (ε - 1) ^ 2) :=
      mul_nonneg (mul_nonneg (pow_nonneg hε0.le _) (hx_nonneg n)) h30.le
    have hy_term : 0 ≤ ε ^ n * y n * (ε * C₀ - (ε - 1) * C₁) :=
      mul_nonneg (mul_nonneg (pow_nonneg hε0.le _) (hy_nonneg n)) h29.le
    linarith
  set M₀ := ε * bwdDiff x 1 + (ε * κ - ε + 1) * ε * x 0 + C₁ * ε * y 1
  set M₁ := max 1 M₀
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hsum1 : ∀ m : ℕ,
      ε ^ (m + 1) * bwdDiff x (m + 1) + (ε * κ - ε + 1) * ε ^ (m + 1) * x m +
        C₁ * ε ^ (m + 1) * y (m + 1) ≤ M₁ := by
    intro m
    induction m with
    | zero =>
      have heq0 : ε ^ (0 + 1) * bwdDiff x (0 + 1) + (ε * κ - ε + 1) * ε ^ (0 + 1) * x 0 +
          C₁ * ε ^ (0 + 1) * y (0 + 1) = M₀ := by
        simp only [zero_add, pow_one, M₀]
      rw [heq0]; exact le_max_right 1 M₀
    | succ m ih =>
      have hs := hstep_tele (m + 1) (by omega)
      simp only [fwdDiff_apply, bwdDiff_apply, Nat.add_sub_cancel] at ih hs ⊢
      linarith
  have hfwd_bound : ∀ m : ℕ, fwdDiff (fun k ↦ ε ^ k * x k) m ≤ M₁ := by
    intro m
    have hm := hsum1 m
    have hy_nonneg_m : 0 ≤ C₁ * ε ^ (m + 1) * y (m + 1) :=
      mul_nonneg (mul_nonneg hC₁.le (pow_nonneg hε0.le _)) (hy_nonneg (m + 1))
    have hx_nonneg_m : 0 ≤ ε ^ m * x m * (1 - ε ^ 2 * (1 - κ)) :=
      mul_nonneg (mul_nonneg (pow_nonneg hε0.le _) (hx_nonneg m)) h31.le
    have hid : fwdDiff (fun k ↦ ε ^ k * x k) m + ε ^ m * x m * (1 - ε ^ 2 * (1 - κ)) =
        ε ^ (m + 1) * bwdDiff x (m + 1) + (ε * κ - ε + 1) * ε ^ (m + 1) * x m := by
      simp only [fwdDiff_apply, bwdDiff_apply, Nat.add_sub_cancel, pow_succ]
      ring
    linarith
  refine ⟨M₁, hM₁_pos, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hf := hfwd_bound k
    simp only [fwdDiff_apply] at hf
    push_cast
    linarith

private theorem linear_rate_of_poly_exp_bound {H : Type*} [NormedAddCommGroup H]
    {w : ℕ → H} {w_star : H} {ε M₁ : ℝ} (hε : 1 < ε) (hM₁ : 0 < M₁)
    (hbound : ∀ k : ℕ, ε ^ k * ‖w k - w_star‖ ^ 2 ≤ ‖w 0 - w_star‖ ^ 2 + k * M₁) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖w n - w_star‖ ≤ C * r ^ n := by
  have hε0 : 0 < ε := by linarith
  set s := Real.sqrt ε
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε0.le
  have hs_gt : 1 < s := by nlinarith [Real.sqrt_nonneg ε]
  have hs0 : 0 < s := by linarith
  set η₁ := s - 1
  have hη₁ : 0 < η₁ := by linarith
  have hbern : ∀ n : ℕ, (n : ℝ) * η₁ ≤ s ^ n := by
    intro n
    have hs_eq : s = 1 + η₁ := by simp [η₁]
    have h1 : 1 + (n : ℝ) * η₁ ≤ (1 + η₁) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        push_cast
        nlinarith [sq_nonneg η₁, Nat.cast_nonneg (α := ℝ) n]
    rw [hs_eq]; linarith
  have hlin_s : ∀ n : ℕ, (n : ℝ) * (s⁻¹) ^ n ≤ η₁⁻¹ := by
    intro n
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hs0 n)]
    have hmul : (n : ℝ) * η₁ * η₁⁻¹ ≤ s ^ n * η₁⁻¹ :=
      mul_le_mul_of_nonneg_right (hbern n) (inv_nonneg.mpr hη₁.le)
    have hcancel : (n : ℝ) * η₁ * η₁⁻¹ = (n : ℝ) := by field_simp [hη₁.ne']
    linarith
  have hs_inv_pos : 0 < s⁻¹ := inv_pos.mpr hs0
  have hs_inv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt
  set A₀ := ‖w 0 - w_star‖ ^ 2 + M₁ * η₁⁻¹
  have hA₀ : 0 < A₀ := by positivity
  have hsq_bound : ∀ n : ℕ, ‖w n - w_star‖ ^ 2 ≤ A₀ * (s⁻¹) ^ n := by
    intro n
    have h1 := hbound n
    have hε_pow : ε ^ n = (s ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hs_sq]
    have hmul : ‖w n - w_star‖ ^ 2 ≤ (‖w 0 - w_star‖ ^ 2 + n * M₁) * (s⁻¹) ^ n * (s⁻¹) ^ n := by
      have hpos : 0 < (s ^ n) ^ 2 := sq_pos_of_pos (pow_pos hs0 n)
      have hdiv : ‖w n - w_star‖ ^ 2 ≤ (‖w 0 - w_star‖ ^ 2 + n * M₁) / (s ^ n) ^ 2 :=
        (le_div_iff₀ hpos).mpr (by rw [mul_comm, ← hε_pow]; exact h1)
      have heq : (‖w 0 - w_star‖ ^ 2 + n * M₁) / (s ^ n) ^ 2 =
          (‖w 0 - w_star‖ ^ 2 + n * M₁) * (s⁻¹) ^ n * (s⁻¹) ^ n := by
        rw [inv_pow]; field_simp [(pow_pos hs0 n).ne']
      linarith
    have hpow_le_one : (s⁻¹) ^ n ≤ 1 := pow_le_one₀ hs_inv_pos.le hs_inv_lt.le
    have hterm1 : ‖w 0 - w_star‖ ^ 2 * (s⁻¹) ^ n ≤ ‖w 0 - w_star‖ ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hpow_le_one
    have hterm2 : (n : ℝ) * M₁ * (s⁻¹) ^ n ≤ M₁ * η₁⁻¹ := by
      have : (n : ℝ) * M₁ * (s⁻¹) ^ n = M₁ * ((n : ℝ) * (s⁻¹) ^ n) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left (hlin_s n) hM₁.le
    calc ‖w n - w_star‖ ^ 2
        ≤ (‖w 0 - w_star‖ ^ 2 + n * M₁) * (s⁻¹) ^ n * (s⁻¹) ^ n := hmul
      _ = (‖w 0 - w_star‖ ^ 2 * (s⁻¹) ^ n + (n : ℝ) * M₁ * (s⁻¹) ^ n) * (s⁻¹) ^ n := by ring
      _ ≤ (‖w 0 - w_star‖ ^ 2 + M₁ * η₁⁻¹) * (s⁻¹) ^ n :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hs_inv_pos.le _)
  set r := Real.sqrt (s⁻¹)
  have hr_sq : r ^ 2 = s⁻¹ := Real.sq_sqrt hs_inv_pos.le
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_inv_pos
  have hr_lt : r < 1 := by nlinarith [Real.sqrt_nonneg (s⁻¹)]
  set C := Real.sqrt A₀ + 1
  have hC_pos : 0 < C := by positivity
  have hC_sq : A₀ ≤ C ^ 2 := by nlinarith [Real.sq_sqrt hA₀.le, Real.sqrt_nonneg A₀]
  refine ⟨C, hC_pos, r, ⟨hr_pos, hr_lt⟩, fun n ↦ ?_⟩
  have hsq_n : ‖w n - w_star‖ ^ 2 ≤ (C * r ^ n) ^ 2 := by
    calc ‖w n - w_star‖ ^ 2
        ≤ A₀ * (s⁻¹) ^ n := hsq_bound n
      _ = A₀ * (r ^ 2) ^ n := by rw [hr_sq]
      _ ≤ C ^ 2 * (r ^ 2) ^ n :=
          mul_le_mul_of_nonneg_right hC_sq (pow_nonneg (sq_nonneg r) n)
      _ = (C * r ^ n) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  nlinarith [norm_nonneg (w n - w_star), mul_nonneg hC_pos.le (pow_nonneg hr_pos.le n)]

/-- Linear convergence rate `‖w n - w_star‖ ≤ C * r ^ n` (`r ∈ (0, 1)`) for the discrete inertial
projection scheme `\eqref{pt25v}` / `\eqref{pt27v}` (Theorem 5.2). -/
theorem isInertialDiscreteScheme_linear_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f)
    {lam α η β γ κ ρ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ < aOneCorr lam α η β γ * min ((1 - κ) / 4) (κ ^ 2 / (4 - κ)))
    {w_star w₀ w₁ : H} (hw_star : IsGIMVIPSol K T g f w_star)
    {w : ℕ → H} (hw : IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ w) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖w n - w_star‖ ≤ C * r ^ n := by
  set a := aCorr lam α η β γ
  set aOne := aOneCorr lam α η β γ
  obtain ⟨_, h4, hC₀, hC₁⟩ := aOneCorr_pos_and_coeff_bounds hκ0 hκ1 hρ0 hρ1
  set C₀ := κ * (aOne * κ / ρ + 1) - 4
  set C₁ := aOne * κ / ρ + 1
  obtain ⟨ε, hε, h29, h30, h31⟩ := exists_eps_gt_one ha hκ0 hκ1 hρ0 hC₀ rfl
  have hdiff := (IsInertialDiscreteScheme.iff_diffEq.mp hw).2.2
  have hlyap : ∀ n ≥ 1,
      bwdFwdDiff (fun k ↦ ‖w k - w_star‖ ^ 2) n +
        κ * bwdDiff (fun k ↦ ‖w k - w_star‖ ^ 2) n +
        a * ρ * ‖w n - w_star‖ ^ 2 +
        C₀ * ‖bwdDiff w n‖ ^ 2 +
        C₁ * fwdDiff (fun k ↦ ‖bwdDiff w k‖ ^ 2) n ≤ 0 :=
    fun n hn ↦ lyapunov_diff_ineq hKcl hf hγ hT_lip hT_sm hg_lip hTg ha hρ0 h4 hw_star hn
      (hdiff n hn)
  obtain ⟨M₁, hM₁, hbound⟩ := weighted_sum_bound (fun k ↦ ‖w k - w_star‖ ^ 2)
    (fun k ↦ ‖bwdDiff w k‖ ^ 2) hε hC₁ h29 h30 h31
    (fun k ↦ sq_nonneg _) (fun k ↦ sq_nonneg _) hlyap
  exact linear_rate_of_poly_exp_bound hε hM₁ hbound

/-- Strong convergence `w n → w_star` of the discrete inertial projection scheme `\eqref{pt25v}` /
`\eqref{pt27v}` to the GIMVIP solution `w_star` (Theorem 5.2). -/
theorem isInertialDiscreteScheme_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f)
    {lam α η β γ κ ρ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ < aOneCorr lam α η β γ * min ((1 - κ) / 4) (κ ^ 2 / (4 - κ)))
    {w_star w₀ w₁ : H} (hw_star : IsGIMVIPSol K T g f w_star)
    {w : ℕ → H} (hw : IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ w) :
    Filter.Tendsto w Filter.atTop (nhds w_star) := by
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hrate⟩ := isInertialDiscreteScheme_linear_rate hKcl hf hγ hT_lip
    hT_sm hg_lip hTg ha hκ0 hκ1 hρ0 hρ1 hw_star hw
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ C * r ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C
  exact squeeze_zero (fun n ↦ norm_nonneg _) hrate hlim

/-- Combined unique existence and linear convergence for `\eqref{pt25v}` / `\eqref{pt27v}`
(Theorem 5.2): there exists a unique GIMVIP solution `w_star`, and from any initial pair
`(w₀, w₁)` there exists a unique sequence `w` generated by the inertial discrete scheme, which
converges linearly and strongly to `w_star`. -/
theorem existsUnique_isInertialDiscreteScheme_linear_convergence {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hKcl : IsClosed K) {T g : H → H} {f : H → EReal}
    (hf : IsProperConvexLscOn K f) {lam α η β γ κ ρ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ < aOneCorr lam α η β γ * min ((1 - κ) / 4) (κ ^ 2 / (4 - κ)))
    (w₀ w₁ : H) :
    ∃! w_star : H, IsGIMVIPSol K T g f w_star ∧
      ∃ w : ℕ → H, IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ w ∧
        (∀ w' : ℕ → H, IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ w' → w' = w) ∧
        (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖w n - w_star‖ ≤ C * r ^ n) ∧
        Filter.Tendsto w Filter.atTop (nhds w_star) := by
  obtain ⟨w_star, hw_star, huniq⟩ :=
    existsUnique_isGIMVIPSol_of_aCorr_pos hKcl hf hγ hT_lip hT_sm hg_lip hTg ha
  set w : ℕ → H := inertialSeq K T g f γ κ ρ w₀ w₁
  have hw : IsInertialDiscreteScheme K T g f γ κ ρ w₀ w₁ w :=
    isInertialDiscreteScheme_inertialSeq K T g f γ κ ρ w₀ w₁
  refine ⟨w_star, ⟨hw_star, w, hw, fun w' hw' ↦ hw'.eq_inertialSeq,
    isInertialDiscreteScheme_linear_rate hKcl hf hγ hT_lip hT_sm hg_lip hTg ha hκ0 hκ1 hρ0 hρ1
      hw_star hw,
    isInertialDiscreteScheme_tendsto hKcl hf hγ hT_lip hT_sm hg_lip hTg ha hκ0 hκ1 hρ0 hρ1
      hw_star hw⟩, fun w' hw' ↦ huniq w' hw'.1⟩

end LinearConvergence

end Papers.arxiv_2601_16043
