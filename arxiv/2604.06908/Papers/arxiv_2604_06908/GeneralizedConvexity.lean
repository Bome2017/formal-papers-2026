module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Roy, Atin Gayen, Aditi Kar
   Gangopadhyay, Sugata Gangopadhyay, "Quantum Relative-alpha-Entropies: A Structural and
   Geometric Perspective", arXiv:2604.06908 (v1), https://arxiv.org/abs/2604.06908. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06908.Defs
public import Papers.arxiv_2604_06908.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Nonlinear Generalized Convexity of Quantum Divergences

This module formalizes Section III.C ("A Nonlinear Convexity Framework for Quantum Divergences")
of `arXiv:2604.06908v1` (`Quantum_relative_alpha_enropy.tex`,
lines 831–997), verified under standard Lean axioms. Generalized convexity for Petz–Rényi and
sandwiched Rényi divergences (lines 1001–1048) is formalized in
`Papers.arxiv_2604_06908.RenyiGeneralizedConvexity`.

## Main declarations

- Standard convexity failures and fixed-`σ` maximally mixed convexity:
  `Papers.arxiv_2604_06908.exists_not_convex_firstArg_gt_one`,
  `exists_not_convex_firstArg_lt_one`, `convexOn_quantumRelAlphaEntropyReal_maximallyMixed`,
  `exists_not_convex_secondArg`, `exists_not_convex_secondArg_lt_one`, `exists_not_jointlyConvex`,
  `exists_not_jointlyConvex_lt_one`.
- Generalized convex combination endpoints, diagonal/finite examples, and sharp Remark 5.2:
  `genConvexComb_zero`, `genConvexComb_one`, `isGeneralizedConvex_posDef_diagonal`,
  `isGeneralizedConvex_pure_maximallyMixed_pair`,
  `IsDensityMatrix.isDensityMatrix_genConvexComb_iff_commute`,
  `exists_genConvexComb_isDensityMatrix_not_commute`,
  `exists_commute_not_isDensityMatrix_genConvexComb`.
- Structure of generalized convex sets: `IsGeneralizedConvex.re_trace_rpow_mul_rpow_pos`,
  `pairwise_commute`, `ne_setOf_isDensityMatrix`, `exists_joint_unitary_diagonal`,
  `exists_joint_isSpectralDecomp_four`, `posSemidef_rpow_mul_rpow`.
- Generalized joint convexity for `S_α` and support-failure counterexample:
  `IsGeneralizedConvex.ker_genConvexComb_le_genConvexComb`, `genConvexNormFactor_pos`,
  `genConvexNormFactor_le_one`, `log_genConvexNormFactor_nonpos`,
  `quantumRelAlphaEntropyReal_genConvexComb_le`, `le_quantumRelAlphaEntropyReal_genConvexComb`,
  `quantumRelAlphaEntropy_genConvexComb_le`, `le_quantumRelAlphaEntropy_genConvexComb`,
  `exists_le_quantumRelAlphaEntropy_genConvexComb_counterexample`.

## Source correspondence

`Quantum_relative_alpha_enropy.tex` (Section III.C,
lines 831–997):
- Standard convexity discussion (lines 857–864): `exists_not_convex_*`,
  `convexOn_quantumRelAlphaEntropyReal_maximallyMixed`, `exists_not_jointlyConvex*`.
- Remark 5 (lines 882–897): `isGeneralizedConvex_posDef_diagonal`,
  `isGeneralizedConvex_pure_maximallyMixed_pair`,
  `IsDensityMatrix.isDensityMatrix_genConvexComb_iff_commute`, and counterexamples.
- Lemma 8 (lines 899–902): `IsGeneralizedConvex.pairwise_commute`, `ne_setOf_isDensityMatrix`,
  `exists_joint_unitary_diagonal`.
- Lemma 9 (`\label{Convexity}`, lines 906–918) and Remark 6 (lines 984–997):
  `genConvexNormFactor_*`, `log_genConvexNormFactor_nonpos`,
  `quantumRelAlphaEntropy*_genConvexComb*`, and
  `exists_le_quantumRelAlphaEntropy_genConvexComb_counterexample`.

## Formalization Notes

1. Fixed-`σ` convexity claim for `α ∈ (0, 1)` (lines 861–862): the paper claims `S_α(· ‖ σ)` is
   convex in `ρ` for fixed `σ` and `α ∈ (0, 1)`. While true for maximally mixed `σ`
   (`convexOn_quantumRelAlphaEntropyReal_maximallyMixed`), it fails for general fixed `σ`, as
   witnessed by `exists_not_convex_firstArg_lt_one` at `α = 2⁻¹`.
2. Unguarded Remark 5.2 (lines 890–891): the paper claims `M_{ρ,σ}^t` is a density operator iff
   `ρ` and `σ` commute, omitting `t ∈ (0, 1)` and `Tr(ρ^t σ^{1 - t}) ≠ 0`. Counterexamples are
   `exists_genConvexComb_isDensityMatrix_not_commute` (at `t = 1` with `σ` positive definite) and
   `exists_commute_not_isDensityMatrix_genConvexComb` (at `t = 2⁻¹` for orthogonal pure states).
   The sharp characterization is `IsDensityMatrix.isDensityMatrix_genConvexComb_iff_commute`.
3. Reversed Lemma 9 (`\label{Convexity}`, line 917) for `α > 1`: under the `+∞` support convention,
   when `supp ρ ⊈ supp τ` (`¬ker τ ≤ ker ρ`) and `t ∈ (0, 1)`, the left-hand side can be `⊤`
   while the combined right-hand side `S_α(M_{ρ,σ}^t ‖ M_{τ,ω}^t)` is finite (`0`), falsifying
   the reversed inequality unless `ker τ ≤ ker ρ` and `ker ω ≤ ker σ` hold
   (`exists_le_quantumRelAlphaEntropy_genConvexComb_counterexample`).
-/

public section

namespace Papers.arxiv_2604_06908

open Matrix Filter Topology
open scoped InnerProductSpace MatrixOrder ComplexOrder Function

/-! ### Diagonal `Fin 2` Helpers and Failure of Standard Convexity -/

section StandardConvexity

private noncomputable def diag2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun i ↦ ((![a, b] i : ℝ) : ℂ)

private lemma diag2_posDef {a b : ℝ} (ha : 0 < a := by norm_num) (hb : 0 < b := by norm_num) :
    (diag2 a b).PosDef := by
  refine posDef_diagonal_iff.mpr fun i ↦ ?_
  fin_cases i <;> simp [RCLike.pos_iff, ha, hb]

private lemma diag2_isDensityMatrix {a b : ℝ} (ha : 0 ≤ a := by norm_num)
    (hb : 0 ≤ b := by norm_num) (hab : a + b = 1 := by norm_num) :
    (diag2 a b).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [RCLike.nonneg_iff, ha, hb], ?_⟩
  simp only [diag2, trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact_mod_cast hab

private lemma diag2_commute (a₁ b₁ a₂ b₂ : ℝ) : Commute (diag2 a₁ b₁) (diag2 a₂ b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, mul_comm]

private lemma diag2_mid (a₁ b₁ a₂ b₂ : ℝ) :
    (2⁻¹ : ℝ) • diag2 a₁ b₁ + (2⁻¹ : ℝ) • diag2 a₂ b₂ =
      diag2 ((a₁ + a₂) / 2) ((b₁ + b₂) / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Complex.real_smul] <;> ring

private lemma diag2_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℝ) :
    diag2 a b ^ r = diag2 (a ^ r) (b ^ r) := by
  have hd : ∀ i : Fin 2, 0 ≤ ![a, b] i := fun i ↦ by fin_cases i <;> assumption
  rw [show diag2 a b = diagonal fun i ↦ (RCLike.ofReal (![a, b] i) : ℂ) from rfl,
    rpow_diagonal_ofReal (𝕜 := ℂ) hd r]
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]

private lemma diag2_mul (u₀ u₁ v₀ v₁ : ℝ) :
    diag2 u₀ u₁ * diag2 v₀ v₁ = diag2 (u₀ * v₀) (u₁ * v₁) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]

private lemma diag2_quantumRelAlphaEntropyReal (α : ℝ) {p₀ p₁ q₀ q₁ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) :
    quantumRelAlphaEntropyReal α (diag2 p₀ p₁) (diag2 q₀ q₁) =
      α / (1 - α) * Real.log (p₀ * q₀ ^ (α - 1) + p₁ * q₁ ^ (α - 1)) -
        1 / (1 - α) * Real.log (p₀ ^ α + p₁ ^ α) + Real.log (q₀ ^ α + q₁ ^ α) := by
  have htr : ∀ u₀ u₁ : ℝ, RCLike.re (diag2 u₀ u₁).trace = u₀ + u₁ := fun u₀ u₁ ↦ by
    simp [diag2, Matrix.trace, Fin.sum_univ_two]
  rw [quantumRelAlphaEntropyReal_def, diag2_rpow hp₀ hp₁ α, diag2_rpow hq₀ hq₁ α,
    diag2_rpow hq₀ hq₁ (α - 1), diag2_mul, htr, htr, htr]

private lemma diag2_S_half {p₀ p₁ q₀ q₁ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) :
    quantumRelAlphaEntropyReal (2⁻¹) (diag2 p₀ p₁) (diag2 q₀ q₁) =
      Real.log (p₀ * (Real.sqrt q₀)⁻¹ + p₁ * (Real.sqrt q₁)⁻¹) -
        2 * Real.log (Real.sqrt p₀ + Real.sqrt p₁) + Real.log (Real.sqrt q₀ + Real.sqrt q₁) := by
  rw [diag2_quantumRelAlphaEntropyReal (2⁻¹) hp₀ hp₁ hq₀ hq₁]
  have hr : ∀ {x : ℝ}, 0 ≤ x → x ^ (2⁻¹ - 1 : ℝ) = (Real.sqrt x)⁻¹ := fun {x} hx ↦ by
    rw [show (2⁻¹ - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx, ← Real.sqrt_eq_rpow]
  have hp : ∀ {x : ℝ}, x ^ (2⁻¹ : ℝ) = Real.sqrt x := fun {x} ↦ by
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [hr hq₀, hr hq₁, hp, hp, hp, hp]; norm_num

/-- Failure of convexity of `quantumRelAlphaEntropyReal` in its first argument for `α > 1`
(specifically at `α = 3`), even for commuting density matrices with positive definite `σ`. -/
theorem exists_not_convex_firstArg_gt_one :
    ∃ ρ₁ ρ₂ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧
      Commute ρ₁ σ ∧ Commute ρ₂ σ ∧ Commute ρ₁ ρ₂ ∧
      quantumRelAlphaEntropyReal 3 ((2⁻¹ : ℝ) • ρ₁ + (2⁻¹ : ℝ) • ρ₂) σ >
        (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal 3 ρ₁ σ +
          (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal 3 ρ₂ σ := by
  refine ⟨diag2 (4 / 5) (1 / 5), diag2 1 0, diag2 (1 / 2) (1 / 2), diag2_isDensityMatrix,
    diag2_isDensityMatrix, diag2_isDensityMatrix, diag2_posDef,
    diag2_commute _ _ _ _, diag2_commute _ _ _ _, diag2_commute _ _ _ _, ?_⟩
  rw [diag2_mid, show ((4 / 5 + 1) / 2 : ℝ) = 9 / 10 by norm_num,
    show ((1 / 5 + 0) / 2 : ℝ) = 1 / 10 by norm_num]
  simp (discharger := norm_num) only [diag2_quantumRelAlphaEntropyReal]
  have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 52 / 100)
    (by norm_num : (52 / 100 : ℝ) < (73 / 100 : ℝ) ^ (2 : ℕ))
  rw [Real.log_pow] at hlt; norm_num at hlt ⊢; linarith

/-- Erratum counterexample to the paper's claim that `S_α(· ‖ σ)` is convex in `ρ` for fixed `σ`
when `α ∈ (0, 1)`: at `α = 2⁻¹`, convexity fails even for commuting positive definite density
matrices. -/
theorem exists_not_convex_firstArg_lt_one :
    ∃ ρ₁ ρ₂ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧
      Commute ρ₁ σ ∧ Commute ρ₂ σ ∧ Commute ρ₁ ρ₂ ∧
      quantumRelAlphaEntropyReal (2⁻¹) ((2⁻¹ : ℝ) • ρ₁ + (2⁻¹ : ℝ) • ρ₂) σ >
        (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal (2⁻¹) ρ₁ σ +
          (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal (2⁻¹) ρ₂ σ := by
  let σ := diag2 (1 / 100) (99 / 100); let ρ₁ := diag2 (16 / 25) (9 / 25)
  refine ⟨ρ₁, σ, σ, diag2_isDensityMatrix, diag2_isDensityMatrix, diag2_isDensityMatrix,
    diag2_posDef, diag2_commute _ _ _ _, diag2_commute _ _ _ _, diag2_commute _ _ _ _, ?_⟩
  rw [show (2⁻¹ : ℝ) • ρ₁ + (2⁻¹ : ℝ) • σ = diag2 (13 / 40) (27 / 40) by
      rw [diag2_mid]; congr 1 <;> norm_num]
  simp (discharger := norm_num) only [diag2_S_half, ρ₁, σ]
  set s : ℝ := Real.sqrt 99
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_lo : (9 : ℝ) < s := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : s < 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq_eq : ∀ (a b : ℝ), 0 ≤ b → a = b ^ 2 → Real.sqrt a = b := fun a b hb h ↦ by
    rw [h, Real.sqrt_sq hb]
  rw [hsq_eq (1 / 100) (1 / 10) (by norm_num) (by norm_num),
    show Real.sqrt (99 / 100) = s / 10 by
      rw [Real.sqrt_div (by norm_num), hsq_eq 100 10 (by norm_num) (by norm_num)],
    hsq_eq (16 / 25) (4 / 5) (by norm_num) (by norm_num),
    hsq_eq (9 / 25) (3 / 5) (by norm_num) (by norm_num),
    show (1 / 100 : ℝ) * (1 / 10)⁻¹ + 99 / 100 * (s / 10)⁻¹ = 1 / 10 + s / 10 by
      field_simp [hs_pos.ne']; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 99 by norm_num)]]
  set Tm : ℝ := 13 / 40 * (1 / 10)⁻¹ + 27 / 40 * (s / 10)⁻¹
  set T1 : ℝ := 16 / 25 * (1 / 10)⁻¹ + 9 / 25 * (s / 10)⁻¹
  set Q : ℝ := 1 / 10 + s / 10; set Nm : ℝ := Real.sqrt (13 / 40) + Real.sqrt (27 / 40)
  have hTm_pos : 0 < Tm := by positivity
  have hT1_pos : 0 < T1 := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hNm_pos : 0 < Nm := by positivity
  have hNm4_lt : Nm ^ 4 < (39 / 20 : ℝ) ^ 2 := by
    have hsq : Nm ^ 2 = 1 + 2 * Real.sqrt (351 / 1600) := by
      rw [show Nm ^ 2 = (Real.sqrt (13 / 40) + Real.sqrt (27 / 40)) ^ 2 from rfl, add_sq,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_assoc,
        ← Real.sqrt_mul (by norm_num)]; norm_num; ring
    have hlt2 : Nm ^ 2 < 39 / 20 := by
      linarith [hsq, (Real.sqrt_lt' (by norm_num)).mpr
        (show (351 / 1600 : ℝ) < (19 / 40) ^ 2 by norm_num)]
    nlinarith [sq_nonneg Nm]
  have hs10 : (s / 10)⁻¹ = 10 / s := by field_simp
  have hTm_gt : 157 / 40 < Tm := by
    have : 1 < 10 / s := (one_lt_div hs_pos).mpr hs_hi
    dsimp only [Tm]; rw [hs10]; norm_num; linarith
  have hT1_lt : T1 < 34 / 5 := by
    have : 10 / s < 10 / 9 := (div_lt_div_iff₀ hs_pos (by norm_num)).mpr (by linarith)
    dsimp only [T1]; rw [hs10]; norm_num; linarith
  have hkey : T1 * Nm ^ 4 < Tm ^ 2 * Q * (4 / 5 + 3 / 5) ^ 2 := by
    have h1 := mul_lt_mul'' hT1_lt hNm4_lt hT1_pos.le (pow_nonneg hNm_pos.le 4)
    have hsq : (157 / 40 : ℝ) ^ 2 < Tm ^ 2 := pow_lt_pow_left₀ hTm_gt (by norm_num) two_ne_zero
    have hQ_gt : 1 < Q := by dsimp only [Q]; linarith
    nlinarith
  have hlog := Real.log_lt_log (by positivity) hkey
  rw [Real.log_mul hT1_pos.ne' (pow_pos hNm_pos 4).ne', Real.log_pow,
    Real.log_mul (mul_pos (pow_pos hTm_pos 2) hQ_pos).ne' (by norm_num),
    Real.log_mul (pow_pos hTm_pos 2).ne' hQ_pos.ne', Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog ⊢; linarith

/-- When `σ` is the maximally mixed state `(Fintype.card n : ℝ)⁻¹ • 1` and `α ∈ (0, 1)`,
`ρ ↦ quantumRelAlphaEntropyReal α ρ σ` is convex on the set of density matrices. -/
theorem convexOn_quantumRelAlphaEntropyReal_maximallyMixed
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvexOn ℝ {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix}
      (fun ρ ↦ quantumRelAlphaEntropyReal α ρ ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜))) := by
  set d : ℝ := (Fintype.card n : ℝ); set σ : Matrix n n 𝕜 := d⁻¹ • (1 : Matrix n n 𝕜)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hc_eq : ∀ ρ : Matrix n n 𝕜, ρ.IsDensityMatrix →
      quantumRelAlphaEntropyReal α ρ σ =
        (α / (1 - α) * Real.log (d⁻¹ ^ (α - 1)) + Real.log (RCLike.re (σ ^ α).trace)) -
          (1 - α)⁻¹ * Real.log (RCLike.re (ρ ^ α).trace) := fun ρ hρ ↦ by
    have hσ_rpow : σ ^ (α - 1) = d⁻¹ ^ (α - 1) • (1 : Matrix n n 𝕜) := by
      rw [show σ = d⁻¹ • (1 : Matrix n n 𝕜) from rfl,
        PosSemidef.smul_rpow PosSemidef.one (inv_nonneg.mpr hd.le) (α - 1), CFC.one_rpow]
    rw [quantumRelAlphaEntropyReal_def, hσ_rpow, mul_smul_comm, mul_one, trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, hρ.re_trace, mul_one, one_div]; ring
  have hlog_conc : ConcaveOn ℝ {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix}
      (fun ρ ↦ Real.log (RCLike.re (ρ ^ α).trace)) := by
    have htr_conc := PosSemidef.re_trace_cfc_concaveOn (𝕜 := 𝕜) (n := n)
      (Real.concaveOn_rpow hα.1.le hα.2.le)
    refine ⟨convex_setOf_isDensityMatrix, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
    have hρm := convex_setOf_isDensityMatrix hρ₁ hρ₂ ha hb hab
    have hne : ∀ {ρ : Matrix n n 𝕜}, ρ.IsDensityMatrix → ρ ≠ 0 :=
      fun hρ h0 ↦ by have ht := hρ.trace; simp [h0] at ht
    have ht₁ := re_trace_rpow_pos_of_posSemidef_ne_zero hρ₁.posSemidef (hne hρ₁) α
    have ht₂ := re_trace_rpow_pos_of_posSemidef_ne_zero hρ₂.posSemidef (hne hρ₂) α
    have hle_tr : a * RCLike.re (ρ₁ ^ α).trace + b * RCLike.re (ρ₂ ^ α).trace ≤
        RCLike.re ((a • ρ₁ + b • ρ₂) ^ α).trace := by
      have h := htr_conc.2 hρ₁.posSemidef hρ₂.posSemidef ha hb hab; dsimp only at h
      rwa [← CFC.rpow_eq_cfc_real hρ₁.posSemidef.nonneg,
        ← CFC.rpow_eq_cfc_real hρ₂.posSemidef.nonneg,
        ← CFC.rpow_eq_cfc_real hρm.posSemidef.nonneg] at h
    exact (strictConcaveOn_log_Ioi.concaveOn.2 ht₁ ht₂ ha hb hab).trans
      (Real.strictMonoOn_log.monotoneOn (convex_Ioi (0 : ℝ) ht₁ ht₂ ha hb hab)
        (re_trace_rpow_pos_of_posSemidef_ne_zero hρm.posSemidef (hne hρm) α) hle_tr)
  have hneg_conv := (hlog_conc.smul (inv_pos.mpr (sub_pos.mpr hα.2)).le).neg
  refine ⟨convex_setOf_isDensityMatrix, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  have h2 := hneg_conv.2 hρ₁ hρ₂ ha hb hab
  simp only [Pi.neg_apply, smul_eq_mul] at h2 ⊢
  rw [hc_eq _ (convex_setOf_isDensityMatrix hρ₁ hρ₂ ha hb hab), hc_eq _ hρ₁, hc_eq _ hρ₂]
  set C := α / (1 - α) * Real.log (d⁻¹ ^ (α - 1)) + Real.log (RCLike.re (σ ^ α).trace)
  have hC : a * C + b * C = C := by rw [← add_mul, hab, one_mul]
  linarith

/-- Failure of convexity of `quantumRelAlphaEntropyReal` in its second argument for `α > 1`
(specifically at `α = 3`). -/
theorem exists_not_convex_secondArg :
    ∃ ρ σ₁ σ₂ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ₁.IsDensityMatrix ∧ σ₂.IsDensityMatrix ∧
      σ₁.PosDef ∧ σ₂.PosDef ∧ Commute ρ σ₁ ∧ Commute ρ σ₂ ∧ Commute σ₁ σ₂ ∧
      quantumRelAlphaEntropyReal 3 ρ ((2⁻¹ : ℝ) • σ₁ + (2⁻¹ : ℝ) • σ₂) >
        (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal 3 ρ σ₁ +
          (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal 3 ρ σ₂ := by
  refine ⟨diag2 (1 / 5) (4 / 5), diag2 (1 / 2) (1 / 2), diag2 (9 / 10) (1 / 10),
    diag2_isDensityMatrix, diag2_isDensityMatrix, diag2_isDensityMatrix,
    diag2_posDef, diag2_posDef,
    diag2_commute _ _ _ _, diag2_commute _ _ _ _, diag2_commute _ _ _ _, ?_⟩
  rw [diag2_mid, show ((1 / 2 + 9 / 10) / 2 : ℝ) = 7 / 10 by norm_num,
    show ((1 / 2 + 1 / 10) / 2 : ℝ) = 3 / 10 by norm_num]
  simp (discharger := norm_num) only [diag2_quantumRelAlphaEntropyReal]
  have hcmp := Real.log_lt_log
    (by norm_num : (0 : ℝ) < (17 / 100) ^ (3 : ℕ) * (73 / 100) ^ (2 : ℕ))
    (by norm_num : ((17 / 100 : ℝ) ^ (3 : ℕ)) * ((73 / 100 : ℝ) ^ (2 : ℕ)) <
      ((37 / 100 : ℝ) ^ (4 : ℕ)) * (1 / 4 : ℝ))
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow] at hcmp
  norm_num at hcmp ⊢; linarith

/-- Failure of convexity of `quantumRelAlphaEntropyReal` in its second argument for `α ∈ (0, 1)`
(specifically at `α = 2⁻¹`). -/
theorem exists_not_convex_secondArg_lt_one :
    ∃ ρ σ₁ σ₂ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ₁.IsDensityMatrix ∧ σ₂.IsDensityMatrix ∧
      σ₁.PosDef ∧ σ₂.PosDef ∧ Commute ρ σ₁ ∧ Commute ρ σ₂ ∧ Commute σ₁ σ₂ ∧
      quantumRelAlphaEntropyReal (2⁻¹) ρ ((2⁻¹ : ℝ) • σ₁ + (2⁻¹ : ℝ) • σ₂) >
        (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal (2⁻¹) ρ σ₁ +
          (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal (2⁻¹) ρ σ₂ := by
  refine ⟨diag2 0 1, diag2 (1 / 10) (9 / 10), diag2 (1 / 2) (1 / 2),
    diag2_isDensityMatrix, diag2_isDensityMatrix, diag2_isDensityMatrix,
    diag2_posDef, diag2_posDef,
    diag2_commute _ _ _ _, diag2_commute _ _ _ _, diag2_commute _ _ _ _, ?_⟩
  rw [diag2_mid, show ((1 / 10 + 1 / 2) / 2 : ℝ) = 3 / 10 by norm_num,
    show ((9 / 10 + 1 / 2) / 2 : ℝ) = 7 / 10 by norm_num]
  have hform : ∀ {q₀ q₁ : ℝ}, 0 ≤ q₀ → 0 < q₁ →
      quantumRelAlphaEntropyReal (2⁻¹) (diag2 0 1) (diag2 q₀ q₁) =
        Real.log (1 + Real.sqrt (q₀ / q₁)) := fun {q₀ q₁} hq₀ hq₁ ↦ by
    rw [diag2_S_half le_rfl zero_le_one hq₀ hq₁.le, Real.sqrt_zero, Real.sqrt_one]
    have hsq : 0 < Real.sqrt q₁ := Real.sqrt_pos.mpr hq₁
    have hsq_nn : 0 < Real.sqrt q₀ + Real.sqrt q₁ :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg q₀) hsq
    have h1 : (Real.sqrt q₁)⁻¹ * (Real.sqrt q₀ + Real.sqrt q₁) = 1 + Real.sqrt (q₀ / q₁) := by
      rw [Real.sqrt_div hq₀]; field_simp [hsq.ne']; ring
    rw [zero_mul, zero_add, zero_add, one_mul, Real.log_one, mul_zero, sub_zero,
      ← Real.log_mul (inv_pos.mpr hsq).ne' hsq_nn.ne', h1]
  rw [hform (by norm_num) (by norm_num), hform (by norm_num) (by norm_num),
    hform (by norm_num) (by norm_num),
    show Real.sqrt ((1 / 10 : ℝ) / (9 / 10)) = 1 / 3 by
      rw [show (1 / 10 : ℝ) / (9 / 10) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.sqrt_one]
  have hsqrt_gt : (16 : ℝ) / 25 < Real.sqrt ((3 / 10) / (7 / 10)) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlog := Real.log_lt_log (by norm_num)
    (show (8 : ℝ) / 3 < (1 + Real.sqrt ((3 / 10) / (7 / 10))) ^ (2 : ℕ) by nlinarith)
  have h83 : Real.log (8 / 3 : ℝ) = Real.log (1 + 1 / 3) + Real.log (1 + 1) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [Real.log_pow] at hlog; norm_num at hlog ⊢; linarith

/-- Failure of joint convexity of `quantumRelAlphaEntropyReal` for `α > 1` (at `α = 2`). -/
theorem exists_not_jointlyConvex :
    ∃ ρ₁ σ₁ ρ₂ σ₂ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ₁.IsDensityMatrix ∧ σ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧ σ₂.IsDensityMatrix ∧
      σ₁.PosDef ∧ σ₂.PosDef ∧
      Commute ρ₁ σ₁ ∧ Commute ρ₂ σ₂ ∧ Commute ρ₁ ρ₂ ∧ Commute σ₁ σ₂ ∧
      quantumRelAlphaEntropyReal 2
          ((2⁻¹ : ℝ) • ρ₁ + (2⁻¹ : ℝ) • ρ₂) ((2⁻¹ : ℝ) • σ₁ + (2⁻¹ : ℝ) • σ₂) >
        (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal 2 ρ₁ σ₁ +
          (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal 2 ρ₂ σ₂ := by
  refine ⟨diag2 (1 / 10) (9 / 10), diag2 (1 / 2) (1 / 2), diag2 (1 / 2) (1 / 2),
    diag2 (9 / 10) (1 / 10), diag2_isDensityMatrix, diag2_isDensityMatrix,
    diag2_isDensityMatrix, diag2_isDensityMatrix, diag2_posDef, diag2_posDef,
    diag2_commute _ _ _ _, diag2_commute _ _ _ _,
    diag2_commute _ _ _ _, diag2_commute _ _ _ _, ?_⟩
  rw [diag2_mid, diag2_mid,
    show ((1 / 10 + 1 / 2) / 2 : ℝ) = 3 / 10 by norm_num,
    show ((9 / 10 + 1 / 2) / 2 : ℝ) = 7 / 10 by norm_num,
    show ((1 / 2 + 9 / 10) / 2 : ℝ) = 7 / 10 by norm_num,
    show ((1 / 2 + 1 / 10) / 2 : ℝ) = 3 / 10 by norm_num]
  simp (discharger := norm_num) only [diag2_quantumRelAlphaEntropyReal]
  have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < (41 / 50) ^ (2 : ℕ) * (21 / 50) ^ (4 : ℕ))
    (by norm_num : ((41 / 50 : ℝ) ^ (2 : ℕ)) * ((21 / 50 : ℝ) ^ (4 : ℕ)) <
      ((29 / 50 : ℝ) ^ (4 : ℕ)) * ((1 / 2 : ℝ) ^ (2 : ℕ)))
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlt
  norm_num at hlt ⊢; linarith

/-- Failure of joint convexity of `quantumRelAlphaEntropyReal` for `α ∈ (0, 1)` (at `α = 2⁻¹`). -/
theorem exists_not_jointlyConvex_lt_one :
    ∃ ρ₁ σ₁ ρ₂ σ₂ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ₁.IsDensityMatrix ∧ σ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧ σ₂.IsDensityMatrix ∧
      σ₁.PosDef ∧ σ₂.PosDef ∧
      Commute ρ₁ σ₁ ∧ Commute ρ₂ σ₂ ∧ Commute ρ₁ ρ₂ ∧ Commute σ₁ σ₂ ∧
      quantumRelAlphaEntropyReal (2⁻¹)
          ((2⁻¹ : ℝ) • ρ₁ + (2⁻¹ : ℝ) • ρ₂) ((2⁻¹ : ℝ) • σ₁ + (2⁻¹ : ℝ) • σ₂) >
        (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal (2⁻¹) ρ₁ σ₁ +
          (2⁻¹ : ℝ) * quantumRelAlphaEntropyReal (2⁻¹) ρ₂ σ₂ := by
  obtain ⟨ρ₁, ρ₂, σ, hρ₁, hρ₂, hσ, hσpd, h1, h2, h12, hgt⟩ := exists_not_convex_firstArg_lt_one
  refine ⟨ρ₁, σ, ρ₂, σ, hρ₁, hσ, hρ₂, hσ, hσpd, hσpd, h1, h2, h12, Commute.refl σ, ?_⟩
  simpa [← add_smul, show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, one_smul] using hgt

end StandardConvexity

/-! ### Generalized Convexity Structure, Joint Diagonalization, and Sharp Remark -/

section GeneralizedConvexStructure

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- At `t = 0`, `genConvexComb 0 ρ σ` equals `σ` for positive semidefinite `ρ` and any density
matrix `σ`. -/
theorem genConvexComb_zero {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.IsDensityMatrix) :
    genConvexComb (0 : ℝ) ρ σ = σ := by
  rw [genConvexComb_def, CFC.rpow_zero ρ hρ.nonneg, sub_zero,
    CFC.rpow_one σ hσ.posSemidef.nonneg, one_mul, hσ.re_trace, inv_one, one_smul]

/-- At `t = 1`, `genConvexComb 1 ρ σ` equals `ρ` for any density matrix `ρ` and positive
semidefinite `σ`. -/
theorem genConvexComb_one {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.PosSemidef) :
    genConvexComb (1 : ℝ) ρ σ = ρ := by
  rw [genConvexComb_def, CFC.rpow_one ρ hρ.posSemidef.nonneg, sub_self,
    CFC.rpow_zero σ hσ.nonneg, mul_one, hρ.re_trace, inv_one, one_smul]

private lemma inner_basis_eq_ite {b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)} (i j : n) :
    ⟪b i, b j⟫_𝕜 = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp
  · simp [h, b.orthonormal.2 h]

private lemma commute_rpow_of_commute {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hcomm : Commute A B) (r s : ℝ) :
    Commute (A ^ r) (B ^ s) := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg, CFC.rpow_eq_cfc_real hB.nonneg]
  have h1 := hA.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian hcomm.eq (fun t : ℝ ↦ t ^ r)
  exact (hB.isHermitian.cfc_mul_eq_mul_cfc hB.isHermitian h1.symm (fun t : ℝ ↦ t ^ s)).symm

private lemma exists_joint_isSpectralDecomp_of_pairwise_commute {ι : Type*}
    (A : ι → Matrix n n 𝕜) (hA : ∀ a, (A a).PosSemidef)
    (hcomm : Pairwise (Commute on A)) :
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (lam : ι → n → ℝ),
      ∀ a, IsSpectralDecomp (A a) (lam a) b := by
  classical
  let T : ι → EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n := fun a ↦ (A a).toEuclideanLin
  have hT : ∀ a, (T a).IsSymmetric := fun a ↦
    isSymmetric_toEuclideanLin_iff.mpr (hA a).isHermitian
  have hC : Pairwise (Commute on T) := fun a b hab ↦ LinearMap.ext fun v ↦ by
    have hmul : ∀ X Y : Matrix n n 𝕜,
        (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) := fun X Y ↦ by
      apply WithLp.ofLp_injective 2; simp [toLpLin_apply, mulVec_mulVec]
    change (A a).toEuclideanLin ((A b).toEuclideanLin v) =
      (A b).toEuclideanLin ((A a).toEuclideanLin v)
    rw [← hmul, ← hmul, (hcomm hab).eq]
  let V : (ι → 𝕜) → Submodule 𝕜 (EuclideanSpace 𝕜 n) := fun χ ↦
    ⨅ a, Module.End.eigenspace (T a) (χ a)
  have hInt := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT hC
  have hOrth := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  let J := {χ : ι → 𝕜 // V χ ≠ ⊥}
  let _ : Fintype J := hInt.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ : DirectSum.IsInternal fun χ : J ↦ V χ.1 := DirectSum.isInternal_ne_bot_iff.mpr hInt
  have hOJ := hOrth.comp (Subtype.val_injective (p := fun χ : ι → 𝕜 ↦ V χ ≠ ⊥))
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let b₀ := hVJ.subordinateOrthonormalBasis hn hOJ
  let b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n) := b₀.reindex e.symm
  let idx : n → ι → 𝕜 := fun i ↦ (hVJ.subordinateOrthonormalBasisIndex hn (e i) hOJ).1
  have hmem : ∀ a i, (A a).toEuclideanLin (b i) = (idx i a) • b i := fun a i ↦ by
    have hsub := hVJ.subordinateOrthonormalBasis_subordinate hn (e i) hOJ
    rw [show b i = b₀ (e i) by simp [b]]
    exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hsub a)
  have hreal_nn : ∀ (a : ι) (i : n),
      ((RCLike.re (idx i a) : ℝ) : 𝕜) = idx i a ∧ 0 ≤ RCLike.re (idx i a) := fun a i ↦ by
    have hinn : ⟪b i, (A a).toEuclideanLin (b i)⟫_𝕜 = idx i a := by
      rw [hmem a i, inner_smul_right, b.inner_eq_one i, mul_one]
    have hnonneg_k : (0 : 𝕜) ≤ idx i a := by
      rw [← hinn, EuclideanSpace.inner_eq_star_dotProduct]
      have hd := (posSemidef_iff_dotProduct_mulVec.mp (hA a)).2 (b i).ofLp
      rw [dotProduct_comm] at hd; simpa [toLpLin_apply] using hd
    obtain ⟨hre, him⟩ := RCLike.nonneg_iff.mp hnonneg_k
    exact ⟨RCLike.ext (by simp) (by simp [him]), hre⟩
  refine ⟨b, fun a i ↦ RCLike.re (idx i a), fun a ↦ ⟨fun i ↦ (hreal_nn a i).2, fun i ↦ ?_⟩⟩
  rw [(hreal_nn a i).1]; exact hmem a i

private lemma exists_joint_isSpectralDecomp_two {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcomm : Commute ρ σ) :
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (p q : n → ℝ),
      IsSpectralDecomp ρ p b ∧ IsSpectralDecomp σ q b := by
  obtain ⟨b, lam, hspec⟩ := exists_joint_isSpectralDecomp_of_pairwise_commute ![ρ, σ]
    (fun a ↦ by fin_cases a <;> assumption) (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | exact hcomm | exact hcomm.symm)
  exact ⟨b, lam 0, lam 1, hspec 0, hspec 1⟩

/-- For commuting operators sharing an orthonormal spectral decomposition, `ρ ^ r * σ ^ s`
admits the spectral decomposition with eigenvalues `fun i ↦ p i ^ r * q i ^ s`. -/
theorem IsSpectralDecomp.rpow_mul_rpow {ρ σ : Matrix n n 𝕜}
    {p q : n → ℝ} {b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hp : IsSpectralDecomp ρ p b) (hq : IsSpectralDecomp σ q b) (r s : ℝ) :
    IsSpectralDecomp (ρ ^ r * σ ^ s) (fun i ↦ p i ^ r * q i ^ s) b := by
  refine ⟨fun i ↦
    mul_nonneg (Real.rpow_nonneg (hp.nonneg i) r) (Real.rpow_nonneg (hq.nonneg i) s), fun i ↦ ?_⟩
  have hmul : (ρ ^ r * σ ^ s).toEuclideanLin (b i) =
      (ρ ^ r).toEuclideanLin ((σ ^ s).toEuclideanLin (b i)) := by
    apply WithLp.ofLp_injective 2; simp [toLpLin_apply, mulVec_mulVec]
  rw [hmul, hq.toEuclideanLin_rpow_apply s i, map_smul, hp.toEuclideanLin_rpow_apply r i,
    smul_smul, ← RCLike.ofReal_mul]
  congr 1; ring

private lemma isSpectralDecomp_smul {A : Matrix n n 𝕜} {p : n → ℝ}
    {b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)} (hA : IsSpectralDecomp A p b)
    {c : ℝ} (hc : 0 ≤ c) :
    IsSpectralDecomp (c • A) (fun i ↦ c * p i) b := by
  refine ⟨fun i ↦ mul_nonneg hc (hA.nonneg i), fun i ↦ ?_⟩
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, LinearMap.smul_apply,
    hA.toEuclideanLin_apply i, smul_smul, ← RCLike.ofReal_mul]

/-- The set of positive definite diagonal density matrices is generalized convex. -/
theorem isGeneralizedConvex_posDef_diagonal :
    IsGeneralizedConvex {A : Matrix n n 𝕜 |
      ∃ d : n → ℝ, (∀ i, 0 < d i) ∧ ∑ i, d i = 1 ∧ A = diagonal fun i ↦ (d i : 𝕜)} := by
  rw [isGeneralizedConvex_iff]
  refine ⟨?_, ?_⟩
  · rintro A ⟨d, hd, hsum, rfl⟩; rw [Set.mem_ofPred_eq, isDensityMatrix_iff]
    refine ⟨PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simp [(hd i).le], by simp⟩, ?_⟩
    simp only [trace_diagonal, ← RCLike.ofReal_sum, hsum, RCLike.ofReal_one]
  · rintro ρ ⟨p, hp, hpsum, rfl⟩ σ ⟨q, hq, _, rfl⟩ t _
    have hne : Nonempty n := by by_contra h; rw [not_nonempty_iff] at h; simp at hpsum
    set c : ℝ := ∑ i, p i ^ t * q i ^ (1 - t)
    have hterm_pos : ∀ i, 0 < p i ^ t * q i ^ (1 - t) := fun i ↦
      mul_pos (Real.rpow_pos_of_pos (hp i) t) (Real.rpow_pos_of_pos (hq i) (1 - t))
    have hc_pos : 0 < c := Finset.sum_pos (fun i _ ↦ hterm_pos i) Finset.univ_nonempty
    have hprod : (diagonal fun i ↦ (p i : 𝕜)) ^ t * (diagonal fun i ↦ (q i : 𝕜)) ^ (1 - t) =
        diagonal fun i ↦ ((p i ^ t * q i ^ (1 - t) : ℝ) : 𝕜) := by
      rw [rpow_diagonal_ofReal (fun i ↦ (hp i).le) t,
        rpow_diagonal_ofReal (fun i ↦ (hq i).le) (1 - t), diagonal_mul_diagonal]
      congr 1; ext i; rw [RCLike.ofReal_mul]
    have htr : RCLike.re ((diagonal fun i ↦ (p i : 𝕜)) ^ t *
        (diagonal fun i ↦ (q i : 𝕜)) ^ (1 - t)).trace = c := by
      rw [hprod, trace_diagonal, map_sum]; simp only [RCLike.ofReal_re, c]
    refine ⟨fun i ↦ (p i ^ t * q i ^ (1 - t)) / c, fun i ↦ div_pos (hterm_pos i) hc_pos,
      by rw [← Finset.sum_div]; exact div_self hc_pos.ne', ?_⟩
    rw [genConvexComb_def, htr, hprod, ← diagonal_smul]
    congr 1; ext i; simp [RCLike.real_smul_eq_coe_mul, div_eq_inv_mul]

/-- Sharp density-matrix characterization for `genConvexComb`: when `ρ` and `σ` are density
matrices, `t ∈ (0, 1)`, and `re Tr(ρ ^ t * σ ^ (1 - t)) ≠ 0`, `genConvexComb t ρ σ` is a
density matrix if and only if `ρ` and `σ` commute. -/
theorem IsDensityMatrix.isDensityMatrix_genConvexComb_iff_commute
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (htr : RCLike.re (ρ ^ t * σ ^ (1 - t)).trace ≠ 0) :
    (genConvexComb t ρ σ).IsDensityMatrix ↔ Commute ρ σ := by
  constructor
  · intro hM
    set c : ℝ := RCLike.re (ρ ^ t * σ ^ (1 - t)).trace
    have h_inv_ne : ((c⁻¹ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (inv_ne_zero htr)
    have hH_mul : (ρ ^ t * σ ^ (1 - t)).IsHermitian := by
      have hconj : ((c⁻¹ : ℝ) • (ρ ^ t * σ ^ (1 - t)))ᴴ = (c⁻¹ : ℝ) • (ρ ^ t * σ ^ (1 - t)) := by
        simpa [genConvexComb_def] using hM.isHermitian.eq
      rw [conjTranspose_smul, star_trivial, RCLike.real_smul_eq_coe_smul (K := 𝕜),
        RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hconj
      exact smul_right_injective (Matrix n n 𝕜) h_inv_ne hconj
    have hcomm_pow : Commute (ρ ^ t) (σ ^ (1 - t)) := by
      have heq := hH_mul.eq.symm
      rw [conjTranspose_mul, (posSemidef_rpow ρ t).isHermitian.eq,
        (posSemidef_rpow σ (1 - t)).isHermitian.eq] at heq
      exact heq
    have hcomm_inv := commute_rpow_of_commute (posSemidef_rpow ρ t)
      (posSemidef_rpow σ (1 - t)) hcomm_pow t⁻¹ (1 - t)⁻¹
    have hrpow_inv : ∀ {A : Matrix n n 𝕜} {r : ℝ}, A.PosSemidef → 0 < r → (A ^ r) ^ r⁻¹ = A :=
      fun {A r} hA hr ↦ by
        rw [CFC.rpow_rpow_of_exponent_nonneg A r r⁻¹ hr.le (inv_nonneg.mpr hr.le) hA.nonneg,
          mul_inv_cancel₀ hr.ne', CFC.rpow_one A hA.nonneg]
    rwa [hrpow_inv hρ.posSemidef ht.1, hrpow_inv hσ.posSemidef (sub_pos.mpr ht.2)] at hcomm_inv
  · intro hcomm
    obtain ⟨b, p, q, hp, hq⟩ :=
      exists_joint_isSpectralDecomp_two hρ.posSemidef hσ.posSemidef hcomm
    have hprod_spec := hp.rpow_mul_rpow hq t (1 - t)
    have hc_nn : 0 ≤ RCLike.re (ρ ^ t * σ ^ (1 - t)).trace := by
      rw [hprod_spec.re_trace_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ hprod_spec.nonneg i
    have hc_pos : 0 < RCLike.re (ρ ^ t * σ ^ (1 - t)).trace := lt_of_le_of_ne hc_nn (Ne.symm htr)
    have hM_spec : IsSpectralDecomp (genConvexComb t ρ σ)
        (fun i ↦ (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace)⁻¹ * (p i ^ t * q i ^ (1 - t))) b := by
      rw [genConvexComb_def]; exact isSpectralDecomp_smul hprod_spec (inv_pos.mpr hc_pos).le
    rw [isDensityMatrix_iff]
    refine ⟨hM_spec.posSemidef, ?_⟩
    rw [hM_spec.trace_eq_sum, ← RCLike.ofReal_sum, ← Finset.mul_sum,
      ← hprod_spec.re_trace_eq_sum, inv_mul_cancel₀ hc_pos.ne', RCLike.ofReal_one]

/-- Counterexample showing that at `t = 1`, `genConvexComb t ρ σ` can be a density matrix (even
with `σ` positive definite) while `ρ` and `σ` do not commute. -/
theorem exists_genConvexComb_isDensityMatrix_not_commute :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧
      (genConvexComb t ρ σ).IsDensityMatrix ∧ ¬Commute ρ σ := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diag2 1 0
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 0]
  let σ : Matrix (Fin 2) (Fin 2) ℂ :=
    (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (4⁻¹ : ℝ) • (A * 1 * Aᴴ)
  have hAA : A * 1 * Aᴴ = !![1, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hσ_eq : σ = (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (4⁻¹ : ℝ) • !![1, 1; 1, 1] :=
    by rw [show σ = (4⁻¹ : ℝ) • 1 + (4⁻¹ : ℝ) • (A * 1 * Aᴴ) from rfl, hAA]
  have hρ := diag2_isDensityMatrix zero_le_one le_rfl (add_zero 1)
  have hσ_pd : σ.PosDef :=
    (PosDef.one.smul (show (0 : ℝ) < 4⁻¹ by norm_num)).add_posSemidef
      ((PosSemidef.one.mul_mul_conjTranspose_same A).smul (by norm_num))
  have hσ : σ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hσ_pd.posSemidef, by
    rw [hσ_eq]; simp [Matrix.trace, Complex.real_smul]; norm_num⟩
  refine ⟨ρ, σ, 1, ⟨zero_le_one, le_rfl⟩, hρ, hσ, hσ_pd, ?_, ?_⟩
  · rw [genConvexComb_one hρ hσ_pd.posSemidef]; exact hρ
  · intro hcomm
    have h01 := congrFun (congrFun hcomm.eq 0) 1
    rw [hσ_eq] at h01
    simp [ρ, diag2, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] at h01

/-- Counterexample showing that for commuting orthogonal pure states at `t = 2⁻¹`,
`genConvexComb t ρ σ = 0`, which is not a density matrix. -/
theorem exists_commute_not_isDensityMatrix_genConvexComb :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ Commute ρ σ ∧
      ¬(genConvexComb t ρ σ).IsDensityMatrix := by
  refine ⟨diag2 1 0, diag2 0 1, 2⁻¹, ⟨by norm_num, by norm_num⟩,
    diag2_isDensityMatrix zero_le_one le_rfl (add_zero 1),
    diag2_isDensityMatrix le_rfl zero_le_one (zero_add 1), diag2_commute _ _ _ _, ?_⟩
  intro hM
  have h0 : genConvexComb (2⁻¹) (diag2 1 0) (diag2 0 1) = 0 := by
    rw [genConvexComb_def, diag2_rpow zero_le_one le_rfl (2⁻¹ : ℝ),
      diag2_rpow le_rfl zero_le_one (1 - 2⁻¹ : ℝ), diag2_mul,
      Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    simp [diag2, Matrix.trace, Fin.sum_univ_two]
  have htr := hM.trace; simp [h0] at htr

end GeneralizedConvexStructure

/-! ### Structure of Generalized Convex Sets -/

section StructureLemma

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For any elements `ρ, σ` of a generalized convex set `𝒜` and `t ∈ [0, 1]`,
`0 < RCLike.re (ρ ^ t * σ ^ (1 - t)).trace`. -/
theorem IsGeneralizedConvex.re_trace_rpow_mul_rpow_pos {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ : Matrix n n 𝕜} (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < RCLike.re (ρ ^ t * σ ^ (1 - t)).trace := by
  have hne : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → RCLike.re (ρ ^ s * σ ^ (1 - s)).trace ≠ 0 :=
    fun {s} hs h0 ↦ by
      have hM0 : genConvexComb s ρ σ = 0 := by
        rw [genConvexComb_def, h0, _root_.inv_zero, zero_smul]
      have htr := (h𝒜.isDensityMatrix_genConvexComb hρ hσ hs).trace; simp [hM0] at htr
  have hhalf : RCLike.re (ρ ^ (2⁻¹ : ℝ) * σ ^ (1 - 2⁻¹ : ℝ)).trace ≠ 0 :=
    hne ⟨by norm_num, by norm_num⟩
  have hcomm : Commute ρ σ :=
    (IsDensityMatrix.isDensityMatrix_genConvexComb_iff_commute (h𝒜.isDensityMatrix hρ)
      (h𝒜.isDensityMatrix hσ) ⟨by norm_num, by norm_num⟩ hhalf).mp
      (h𝒜.isDensityMatrix_genConvexComb hρ hσ ⟨by norm_num, by norm_num⟩)
  obtain ⟨b, p, q, hp, hq⟩ := exists_joint_isSpectralDecomp_two
    (h𝒜.isDensityMatrix hρ).posSemidef (h𝒜.isDensityMatrix hσ).posSemidef hcomm
  have hprod := hp.rpow_mul_rpow hq t (1 - t)
  have hnn : 0 ≤ RCLike.re (ρ ^ t * σ ^ (1 - t)).trace := by
    rw [hprod.re_trace_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ hprod.nonneg i
  exact lt_of_le_of_ne hnn (Ne.symm (hne ht))

/-- Any two density matrices in a generalized convex set commute. -/
theorem IsGeneralizedConvex.pairwise_commute {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ : Matrix n n 𝕜} (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) :
    Commute ρ σ := by
  have htr : RCLike.re (ρ ^ (2⁻¹ : ℝ) * σ ^ (1 - 2⁻¹ : ℝ)).trace ≠ 0 :=
    (h𝒜.re_trace_rpow_mul_rpow_pos hρ hσ ⟨by norm_num, by norm_num⟩).ne'
  exact (IsDensityMatrix.isDensityMatrix_genConvexComb_iff_commute (h𝒜.isDensityMatrix hρ)
    (h𝒜.isDensityMatrix hσ) ⟨by norm_num, by norm_num⟩ htr).mp
    (h𝒜.isDensityMatrix_genConvexComb hρ hσ ⟨by norm_num, by norm_num⟩)

/-- For `card n ≥ 2`, no generalized convex set equals the set of all density matrices. -/
theorem IsGeneralizedConvex.ne_setOf_isDensityMatrix {𝒜 : Set (Matrix n n 𝕜)}
    (hn : 2 ≤ Fintype.card n) (h𝒜 : IsGeneralizedConvex 𝒜) :
    𝒜 ≠ {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix} := by
  intro heq
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hn
  let ρ : Matrix n n 𝕜 := Matrix.single i i 1
  let u : n → 𝕜 := fun k ↦ if k = i ∨ k = j then 1 else 0
  let C : Matrix n n 𝕜 := Matrix.of fun a b ↦ if b = i then u a else 0
  let B : Matrix n n 𝕜 := C * 1 * Cᴴ
  let σ : Matrix n n 𝕜 := (2⁻¹ : ℝ) • B
  have hρ_dm : ρ.IsDensityMatrix := by
    rw [isDensityMatrix_iff]
    refine ⟨?_, by simp [ρ, Matrix.trace, Matrix.single]⟩
    rw [show ρ = diagonal fun k ↦ if k = i then (1 : 𝕜) else 0 by
      ext a b; by_cases hab : a = b
      · subst hab; by_cases ha : a = i
        · subst ha; simp [ρ]
        · simp [ρ, ha, Ne.symm ha]
      · by_cases ha : i = a <;> simp [ρ, ha, hab]]
    exact PosSemidef.diagonal fun k ↦ by
      split_ifs; exacts [RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩, le_rfl]
  have hB_entry : ∀ a b, B a b = u a * star (u b) := fun a b ↦ by
    dsimp only [B]; rw [Matrix.mul_one]; simp [C, Matrix.mul_apply]
  have hσ_dm : σ.IsDensityMatrix := by
    rw [isDensityMatrix_iff]
    refine ⟨((PosSemidef.one).mul_mul_conjTranspose_same C).smul (by norm_num), ?_⟩
    have hBtr : B.trace = 2 := by
      have hdiag : ∀ k : n, u k * star (u k) = if k = i ∨ k = j then (1 : 𝕜) else 0 := fun k ↦ by
        by_cases h : k = i ∨ k = j <;> simp [u, h]
      rw [show B.trace = ∑ k : n, if k = i ∨ k = j then (1 : 𝕜) else 0 from by
          simp only [Matrix.trace, diag_apply, hB_entry, hdiag],
        Finset.sum_boole,
        show Finset.univ.filter (fun k : n ↦ k = i ∨ k = j) = {i, j} from by ext k; simp,
        Finset.card_pair hij, Nat.cast_ofNat]
    rw [show σ.trace = (2⁻¹ : ℝ) • B.trace from trace_smul _ _, hBtr,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, RCLike.ofReal_inv, RCLike.ofReal_ofNat,
      inv_mul_cancel₀ two_ne_zero]
  have h01 := congrFun (congrFun (h𝒜.pairwise_commute
    (show ρ ∈ 𝒜 from by rw [heq]; exact hρ_dm)
    (show σ ∈ 𝒜 from by rw [heq]; exact hσ_dm)).eq i) j
  have hlhs : (ρ * σ) i j = ((2⁻¹ : ℝ) : 𝕜) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [ρ, σ, hB_entry, u, hij.symm, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    · intro k _ hki; simp [ρ, hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hrhs : (σ * ρ) i j = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [ρ, hij]
  rw [hlhs, hrhs] at h01; norm_num at h01

/-- All matrices in a generalized convex set `𝒜` are simultaneously diagonalizable by a single
unitary matrix `U ∈ unitaryGroup n 𝕜`. -/
theorem IsGeneralizedConvex.exists_joint_unitary_diagonal {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) :
    ∃ U ∈ unitaryGroup n 𝕜, ∀ ρ ∈ 𝒜, ∃ d : n → ℝ,
      (∀ i, 0 ≤ d i) ∧ (∑ i, d i = 1) ∧
        U * ρ * Uᴴ = diagonal fun i ↦ (d i : 𝕜) := by
  let A : 𝒜 → Matrix n n 𝕜 := Subtype.val
  obtain ⟨b, lam, hspec⟩ := exists_joint_isSpectralDecomp_of_pairwise_commute A
    (fun a ↦ (h𝒜.isDensityMatrix a.2).posSemidef) (fun a b _ ↦ h𝒜.pairwise_commute a.2 b.2)
  let M : Matrix n n 𝕜 := Matrix.of fun i j ↦ (b j).ofLp i
  have hM_mul : Mᴴ * M = 1 := by
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinn : ∑ i, star ((b j).ofLp i) * (b k).ofLp i = ⟪b j, b k⟫_𝕜 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    simp only [M, conjTranspose_apply, Matrix.of_apply]; rw [hinn, inner_basis_eq_ite]
  let U : Matrix n n 𝕜 := Mᴴ
  have hU : U ∈ unitaryGroup n 𝕜 := by
    simpa [mem_unitaryGroup_iff, U, star_eq_conjTranspose] using hM_mul
  refine ⟨U, hU, fun ρ hρ ↦ ⟨lam ⟨ρ, hρ⟩, fun i ↦ (hspec ⟨ρ, hρ⟩).nonneg i, ?_, ?_⟩⟩
  · have htr := (h𝒜.isDensityMatrix hρ).re_trace
    rwa [(hspec ⟨ρ, hρ⟩).re_trace_eq_sum] at htr
  · ext j k
    have hjk : (U * ρ * Uᴴ) j k = ⟪b j, ρ.toEuclideanLin (b k)⟫_𝕜 := by
      simp only [U, Matrix.mul_apply, conjTranspose_apply, conjTranspose_conjTranspose]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp only [M, Matrix.of_apply, toLpLin_apply, mulVec, dotProduct, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hjk, (hspec ⟨ρ, hρ⟩).toEuclideanLin_apply k, inner_smul_right,
      inner_basis_eq_ite j k, diagonal_apply]
    by_cases h : j = k <;> simp [h]

end StructureLemma

/-! ### Remark 6 and Lemma 9: Generalized Joint Convexity of `S_α` -/

section Lemma9

private lemma sum_rpow_mul_rpow_le {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, u i ^ t * v i ^ (1 - t) ≤ (∑ i, u i) ^ t * (∑ i, v i) ^ (1 - t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [Real.rpow_zero, Real.rpow_one]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp [Real.rpow_zero, Real.rpow_one]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let p : ℝ := t⁻¹
  let q : ℝ := (1 - t)⁻¹
  have hp : 1 < p := by dsimp [p]; rw [← one_div]; exact (one_lt_div ht0).mpr ht1
  have hpq : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp, by simp [p, q]⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun i _ ↦ Real.rpow_nonneg (hu i) t) (fun i _ ↦ Real.rpow_nonneg (hv i) (1 - t))
  have hfp : ∑ i, (u i ^ t) ^ p = ∑ i, u i := Finset.sum_congr rfl fun i _ ↦ by
    rw [← Real.rpow_mul (hu i), mul_inv_cancel₀ ht0.ne', Real.rpow_one]
  have hgq : ∑ i, (v i ^ (1 - t)) ^ q = ∑ i, v i := Finset.sum_congr rfl fun i _ ↦ by
    rw [← Real.rpow_mul (hv i), mul_inv_cancel₀ h1t.ne', Real.rpow_one]
  simpa only [show 1 / p = t by simp [p], show 1 / q = 1 - t by simp [q], hfp, hgq] using hhold

private lemma rpow_comb_mul_rpow_comb {a b c d t u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hca : c = 0 → a = 0) (hdb : d = 0 → b = 0)
    (hu : u ≠ 0) :
    (a ^ t * b ^ (1 - t)) ^ u * (c ^ t * d ^ (1 - t)) ^ v =
      (a ^ u * c ^ v) ^ t * (b ^ u * d ^ v) ^ (1 - t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rcases hc.eq_or_lt with hc0 | hcp
  · rw [← hc0, hca hc0.symm]; simp [Real.zero_rpow ht0.ne', Real.zero_rpow hu]
  rcases hd.eq_or_lt with hd0 | hdp
  · rw [← hd0, hdb hd0.symm]; simp [Real.zero_rpow h1t.ne', Real.zero_rpow hu]
  rcases ha.eq_or_lt with ha0 | hap
  · rw [← ha0]; simp [Real.zero_rpow ht0.ne', Real.zero_rpow hu]
  rcases hb.eq_or_lt with hb0 | hbp
  · rw [← hb0]; simp [Real.zero_rpow h1t.ne', Real.zero_rpow hu]
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hap t).le (Real.rpow_pos_of_pos hbp (1 - t)).le,
    Real.mul_rpow (Real.rpow_pos_of_pos hcp t).le (Real.rpow_pos_of_pos hdp (1 - t)).le,
    Real.mul_rpow (Real.rpow_nonneg hap.le u) (Real.rpow_nonneg hcp.le v),
    Real.mul_rpow (Real.rpow_nonneg hbp.le u) (Real.rpow_nonneg hdp.le v)]
  simp only [← Real.rpow_mul hap.le, ← Real.rpow_mul hbp.le, ← Real.rpow_mul hcp.le,
    ← Real.rpow_mul hdp.le, mul_comm t u, mul_comm (1 - t) u, mul_comm t v, mul_comm (1 - t) v]
  ring

private lemma log_holder_le {T L R t : ℝ} (hT : 0 < T) (hL : 0 < L) (hR : 0 < R)
    (hle : T ≤ L ^ t * R ^ (1 - t)) :
    Real.log T ≤ t * Real.log L + (1 - t) * Real.log R := by
  have h1 := Real.log_le_log hT hle
  rwa [Real.log_mul (Real.rpow_pos_of_pos hL t).ne' (Real.rpow_pos_of_pos hR (1 - t)).ne',
    Real.log_rpow hL, Real.log_rpow hR] at h1

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma isDensityMatrix_ne_zero {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) : ρ ≠ 0 := by
  intro h0; have ht := hρ.trace; simp [h0] at ht

/-- Four elements of a generalized convex set admit a simultaneous orthonormal spectral
decomposition. -/
theorem IsGeneralizedConvex.exists_joint_isSpectralDecomp_four {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜) :
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (p q r s : n → ℝ),
      IsSpectralDecomp ρ p b ∧ IsSpectralDecomp σ q b ∧
        IsSpectralDecomp τ r b ∧ IsSpectralDecomp ω s b := by
  let fam : Fin 4 → Matrix n n 𝕜 := ![ρ, σ, τ, ω]
  have hmem : ∀ a : Fin 4, fam a ∈ 𝒜 := fun a ↦ by fin_cases a <;> assumption
  obtain ⟨b, lam, hspec⟩ := exists_joint_isSpectralDecomp_of_pairwise_commute fam
    (fun a ↦ (h𝒜.isDensityMatrix (hmem a)).posSemidef)
    (fun a b _ ↦ h𝒜.pairwise_commute (hmem a) (hmem b))
  exact ⟨b, lam 0, lam 1, lam 2, lam 3, hspec 0, hspec 1, hspec 2, hspec 3⟩

private lemma re_trace_mul_rpow_sub_one_same_basis {A B : Matrix n n 𝕜} {p q : n → ℝ}
    {b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hp : IsSpectralDecomp A p b) (hq : IsSpectralDecomp B q b) (α : ℝ) :
    RCLike.re (A * B ^ (α - 1)).trace = ∑ i, p i * q i ^ (α - 1) := by
  rw [re_trace_mul_rpow_sub_one_of_isSpectralDecomp hp hq α]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner (j : n) : ‖⟪b i, b j⟫_𝕜‖ ^ 2 = if i = j then (1 : ℝ) else 0 := by
    rw [inner_basis_eq_ite i j]; split_ifs <;> norm_num
  simp_rw [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- For two operators sharing an orthonormal spectral decomposition, kernel domination is equivalent
to pointwise eigenvalue zero implication. -/
theorem ker_le_iff_eigenval_zero_of_isSpectralDecomp {A B : Matrix n n 𝕜}
    {p q : n → ℝ} {b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hp : IsSpectralDecomp A p b) (hq : IsSpectralDecomp B q b) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔ ∀ i, q i = 0 → p i = 0 := by
  rw [← kerSubspace_le_iff_ker_mulVecLin_le,
    ← IsHermitian.supportSubspace_le_iff_kerSubspace_le hp.isHermitian hq.isHermitian,
    supportSubspace_le_iff_eigenval_inner_eq_zero hp hq]
  constructor
  · intro h i hqi; by_contra hpi
    have h0 := h i i hpi hqi; rw [b.inner_eq_one i] at h0; norm_num at h0
  · intro h i j hpi hqj
    by_cases hij : i = j
    · subst hij; exact absurd (h i hqj) hpi
    · exact b.orthonormal.2 hij

/-- For elements `ρ, σ` of a generalized convex set and `t ∈ [0, 1]`, `ρ ^ t * σ ^ (1 - t)` is
positive semidefinite. -/
theorem IsGeneralizedConvex.posSemidef_rpow_mul_rpow {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ : Matrix n n 𝕜} (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (ρ ^ t * σ ^ (1 - t)).PosSemidef := by
  have hc := h𝒜.re_trace_rpow_mul_rpow_pos hρ hσ ht
  rw [show ρ ^ t * σ ^ (1 - t) = RCLike.re (ρ ^ t * σ ^ (1 - t)).trace • genConvexComb t ρ σ by
    rw [genConvexComb_def, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]]
  exact (h𝒜.isDensityMatrix_genConvexComb hρ hσ ht).posSemidef.smul hc.le

/-- Under a generalized convex set `𝒜`, kernel domination is preserved by `genConvexComb t`
for every `t ∈ [0, 1]`. -/
theorem IsGeneralizedConvex.ker_genConvexComb_le_genConvexComb {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    LinearMap.ker (genConvexComb t τ ω).mulVecLin ≤
      LinearMap.ker (genConvexComb t ρ σ).mulVecLin := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [genConvexComb_zero (h𝒜.isDensityMatrix hρ).posSemidef (h𝒜.isDensityMatrix hσ),
      genConvexComb_zero (h𝒜.isDensityMatrix hτ).posSemidef (h𝒜.isDensityMatrix hω)]; exact hker₂
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [genConvexComb_one (h𝒜.isDensityMatrix hρ) (h𝒜.isDensityMatrix hσ).posSemidef,
      genConvexComb_one (h𝒜.isDensityMatrix hτ) (h𝒜.isDensityMatrix hω).posSemidef]; exact hker₁
  obtain ⟨b, p, q, r, s, hp, hq, hr, hs⟩ :=
    h𝒜.exists_joint_isSpectralDecomp_four hρ hσ hτ hω
  have h1 := (ker_le_iff_eigenval_zero_of_isSpectralDecomp hp hr).mp hker₁
  have h2 := (ker_le_iff_eigenval_zero_of_isSpectralDecomp hq hs).mp hker₂
  have hc₁ := h𝒜.re_trace_rpow_mul_rpow_pos hρ hσ ht
  have hc₂ := h𝒜.re_trace_rpow_mul_rpow_pos hτ hω ht
  have hm₁ : IsSpectralDecomp (genConvexComb t ρ σ)
      (fun i ↦ (RCLike.re (ρ ^ t * σ ^ (1 - t)).trace)⁻¹ * (p i ^ t * q i ^ (1 - t))) b := by
    rw [genConvexComb_def]; exact isSpectralDecomp_smul
      (hp.rpow_mul_rpow hq t (1 - t)) (inv_pos.mpr hc₁).le
  have hm₂ : IsSpectralDecomp (genConvexComb t τ ω)
      (fun i ↦ (RCLike.re (τ ^ t * ω ^ (1 - t)).trace)⁻¹ * (r i ^ t * s i ^ (1 - t))) b := by
    rw [genConvexComb_def]; exact isSpectralDecomp_smul
      (hr.rpow_mul_rpow hs t (1 - t)) (inv_pos.mpr hc₂).le
  rw [ker_le_iff_eigenval_zero_of_isSpectralDecomp hm₁ hm₂]
  intro i hi
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (inv_ne_zero hc₂.ne')) with hr0 | hs0
  · rw [h1 i ((Real.rpow_eq_zero (hr.nonneg i) ht0.ne').mp hr0),
      Real.zero_rpow ht0.ne', zero_mul, mul_zero]
  · rw [h2 i ((Real.rpow_eq_zero (hs.nonneg i) (sub_pos.mpr ht1).ne').mp hs0),
      Real.zero_rpow (sub_pos.mpr ht1).ne', mul_zero, mul_zero]

/-- For elements `ρ, σ` of a generalized convex set, `t ∈ [0, 1]`, and `α > 0`, the
normalization factor `genConvexNormFactor α t ρ σ` is strictly positive. -/
theorem IsGeneralizedConvex.genConvexNormFactor_pos {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ : Matrix n n 𝕜} (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    0 < genConvexNormFactor α t ρ σ := by
  have hsnρ := schattenNorm_pos_of_ne_zero hα (isDensityMatrix_ne_zero (h𝒜.isDensityMatrix hρ))
  have hsnσ := schattenNorm_pos_of_ne_zero hα (isDensityMatrix_ne_zero (h𝒜.isDensityMatrix hσ))
  let k : ℝ := (schattenNorm α ρ)⁻¹ ^ t * (schattenNorm α σ)⁻¹ ^ (1 - t)
  have hk : 0 < k := mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hsnρ) t)
    (Real.rpow_pos_of_pos (inv_pos.mpr hsnσ) (1 - t))
  have hc := h𝒜.re_trace_rpow_mul_rpow_pos hρ hσ ht
  have hprod_psd := h𝒜.posSemidef_rpow_mul_rpow hρ hσ ht
  rw [genConvexNormFactor_def,
    (h𝒜.isDensityMatrix hρ).posSemidef.smul_rpow (inv_pos.mpr hsnρ).le t,
    (h𝒜.isDensityMatrix hσ).posSemidef.smul_rpow (inv_pos.mpr hsnσ).le (1 - t),
    smul_mul_smul_comm]
  change 0 < RCLike.re ((k • (ρ ^ t * σ ^ (1 - t))) ^ α).trace
  rw [hprod_psd.smul_rpow hk.le α, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  exact mul_pos (Real.rpow_pos_of_pos hk α)
    (re_trace_rpow_pos_of_posSemidef_ne_zero hprod_psd (fun h0 ↦ by simp [h0] at hc) α)

/-- For elements `ρ, σ` of a generalized convex set, `t ∈ [0, 1]`, and `α > 0`,
`genConvexNormFactor α t ρ σ ≤ 1`. -/
theorem IsGeneralizedConvex.genConvexNormFactor_le_one {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ : Matrix n n 𝕜} (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    genConvexNormFactor α t ρ σ ≤ 1 := by
  have hρ_dm := h𝒜.isDensityMatrix hρ; have hσ_dm := h𝒜.isDensityMatrix hσ
  obtain ⟨b, p, q, hp, hq⟩ := exists_joint_isSpectralDecomp_two
    hρ_dm.posSemidef hσ_dm.posSemidef (h𝒜.pairwise_commute hρ hσ)
  have hsnρ := schattenNorm_pos_of_ne_zero hα (isDensityMatrix_ne_zero hρ_dm)
  have hsnσ := schattenNorm_pos_of_ne_zero hα (isDensityMatrix_ne_zero hσ_dm)
  have hp_smul := isSpectralDecomp_smul hp (inv_pos.mpr hsnρ).le
  have hq_smul := isSpectralDecomp_smul hq (inv_pos.mpr hsnσ).le
  rw [genConvexNormFactor_def,
    ((hp_smul.rpow_mul_rpow hq_smul t (1 - t)).rpow α).re_trace_eq_sum]
  have hsum_unit : ∀ {M : Matrix n n 𝕜} {u : n → ℝ}, M.IsDensityMatrix →
      IsSpectralDecomp M u b → 0 < schattenNorm α M →
      ∑ i, ((schattenNorm α M)⁻¹ * u i) ^ α = 1 := fun {M u} hM hu hsn ↦ by
    have heq : ∑ i, ((schattenNorm α M)⁻¹ * u i) ^ α =
        (schattenNorm α M)⁻¹ ^ α * RCLike.re (M ^ α).trace := by
      rw [hu.re_trace_rpow_eq_sum α, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow (inv_pos.mpr hsn).le (hu.nonneg i)
    rw [heq, ← schattenNorm_rpow_eq_re_trace_rpow hM.posSemidef hα, Real.inv_rpow hsn.le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hsn α).ne']
  rw [Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg (hp_smul.nonneg i) t)
        (Real.rpow_nonneg (hq_smul.nonneg i) (1 - t)),
      ← Real.rpow_mul (hp_smul.nonneg i), ← Real.rpow_mul (hq_smul.nonneg i),
      mul_comm t α, mul_comm (1 - t) α,
      Real.rpow_mul (hp_smul.nonneg i), Real.rpow_mul (hq_smul.nonneg i)]]
  calc ∑ i, (((schattenNorm α ρ)⁻¹ * p i) ^ α) ^ t * (((schattenNorm α σ)⁻¹ * q i) ^ α) ^ (1 - t)
      ≤ (∑ i, ((schattenNorm α ρ)⁻¹ * p i) ^ α) ^ t *
          (∑ i, ((schattenNorm α σ)⁻¹ * q i) ^ α) ^ (1 - t) :=
        sum_rpow_mul_rpow_le (fun i ↦ Real.rpow_nonneg (hp_smul.nonneg i) α)
          (fun i ↦ Real.rpow_nonneg (hq_smul.nonneg i) α) ht
    _ = 1 := by rw [hsum_unit hρ_dm hp hsnρ, hsum_unit hσ_dm hq hsnσ, Real.one_rpow,
        Real.one_rpow, mul_one]

/-- For elements `ρ, σ` of a generalized convex set, `t ∈ [0, 1]`, and `α > 0`,
`Real.log (genConvexNormFactor α t ρ σ) ≤ 0`. -/
theorem IsGeneralizedConvex.log_genConvexNormFactor_nonpos {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ : Matrix n n 𝕜} (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    Real.log (genConvexNormFactor α t ρ σ) ≤ 0 :=
  Real.log_nonpos (h𝒜.genConvexNormFactor_pos hρ hσ ht hα).le
    (h𝒜.genConvexNormFactor_le_one hρ hσ ht hα)

private lemma genConvexNormFactor_zero {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.IsDensityMatrix) {α : ℝ} (hα : 0 < α) :
    genConvexNormFactor α 0 ρ σ = 1 := by
  have hsnσ := schattenNorm_pos_of_ne_zero hα (isDensityMatrix_ne_zero hσ)
  rw [genConvexNormFactor_def,
    CFC.rpow_zero _ (hρ.smul (inv_nonneg.mpr (schattenNorm_nonneg α ρ))).nonneg, sub_zero,
    CFC.rpow_one _ (hσ.posSemidef.smul (inv_pos.mpr hsnσ).le).nonneg, one_mul,
    hσ.posSemidef.smul_rpow (inv_pos.mpr hsnσ).le α, trace_smul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, Real.inv_rpow hsnσ.le,
    ← schattenNorm_rpow_eq_re_trace_rpow hσ.posSemidef hα,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hsnσ α).ne']

private lemma genConvexNormFactor_one {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.PosSemidef) {α : ℝ} (hα : 0 < α) :
    genConvexNormFactor α 1 ρ σ = 1 := by
  have hsnρ := schattenNorm_pos_of_ne_zero hα (isDensityMatrix_ne_zero hρ)
  rw [genConvexNormFactor_def, sub_self,
    CFC.rpow_zero _ (hσ.smul (inv_nonneg.mpr (schattenNorm_nonneg α σ))).nonneg, mul_one,
    CFC.rpow_one _ (hρ.posSemidef.smul (inv_pos.mpr hsnρ).le).nonneg,
    hρ.posSemidef.smul_rpow (inv_pos.mpr hsnρ).le α, trace_smul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, Real.inv_rpow hsnρ.le,
    ← schattenNorm_rpow_eq_re_trace_rpow hρ.posSemidef hα,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hsnρ α).ne']

private lemma re_trace_norm_mul_norm_rpow_pos {ρ τ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    (hker : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) {α : ℝ} (hα : 0 < α) :
    0 < RCLike.re (((schattenNorm α ρ)⁻¹ • ρ) * ((schattenNorm α τ)⁻¹ • τ) ^ (α - 1)).trace := by
  have hρ_ne := isDensityMatrix_ne_zero hρ
  have hsnρ := schattenNorm_pos_of_ne_zero hα hρ_ne
  have hsnτ := schattenNorm_pos_of_ne_zero hα (isDensityMatrix_ne_zero hτ)
  refine re_trace_mul_rpow_pos_of_ker_le (hρ.posSemidef.smul (inv_pos.mpr hsnρ).le)
    (smul_ne_zero (RCLike.ofReal_ne_zero.mpr (inv_pos.mpr hsnρ).ne') hρ_ne)
    (hτ.posSemidef.smul (inv_pos.mpr hsnτ).le) (fun v hv ↦ ?_) α
  simp only [LinearMap.mem_ker, mulVecLin_apply, Matrix.smul_mulVec, smul_eq_zero,
    (inv_pos.mpr hsnτ).ne', (inv_pos.mpr hsnρ).ne', false_or] at hv ⊢
  exact hker hv

private lemma quantumRelAlphaEntropyReal_genConvexComb_diff {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    ∃ D ≤ (0 : ℝ),
      quantumRelAlphaEntropyReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) -
        (t * quantumRelAlphaEntropyReal α ρ τ + (1 - t) * quantumRelAlphaEntropyReal α σ ω +
          (α - 1)⁻¹ * Real.log (genConvexNormFactor α t ρ σ) +
          Real.log (genConvexNormFactor α t τ ω)) =
        α / (1 - α) * D := by
  set M₁ := genConvexComb t ρ σ; set M₂ := genConvexComb t τ ω
  have hM₁_dm := h𝒜.isDensityMatrix_genConvexComb hρ hσ ht
  have hM₂_dm := h𝒜.isDensityMatrix_genConvexComb hτ hω ht
  have hM₁_ne : M₁ ≠ 0 := isDensityMatrix_ne_zero hM₁_dm
  have hker_M := h𝒜.ker_genConvexComb_le_genConvexComb hρ hσ hτ hω ht hker₁ hker₂
  have hsn : ∀ {A : Matrix n n 𝕜}, A ∈ 𝒜 → 0 < schattenNorm α A := fun hA ↦
    schattenNorm_pos_of_ne_zero hα (isDensityMatrix_ne_zero (h𝒜.isDensityMatrix hA))
  have hsnρ := hsn hρ; have hsnσ := hsn hσ; have hsnτ := hsn hτ; have hsnω := hsn hω
  let X' : Matrix n n 𝕜 := ((schattenNorm α ρ)⁻¹ • ρ) ^ t * ((schattenNorm α σ)⁻¹ • σ) ^ (1 - t)
  let Y' : Matrix n n 𝕜 := ((schattenNorm α τ)⁻¹ • τ) ^ t * ((schattenNorm α ω)⁻¹ • ω) ^ (1 - t)
  let Z₁ := genConvexNormFactor α t ρ σ; let Z₂ := genConvexNormFactor α t τ ω
  have hZ₁ := h𝒜.genConvexNormFactor_pos hρ hσ ht hα
  have hZ₂ := h𝒜.genConvexNormFactor_pos hτ hω ht hα
  have hscaled : ∀ {A B : Matrix n n 𝕜}, A ∈ 𝒜 → B ∈ 𝒜 →
      ∃ s : ℝ, 0 < s ∧
        ((schattenNorm α A)⁻¹ • A) ^ t * ((schattenNorm α B)⁻¹ • B) ^ (1 - t) =
          s • genConvexComb t A B := fun {A B} hA hB ↦ by
    have hAdm := h𝒜.isDensityMatrix hA; have hBdm := h𝒜.isDensityMatrix hB
    have hsnA := hsn hA; have hsnB := hsn hB
    have hc := h𝒜.re_trace_rpow_mul_rpow_pos hA hB ht
    let k : ℝ := (schattenNorm α A)⁻¹ ^ t * (schattenNorm α B)⁻¹ ^ (1 - t)
    refine ⟨k * RCLike.re (A ^ t * B ^ (1 - t)).trace,
      mul_pos (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hsnA) t)
        (Real.rpow_pos_of_pos (inv_pos.mpr hsnB) (1 - t))) hc, ?_⟩
    rw [hAdm.posSemidef.smul_rpow (inv_pos.mpr hsnA).le t,
      hBdm.posSemidef.smul_rpow (inv_pos.mpr hsnB).le (1 - t), smul_mul_smul_comm,
      genConvexComb_def, smul_smul, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  obtain ⟨s₁, hs₁, hX'_eq⟩ := hscaled hρ hσ; change X' = s₁ • M₁ at hX'_eq
  obtain ⟨s₂, hs₂, hY'_eq⟩ := hscaled hτ hω; change Y' = s₂ • M₂ at hY'_eq
  have hnorm_rel : ∀ {M W : Matrix n n 𝕜} {s : ℝ}, M.IsDensityMatrix →
      M ≠ 0 → 0 < s → W = s • M →
      (schattenNorm α M)⁻¹ • M = (RCLike.re (W ^ α).trace ^ (-(1 / α))) • W :=
    fun {M W s} hM hM_ne hs hW ↦ by
      have hsnM := schattenNorm_pos_of_ne_zero hα hM_ne
      have hZ_pos : 0 < RCLike.re (W ^ α).trace := by
        rw [hW, hM.posSemidef.smul_rpow hs.le α, trace_smul, RCLike.real_smul_eq_coe_mul,
          RCLike.re_ofReal_mul]
        exact mul_pos (Real.rpow_pos_of_pos hs α)
          (re_trace_rpow_pos_of_posSemidef_ne_zero hM.posSemidef hM_ne α)
      have hroot : s * schattenNorm α M = RCLike.re (W ^ α).trace ^ (1 / α) := by
        rw [hW, hM.posSemidef.smul_rpow hs.le α, trace_smul, RCLike.real_smul_eq_coe_mul,
          RCLike.re_ofReal_mul, ← schattenNorm_rpow_eq_re_trace_rpow hM.posSemidef hα,
          Real.mul_rpow (Real.rpow_nonneg hs.le α) (Real.rpow_nonneg hsnM.le α),
          ← Real.rpow_mul hs.le, ← Real.rpow_mul hsnM.le, mul_one_div_cancel hα.ne',
          Real.rpow_one, Real.rpow_one]
      rw [Real.rpow_neg hZ_pos.le, ← hroot, hW, smul_smul]; congr 1; field_simp [hsnM.ne', hs.ne']
  have hM₁_norm := hnorm_rel hM₁_dm hM₁_ne hs₁ hX'_eq
  have hM₂_norm := hnorm_rel hM₂_dm (isDensityMatrix_ne_zero hM₂_dm) hs₂ hY'_eq
  have hY'_psd : Y'.PosSemidef := by rw [hY'_eq]; exact hM₂_dm.posSemidef.smul hs₂.le
  have hX'_psd : X'.PosSemidef := by rw [hX'_eq]; exact hM₁_dm.posSemidef.smul hs₁.le
  have hT_pos : 0 < RCLike.re (X' * Y' ^ (α - 1)).trace := by
    have hk : ∀ (A : Matrix n n 𝕜) {c : ℝ}, 0 < c →
        LinearMap.ker (c • A).mulVecLin = LinearMap.ker A.mulVecLin := fun A {c} hc ↦ by
      ext v; simp [LinearMap.mem_ker, hc.ne']
    have hX'_ne : X' ≠ 0 := fun h0 ↦ by
      rw [h0] at hX'_eq
      exact hM₁_ne ((smul_eq_zero.mp hX'_eq.symm).resolve_left hs₁.ne')
    exact re_trace_mul_rpow_pos_of_ker_le hX'_psd hX'_ne hY'_psd
      (by rw [hX'_eq, hY'_eq, hk _ hs₁, hk _ hs₂]; exact hker_M) α
  have hS_eq : quantumRelAlphaEntropyReal α M₁ M₂ =
      α / (1 - α) * Real.log (RCLike.re (X' * Y' ^ (α - 1)).trace) +
        (α - 1)⁻¹ * Real.log Z₁ + Real.log Z₂ := by
    have hZ₁_eq : RCLike.re (X' ^ α).trace = Z₁ := (genConvexNormFactor_def _ _ _ _).symm
    have hZ₂_eq : RCLike.re (Y' ^ α).trace = Z₂ := (genConvexNormFactor_def _ _ _ _).symm
    rw [quantumRelAlphaEntropyReal_eq_schattenNorm hα hα1 hM₁_dm.posSemidef hM₁_ne
        hM₂_dm.posSemidef hker_M, hM₁_norm, hM₂_norm, hZ₁_eq, hZ₂_eq,
      hY'_psd.smul_rpow (Real.rpow_pos_of_pos hZ₂ _).le (α - 1),
      smul_mul_smul_comm, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    have ha1 := Real.rpow_pos_of_pos hZ₁ (-(1 / α))
    have hb1 := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hZ₂ (-(1 / α))) (α - 1)
    rw [Real.log_mul (mul_pos ha1 hb1).ne' hT_pos.ne', Real.log_mul ha1.ne' hb1.ne',
      Real.log_rpow hZ₁, ← Real.rpow_mul hZ₂.le, Real.log_rpow hZ₂]
    field_simp [sub_ne_zero.mpr hα1.symm, hα.ne']; ring
  obtain ⟨b, p, q, r, s, hp, hq, hr, hs⟩ :=
    h𝒜.exists_joint_isSpectralDecomp_four hρ hσ hτ hω
  let p' := fun i ↦ (schattenNorm α ρ)⁻¹ * p i; let q' := fun i ↦ (schattenNorm α σ)⁻¹ * q i
  let r' := fun i ↦ (schattenNorm α τ)⁻¹ * r i; let s' := fun i ↦ (schattenNorm α ω)⁻¹ * s i
  have hp' := isSpectralDecomp_smul hp (inv_pos.mpr hsnρ).le
  have hq' := isSpectralDecomp_smul hq (inv_pos.mpr hsnσ).le
  have hr' := isSpectralDecomp_smul hr (inv_pos.mpr hsnτ).le
  have hs' := isSpectralDecomp_smul hs (inv_pos.mpr hsnω).le
  have hker_pr : ∀ i, r' i = 0 → p' i = 0 := fun i hri ↦ by
    have h1 := (ker_le_iff_eigenval_zero_of_isSpectralDecomp hp hr).mp hker₁
    simp [p', h1 i ((mul_eq_zero.mp hri).resolve_left (inv_ne_zero hsnτ.ne'))]
  have hker_qs : ∀ i, s' i = 0 → q' i = 0 := fun i hsi ↦ by
    have h2 := (ker_le_iff_eigenval_zero_of_isSpectralDecomp hq hs).mp hker₂
    simp [q', h2 i ((mul_eq_zero.mp hsi).resolve_left (inv_ne_zero hsnω.ne'))]
  have hhold : RCLike.re (X' * Y' ^ (α - 1)).trace ≤
      (RCLike.re ((schattenNorm α ρ)⁻¹ • ρ * ((schattenNorm α τ)⁻¹ • τ) ^ (α - 1)).trace) ^ t *
        (RCLike.re ((schattenNorm α σ)⁻¹ • σ *
          ((schattenNorm α ω)⁻¹ • ω) ^ (α - 1)).trace) ^ (1 - t) := by
    rw [re_trace_mul_rpow_sub_one_same_basis (hp'.rpow_mul_rpow hq' t (1 - t))
        (hr'.rpow_mul_rpow hs' t (1 - t)) α,
      re_trace_mul_rpow_sub_one_same_basis hp' hr' α,
      re_trace_mul_rpow_sub_one_same_basis hq' hs' α,
      Finset.sum_congr rfl fun i _ ↦ by
        simpa only [Real.rpow_one] using rpow_comb_mul_rpow_comb (hp'.nonneg i) (hq'.nonneg i)
          (hr'.nonneg i) (hs'.nonneg i) ht (hker_pr i) (hker_qs i) one_ne_zero]
    exact sum_rpow_mul_rpow_le
      (fun i ↦ mul_nonneg (hp'.nonneg i) (Real.rpow_nonneg (hr'.nonneg i) (α - 1)))
      (fun i ↦ mul_nonneg (hq'.nonneg i) (Real.rpow_nonneg (hs'.nonneg i) (α - 1))) ht
  have hlog := log_holder_le hT_pos
    (re_trace_norm_mul_norm_rpow_pos (h𝒜.isDensityMatrix hρ) (h𝒜.isDensityMatrix hτ) hker₁ hα)
    (re_trace_norm_mul_norm_rpow_pos (h𝒜.isDensityMatrix hσ) (h𝒜.isDensityMatrix hω) hker₂ hα)
    hhold
  have hS_ρτ := quantumRelAlphaEntropyReal_eq_schattenNorm hα hα1
    (h𝒜.isDensityMatrix hρ).posSemidef (isDensityMatrix_ne_zero (h𝒜.isDensityMatrix hρ))
    (h𝒜.isDensityMatrix hτ).posSemidef hker₁
  have hS_σω := quantumRelAlphaEntropyReal_eq_schattenNorm hα hα1
    (h𝒜.isDensityMatrix hσ).posSemidef (isDensityMatrix_ne_zero (h𝒜.isDensityMatrix hσ))
    (h𝒜.isDensityMatrix hω).posSemidef hker₂
  refine ⟨_, sub_nonpos.mpr hlog, ?_⟩
  rw [hS_eq, hS_ρτ, hS_σω]; ring

/-- Generalized joint convexity of `quantumRelAlphaEntropyReal` for `α ∈ (0, 1)`. -/
theorem IsGeneralizedConvex.quantumRelAlphaEntropyReal_genConvexComb_le {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    quantumRelAlphaEntropyReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) ≤
      t * quantumRelAlphaEntropyReal α ρ τ + (1 - t) * quantumRelAlphaEntropyReal α σ ω +
        (α - 1)⁻¹ * Real.log (genConvexNormFactor α t ρ σ) +
        Real.log (genConvexNormFactor α t τ ω) := by
  obtain ⟨D, hD, heq⟩ := quantumRelAlphaEntropyReal_genConvexComb_diff h𝒜 hρ hσ hτ hω
    ht hα.1 hα.2.ne hker₁ hker₂
  linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hα.1.le (sub_pos.mpr hα.2).le) hD]

/-- Reversed generalized joint convexity inequality for `quantumRelAlphaEntropyReal` when
`α > 1`. -/
theorem IsGeneralizedConvex.le_quantumRelAlphaEntropyReal_genConvexComb {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 1 < α)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    t * quantumRelAlphaEntropyReal α ρ τ + (1 - t) * quantumRelAlphaEntropyReal α σ ω +
        (α - 1)⁻¹ * Real.log (genConvexNormFactor α t ρ σ) +
        Real.log (genConvexNormFactor α t τ ω) ≤
      quantumRelAlphaEntropyReal α (genConvexComb t ρ σ) (genConvexComb t τ ω) := by
  have hα0 := zero_lt_one.trans hα
  obtain ⟨D, hD, heq⟩ := quantumRelAlphaEntropyReal_genConvexComb_diff h𝒜 hρ hσ hτ hω
    ht hα0 hα.ne' hker₁ hker₂
  linarith [mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos hα0.le (sub_neg.mpr hα).le) hD]

private lemma ereal_genConvexComb_le_lift {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {fReal : Matrix n n 𝕜 → Matrix n n 𝕜 → ℝ} {f : Matrix n n 𝕜 → Matrix n n 𝕜 → EReal}
    (hf_ker : ∀ ⦃A B : Matrix n n 𝕜⦄,
      LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin → f A B = (fReal A B : EReal))
    (hf_nker : ∀ ⦃A B : Matrix n n 𝕜⦄,
      ¬LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin → f A B = ⊤)
    (hf_ne_bot : ∀ A B : Matrix n n 𝕜, f A B ≠ ⊥)
    {t c : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc0 : t = 0 → c = 0) (hc1 : t = 1 → c = 0)
    (hreal : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin →
      LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin →
      LinearMap.ker (genConvexComb t τ ω).mulVecLin ≤
        LinearMap.ker (genConvexComb t ρ σ).mulVecLin ∧
      fReal (genConvexComb t ρ σ) (genConvexComb t τ ω) ≤
        t * fReal ρ τ + (1 - t) * fReal σ ω + c) :
    f (genConvexComb t ρ σ) (genConvexComb t τ ω) ≤
      (t : EReal) * f ρ τ + ((1 - t : ℝ) : EReal) * f σ ω + (c : EReal) := by
  have hmul_ne_bot : ∀ {r : ℝ} {d : EReal}, 0 ≤ r → d ≠ ⊥ → (r : EReal) * d ≠ ⊥ :=
    fun {r d} hr hd ↦ (EReal.mul_ne_bot (r : EReal) d).mpr
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hd,
        Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr hr)⟩
  by_cases hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · by_cases hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin
    · obtain ⟨hkerM, hle⟩ := hreal hker₁ hker₂
      rw [hf_ker hkerM, hf_ker hker₁, hf_ker hker₂]; exact_mod_cast hle
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [genConvexComb_one (h𝒜.isDensityMatrix hρ) (h𝒜.isDensityMatrix hσ).posSemidef,
          genConvexComb_one (h𝒜.isDensityMatrix hτ) (h𝒜.isDensityMatrix hω).posSemidef,
          hc1 rfl]; simp
      · rw [show ((1 - t : ℝ) : EReal) * f σ ω = ⊤ by
            rw [hf_nker hker₂, EReal.mul_top_of_pos (by exact_mod_cast sub_pos.mpr ht1)],
          EReal.add_top_of_ne_bot (hmul_ne_bot ht.1 (hf_ne_bot ρ τ)), EReal.top_add_coe]
        exact le_top
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [genConvexComb_zero (h𝒜.isDensityMatrix hρ).posSemidef (h𝒜.isDensityMatrix hσ),
        genConvexComb_zero (h𝒜.isDensityMatrix hτ).posSemidef (h𝒜.isDensityMatrix hω),
        hc0 rfl]; simp
    · rw [show (t : EReal) * f ρ τ = ⊤ by
          rw [hf_nker hker₁, EReal.mul_top_of_pos (by exact_mod_cast ht0)],
        EReal.top_add_of_ne_bot (hmul_ne_bot (sub_nonneg.mpr ht.2) (hf_ne_bot σ ω)),
        EReal.top_add_coe]
      exact le_top

/-- Extended-real generalized joint convexity of `quantumRelAlphaEntropy` for `α ∈ (0, 1)`. -/
theorem IsGeneralizedConvex.quantumRelAlphaEntropy_genConvexComb_le {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    quantumRelAlphaEntropy α (genConvexComb t ρ σ) (genConvexComb t τ ω) ≤
      (t : EReal) * quantumRelAlphaEntropy α ρ τ +
        ((1 - t : ℝ) : EReal) * quantumRelAlphaEntropy α σ ω +
        (((α - 1)⁻¹ * Real.log (genConvexNormFactor α t ρ σ) +
          Real.log (genConvexNormFactor α t τ ω) : ℝ) : EReal) :=
  ereal_genConvexComb_le_lift h𝒜 hρ hσ hτ hω
    (fun _ _ h ↦ quantumRelAlphaEntropy_of_ker_le h)
    (fun _ _ h ↦ quantumRelAlphaEntropy_of_not_ker_le h) (quantumRelAlphaEntropy_ne_bot α) ht
    (fun ht0 ↦ by simp [ht0, genConvexNormFactor_zero (h𝒜.isDensityMatrix hρ).posSemidef
      (h𝒜.isDensityMatrix hσ) hα.1, genConvexNormFactor_zero (h𝒜.isDensityMatrix hτ).posSemidef
      (h𝒜.isDensityMatrix hω) hα.1])
    (fun ht1 ↦ by simp [ht1, genConvexNormFactor_one (h𝒜.isDensityMatrix hρ)
      (h𝒜.isDensityMatrix hσ).posSemidef hα.1, genConvexNormFactor_one (h𝒜.isDensityMatrix hτ)
      (h𝒜.isDensityMatrix hω).posSemidef hα.1])
    (fun h1 h2 ↦ ⟨h𝒜.ker_genConvexComb_le_genConvexComb hρ hσ hτ hω ht h1 h2, by
      linarith [h𝒜.quantumRelAlphaEntropyReal_genConvexComb_le hρ hσ hτ hω ht hα h1 h2]⟩)

/-- Extended-real reversed generalized joint convexity of `quantumRelAlphaEntropy` for
`α > 1`. -/
theorem IsGeneralizedConvex.le_quantumRelAlphaEntropy_genConvexComb {𝒜 : Set (Matrix n n 𝕜)}
    (h𝒜 : IsGeneralizedConvex 𝒜) {ρ σ τ ω : Matrix n n 𝕜}
    (hρ : ρ ∈ 𝒜) (hσ : σ ∈ 𝒜) (hτ : τ ∈ 𝒜) (hω : ω ∈ 𝒜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 1 < α)
    (hker₁ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (hker₂ : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker σ.mulVecLin) :
    (t : EReal) * quantumRelAlphaEntropy α ρ τ +
        ((1 - t : ℝ) : EReal) * quantumRelAlphaEntropy α σ ω +
        (((α - 1)⁻¹ * Real.log (genConvexNormFactor α t ρ σ) +
          Real.log (genConvexNormFactor α t τ ω) : ℝ) : EReal) ≤
      quantumRelAlphaEntropy α (genConvexComb t ρ σ) (genConvexComb t τ ω) := by
  rw [quantumRelAlphaEntropy_of_ker_le
      (h𝒜.ker_genConvexComb_le_genConvexComb hρ hσ hτ hω ht hker₁ hker₂),
    quantumRelAlphaEntropy_of_ker_le hker₁, quantumRelAlphaEntropy_of_ker_le hker₂,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [h𝒜.le_quantumRelAlphaEntropyReal_genConvexComb hρ hσ hτ hω ht hα hker₁ hker₂]

/-- The two-element commuting set `{diag(1, 0), (1/2) • I₂}` is generalized convex. -/
theorem isGeneralizedConvex_pure_maximallyMixed_pair :
    IsGeneralizedConvex
      ({diagonal ![(1 : ℂ), 0], (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)} :
        Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have he₀_eq : (diagonal ![(1 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) = diag2 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
  have hu_eq : (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = diag2 (2⁻¹) (2⁻¹) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Complex.real_smul]
  have he₀_dm : (diag2 1 0).IsDensityMatrix := diag2_isDensityMatrix zero_le_one le_rfl (add_zero 1)
  have hu_dm : (diag2 (2⁻¹) (2⁻¹)).IsDensityMatrix :=
    diag2_isDensityMatrix (by norm_num) (by norm_num) (by norm_num)
  rw [isGeneralizedConvex_iff]
  refine ⟨?_, ?_⟩
  · rintro A (rfl | rfl)
    · rw [Set.mem_ofPred_eq, he₀_eq]; exact he₀_dm
    · rw [Set.mem_ofPred_eq, hu_eq]; exact hu_dm
  · intro A hA B hB t ht
    rw [he₀_eq, hu_eq] at hA hB ⊢
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [genConvexComb_zero (hA.elim (fun h ↦ h ▸ he₀_dm.posSemidef)
        (fun h ↦ h ▸ hu_dm.posSemidef)) (hB.elim (fun h ↦ h ▸ he₀_dm) (fun h ↦ h ▸ hu_dm))]
      exact hB
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [genConvexComb_one (hA.elim (fun h ↦ h ▸ he₀_dm) (fun h ↦ h ▸ hu_dm))
        (hB.elim (fun h ↦ h ▸ he₀_dm.posSemidef) (fun h ↦ h ▸ hu_dm.posSemidef))]
      exact hA
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have htr : ∀ a b : ℝ, RCLike.re (diag2 a b).trace = a + b := fun a b ↦ by
      simp [diag2, Matrix.trace, Fin.sum_univ_two]
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · refine Or.inl ?_
      rw [genConvexComb_def, diag2_rpow zero_le_one le_rfl t,
        diag2_rpow zero_le_one le_rfl (1 - t), diag2_mul, Real.one_rpow, Real.one_rpow,
        Real.zero_rpow ht0.ne', Real.zero_rpow h1t.ne', mul_one, zero_mul, htr, add_zero, inv_one,
        one_smul]
    · refine Or.inl ?_
      have hc : 0 < (2⁻¹ : ℝ) ^ (1 - t) := by positivity
      rw [genConvexComb_def, diag2_rpow zero_le_one le_rfl t,
        diag2_rpow (by norm_num) (by norm_num) (1 - t), diag2_mul, Real.one_rpow,
        Real.zero_rpow ht0.ne', one_mul, zero_mul, htr, add_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Complex.real_smul, hc.ne']
    · refine Or.inl ?_
      have hc : 0 < (2⁻¹ : ℝ) ^ t := by positivity
      rw [genConvexComb_def, diag2_rpow (by norm_num) (by norm_num) t,
        diag2_rpow zero_le_one le_rfl (1 - t), diag2_mul, Real.one_rpow,
        Real.zero_rpow h1t.ne', mul_one, mul_zero, htr, add_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Complex.real_smul, hc.ne']
    · refine Or.inr ?_
      rw [genConvexComb_def, diag2_rpow (by norm_num) (by norm_num) t,
        diag2_rpow (by norm_num) (by norm_num) (1 - t), diag2_mul,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹), add_sub_cancel, Real.rpow_one, htr,
        show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, inv_one, one_smul]
      rfl

/-- Counterexample showing that for `α > 1` (at `α = 2`), the reversed generalized joint
convexity inequality for `quantumRelAlphaEntropy` fails in `EReal` when `ker τ ≤ ker ρ` fails,
even though all generalized-convex membership hypotheses hold. -/
theorem exists_le_quantumRelAlphaEntropy_genConvexComb_counterexample :
    ∃ (𝒜 : Set (Matrix (Fin 2) (Fin 2) ℂ))
      (ρ σ τ ω : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 ∧ IsGeneralizedConvex 𝒜 ∧
      ρ ∈ 𝒜 ∧ σ ∈ 𝒜 ∧ τ ∈ 𝒜 ∧ ω ∈ 𝒜 ∧
      ¬LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      ¬((t : EReal) * quantumRelAlphaEntropy 2 ρ τ +
          ((1 - t : ℝ) : EReal) * quantumRelAlphaEntropy 2 σ ω +
          ((((2 : ℝ) - 1)⁻¹ * Real.log (genConvexNormFactor 2 t ρ σ) +
            Real.log (genConvexNormFactor 2 t τ ω) : ℝ) : EReal) ≤
        quantumRelAlphaEntropy 2 (genConvexComb t ρ σ) (genConvexComb t τ ω)) := by
  let e₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 0]
  let u : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let 𝒜 : Set (Matrix (Fin 2) (Fin 2) ℂ) := {e₀, u}
  have h𝒜 : IsGeneralizedConvex 𝒜 := isGeneralizedConvex_pure_maximallyMixed_pair
  have he₀_eq : e₀ = diag2 1 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, diag2]
  have hu_eq : u = diag2 (2⁻¹) (2⁻¹) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, diag2, Complex.real_smul]
  have htr : ∀ a b : ℝ, RCLike.re (diag2 a b).trace = a + b := fun a b ↦ by
    simp [diag2, Matrix.trace, Fin.sum_univ_two]
  have hm₁ : genConvexComb (2⁻¹) u e₀ = e₀ := by
    have hc : 0 < (2⁻¹ : ℝ) ^ (2⁻¹ : ℝ) := by positivity
    rw [he₀_eq, hu_eq, genConvexComb_def, diag2_rpow (by norm_num) (by norm_num) (2⁻¹ : ℝ),
      diag2_rpow zero_le_one le_rfl (1 - 2⁻¹ : ℝ), diag2_mul, Real.one_rpow,
      Real.zero_rpow (by norm_num), mul_one, mul_zero, htr, add_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Complex.real_smul, hc.ne']
  have hm₂ : genConvexComb (2⁻¹) e₀ u = e₀ := by
    have hc : 0 < (2⁻¹ : ℝ) ^ (1 - 2⁻¹ : ℝ) := by positivity
    rw [he₀_eq, hu_eq, genConvexComb_def, diag2_rpow zero_le_one le_rfl (2⁻¹ : ℝ),
      diag2_rpow (by norm_num) (by norm_num) (1 - 2⁻¹ : ℝ), diag2_mul, Real.one_rpow,
      Real.zero_rpow (by norm_num), one_mul, zero_mul, htr, add_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Complex.real_smul, hc.ne']
  have hnot : ¬LinearMap.ker e₀.mulVecLin ≤ LinearMap.ker u.mulVecLin := by
    intro hle
    have hv : (![0, 1] : Fin 2 → ℂ) ∈ LinearMap.ker e₀.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; ext i; fin_cases i <;> simp [e₀, mulVec_diagonal]
    have huv := congrFun (LinearMap.mem_ker.mp (hle hv)) 1
    simp [u, Complex.real_smul] at huv
  refine ⟨𝒜, u, e₀, e₀, u, 2⁻¹, ⟨by norm_num, by norm_num⟩, h𝒜, Or.inr rfl, Or.inl rfl,
    Or.inl rfl, Or.inr rfl, hnot, ?_⟩
  rw [hm₁, hm₂, quantumRelAlphaEntropy_of_not_ker_le hnot,
    EReal.mul_top_of_pos (by norm_num : (0 : EReal) < (2⁻¹ : ℝ))]
  have hne : (((1 - 2⁻¹ : ℝ) : EReal) * quantumRelAlphaEntropy 2 e₀ u) ≠ ⊥ :=
    (EReal.mul_ne_bot ((1 - 2⁻¹ : ℝ) : EReal) _).mpr
      ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (quantumRelAlphaEntropy_ne_bot 2 e₀ u),
        Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr (by norm_num))⟩
  rw [EReal.top_add_of_ne_bot hne, EReal.top_add_coe, quantumRelAlphaEntropy_of_ker_le le_rfl]
  exact not_le_of_gt (EReal.coe_lt_top _)

end Lemma9

end Papers.arxiv_2604_06908
