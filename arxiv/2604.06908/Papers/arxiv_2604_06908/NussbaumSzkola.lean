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
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Nussbaum–Szkoła Distributions and Quantum Relative `α`-Entropy

This module formalizes Section V (`\label{5sec:NZDistributions}`, lines 1312–1464) of
`arXiv:2604.06908v1` (`Quantum_relative_alpha_enropy.tex`),
verified under standard Lean axioms:

1. Probability distribution property of the Nussbaum–Szkoła (NZ) and `α`-escort NZ distributions
   (`isProbDist_escortNZDistLeft`, `isProbDist_escortNZDistRight`).
2. Csiszár `f`-divergence between the `α`-escort NZ distributions (`classicalFDiv_escortNZ`,
   `classicalFDiv_escortNZ_of_pos`).
3. Escort-ratio divergence generator (`nzDivGenerator`), eigenvalue ratio simplification
   (`nzDivGenerator_escort_ratio`), and the repaired `f`-divergence trace bridge
   (`classicalFDiv_nzDivGenerator_escortNZ`).
4. Repaired escort NZ representation of quantum relative `α`-entropy
   (`quantumRelAlphaEntropyReal_eq_escortNZ_fDiv`), exact reduction to `J_α(P ‖ Q)` when basis
   overlaps lie in `{0, 1}` and for commuting positive semidefinite matrices
   (`quantumRelAlphaEntropyReal_eq_classicalRelAlphaEntropyReal_nz_of_overlap_zero_or_one`,
   `quantumRelAlphaEntropy_eq_classicalRelAlphaEntropy_nz_of_overlap_zero_or_one`,
   `PosSemidef.exists_nz_eq_quantumRelAlphaEntropy_of_commute`), and an explicit non-commuting
   rational `2 × 2` counterexample refuting the unguarded equality `S_α(ρ ‖ σ) = J_α(P ‖ Q)`
   (`exists_theorem16_noncommuting_counterexample`).
5. Classical relative `α`-entropy non-negativity and faithfulness
   (`classicalRelAlphaEntropyReal_nonneg`, `classicalRelAlphaEntropyReal_eq_zero_iff`), bridge
   inequalities (`escortNZ_fDiv_bridge_nonneg`), and deduction of quantum non-negativity and
   faithfulness via the escort NZ representation
   (`IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg_of_escortNZ`,
   `IsDensityMatrix.quantumRelAlphaEntropy_nonneg_of_escortNZ`,
   `IsDensityMatrix.quantumRelAlphaEntropyReal_eq_zero_iff_of_escortNZ`,
   `IsDensityMatrix.quantumRelAlphaEntropy_eq_zero_iff_of_escortNZ`, consistent with
   `Properties.lean`).

## Main declarations

- `Papers.arxiv_2604_06908.IsSpectralDecomp.isProbDist_escortNZDistLeft`,
  `Papers.arxiv_2604_06908.IsSpectralDecomp.isProbDist_escortNZDistRight`.
- `Papers.arxiv_2604_06908.IsSpectralDecomp.classicalFDiv_escortNZ`,
  `Papers.arxiv_2604_06908.IsSpectralDecomp.classicalFDiv_escortNZ_of_pos`.
- `Papers.arxiv_2604_06908.nzDivGenerator`,
  `Papers.arxiv_2604_06908.nzDivGenerator_escort_ratio`,
  `Papers.arxiv_2604_06908.IsSpectralDecomp.classicalFDiv_nzDivGenerator_escortNZ`.
- `Papers.arxiv_2604_06908.IsSpectralDecomp.quantumRelAlphaEntropyReal_eq_escortNZ_fDiv`,
  `Papers.arxiv_2604_06908.IsSpectralDecomp.quantumRelAlphaEntropy_eq_escortNZ_fDiv`,
  `IsSpectralDecomp` overlap-`{0, 1}` reductions
  (`quantumRelAlphaEntropyReal_eq_classicalRelAlphaEntropyReal_nz_of_overlap_zero_or_one`,
  `quantumRelAlphaEntropy_eq_classicalRelAlphaEntropy_nz_of_overlap_zero_or_one`),
  `Papers.arxiv_2604_06908.PosSemidef.exists_nz_eq_quantumRelAlphaEntropy_of_commute`,
  `Papers.arxiv_2604_06908.exists_theorem16_noncommuting_counterexample`.
- `Papers.arxiv_2604_06908.classicalRelAlphaEntropyReal_nonneg`,
  `Papers.arxiv_2604_06908.classicalRelAlphaEntropyReal_eq_zero_iff`,
  `Papers.arxiv_2604_06908.escortNZ_fDiv_bridge_nonneg`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg_of_escortNZ`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.quantumRelAlphaEntropy_nonneg_of_escortNZ`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.quantumRelAlphaEntropyReal_eq_zero_iff_of_escortNZ`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.quantumRelAlphaEntropy_eq_zero_iff_of_escortNZ`.

## Source correspondence

`Quantum_relative_alpha_enropy.tex`, Section V
(`\label{5sec:NZDistributions}`, lines 1312–1464):
- Remark 9 (lines 1325–1350): `IsSpectralDecomp.isProbDist_escortNZDistLeft`,
  `IsSpectralDecomp.isProbDist_escortNZDistRight` (and density-matrix specializations).
- Lemma 15 (`\label{Lemma3}`, eq `\eqref{fdivNZ}`, lines 1351–1370):
  `IsSpectralDecomp.classicalFDiv_escortNZ`, `IsSpectralDecomp.classicalFDiv_escortNZ_of_pos`.
- Remark 10 (`\label{Remark:fconnection}`, eq `\eqref{jonesin2015}`, lines 1373–1422):
  `nzDivGenerator`, `nzDivGenerator_escort_ratio`,
  `IsSpectralDecomp.classicalFDiv_nzDivGenerator_escortNZ`.
- Theorem 16 (`\label{1:Theorem7}`, lines 1424–1460):
  `IsSpectralDecomp.quantumRelAlphaEntropyReal_eq_escortNZ_fDiv`,
  `IsSpectralDecomp.quantumRelAlphaEntropy_eq_escortNZ_fDiv`,
  `quantumRelAlphaEntropyReal_eq_classicalRelAlphaEntropyReal_nz_of_overlap_zero_or_one`,
  `quantumRelAlphaEntropy_eq_classicalRelAlphaEntropy_nz_of_overlap_zero_or_one`,
  `PosSemidef.exists_nz_eq_quantumRelAlphaEntropy_of_commute`,
  `exists_theorem16_noncommuting_counterexample`.
- Remark 11 (lines 1462–1464): `classicalRelAlphaEntropyReal_nonneg`,
  `classicalRelAlphaEntropyReal_eq_zero_iff`, `escortNZ_fDiv_bridge_nonneg`,
  `IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg_of_escortNZ`,
  `IsDensityMatrix.quantumRelAlphaEntropy_nonneg_of_escortNZ`,
  `IsDensityMatrix.quantumRelAlphaEntropyReal_eq_zero_iff_of_escortNZ`,
  `IsDensityMatrix.quantumRelAlphaEntropy_eq_zero_iff_of_escortNZ`.

## Formalization Notes

1. In Section V (`\label{1:Theorem7}`, lines 1424–1433), the claimed equality
   `S_α(ρ ‖ σ) = J_α(P ‖ Q)` between quantum relative `α`-entropy and classical relative
   `α`-entropy of the un-escorted NZ distributions `P, Q` fails for general non-commuting
   density matrices (`exists_theorem16_noncommuting_counterexample`): the escort NZ distributions
   `P^{(α)}, Q^{(α)}` carry the squared overlap `|⟨x_i|y_j⟩|²` rather than `|⟨x_i|y_j⟩|^{2α}`.
   The equality holds whenever `|⟨x_i|y_j⟩|² ∈ {0, 1}` (in particular for commuting states),
   while for general states `S_α(ρ ‖ σ)` equals the `f`-divergence representation in terms of
   `escortNZDistLeft` and `escortNZDistRight` (`quantumRelAlphaEntropyReal_eq_escortNZ_fDiv`).
2. In the proof of `\label{1:Theorem7}` (line 1444 of the source), subtracting the constant `1`
   drops the outer sum over `i` and the overlap factor `|⟨x_i|y_j⟩|²`, writing
   `∑_{j : ⟨x_i|y_j⟩ ≠ 0} q_j^α / Tr(σ^α) = 1`; the repaired calculation sums over both
   indices `∑_i ∑_j (q_j^α / re Tr(σ^α)) * ‖⟪x_i, y_j⟫‖² = 1` via Parseval's identity
   (`classicalFDiv_nzDivGenerator_escortNZ`).
-/

public section

namespace Papers.arxiv_2604_06908

open Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder

private lemma isDensityMatrix_ne_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) : ρ ≠ 0 := by
  rintro rfl
  have htr := hρ.trace
  simp at htr

/-! ### Probability Distribution Property of Escort NZ Distributions -/

section EscortNZProbDist

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Under a spectral decomposition of a density matrix `ρ`, its eigenvalue vector `p` forms a
finite probability distribution. -/
theorem IsSpectralDecomp.isProbDist_of_isDensityMatrix
    {ρ : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hρ : ρ.IsDensityMatrix) :
    ProbabilityTheory.IsProbDist p := by
  refine ⟨hx.nonneg, ?_⟩
  rw [← hx.re_trace_eq_sum, hρ.re_trace]

/-- Under a spectral decomposition of a nonzero matrix `ρ`, the classical `α`-escort of its
eigenvalues `p` is a finite probability distribution for every `α : ℝ`. -/
theorem IsSpectralDecomp.isProbDist_classicalEscort
    {ρ : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hρ0 : ρ ≠ 0) (α : ℝ) :
    ProbabilityTheory.IsProbDist (classicalEscort α p) := by
  have hpos : 0 < ∑ i, p i ^ α := by
    rw [← hx.re_trace_rpow_eq_sum α]
    exact re_trace_rpow_pos_of_posSemidef_ne_zero hx.posSemidef hρ0 α
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [classicalEscort_apply]
    exact div_nonneg (Real.rpow_nonneg (hx.nonneg i) α) hpos.le
  · simp only [classicalEscort_apply, ← Finset.sum_div]
    exact div_self hpos.ne'

/-- For a nonzero positive semidefinite matrix `ρ` with spectral decomposition `(p, x)`, the left
`α`-escort NZ distribution is a probability distribution on `n × n`. -/
theorem IsSpectralDecomp.isProbDist_escortNZDistLeft
    {ρ : Matrix n n 𝕜} {p : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hρ0 : ρ ≠ 0) (α : ℝ) :
    ProbabilityTheory.IsProbDist (escortNZDistLeft α ρ p x y) := by
  rw [escortNZDistLeft_eq_nzDistLeft_classicalEscort α (hx.re_trace_rpow_eq_sum α) x y]
  exact isProbDist_nzDistLeft (hx.isProbDist_classicalEscort hρ0 α) x y

/-- For a nonzero positive semidefinite matrix `σ` with spectral decomposition `(q, y)`, the right
`α`-escort NZ distribution is a probability distribution on `n × n`. -/
theorem IsSpectralDecomp.isProbDist_escortNZDistRight
    {σ : Matrix n n 𝕜} {q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hy : IsSpectralDecomp σ q y) (hσ0 : σ ≠ 0) (α : ℝ) :
    ProbabilityTheory.IsProbDist (escortNZDistRight α σ q x y) := by
  rw [escortNZDistRight_eq_nzDistRight_classicalEscort α (hy.re_trace_rpow_eq_sum α) x y]
  exact isProbDist_nzDistRight (hy.isProbDist_classicalEscort hσ0 α) x y

/-- Density-matrix specialization of `isProbDist_nzDistLeft`. -/
theorem IsSpectralDecomp.isProbDist_nzDistLeft_of_isDensityMatrix
    {ρ : Matrix n n 𝕜} {p : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hρ : ρ.IsDensityMatrix) :
    ProbabilityTheory.IsProbDist (nzDistLeft p x y) :=
  isProbDist_nzDistLeft (hx.isProbDist_of_isDensityMatrix hρ) x y

/-- Density-matrix specialization of `isProbDist_nzDistRight`. -/
theorem IsSpectralDecomp.isProbDist_nzDistRight_of_isDensityMatrix
    {σ : Matrix n n 𝕜} {q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hy : IsSpectralDecomp σ q y) (hσ : σ.IsDensityMatrix) :
    ProbabilityTheory.IsProbDist (nzDistRight q x y) :=
  isProbDist_nzDistRight (hy.isProbDist_of_isDensityMatrix hσ) x y

/-- Density-matrix specialization of `IsSpectralDecomp.isProbDist_escortNZDistLeft`. -/
theorem IsSpectralDecomp.isProbDist_escortNZDistLeft_of_isDensityMatrix
    {ρ : Matrix n n 𝕜} {p : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hρ : ρ.IsDensityMatrix) (α : ℝ) :
    ProbabilityTheory.IsProbDist (escortNZDistLeft α ρ p x y) :=
  hx.isProbDist_escortNZDistLeft (isDensityMatrix_ne_zero hρ) α

/-- Density-matrix specialization of `IsSpectralDecomp.isProbDist_escortNZDistRight`. -/
theorem IsSpectralDecomp.isProbDist_escortNZDistRight_of_isDensityMatrix
    {σ : Matrix n n 𝕜} {q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hy : IsSpectralDecomp σ q y) (hσ : σ.IsDensityMatrix) (α : ℝ) :
    ProbabilityTheory.IsProbDist (escortNZDistRight α σ q x y) :=
  hy.isProbDist_escortNZDistRight (isDensityMatrix_ne_zero hσ) α

end EscortNZProbDist

/-! ### Classical `f`-Divergence Between Escort NZ Distributions -/

section EscortNZFDiv

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Classical `f`-divergence between the `α`-escort NZ distributions of `ρ` and `σ` for `0 < α`
and nonzero `σ`. -/
theorem IsSpectralDecomp.classicalFDiv_escortNZ
    {α : ℝ} (hα : 0 < α) {ρ σ : Matrix n n 𝕜} (hσ0 : σ ≠ 0) {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) (f : ℝ → ℝ) :
    classicalFDiv f (escortNZDistLeft α ρ p x y) (escortNZDistRight α σ q x y) =
      let _ : DecidableEq 𝕜 := Classical.decEq 𝕜
      let _ : DecidableEq ℝ := Classical.decEq ℝ
      ∑ i, ∑ j, if ⟪x i, y j⟫_𝕜 = 0 ∨ q j = 0 then 0 else
        f (classicalEscort α p i / classicalEscort α q j) *
          classicalEscort α q j * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
  classical
  have hB : 0 < ∑ k, q k ^ α := by
    rw [← hy.re_trace_rpow_eq_sum α]
    exact re_trace_rpow_pos_of_posSemidef_ne_zero hy.posSemidef hσ0 α
  rw [escortNZDistLeft_eq_nzDistLeft_classicalEscort α (hx.re_trace_rpow_eq_sum α) x y,
    escortNZDistRight_eq_nzDistRight_classicalEscort α (hy.re_trace_rpow_eq_sum α) x y,
    classicalFDiv_def, Fintype.sum_prod_type]
  dsimp only
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hQ_eq :
      nzDistRight (classicalEscort α q) x y (i, j) =
        classicalEscort α q j * ‖⟪x i, y j⟫_𝕜‖ ^ 2 :=
    nzDistRight_apply _ _ _ _
  have hzero_iff :
      nzDistRight (classicalEscort α q) x y (i, j) = 0 ↔ ⟪x i, y j⟫_𝕜 = 0 ∨ q j = 0 := by
    rw [hQ_eq, mul_eq_zero, classicalEscort_apply, div_eq_zero_iff,
      Real.rpow_eq_zero (hy.nonneg j) hα.ne', or_iff_left hB.ne', pow_eq_zero_iff two_ne_zero,
      norm_eq_zero, or_comm]
  by_cases hcond : ⟪x i, y j⟫_𝕜 = 0 ∨ q j = 0
  · split_ifs with h1
    · rfl
    · exact absurd (hzero_iff.mpr hcond) h1
  · split_ifs with h1
    · exact absurd (hzero_iff.mp h1) hcond
    · push Not at hcond
      have hM_ne : ‖⟪x i, y j⟫_𝕜‖ ^ 2 ≠ 0 := by
        simp [hcond.1]
      rw [nzDistLeft_apply, hQ_eq, mul_div_mul_right _ _ hM_ne]
      ring

/-- Simplified `f`-divergence formula for `α`-escort NZ distributions when all eigenvalues `q j`
of `σ` are strictly positive. -/
theorem IsSpectralDecomp.classicalFDiv_escortNZ_of_pos
    {α : ℝ} (hα : 0 < α) {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hq : ∀ j, 0 < q j) (f : ℝ → ℝ) :
    classicalFDiv f (escortNZDistLeft α ρ p x y) (escortNZDistRight α σ q x y) =
      let _ : DecidableEq 𝕜 := Classical.decEq 𝕜
      ∑ i, ∑ j, if ⟪x i, y j⟫_𝕜 = 0 then 0 else
        f (classicalEscort α p i / classicalEscort α q j) *
          classicalEscort α q j * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
  classical
  by_cases hn : Nonempty n
  · obtain ⟨j₀⟩ := hn
    have hσ0 : σ ≠ 0 := by
      intro h0
      have hsum : ∑ j, q j = 0 := by
        rw [← hy.re_trace_eq_sum, h0, trace_zero, map_zero]
      have hle : q j₀ ≤ ∑ j, q j :=
        Finset.single_le_sum (fun j _ ↦ hy.nonneg j) (Finset.mem_univ j₀)
      linarith [hq j₀]
    rw [hx.classicalFDiv_escortNZ hα hσ0 hy f]
    dsimp only
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [(hq j).ne']
  · have hempty : IsEmpty n := not_nonempty_iff.mp hn
    rw [classicalFDiv_def]
    dsimp only
    simp

end EscortNZFDiv

/-! ### Escort-Ratio Generator and Repaired Trace Bridge -/

section GeneratorAndBridge

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Csiszár `f`-divergence generator `f(x) = sgn((1 - α) / α) * (x^(1 / α) - 1)` connecting
`α`-escort distributions with relative `α`-entropy. -/
noncomputable def nzDivGenerator (α x : ℝ) : ℝ :=
  Real.sign ((1 - α) / α) * (x ^ (1 / α) - 1)

/-- Unapplied definitional expansion of `nzDivGenerator`. -/
theorem nzDivGenerator_def (α : ℝ) :
    nzDivGenerator α = fun x ↦ Real.sign ((1 - α) / α) * (x ^ (1 / α) - 1) := by
  rfl

/-- Pointwise definitional expansion of `nzDivGenerator`. -/
@[simp]
theorem nzDivGenerator_apply (α x : ℝ) :
    nzDivGenerator α x = Real.sign ((1 - α) / α) * (x ^ (1 / α) - 1) := by
  rfl

/-- At `x = 1`, `nzDivGenerator α` vanishes for every `α : ℝ`. -/
theorem nzDivGenerator_one (α : ℝ) : nzDivGenerator α 1 = 0 := by
  simp [nzDivGenerator_apply]

private lemma sign_one_sub_div_mul_self {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    Real.sign ((1 - α) / α) * Real.sign ((1 - α) / α) = 1 := by
  rcases hα1.lt_or_gt with hlt | hgt
  · have hs : Real.sign ((1 - α) / α) = 1 :=
      Real.sign_of_pos (div_pos (sub_pos.mpr hlt) hα)
    rw [hs, mul_one]
  · have hs : Real.sign ((1 - α) / α) = -1 :=
      Real.sign_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hgt) hα)
    rw [hs]
    norm_num

private lemma sign_one_sub_div_ne_zero {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    Real.sign ((1 - α) / α) ≠ 0 := by
  intro h0
  have hsq := sign_one_sub_div_mul_self hα hα1
  rw [h0, zero_mul] at hsq
  norm_num at hsq

private lemma escort_ratio_rpow {α a b A B : ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) :
    ((a ^ α / A) / (b ^ α / B)) ^ (1 / α) = a / b * (B / A) ^ (1 / α) := by
  have h1 : (a ^ α / A) / (b ^ α / B) = (a ^ α / b ^ α) * (B / A) := by
    field_simp [hA.ne', hB.ne', (Real.rpow_pos_of_pos hb α).ne']
  rw [h1,
    Real.mul_rpow (div_nonneg (Real.rpow_nonneg ha α) (Real.rpow_nonneg hb.le α))
      (div_nonneg hB.le hA.le),
    Real.div_rpow (Real.rpow_nonneg ha α) (Real.rpow_nonneg hb.le α),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb.le, mul_one_div_cancel hα.ne',
    Real.rpow_one, Real.rpow_one]

private lemma sign_mul_nzDivGenerator_ratio_mul {α a b A B : ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1) (ha : 0 ≤ a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) :
    Real.sign ((1 - α) / α) *
        (nzDivGenerator α ((a ^ α / A) / (b ^ α / B)) * (b ^ α / B)) =
      a * b ^ (α - 1) * (A ^ (-(1 / α)) * B ^ (-((α - 1) / α))) - b ^ α / B := by
  have hs := sign_one_sub_div_mul_self hα hα1
  have hpow :
      ((a ^ α / A) / (b ^ α / B)) ^ (1 / α) = a / b * (B / A) ^ (1 / α) :=
    escort_ratio_rpow hα ha hb hA hB
  have hsmul :
      Real.sign ((1 - α) / α) *
          (nzDivGenerator α ((a ^ α / A) / (b ^ α / B)) * (b ^ α / B)) =
        (a / b * (B / A) ^ (1 / α) - 1) * (b ^ α / B) := by
    rw [nzDivGenerator_apply, hpow]
    calc
      Real.sign ((1 - α) / α) *
          (Real.sign ((1 - α) / α) * (a / b * (B / A) ^ (1 / α) - 1) * (b ^ α / B)) =
          (Real.sign ((1 - α) / α) * Real.sign ((1 - α) / α)) *
            (a / b * (B / A) ^ (1 / α) - 1) * (b ^ α / B) := by ring
      _ = (a / b * (B / A) ^ (1 / α) - 1) * (b ^ α / B) := by rw [hs, one_mul]
  have hb_pow : b⁻¹ * b ^ α = b ^ (α - 1) := by
    rw [← Real.rpow_neg_one b, ← Real.rpow_add hb, neg_add_eq_sub]
  have hBA_pow :
      (B / A) ^ (1 / α) / B = A ^ (-(1 / α)) * B ^ (-((α - 1) / α)) := by
    rw [Real.div_rpow hB.le hA.le, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hA.le,
      ← Real.rpow_neg_one B, mul_right_comm _ (A ^ _), ← Real.rpow_add hB,
      mul_comm (B ^ _),
      show (1 / α + -1 : ℝ) = -((α - 1) / α) by field_simp [hα.ne']; ring]
  rw [hsmul]
  calc
    (a / b * (B / A) ^ (1 / α) - 1) * (b ^ α / B) =
        a * (b⁻¹ * b ^ α) * ((B / A) ^ (1 / α) / B) - b ^ α / B := by ring
    _ = a * b ^ (α - 1) * (A ^ (-(1 / α)) * B ^ (-((α - 1) / α))) - b ^ α / B := by
        rw [hb_pow, hBA_pow]

/-- Evaluation of `nzDivGenerator α` on the ratio `classicalEscort α p i / classicalEscort α q j`
of escort eigenvalues. -/
theorem nzDivGenerator_escort_ratio
    {α : ℝ} (hα : 0 < α) {ρ σ : Matrix n n 𝕜} (hρ0 : ρ ≠ 0) (hσ0 : σ ≠ 0)
    {p q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    {i j : n} (hqj : 0 < q j) :
    nzDivGenerator α (classicalEscort α p i / classicalEscort α q j) =
      Real.sign ((1 - α) / α) *
        (p i / q j * (RCLike.re (σ ^ α).trace / RCLike.re (ρ ^ α).trace) ^ (1 / α) - 1) := by
  have hA : 0 < RCLike.re (ρ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hx.posSemidef hρ0 α
  have hB : 0 < RCLike.re (σ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hy.posSemidef hσ0 α
  rw [nzDivGenerator_apply, classicalEscort_apply, classicalEscort_apply,
    ← hx.re_trace_rpow_eq_sum α, ← hy.re_trace_rpow_eq_sum α,
    escort_ratio_rpow hα (hx.nonneg i) hqj hA hB]

/-- Under kernel inclusion `ker σ ≤ ker ρ` and `0 < α`, absolute continuity passes to the
`α`-escort NZ distributions: `Q^{(α)}(i, j) = 0 → P^{(α)}(i, j) = 0`. -/
theorem IsSpectralDecomp.escortNZDistLeft_eq_zero_of_escortNZDistRight_eq_zero
    {α : ℝ} (hα : 0 < α) {ρ σ : Matrix n n 𝕜}
    {p q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    {ij : n × n} (hq0 : escortNZDistRight α σ q x y ij = 0) :
    escortNZDistLeft α ρ p x y ij = 0 := by
  rcases ij with ⟨i, j⟩
  rw [escortNZDistRight_apply, mul_eq_zero] at hq0
  rcases hq0 with hq_div | hM0
  · rw [div_eq_zero_iff] at hq_div
    rcases hq_div with hqpow | hB0
    · have hqj : q j = 0 := (Real.rpow_eq_zero (hy.nonneg j) hα.ne').mp hqpow
      by_cases hij : ⟪x i, y j⟫_𝕜 = 0
      · simp [escortNZDistLeft_apply, hij]
      · have hpi : p i = 0 :=
          eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hij hqj
        simp [escortNZDistLeft_apply, hpi, Real.zero_rpow hα.ne']
    · have hσ0 : σ = 0 := by
        by_contra hne
        exact (re_trace_rpow_pos_of_posSemidef_ne_zero hy.posSemidef hne α).ne' hB0
      have hρ0 : ρ = 0 := by
        by_contra hne
        exact absurd hσ0 (ne_zero_of_ne_zero_of_ker_le hne hker)
      have hp0 : ∀ k, p k = 0 := fun k ↦ by
        have hk := hx.toEuclideanLin_apply k
        rw [hρ0] at hk
        simp only [map_zero] at hk
        have hxk_ne : x k ≠ 0 := by
          intro h0
          have h1 := x.norm_eq_one k
          simp [h0] at h1
        exact RCLike.ofReal_eq_zero.mp ((smul_eq_zero.mp hk.symm).resolve_right hxk_ne)
      have hA0 : RCLike.re (ρ ^ α).trace = 0 := by
        rw [hx.re_trace_rpow_eq_sum α]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hp0 k, Real.zero_rpow hα.ne']
      simp [escortNZDistLeft_apply, hA0]
  · simp [escortNZDistLeft_apply, hM0]

/-- Repaired `f`-divergence bridge for `α`-escort NZ distributions:
`sgn((1 - α) / α) * D_{nzDivGenerator α}(P^{(α)} ‖ Q^{(α)}) + 1` equals
`re Tr(ρ σ^(α - 1)) * (re Tr(ρ^α))^(-1/α) * (re Tr(σ^α))^(-(α - 1)/α)`. -/
theorem IsSpectralDecomp.classicalFDiv_nzDivGenerator_escortNZ
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜} (hρ0 : ρ ≠ 0)
    {p q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Real.sign ((1 - α) / α) *
        classicalFDiv (nzDivGenerator α) (escortNZDistLeft α ρ p x y)
          (escortNZDistRight α σ q x y) + 1 =
      RCLike.re (ρ * σ ^ (α - 1)).trace *
        (RCLike.re (ρ ^ α).trace) ^ (-(1 / α)) *
        (RCLike.re (σ ^ α).trace) ^ (-((α - 1) / α)) := by
  classical
  have hσ0 : σ ≠ 0 := ne_zero_of_ne_zero_of_ker_le hρ0 hker
  have hA : 0 < RCLike.re (ρ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hx.posSemidef hρ0 α
  have hB : 0 < RCLike.re (σ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hy.posSemidef hσ0 α
  have hterm (i j : n) :
      (if ⟪x i, y j⟫_𝕜 = 0 ∨ q j = 0 then (0 : ℝ) else
        Real.sign ((1 - α) / α) *
          (nzDivGenerator α (classicalEscort α p i / classicalEscort α q j) *
            classicalEscort α q j * ‖⟪x i, y j⟫_𝕜‖ ^ 2)) =
        p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 *
          ((RCLike.re (ρ ^ α).trace) ^ (-(1 / α)) *
            (RCLike.re (σ ^ α).trace) ^ (-((α - 1) / α))) -
          q j ^ α / RCLike.re (σ ^ α).trace * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
    by_cases hcond : ⟪x i, y j⟫_𝕜 = 0 ∨ q j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      rcases hcond with hij0 | hqj0
      · simp [hij0]
      · have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
        simp [hqj0, Real.zero_rpow hα1_ne, Real.zero_rpow hα.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      push Not at hcond
      have hqj_pos : 0 < q j := lt_of_le_of_ne (hy.nonneg j) (Ne.symm hcond.2)
      have hcore := sign_mul_nzDivGenerator_ratio_mul hα hα1 (hx.nonneg i) hqj_pos hA hB
      rw [classicalEscort_apply, classicalEscort_apply, ← hx.re_trace_rpow_eq_sum α,
        ← hy.re_trace_rpow_eq_sum α]
      calc
        Real.sign ((1 - α) / α) *
            (nzDivGenerator α ((p i ^ α / RCLike.re (ρ ^ α).trace) /
                (q j ^ α / RCLike.re (σ ^ α).trace)) *
              (q j ^ α / RCLike.re (σ ^ α).trace) * ‖⟪x i, y j⟫_𝕜‖ ^ 2) =
            (Real.sign ((1 - α) / α) *
              (nzDivGenerator α ((p i ^ α / RCLike.re (ρ ^ α).trace) /
                  (q j ^ α / RCLike.re (σ ^ α).trace)) *
                (q j ^ α / RCLike.re (σ ^ α).trace))) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by ring
        _ = (p i * q j ^ (α - 1) *
              ((RCLike.re (ρ ^ α).trace) ^ (-(1 / α)) *
                (RCLike.re (σ ^ α).trace) ^ (-((α - 1) / α))) -
              q j ^ α / RCLike.re (σ ^ α).trace) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by rw [hcore]
        _ = p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 *
              ((RCLike.re (ρ ^ α).trace) ^ (-(1 / α)) *
                (RCLike.re (σ ^ α).trace) ^ (-((α - 1) / α))) -
              q j ^ α / RCLike.re (σ ^ α).trace * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by ring
  have hsum_one :
      ∑ i, ∑ j, q j ^ α / RCLike.re (σ ^ α).trace * ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1 := by
    rw [Finset.sum_comm]
    have hcol (j : n) :
        ∑ i, q j ^ α / RCLike.re (σ ^ α).trace * ‖⟪x i, y j⟫_𝕜‖ ^ 2 =
          q j ^ α / RCLike.re (σ ^ α).trace := by
      rw [← Finset.mul_sum]
      simpa [overlapMatrix_apply] using
        congrArg (fun t ↦ q j ^ α / RCLike.re (σ ^ α).trace * t) (sum_overlapMatrix_left x y j)
    simp_rw [hcol, ← Finset.sum_div, ← hy.re_trace_rpow_eq_sum α]
    exact div_self hB.ne'
  rw [hx.classicalFDiv_escortNZ hα hσ0 hy (nzDivGenerator α)]
  dsimp only
  simp_rw [Finset.mul_sum, mul_ite, mul_zero, hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← re_trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy α, hsum_one]
  ring

end GeneratorAndBridge

/-! ### Repaired Theorem 16, Overlap `{0, 1}` Reduction, and Non-Commuting Counterexample -/

section Theorem16

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Repaired representation of `quantumRelAlphaEntropyReal` as the `f`-divergence of the
`α`-escort NZ distributions with generator `nzDivGenerator α`. -/
theorem IsSpectralDecomp.quantumRelAlphaEntropyReal_eq_escortNZ_fDiv
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜} (hρ0 : ρ ≠ 0)
    {p q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropyReal α ρ σ =
      α / (1 - α) * Real.log (Real.sign ((1 - α) / α) *
        classicalFDiv (nzDivGenerator α) (escortNZDistLeft α ρ p x y)
          (escortNZDistRight α σ q x y) + 1) := by
  rw [quantumRelAlphaEntropyReal_eq_trace_rpow hα hα1 hx.posSemidef hρ0 hy.posSemidef hker,
    hx.classicalFDiv_nzDivGenerator_escortNZ hα hα1 hρ0 hy hker]

/-- Extended-real version of `IsSpectralDecomp.quantumRelAlphaEntropyReal_eq_escortNZ_fDiv` on
the support-dominated branch `ker σ ≤ ker ρ`. -/
theorem IsSpectralDecomp.quantumRelAlphaEntropy_eq_escortNZ_fDiv
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜} (hρ0 : ρ ≠ 0)
    {p q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropy α ρ σ =
      ((α / (1 - α) * Real.log (Real.sign ((1 - α) / α) *
        classicalFDiv (nzDivGenerator α) (escortNZDistLeft α ρ p x y)
          (escortNZDistRight α σ q x y) + 1) : ℝ) : EReal) := by
  rw [quantumRelAlphaEntropy_of_ker_le hker,
    hx.quantumRelAlphaEntropyReal_eq_escortNZ_fDiv hα hα1 hρ0 hy hker]

private lemma rpow_overlap_eq_self {α m : ℝ} (hα : 0 < α) (hm : m = 0 ∨ m = 1) :
    m ^ α = m := by
  rcases hm with rfl | rfl
  · exact Real.zero_rpow hα.ne'
  · exact Real.one_rpow α

/-- When all eigenbasis overlaps satisfy `‖⟪x i, y j⟫‖² ∈ {0, 1}` and `0 < α`, the left escort
NZ distribution coincides with the classical escort of `nzDistLeft p x y`. -/
theorem IsSpectralDecomp.escortNZDistLeft_eq_classicalEscort_nzDistLeft_of_overlap_zero_or_one
    {α : ℝ} (hα : 0 < α) {ρ : Matrix n n 𝕜} {p : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x)
    (hoverlap : ∀ i j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 0 ∨ ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1) :
    escortNZDistLeft α ρ p x y = classicalEscort α (nzDistLeft p x y) := by
  ext ⟨i, j⟩
  rw [escortNZDistLeft_apply, classicalEscort_apply, Fintype.sum_prod_type]
  dsimp only
  have hnum : (nzDistLeft p x y (i, j)) ^ α = p i ^ α * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
    rw [nzDistLeft_apply, Real.mul_rpow (hx.nonneg i) (sq_nonneg _),
      rpow_overlap_eq_self hα (hoverlap i j)]
  have hden :
      ∑ a, ∑ b, (nzDistLeft p x y (a, b)) ^ α = RCLike.re (ρ ^ α).trace := by
    have hterm (a b : n) :
        (nzDistLeft p x y (a, b)) ^ α = p a ^ α * ‖⟪x a, y b⟫_𝕜‖ ^ 2 := by
      rw [nzDistLeft_apply, Real.mul_rpow (hx.nonneg a) (sq_nonneg _),
        rpow_overlap_eq_self hα (hoverlap a b)]
    simp_rw [hterm, ← Finset.mul_sum]
    have hrow (a : n) : ∑ b, ‖⟪x a, y b⟫_𝕜‖ ^ 2 = 1 := by
      simpa [overlapMatrix_apply] using sum_overlapMatrix_right x y a
    simp_rw [hrow, mul_one, hx.re_trace_rpow_eq_sum α]
  rw [hnum, hden]
  ring

/-- When all eigenbasis overlaps satisfy `‖⟪x i, y j⟫‖² ∈ {0, 1}` and `0 < α`, the right escort
NZ distribution coincides with the classical escort of `nzDistRight q x y`. -/
theorem IsSpectralDecomp.escortNZDistRight_eq_classicalEscort_nzDistRight_of_overlap_zero_or_one
    {α : ℝ} (hα : 0 < α) {σ : Matrix n n 𝕜} {q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hy : IsSpectralDecomp σ q y)
    (hoverlap : ∀ i j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 0 ∨ ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1) :
    escortNZDistRight α σ q x y = classicalEscort α (nzDistRight q x y) := by
  ext ⟨i, j⟩
  rw [escortNZDistRight_apply, classicalEscort_apply, Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  have hnum : (nzDistRight q x y (i, j)) ^ α = q j ^ α * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
    rw [nzDistRight_apply, Real.mul_rpow (hy.nonneg j) (sq_nonneg _),
      rpow_overlap_eq_self hα (hoverlap i j)]
  have hden :
      ∑ b, ∑ a, (nzDistRight q x y (a, b)) ^ α = RCLike.re (σ ^ α).trace := by
    have hterm (a b : n) :
        (nzDistRight q x y (a, b)) ^ α = q b ^ α * ‖⟪x a, y b⟫_𝕜‖ ^ 2 := by
      rw [nzDistRight_apply, Real.mul_rpow (hy.nonneg b) (sq_nonneg _),
        rpow_overlap_eq_self hα (hoverlap a b)]
    simp_rw [hterm, ← Finset.mul_sum]
    have hcol (b : n) : ∑ a, ‖⟪x a, y b⟫_𝕜‖ ^ 2 = 1 := by
      simpa [overlapMatrix_apply] using sum_overlapMatrix_left x y b
    simp_rw [hcol, mul_one, hy.re_trace_rpow_eq_sum α]
  rw [hnum, hden]
  ring

/-- Under `IsSpectralDecomp ρ p x` and `IsSpectralDecomp σ q y`, kernel inclusion
`ker σ ≤ ker ρ` is equivalent to classical absolute continuity of `nzDistLeft p x y` with
respect to `nzDistRight q x y`. -/
theorem IsSpectralDecomp.ker_le_iff_nzDistRight_eq_zero_imp
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) :
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ↔
      ∀ ij : n × n, nzDistRight q x y ij = 0 → nzDistLeft p x y ij = 0 := by
  rw [← IsHermitian.supportSubspace_le_iff_ker_mulVecLin_le hx.isHermitian hy.isHermitian,
    supportSubspace_le_iff_eigenval_inner_eq_zero hx hy]
  constructor
  · intro h ⟨i, j⟩ hq0
    rw [nzDistRight_apply, mul_eq_zero] at hq0
    rcases hq0 with hqj | hij
    · by_cases hpi : p i = 0
      · simp [nzDistLeft_apply, hpi]
      · simp [nzDistLeft_apply, h i j hpi hqj]
    · simp [nzDistLeft_apply, hij]
  · intro h i j hpi hqj
    have hq0 : nzDistRight q x y (i, j) = 0 := by simp [nzDistRight_apply, hqj]
    have hp0 := h (i, j) hq0
    rw [nzDistLeft_apply, mul_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at hp0
    exact hp0.resolve_left hpi

namespace IsSpectralDecomp

/-- Exact reduction of `quantumRelAlphaEntropyReal` to `classicalRelAlphaEntropyReal` of the
un-escorted NZ distributions whenever all eigenbasis overlaps satisfy `‖⟪x i, y j⟫‖² ∈ {0, 1}`
and `0 < α`. -/
theorem
    quantumRelAlphaEntropyReal_eq_classicalRelAlphaEntropyReal_nz_of_overlap_zero_or_one
    {α : ℝ} (hα : 0 < α) {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hoverlap : ∀ i j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 0 ∨ ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1) :
    quantumRelAlphaEntropyReal α ρ σ =
      classicalRelAlphaEntropyReal α (nzDistLeft p x y) (nzDistRight q x y) := by
  rw [quantumRelAlphaEntropyReal_eq_spectral_sum hx hy α, classicalRelAlphaEntropyReal_def,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 :
      ∑ i, ∑ j, nzDistLeft p x y (i, j) * nzDistRight q x y (i, j) ^ (α - 1) =
        ∑ i, ∑ j, p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hoverlap i j with h0 | h1
    · have hM : ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 0 := h0
      simp [nzDistLeft_apply, nzDistRight_apply, hM]
    · simp [nzDistLeft_apply, nzDistRight_apply, h1]
  have h2 :
      ∑ i, ∑ j, nzDistLeft p x y (i, j) ^ α = ∑ i, p i ^ α := by
    have hterm (i j : n) :
        nzDistLeft p x y (i, j) ^ α = p i ^ α * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
      rw [nzDistLeft_apply, Real.mul_rpow (hx.nonneg i) (sq_nonneg _),
        rpow_overlap_eq_self hα (hoverlap i j)]
    simp_rw [hterm, ← Finset.mul_sum]
    have hrow (i : n) : ∑ j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1 := by
      simpa [overlapMatrix_apply] using sum_overlapMatrix_right x y i
    simp_rw [hrow, mul_one]
  have h3 :
      ∑ i, ∑ j, nzDistRight q x y (i, j) ^ α = ∑ j, q j ^ α := by
    rw [Finset.sum_comm]
    have hterm (j i : n) :
        nzDistRight q x y (i, j) ^ α = q j ^ α * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
      rw [nzDistRight_apply, Real.mul_rpow (hy.nonneg j) (sq_nonneg _),
        rpow_overlap_eq_self hα (hoverlap i j)]
    simp_rw [hterm, ← Finset.mul_sum]
    have hcol (j : n) : ∑ i, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1 := by
      simpa [overlapMatrix_apply] using sum_overlapMatrix_left x y j
    simp_rw [hcol, mul_one]
  rw [h1, h2, h3]

/-- Extended-real reduction of `quantumRelAlphaEntropy` to `classicalRelAlphaEntropy` of the
un-escorted NZ distributions whenever all eigenbasis overlaps satisfy `‖⟪x i, y j⟫‖² ∈ {0, 1}`
and `0 < α`. -/
theorem
    quantumRelAlphaEntropy_eq_classicalRelAlphaEntropy_nz_of_overlap_zero_or_one
    {α : ℝ} (hα : 0 < α) {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hoverlap : ∀ i j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 0 ∨ ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1) :
    quantumRelAlphaEntropy α ρ σ =
      classicalRelAlphaEntropy α (nzDistLeft p x y) (nzDistRight q x y) := by
  have hker_iff := hx.ker_le_iff_nzDistRight_eq_zero_imp hy
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [quantumRelAlphaEntropy_of_ker_le hker,
      classicalRelAlphaEntropy_of_supp_le (hker_iff.mp hker),
      hx.quantumRelAlphaEntropyReal_eq_classicalRelAlphaEntropyReal_nz_of_overlap_zero_or_one
        hα hy hoverlap]
  · rw [quantumRelAlphaEntropy_of_not_ker_le hker,
      classicalRelAlphaEntropy_of_not_supp_le (mt hker_iff.mpr hker)]

end IsSpectralDecomp

private lemma toEuclideanLin_mul_apply (A B : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  simp [toLpLin_apply, mulVec_mulVec]

private lemma exists_joint_isSpectralDecomp_commute
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcomm : Commute ρ σ) :
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (p q : n → ℝ),
      IsSpectralDecomp ρ p b ∧ IsSpectralDecomp σ q b := by
  classical
  have hρsym := isSymmetric_toEuclideanLin_iff.mpr hρ.1
  have hσsym := isSymmetric_toEuclideanLin_iff.mpr hσ.1
  have hAB : Commute ρ.toEuclideanLin σ.toEuclideanLin := LinearMap.ext fun v ↦ by
    change ρ.toEuclideanLin (σ.toEuclideanLin v) = σ.toEuclideanLin (ρ.toEuclideanLin v)
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hcomm.eq]
  let V : 𝕜 × 𝕜 → Submodule 𝕜 (EuclideanSpace 𝕜 n) := fun χ ↦
    Module.End.eigenspace ρ.toEuclideanLin χ.2 ⊓ Module.End.eigenspace σ.toEuclideanLin χ.1
  have hInt := hρsym.directSum_isInternal_of_commute hσsym hAB
  let _ : Fintype {χ : 𝕜 × 𝕜 // V χ ≠ ⊥} :=
    hInt.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ := DirectSum.isInternal_ne_bot_iff.mpr hInt
  have hOJ := (hρsym.orthogonalFamily_eigenspace_inf_eigenspace hσsym).comp
    (Subtype.val_injective (p := fun χ : 𝕜 × 𝕜 ↦ V χ ≠ ⊥))
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  let e := Fintype.equivFin n
  let b := (hVJ.subordinateOrthonormalBasis hn hOJ).reindex e.symm
  let idx : n → 𝕜 × 𝕜 := fun i ↦ (hVJ.subordinateOrthonormalBasisIndex hn (e i) hOJ).1
  have hmem : ∀ i : n,
      ρ.toEuclideanLin (b i) = (idx i).2 • b i ∧ σ.toEuclideanLin (b i) = (idx i).1 • b i := by
    intro i
    have hsub := hVJ.subordinateOrthonormalBasis_subordinate hn (e i) hOJ
    rw [show b i = (hVJ.subordinateOrthonormalBasis hn hOJ) (e i) by simp [b]]
    exact ⟨Module.End.mem_eigenspace_iff.mp hsub.1, Module.End.mem_eigenspace_iff.mp hsub.2⟩
  have hreal : ∀ {M : Matrix n n 𝕜} (hM : M.PosSemidef) (u : EuclideanSpace 𝕜 n),
      ⟪u, u⟫_𝕜 = 1 → ∀ μ : 𝕜, M.toEuclideanLin u = μ • u →
      ((RCLike.re μ : ℝ) : 𝕜) = μ ∧ 0 ≤ RCLike.re μ := by
    intro M hM u hu μ hMu
    have hnn : (0 : 𝕜) ≤ μ := by
      rw [← show ⟪u, M.toEuclideanLin u⟫_𝕜 = μ by rw [hMu, inner_smul_right, hu, mul_one],
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simpa [toLpLin_apply] using (posSemidef_iff_dotProduct_mulVec.mp hM).2 u.ofLp
    obtain ⟨hre, him⟩ := RCLike.nonneg_iff.mp hnn
    exact ⟨RCLike.ext (by simp) (by simp [him]), hre⟩
  have hρr := fun i ↦ hreal hρ (b i) (b.inner_eq_one i) (idx i).2 (hmem i).1
  have hσr := fun i ↦ hreal hσ (b i) (b.inner_eq_one i) (idx i).1 (hmem i).2
  exact ⟨b, fun i ↦ RCLike.re (idx i).2, fun i ↦ RCLike.re (idx i).1,
    ⟨fun i ↦ (hρr i).2, fun i ↦ by rw [(hρr i).1]; exact (hmem i).1⟩,
    ⟨fun i ↦ (hσr i).2, fun i ↦ by rw [(hσr i).1]; exact (hmem i).2⟩⟩

/-- When positive semidefinite matrices `ρ` and `σ` commute and `0 < α`, they admit a joint
eigenbasis `b` whose associated NZ distributions reduce both `quantumRelAlphaEntropyReal` and
`quantumRelAlphaEntropy` to `classicalRelAlphaEntropyReal` and `classicalRelAlphaEntropy`. -/
theorem PosSemidef.exists_nz_eq_quantumRelAlphaEntropy_of_commute
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hcomm : Commute ρ σ)
    {α : ℝ} (hα : 0 < α) :
    ∃ (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (p q : n → ℝ),
      IsSpectralDecomp ρ p b ∧ IsSpectralDecomp σ q b ∧
      quantumRelAlphaEntropyReal α ρ σ =
        classicalRelAlphaEntropyReal α (nzDistLeft p b b) (nzDistRight q b b) ∧
      quantumRelAlphaEntropy α ρ σ =
        classicalRelAlphaEntropy α (nzDistLeft p b b) (nzDistRight q b b) := by
  obtain ⟨b, p, q, hρb, hσb⟩ := exists_joint_isSpectralDecomp_commute hρ hσ hcomm
  have hoverlap : ∀ i j, ‖⟪b i, b j⟫_𝕜‖ ^ 2 = 0 ∨ ‖⟪b i, b j⟫_𝕜‖ ^ 2 = 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      right
      simp
    · left
      simp [b.inner_eq_zero hij]
  refine ⟨b, p, q, hρb, hσb, ?_, ?_⟩
  · exact hρb
      |>.quantumRelAlphaEntropyReal_eq_classicalRelAlphaEntropyReal_nz_of_overlap_zero_or_one
      hα hσb hoverlap
  · exact hρb
      |>.quantumRelAlphaEntropy_eq_classicalRelAlphaEntropy_nz_of_overlap_zero_or_one
      hα hσb hoverlap

/-- Counterexample refuting the unguarded equality `S_α(ρ ‖ σ) = J_α(P ‖ Q)` for non-commuting
density matrices at `α = 2`: with the 3-4-5 orthonormal basis `x₀ = (4/5, 3/5)`,
`x₁ = (-3/5, 4/5)`, standard basis `y`, and eigenvalues `p = (3/4, 1/4)`, `q = (1/3, 2/3)`,
we have `ker σ ≤ ker ρ`, `S_2(ρ ‖ σ) = log (31250 / 20449)`, and
`J_2(P ‖ Q) = log (5678450 / 3411409)`. -/
theorem exists_theorem16_noncommuting_counterexample :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2 → ℝ)
      (x y : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))),
      IsSpectralDecomp ρ p x ∧ IsSpectralDecomp σ q y ∧
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      quantumRelAlphaEntropyReal 2 ρ σ = Real.log (31250 / 20449) ∧
      classicalRelAlphaEntropyReal 2 (nzDistLeft p x y) (nzDistRight q x y) =
        Real.log (5678450 / 3411409) ∧
      quantumRelAlphaEntropyReal 2 ρ σ ≠
        classicalRelAlphaEntropyReal 2 (nzDistLeft p x y) (nzDistRight q x y) ∧
      quantumRelAlphaEntropy 2 ρ σ ≠
        classicalRelAlphaEntropy 2 (nzDistLeft p x y) (nzDistRight q x y) := by
  let U0 : Matrix (Fin 2) (Fin 2) ℂ := !![(4 / 5 : ℂ), -3 / 5; 3 / 5, 4 / 5]
  have hU_mem : U0 ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    change U0 * U0ᴴ = 1
    apply Matrix.ext
    intro i j
    simp only [U0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  let U : unitaryGroup (Fin 2) ℂ := ⟨U0, hU_mem⟩
  let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let q : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let y : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  let x : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) := y.map L
  let Dp : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (p i : ℂ)
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := U0 * Dp * U0ᴴ
  let σ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun j ↦ (q j : ℂ)
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq_pos : ∀ j, 0 < q j := fun j ↦ by fin_cases j <;> norm_num [q]
  have hDp_psd : Dp.PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hp_nn i, by simp⟩
  have hρ_psd : ρ.PosSemidef := Matrix.PosSemidef.mul_mul_conjTranspose_same hDp_psd U0
  have hσ_pd : σ.PosDef :=
    PosDef.diagonal fun j ↦ RCLike.pos_iff.mpr ⟨by simpa using hq_pos j, by simp⟩
  have hρ_tr : ρ.trace = 1 := by
    dsimp [ρ]
    rw [trace_mul_cycle, show U0ᴴ * U0 = 1 from mem_unitaryGroup_iff'.mp hU_mem, one_mul,
      trace_diagonal, Fin.sum_univ_two]
    simp [p]
    norm_num
  have hσ_tr : σ.trace = 1 := by
    dsimp [σ]
    rw [trace_diagonal, Fin.sum_univ_two]
    simp [q]
    norm_num
  have hρ_dm : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hρ_psd, hρ_tr⟩
  have hσ_dm : σ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hσ_pd.posSemidef, hσ_tr⟩
  have hx_vec (i : Fin 2) : x i = WithLp.toLp 2 (U0.col i) := by
    change (y.map L) i = WithLp.toLp 2 (U0.col i)
    rw [OrthonormalBasis.map_apply, show y i = EuclideanSpace.single i (1 : ℂ) from
      EuclideanSpace.basisFun_apply (Fin 2) ℂ i]
    exact Matrix.UnitaryGroup.toLinearIsometryEquiv_single U i
  have hUstar_mul_U : U0ᴴ * U0 = 1 := mem_unitaryGroup_iff'.mp hU_mem
  have hx_sp : IsSpectralDecomp ρ p x := by
    refine ⟨hp_nn, fun i ↦ ?_⟩
    apply WithLp.ofLp_injective 2
    rw [toLpLin_apply, hx_vec i, WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_toLp]
    have hcol : U0 *ᵥ Pi.single i (1 : ℂ) = U0.col i := by
      ext k; simp [mulVec_single, col_apply]
    calc
      ρ *ᵥ U0.col i = (U0 * Dp * U0ᴴ) *ᵥ (U0 *ᵥ Pi.single i 1) := by rw [hcol]
      _ = (U0 * Dp * (U0ᴴ * U0)) *ᵥ Pi.single i 1 := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (U0 * Dp) *ᵥ Pi.single i 1 := by rw [hUstar_mul_U, Matrix.mul_one]
      _ = U0 *ᵥ (Dp *ᵥ Pi.single i 1) := by rw [mulVec_mulVec]
      _ = U0 *ᵥ ((p i : ℂ) • Pi.single i 1) := by
          congr 1; ext k; by_cases hk : k = i <;> simp [Dp, mulVec_diagonal, hk]
      _ = (p i : ℂ) • (U0 *ᵥ Pi.single i 1) := by rw [mulVec_smul]
      _ = (p i : ℂ) • U0.col i := by rw [hcol]
  have hy_sp : IsSpectralDecomp σ q y := by
    refine ⟨fun j ↦ (hq_pos j).le, fun j ↦ ?_⟩
    apply WithLp.ofLp_injective 2
    rw [toLpLin_apply, WithLp.ofLp_smul]
    ext k
    fin_cases j <;> fin_cases k <;>
      simp [y, EuclideanSpace.basisFun_apply (Fin 2) ℂ, EuclideanSpace.single, σ,
        mulVec_diagonal, mul_comm]
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]
    exact bot_le
  have hinner_sq (i j : Fin 2) : ‖⟪x i, y j⟫_ℂ‖ ^ 2 = (U0 j i).re ^ 2 + (U0 j i).im ^ 2 := by
    have hij : ⟪x i, y j⟫_ℂ = star (U0 j i) := by
      rw [hx_vec i, EuclideanSpace.inner_eq_star_dotProduct,
        show y j = EuclideanSpace.single j (1 : ℂ) from
          EuclideanSpace.basisFun_apply (Fin 2) ℂ j]
      simp [EuclideanSpace.single, dotProduct, col_apply]
    rw [hij, norm_star, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hover00 : ‖⟪x 0, y 0⟫_ℂ‖ ^ 2 = 16 / 25 := by rw [hinner_sq]; simp [U0]; norm_num
  have hover01 : ‖⟪x 0, y 1⟫_ℂ‖ ^ 2 = 9 / 25 := by rw [hinner_sq]; simp [U0]; norm_num
  have hover10 : ‖⟪x 1, y 0⟫_ℂ‖ ^ 2 = 9 / 25 := by rw [hinner_sq]; simp [U0]; norm_num
  have hover11 : ‖⟪x 1, y 1⟫_ℂ‖ ^ 2 = 16 / 25 := by rw [hinner_sq]; simp [U0]; norm_num
  have hS2 : quantumRelAlphaEntropyReal 2 ρ σ = Real.log (31250 / 20449) := by
    rw [quantumRelAlphaEntropyReal_eq_spectral_sum hx_sp hy_sp 2]
    have hsum1 : ∑ i : Fin 2, ∑ j : Fin 2, p i * q j ^ ((2 : ℝ) - 1) * ‖⟪x i, y j⟫_ℂ‖ ^ 2 =
        143 / 300 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [hover00, hover01, hover10, hover11]
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hsum2 : ∑ i : Fin 2, p i ^ (2 : ℝ) = 5 / 8 := by
      rw [Fin.sum_univ_two]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hsum3 : ∑ j : Fin 2, q j ^ (2 : ℝ) = 5 / 9 := by
      rw [Fin.sum_univ_two]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hsum1, hsum2, hsum3]
    have hlog :
        Real.log ((5 / 8 : ℝ) * (5 / 9) / (143 / 300) ^ 2) =
          2 / (1 - 2) * Real.log (143 / 300) - 1 / (1 - 2) * Real.log (5 / 8) +
            Real.log (5 / 9) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
      ring
    rw [← hlog]
    norm_num
  have hJ2 :
      classicalRelAlphaEntropyReal 2 (nzDistLeft p x y) (nzDistRight q x y) =
        Real.log (5678450 / 3411409) := by
    rw [classicalRelAlphaEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have hsum1 :
        ∑ i : Fin 2, ∑ j : Fin 2,
          nzDistLeft p x y (i, j) * nzDistRight q x y (i, j) ^ ((2 : ℝ) - 1) =
          1847 / 7500 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [nzDistLeft_apply, nzDistRight_apply, hover00, hover01, hover10, hover11, p, q,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hsum2 : ∑ i : Fin 2, ∑ j : Fin 2, nzDistLeft p x y (i, j) ^ (2 : ℝ) = 337 / 1000 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [nzDistLeft_apply, hover00, hover01, hover10, hover11, p,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hsum3 : ∑ i : Fin 2, ∑ j : Fin 2, nzDistRight q x y (i, j) ^ (2 : ℝ) = 337 / 1125 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [nzDistRight_apply, hover00, hover01, hover10, hover11, q,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hsum1, hsum2, hsum3]
    have hlog :
        Real.log ((337 / 1000 : ℝ) * (337 / 1125) / (1847 / 7500) ^ 2) =
          2 / (1 - 2) * Real.log (1847 / 7500) - 1 / (1 - 2) * Real.log (337 / 1000) +
            Real.log (337 / 1125) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
      ring
    rw [← hlog]
    norm_num
  have hne_real :
      quantumRelAlphaEntropyReal 2 ρ σ ≠
        classicalRelAlphaEntropyReal 2 (nzDistLeft p x y) (nzDistRight q x y) := by
    rw [hS2, hJ2]
    exact ne_of_lt (Real.log_lt_log (by norm_num) (by norm_num))
  have hne_ereal :
      quantumRelAlphaEntropy 2 ρ σ ≠
        classicalRelAlphaEntropy 2 (nzDistLeft p x y) (nzDistRight q x y) := by
    have hsupp := (hx_sp.ker_le_iff_nzDistRight_eq_zero_imp hy_sp).mp hker
    rw [quantumRelAlphaEntropy_of_ker_le hker, classicalRelAlphaEntropy_of_supp_le hsupp]
    exact mt EReal.coe_eq_coe_iff.mp hne_real
  exact ⟨ρ, σ, p, q, x, y, hx_sp, hy_sp, hρ_dm, hσ_dm, hker, hS2, hJ2, hne_real, hne_ereal⟩

end Theorem16

/-! ### Non-negativity from the Escort NZ Representation -/

section NonnegativityFromEscortNZ

private lemma nzDivGenerator_ge_linear_tangent {α u : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hu : 0 ≤ u) :
    Real.sign ((1 - α) / α) / α * (u - 1) ≤ nzDivGenerator α u ∧
      (Real.sign ((1 - α) / α) / α * (u - 1) = nzDivGenerator α u ↔ u = 1) := by
  rcases hα1.lt_or_gt with hlt | hgt
  · have hs : Real.sign ((1 - α) / α) = 1 :=
      Real.sign_of_pos (div_pos (sub_pos.mpr hlt) hα)
    have hw1 : 0 < α := hα
    have hw2 : 0 < 1 - α := sub_pos.mpr hlt
    have hw : α + (1 - α) = 1 := by ring
    have hur_nn : 0 ≤ u ^ (1 / α) := Real.rpow_nonneg hu (1 / α)
    have hgm_le : (u ^ (1 / α)) ^ α * (1 : ℝ) ^ (1 - α) ≤ α * u ^ (1 / α) + (1 - α) * 1 :=
      Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le hur_nn zero_le_one hw
    have hu_eq : (u ^ (1 / α)) ^ α * (1 : ℝ) ^ (1 - α) = u := by
      rw [← Real.rpow_mul hu, one_div_mul_cancel hα.ne', Real.rpow_one, Real.one_rpow, mul_one]
    rw [hu_eq, mul_one] at hgm_le
    have hmain : Real.sign ((1 - α) / α) / α * (u - 1) ≤ nzDivGenerator α u := by
      rw [nzDivGenerator_apply, hs, one_div]
      have hgm_le' : u ≤ α * u ^ α⁻¹ + (1 - α) := by simpa [one_div] using hgm_le
      have hmul : α⁻¹ * u ≤ α⁻¹ * (α * u ^ α⁻¹ + (1 - α)) :=
        mul_le_mul_of_nonneg_left hgm_le' (inv_pos.mpr hα).le
      have hrhs : α⁻¹ * (α * u ^ α⁻¹ + (1 - α)) = u ^ α⁻¹ + α⁻¹ - 1 := by
        field_simp [hα.ne']
        ring
      linarith
    refine ⟨hmain, ?_⟩
    constructor
    · intro heq
      rw [nzDivGenerator_apply, hs, one_mul, one_div] at heq
      have hgm_eq : (u ^ (1 / α)) ^ α * (1 : ℝ) ^ (1 - α) = α * u ^ (1 / α) + (1 - α) * 1 := by
        rw [hu_eq, mul_one]
        have heq' : α * (α⁻¹ * (u - 1)) = α * (u ^ α⁻¹ - 1) := congrArg (α * ·) heq
        field_simp [hα.ne'] at heq'
        have hline : u = α * u ^ (1 / α) + (1 - α) := by linarith
        exact hline
      have hur_one : u ^ (1 / α) = 1 :=
        (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2 hur_nn zero_le_one hw).mp
          hgm_eq
      have hpow_α := congrArg (fun t : ℝ ↦ t ^ α) hur_one
      rw [← Real.rpow_mul hu, one_div_mul_cancel hα.ne', Real.rpow_one, Real.one_rpow] at hpow_α
      exact hpow_α
    · rintro rfl
      simp [nzDivGenerator_apply]
  · have hs : Real.sign ((1 - α) / α) = -1 :=
      Real.sign_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hgt) hα)
    have hw1 : 0 < 1 / α := one_div_pos.mpr hα
    have hw2 : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα).mpr hgt)
    have hw : 1 / α + (1 - 1 / α) = 1 := by ring
    have hgm_le : u ^ (1 / α) * (1 : ℝ) ^ (1 - 1 / α) ≤ 1 / α * u + (1 - 1 / α) * 1 :=
      Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le hu zero_le_one hw
    rw [Real.one_rpow, mul_one, mul_one] at hgm_le
    have hmain : Real.sign ((1 - α) / α) / α * (u - 1) ≤ nzDivGenerator α u := by
      rw [nzDivGenerator_apply, hs, show (-1 : ℝ) / α * (u - 1) = -(1 / α * u) + 1 / α by ring,
        show (-1 : ℝ) * (u ^ (1 / α) - 1) = 1 - u ^ (1 / α) by ring]
      linarith
    refine ⟨hmain, ?_⟩
    constructor
    · intro heq
      rw [nzDivGenerator_apply, hs, show (-1 : ℝ) / α * (u - 1) = -(1 / α * u) + 1 / α by ring,
        show (-1 : ℝ) * (u ^ (1 / α) - 1) = 1 - u ^ (1 / α) by ring] at heq
      have hgm_eq : u ^ (1 / α) * (1 : ℝ) ^ (1 - 1 / α) = 1 / α * u + (1 - 1 / α) * 1 := by
        rw [Real.one_rpow, mul_one, mul_one]
        linarith
      exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2 hu zero_le_one hw).mp
        hgm_eq
    · rintro rfl
      simp [nzDivGenerator_apply]

private lemma classicalFDiv_nzDivGenerator_nonneg_and_eq_zero_iff
    {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    {P Q : Ω → ℝ} (hP : ProbabilityTheory.IsProbDist P) (hQ : ProbabilityTheory.IsProbDist Q)
    (hsupp : ∀ ω, Q ω = 0 → P ω = 0) :
    0 ≤ classicalFDiv (nzDivGenerator α) P Q ∧
      (classicalFDiv (nzDivGenerator α) P Q = 0 ↔ P = Q) := by
  classical
  let s : ℝ := Real.sign ((1 - α) / α)
  have hpt : ∀ ω : Ω, s / α * (P ω - Q ω) ≤
      if Q ω = 0 then 0 else Q ω * nzDivGenerator α (P ω / Q ω) := by
    intro ω
    by_cases hQ0 : Q ω = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hQ0 h, hsupp ω hQ0, hQ0, sub_self, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hQ0]
      have hQ_pos : 0 < Q ω := lt_of_le_of_ne (hQ.nonneg ω) (Ne.symm hQ0)
      have hgen :=
        (nzDivGenerator_ge_linear_tangent hα hα1 (div_nonneg (hP.nonneg ω) hQ_pos.le)).1
      have hmul := mul_le_mul_of_nonneg_left hgen hQ_pos.le
      calc
        s / α * (P ω - Q ω) = Q ω * (s / α * (P ω / Q ω - 1)) := by
          field_simp [hQ0]
        _ ≤ Q ω * nzDivGenerator α (P ω / Q ω) := hmul
  have hsum_lin : ∑ ω : Ω, s / α * (P ω - Q ω) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hP.sum_eq_one, hQ.sum_eq_one,
      sub_self, mul_zero]
  rw [classicalFDiv_def]
  dsimp only
  have hge : 0 ≤ ∑ ω : Ω, if Q ω = 0 then 0 else Q ω * nzDivGenerator α (P ω / Q ω) := by
    calc
      (0 : ℝ) = ∑ ω : Ω, s / α * (P ω - Q ω) := hsum_lin.symm
      _ ≤ ∑ ω : Ω, if Q ω = 0 then 0 else Q ω * nzDivGenerator α (P ω / Q ω) :=
          Finset.sum_le_sum fun ω _ ↦ hpt ω
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have hsum_eq :
        ∑ ω : Ω, s / α * (P ω - Q ω) =
          ∑ ω : Ω, if Q ω = 0 then 0 else Q ω * nzDivGenerator α (P ω / Q ω) := by
      rw [hsum_lin, heq]
    have hpt_eq := (Finset.sum_eq_sum_iff_of_le fun ω _ ↦ hpt ω).mp hsum_eq
    ext ω
    by_cases hQ0 : Q ω = 0
    · rw [hQ0, hsupp ω hQ0]
    · have hQ_pos : 0 < Q ω := lt_of_le_of_ne (hQ.nonneg ω) (Ne.symm hQ0)
      have hω := hpt_eq ω (Finset.mem_univ ω)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hQ0] at hω
      have hlin_eq : s / α * (P ω / Q ω - 1) = nzDivGenerator α (P ω / Q ω) := by
        apply mul_left_cancel₀ hQ_pos.ne'
        calc
          Q ω * (s / α * (P ω / Q ω - 1)) = s / α * (P ω - Q ω) := by field_simp [hQ0]
          _ = Q ω * nzDivGenerator α (P ω / Q ω) := hω
      have hdiv_one : P ω / Q ω = 1 :=
        ((nzDivGenerator_ge_linear_tangent hα hα1 (div_nonneg (hP.nonneg ω) hQ_pos.le)).2).mp
          hlin_eq
      exact (div_eq_one_iff_eq hQ0).mp hdiv_one
  · rintro rfl
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    split_ifs with hQ0
    · rfl
    · rw [div_self hQ0, nzDivGenerator_one, mul_zero]

private lemma classicalRelAlphaEntropyReal_eq_escort_fDiv
    {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    {P Q : Ω → ℝ} (hP : ProbabilityTheory.IsProbDist P) (hQ : ProbabilityTheory.IsProbDist Q)
    (hsupp : ∀ ω, Q ω = 0 → P ω = 0) :
    classicalRelAlphaEntropyReal α P Q =
      α / (1 - α) * Real.log (Real.sign ((1 - α) / α) *
        classicalFDiv (nzDivGenerator α) (classicalEscort α P) (classicalEscort α Q) + 1) ∧
      0 < Real.sign ((1 - α) / α) *
        classicalFDiv (nzDivGenerator α) (classicalEscort α P) (classicalEscort α Q) + 1 := by
  classical
  have hA : 0 < ∑ ω, P ω ^ α := sum_rpow_pos_of_isProbDist hP α
  have hB : 0 < ∑ ω, Q ω ^ α := sum_rpow_pos_of_isProbDist hQ α
  have hT : 0 < ∑ ω, P ω * Q ω ^ (α - 1) := by
    obtain ⟨ω₀, hP₀⟩ := hP.exists_pos
    have hQ₀ : 0 < Q ω₀ :=
      lt_of_le_of_ne (hQ.nonneg ω₀) (fun h0 ↦ hP₀.ne' (hsupp ω₀ h0.symm))
    exact Finset.sum_pos'
      (fun ω _ ↦ mul_nonneg (hP.nonneg ω) (Real.rpow_nonneg (hQ.nonneg ω) _))
      ⟨ω₀, Finset.mem_univ ω₀, mul_pos hP₀ (Real.rpow_pos_of_pos hQ₀ _)⟩
  have hbridge :
      Real.sign ((1 - α) / α) *
          classicalFDiv (nzDivGenerator α) (classicalEscort α P) (classicalEscort α Q) + 1 =
        (∑ ω, P ω * Q ω ^ (α - 1)) * (∑ ω, P ω ^ α) ^ (-(1 / α)) *
          (∑ ω, Q ω ^ α) ^ (-((α - 1) / α)) := by
    rw [classicalFDiv_def, Finset.mul_sum]
    have hterm (ω : Ω) :
        Real.sign ((1 - α) / α) *
            (if classicalEscort α Q ω = 0 then 0 else
              classicalEscort α Q ω *
                nzDivGenerator α (classicalEscort α P ω / classicalEscort α Q ω)) =
          P ω * Q ω ^ (α - 1) *
            ((∑ ω', P ω' ^ α) ^ (-(1 / α)) * (∑ ω', Q ω' ^ α) ^ (-((α - 1) / α))) -
            classicalEscort α Q ω := by
      by_cases hQ0 : Q ω = 0
      · have hQc0 : classicalEscort α Q ω = 0 :=
          (classicalEscort_eq_zero_iff_of_isProbDist hQ hα ω).mpr hQ0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hQc0 h, mul_zero, hQc0, hsupp ω hQ0]
        ring
      · have hQ_pos : 0 < Q ω := lt_of_le_of_ne (hQ.nonneg ω) (Ne.symm hQ0)
        have hQc0 : classicalEscort α Q ω ≠ 0 :=
          mt (classicalEscort_eq_zero_iff_of_isProbDist hQ hα ω).mp hQ0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hQc0]
        have hcore := sign_mul_nzDivGenerator_ratio_mul hα hα1 (hP.nonneg ω) hQ_pos hA hB
        simp_rw [classicalEscort_apply]
        calc
          Real.sign ((1 - α) / α) *
              ((Q ω ^ α / ∑ ω', Q ω' ^ α) *
                nzDivGenerator α
                  ((P ω ^ α / ∑ ω', P ω' ^ α) / (Q ω ^ α / ∑ ω', Q ω' ^ α))) =
              Real.sign ((1 - α) / α) *
                (nzDivGenerator α
                    ((P ω ^ α / ∑ ω', P ω' ^ α) / (Q ω ^ α / ∑ ω', Q ω' ^ α)) *
                  (Q ω ^ α / ∑ ω', Q ω' ^ α)) := by ring
          _ = P ω * Q ω ^ (α - 1) *
                ((∑ ω', P ω' ^ α) ^ (-(1 / α)) * (∑ ω', Q ω' ^ α) ^ (-((α - 1) / α))) -
                Q ω ^ α / ∑ ω', Q ω' ^ α := hcore
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (isProbDist_classicalEscort hQ α).sum_eq_one]
    ring
  have hpos :
      0 < Real.sign ((1 - α) / α) *
        classicalFDiv (nzDivGenerator α) (classicalEscort α P) (classicalEscort α Q) + 1 := by
    rw [hbridge]
    exact mul_pos (mul_pos hT (Real.rpow_pos_of_pos hA _)) (Real.rpow_pos_of_pos hB _)
  refine ⟨?_, hpos⟩
  rw [hbridge, classicalRelAlphaEntropyReal_def,
    Real.log_mul (mul_pos hT (Real.rpow_pos_of_pos hA _)).ne' (Real.rpow_pos_of_pos hB _).ne',
    Real.log_mul hT.ne' (Real.rpow_pos_of_pos hA _).ne', Real.log_rpow hA, Real.log_rpow hB]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  field_simp [h1α, hα.ne']
  ring

private lemma classicalEscort_inj_of_isProbDist
    {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : 0 < α) {P Q : Ω → ℝ}
    (hP : ProbabilityTheory.IsProbDist P) (hQ : ProbabilityTheory.IsProbDist Q)
    (heq : classicalEscort α P = classicalEscort α Q) :
    P = Q := by
  have hA : 0 < ∑ ω, P ω ^ α := sum_rpow_pos_of_isProbDist hP α
  have hB : 0 < ∑ ω, Q ω ^ α := sum_rpow_pos_of_isProbDist hQ α
  let c : ℝ := ((∑ ω, P ω ^ α) / (∑ ω, Q ω ^ α)) ^ (1 / α)
  have hpt (ω : Ω) : P ω = c * Q ω := by
    have hω := congrFun heq ω
    rw [classicalEscort_apply, classicalEscort_apply, div_eq_div_iff hA.ne' hB.ne'] at hω
    have hpow : P ω ^ α = ((∑ ω', P ω' ^ α) / (∑ ω', Q ω' ^ α)) * Q ω ^ α := by
      rw [div_mul_eq_mul_div, eq_div_iff hB.ne']
      linarith
    have hroot := congrArg (· ^ (1 / α)) hpow
    rw [← Real.rpow_mul (hP.nonneg ω), mul_one_div_cancel hα.ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg hA.le hB.le) (Real.rpow_nonneg (hQ.nonneg ω) α),
      ← Real.rpow_mul (hQ.nonneg ω), mul_one_div_cancel hα.ne', Real.rpow_one] at hroot
    exact hroot
  have hc1 : c = 1 := by
    have hsum : 1 = c * 1 := by
      calc
        (1 : ℝ) = ∑ ω, P ω := hP.sum_eq_one.symm
        _ = ∑ ω, c * Q ω := Finset.sum_congr rfl fun ω _ ↦ hpt ω
        _ = c * ∑ ω, Q ω := (Finset.mul_sum _ _ _).symm
        _ = c * 1 := by rw [hQ.sum_eq_one]
    linarith
  ext ω
  rw [hpt ω, hc1, one_mul]

private lemma classicalEscort_supp_le {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : 0 < α)
    {P Q : Ω → ℝ} (hP : ProbabilityTheory.IsProbDist P) (hQ : ProbabilityTheory.IsProbDist Q)
    (hsupp : ∀ ω, Q ω = 0 → P ω = 0) :
    ∀ ω, classicalEscort α Q ω = 0 → classicalEscort α P ω = 0 := fun ω hω ↦
  (classicalEscort_eq_zero_iff_of_isProbDist hP hα ω).mpr
    (hsupp ω ((classicalEscort_eq_zero_iff_of_isProbDist hQ hα ω).mp hω))

private lemma fDiv_eq_zero_of_mul_log_eq_zero {α D : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hpos : 0 < Real.sign ((1 - α) / α) * D + 1)
    (heq : α / (1 - α) * Real.log (Real.sign ((1 - α) / α) * D + 1) = 0) :
    D = 0 := by
  have hcoeff_ne : α / (1 - α) ≠ 0 := div_ne_zero hα.ne' (sub_ne_zero.mpr hα1.symm)
  have hlog0 : Real.log (Real.sign ((1 - α) / α) * D + 1) = 0 :=
    (mul_eq_zero.mp heq).resolve_left hcoeff_ne
  have hval1 : Real.sign ((1 - α) / α) * D + 1 = 1 :=
    ((Real.log_eq_zero.mp hlog0).resolve_left hpos.ne').resolve_right (by linarith)
  exact mul_left_cancel₀ (sign_one_sub_div_ne_zero hα hα1) (by linarith)

/-- Non-negativity of the classical relative `α`-entropy `J_α(P ‖ Q)` for finite probability
distributions `P, Q` satisfying `∀ ω, Q ω = 0 → P ω = 0` and `0 < α, α ≠ 1`. -/
theorem classicalRelAlphaEntropyReal_nonneg
    {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    {P Q : Ω → ℝ} (hP : ProbabilityTheory.IsProbDist P) (hQ : ProbabilityTheory.IsProbDist Q)
    (hsupp : ∀ ω, Q ω = 0 → P ω = 0) :
    0 ≤ classicalRelAlphaEntropyReal α P Q := by
  have hD_nn := (classicalFDiv_nzDivGenerator_nonneg_and_eq_zero_iff hα hα1
    (isProbDist_classicalEscort hP α) (isProbDist_classicalEscort hQ α)
    (classicalEscort_supp_le hα hP hQ hsupp)).1
  obtain ⟨hrep, hpos⟩ := classicalRelAlphaEntropyReal_eq_escort_fDiv hα hα1 hP hQ hsupp
  rw [hrep]
  rcases hα1.lt_or_gt with hlt | hgt
  · have hs : Real.sign ((1 - α) / α) = 1 :=
      Real.sign_of_pos (div_pos (sub_pos.mpr hlt) hα)
    have hcoeff : 0 < α / (1 - α) := div_pos hα (sub_pos.mpr hlt)
    have hge1 :
        1 ≤ Real.sign ((1 - α) / α) *
          classicalFDiv (nzDivGenerator α) (classicalEscort α P) (classicalEscort α Q) + 1 := by
      rw [hs, one_mul]
      linarith
    exact mul_nonneg hcoeff.le (Real.log_nonneg hge1)
  · have hs : Real.sign ((1 - α) / α) = -1 :=
      Real.sign_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hgt) hα)
    have hcoeff : α / (1 - α) < 0 := div_neg_of_pos_of_neg hα (sub_neg.mpr hgt)
    have hle1 :
        Real.sign ((1 - α) / α) *
          classicalFDiv (nzDivGenerator α) (classicalEscort α P) (classicalEscort α Q) +
            1 ≤ 1 := by
      rw [hs]
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos hcoeff.le (Real.log_nonpos hpos.le hle1)

/-- Faithfulness of the classical relative `α`-entropy `J_α(P ‖ Q)`: for finite probability
distributions `P, Q` satisfying `∀ ω, Q ω = 0 → P ω = 0` and `0 < α, α ≠ 1`,
`classicalRelAlphaEntropyReal α P Q = 0 ↔ P = Q`. -/
theorem classicalRelAlphaEntropyReal_eq_zero_iff
    {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    {P Q : Ω → ℝ} (hP : ProbabilityTheory.IsProbDist P) (hQ : ProbabilityTheory.IsProbDist Q)
    (hsupp : ∀ ω, Q ω = 0 → P ω = 0) :
    classicalRelAlphaEntropyReal α P Q = 0 ↔ P = Q := by
  have hD_eq := (classicalFDiv_nzDivGenerator_nonneg_and_eq_zero_iff hα hα1
    (isProbDist_classicalEscort hP α) (isProbDist_classicalEscort hQ α)
    (classicalEscort_supp_le hα hP hQ hsupp)).2
  obtain ⟨hrep, hpos⟩ := classicalRelAlphaEntropyReal_eq_escort_fDiv hα hα1 hP hQ hsupp
  constructor
  · intro heq
    rw [hrep] at heq
    exact classicalEscort_inj_of_isProbDist hα hP hQ
      (hD_eq.mp (fDiv_eq_zero_of_mul_log_eq_zero hα hα1 hpos heq))
  · rintro rfl
    rw [hrep, hD_eq.mpr rfl, mul_zero, zero_add, Real.log_one, mul_zero]

/-- Non-negativity and bridge bounds for the `f`-divergence of the `α`-escort NZ distributions:
under `0 < α`, `α ≠ 1`, nonzero `ρ`, and `ker σ ≤ ker ρ`, the `f`-divergence is nonnegative, its
signed affine shift is strictly positive (`≥ 1` for `0 < α < 1`, and `≤ 1` for `1 < α`). -/
theorem escortNZ_fDiv_bridge_nonneg
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜} (hρ0 : ρ ≠ 0)
    {p q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 ≤ classicalFDiv (nzDivGenerator α) (escortNZDistLeft α ρ p x y)
        (escortNZDistRight α σ q x y) ∧
      0 < Real.sign ((1 - α) / α) *
        classicalFDiv (nzDivGenerator α) (escortNZDistLeft α ρ p x y)
          (escortNZDistRight α σ q x y) + 1 ∧
      (α < 1 →
        1 ≤ Real.sign ((1 - α) / α) *
          classicalFDiv (nzDivGenerator α) (escortNZDistLeft α ρ p x y)
            (escortNZDistRight α σ q x y) + 1) ∧
      (1 < α →
        Real.sign ((1 - α) / α) *
          classicalFDiv (nzDivGenerator α) (escortNZDistLeft α ρ p x y)
            (escortNZDistRight α σ q x y) + 1 ≤ 1) := by
  have hσ0 : σ ≠ 0 := ne_zero_of_ne_zero_of_ker_le hρ0 hker
  have hP := hx.isProbDist_escortNZDistLeft (y := y) hρ0 α
  have hQ := hy.isProbDist_escortNZDistRight (x := x) hσ0 α
  have hsupp : ∀ ij : n × n,
      escortNZDistRight α σ q x y ij = 0 → escortNZDistLeft α ρ p x y ij = 0 :=
    fun _ hq0 ↦ hx.escortNZDistLeft_eq_zero_of_escortNZDistRight_eq_zero hα hy hker hq0
  have hD_nn := (classicalFDiv_nzDivGenerator_nonneg_and_eq_zero_iff hα hα1 hP hQ hsupp).1
  have hpos :
      0 < Real.sign ((1 - α) / α) *
        classicalFDiv (nzDivGenerator α) (escortNZDistLeft α ρ p x y)
          (escortNZDistRight α σ q x y) + 1 := by
    rw [hx.classicalFDiv_nzDivGenerator_escortNZ hα hα1 hρ0 hy hker]
    exact mul_pos
      (mul_pos (re_trace_mul_rpow_pos_of_ker_le hx.posSemidef hρ0 hy.posSemidef hker α)
        (Real.rpow_pos_of_pos (re_trace_rpow_pos_of_posSemidef_ne_zero hx.posSemidef hρ0 α) _))
      (Real.rpow_pos_of_pos (re_trace_rpow_pos_of_posSemidef_ne_zero hy.posSemidef hσ0 α) _)
  refine ⟨hD_nn, hpos, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [Real.sign_of_pos (div_pos (sub_pos.mpr hlt) hα), one_mul]
    linarith
  · rw [Real.sign_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hgt) hα)]
    linarith

/-- Non-negativity of `quantumRelAlphaEntropyReal α ρ σ` deduced directly from the escort NZ
`f`-divergence representation for density matrices `ρ, σ` with `ker σ ≤ ker ρ`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg_of_escortNZ
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 ≤ quantumRelAlphaEntropyReal α ρ σ := by
  have hρ0 : ρ ≠ 0 := isDensityMatrix_ne_zero hρ
  have hx := PosSemidef.isSpectralDecomp hρ.posSemidef
  have hy := PosSemidef.isSpectralDecomp hσ.posSemidef
  obtain ⟨_, hpos, hge1, hle1⟩ := escortNZ_fDiv_bridge_nonneg hα hα1 hρ0 hx hy hker
  rw [hx.quantumRelAlphaEntropyReal_eq_escortNZ_fDiv hα hα1 hρ0 hy hker]
  rcases hα1.lt_or_gt with hlt | hgt
  · exact mul_nonneg (div_pos hα (sub_pos.mpr hlt)).le (Real.log_nonneg (hge1 hlt))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (div_neg_of_pos_of_neg hα (sub_neg.mpr hgt)).le (Real.log_nonpos hpos.le (hle1 hgt))

/-- Extended-real non-negativity of `quantumRelAlphaEntropy α ρ σ` deduced via the escort NZ
`f`-divergence representation. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_nonneg_of_escortNZ
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    0 ≤ quantumRelAlphaEntropy α ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [quantumRelAlphaEntropy_of_ker_le hker, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact Papers.arxiv_2604_06908.IsDensityMatrix.quantumRelAlphaEntropyReal_nonneg_of_escortNZ
      hα hα1 hρ hσ hker
  · rw [quantumRelAlphaEntropy_of_not_ker_le hker]
    exact le_top

private lemma eq_of_escortNZDistLeft_eq_escortNZDistRight
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {p q : n → ℝ} {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (heq : escortNZDistLeft α ρ p x y = escortNZDistRight α σ q x y) :
    ρ = σ := by
  have hρ0 := isDensityMatrix_ne_zero hρ
  have hσ0 := isDensityMatrix_ne_zero hσ
  have hA : 0 < RCLike.re (ρ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hx.posSemidef hρ0 α
  have hB : 0 < RCLike.re (σ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hy.posSemidef hσ0 α
  let c : ℝ := (RCLike.re (ρ ^ α).trace / RCLike.re (σ ^ α).trace) ^ (1 / α)
  have hpt : ∀ i j, ⟪x i, y j⟫_𝕜 ≠ 0 → p i = c * q j := by
    intro i j hij
    have hij_eq := congrFun heq (i, j)
    rw [escortNZDistLeft_apply, escortNZDistRight_apply] at hij_eq
    have hM_ne : ‖⟪x i, y j⟫_𝕜‖ ^ 2 ≠ 0 := by simp [hij]
    have hdiv := mul_right_cancel₀ hM_ne hij_eq
    rw [div_eq_div_iff hA.ne' hB.ne'] at hdiv
    have hpow : p i ^ α = (RCLike.re (ρ ^ α).trace / RCLike.re (σ ^ α).trace) * q j ^ α := by
      rw [div_mul_eq_mul_div, eq_div_iff hB.ne']
      linarith
    have hroot := congrArg (· ^ (1 / α)) hpow
    rw [← Real.rpow_mul (hx.nonneg i), mul_one_div_cancel hα.ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg hA.le hB.le) (Real.rpow_nonneg (hy.nonneg j) α),
      ← Real.rpow_mul (hy.nonneg j), mul_one_div_cancel hα.ne', Real.rpow_one] at hroot
    exact hroot
  have hlin : ρ.toEuclideanLin = (c : 𝕜) • σ.toEuclideanLin := by
    refine y.toBasis.ext fun j ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, LinearMap.smul_apply, hy.toEuclideanLin_apply j, smul_smul]
    have hrep : y j = ∑ i, ⟪x i, y j⟫_𝕜 • x i := (x.sum_repr' (y j)).symm
    conv_lhs => rw [hrep]
    simp only [map_sum, LinearMap.map_smul, hx.toEuclideanLin_apply]
    have hterm (i : n) :
        ⟪x i, y j⟫_𝕜 • (p i : 𝕜) • x i =
          ((c : 𝕜) * (q j : 𝕜)) • (⟪x i, y j⟫_𝕜 • x i) := by
      by_cases hij : ⟪x i, y j⟫_𝕜 = 0
      · simp [hij]
      · rw [hpt i j hij, RCLike.ofReal_mul, smul_smul, smul_smul]
        congr 1
        ring
    simp_rw [hterm, ← Finset.smul_sum, ← hrep]
  rw [← map_smul] at hlin
  have hmat : ρ = (c : 𝕜) • σ := Matrix.toEuclideanLin.injective hlin
  have hc1 : (c : 𝕜) = 1 := by
    have htr := congrArg Matrix.trace hmat
    rw [hρ.trace, trace_smul, hσ.trace, smul_eq_mul, mul_one] at htr
    exact htr.symm
  simpa [hc1] using hmat

/-- Faithfulness of `quantumRelAlphaEntropyReal` deduced via the escort NZ `f`-divergence
representation: for density matrices `ρ, σ` with `ker σ ≤ ker ρ` and `0 < α, α ≠ 1`,
`quantumRelAlphaEntropyReal α ρ σ = 0 ↔ ρ = σ`. -/
theorem IsDensityMatrix.quantumRelAlphaEntropyReal_eq_zero_iff_of_escortNZ
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropyReal α ρ σ = 0 ↔ ρ = σ := by
  have hρ0 := isDensityMatrix_ne_zero hρ
  have hσ0 := isDensityMatrix_ne_zero hσ
  have hx := PosSemidef.isSpectralDecomp hρ.posSemidef
  have hy := PosSemidef.isSpectralDecomp hσ.posSemidef
  set p := hρ.posSemidef.1.eigenvalues
  set x := hρ.posSemidef.1.eigenvectorBasis
  set q := hσ.posSemidef.1.eigenvalues
  set y := hσ.posSemidef.1.eigenvectorBasis
  set P := escortNZDistLeft α ρ p x y
  set Q := escortNZDistRight α σ q x y
  have hP := hx.isProbDist_escortNZDistLeft (y := y) hρ0 α
  have hQ := hy.isProbDist_escortNZDistRight (x := x) hσ0 α
  have hsupp : ∀ ij : n × n, Q ij = 0 → P ij = 0 :=
    fun _ hq0 ↦ hx.escortNZDistLeft_eq_zero_of_escortNZDistRight_eq_zero hα hy hker hq0
  have hD_eq := (classicalFDiv_nzDivGenerator_nonneg_and_eq_zero_iff hα hα1 hP hQ hsupp).2
  obtain ⟨_, hpos, _, _⟩ := escortNZ_fDiv_bridge_nonneg hα hα1 hρ0 hx hy hker
  constructor
  · intro heq
    rw [hx.quantumRelAlphaEntropyReal_eq_escortNZ_fDiv hα hα1 hρ0 hy hker] at heq
    exact eq_of_escortNZDistLeft_eq_escortNZDistRight hα hρ hσ hx hy
      (hD_eq.mp (fDiv_eq_zero_of_mul_log_eq_zero hα hα1 hpos heq))
  · rintro rfl
    have hpq : p = q := rfl
    have hxy : x = y := rfl
    have hsame : P = Q := by
      ext ⟨i, j⟩
      by_cases hij : i = j
      · subst hij; simp [P, Q, hpq, hxy, escortNZDistLeft_apply, escortNZDistRight_apply]
      · simp [P, Q, hpq, hxy, escortNZDistLeft_apply, escortNZDistRight_apply,
          y.inner_eq_zero hij]
    rw [hx.quantumRelAlphaEntropyReal_eq_escortNZ_fDiv hα hα1 hρ0 hx hker,
      hD_eq.mpr hsame, mul_zero, zero_add, Real.log_one, mul_zero]

/-- Extended-real faithfulness of `quantumRelAlphaEntropy` deduced via the escort NZ
`f`-divergence representation. -/
theorem IsDensityMatrix.quantumRelAlphaEntropy_eq_zero_iff_of_escortNZ
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    quantumRelAlphaEntropy α ρ σ = 0 ↔ ρ = σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [quantumRelAlphaEntropy_of_ker_le hker, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    exact
      Papers.arxiv_2604_06908.IsDensityMatrix.quantumRelAlphaEntropyReal_eq_zero_iff_of_escortNZ
        hα hα1 hρ hσ hker
  · rw [quantumRelAlphaEntropy_of_not_ker_le hker]
    refine ⟨fun h ↦ absurd h EReal.top_ne_zero, fun h ↦ ?_⟩
    subst h
    exact absurd le_rfl hker

end NonnegativityFromEscortNZ

end Papers.arxiv_2604_06908
