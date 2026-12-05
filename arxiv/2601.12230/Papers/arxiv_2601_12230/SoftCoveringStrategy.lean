module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Koki Takahashi, Shun Watanabe, "Classical-Quantum Channel Resolvability Using Matrix Multiplicative
Weight Update Algorithm", arXiv:2601.12230 (v1), https://arxiv.org/abs/2601.12230.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Papers.arxiv_2601_12230.MMWU

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Whitened Hypergraph Cost Matrices and Greedy MMWU Strategy (Subsection IV-A)

This module formalizes Subsection IV-A of `arXiv:2601.12230v1`:

1. Hermitian generalized inverse square root `hermitianInvSqrt` ($A^{-1/2}$) and range projector
   identities (`cfc_sqrt_mul_hermitianInvSqrt`, `hermitianInvSqrt_mul_self_mul_self`).
2. Definition 2 (`whitenedEdge`, `maxLambdaCost`, `dMax`, `softCoveringCost`).
3. Definition 3 (`argmaxStrategy`, `mmwuGreedySeq`, `softCoveringSeq`, `softCoveringCodebook`).
4. Lemma 4 (`exp_neg_dMax_le_re_trace_argmaxStrategy`, `exp_neg_dMax_le_re_trace_softCoveringSeq`)
   and Lemma 5 (`one_sub_two_mul_smul_hermitianRangeProj_le_whitened_codebookOutput`,
   `channelOutput_sub_pinch_codebookOutput_le`, `channelOutput_sub_codebookOutput_le`).

## Main declarations

- `Papers.arxiv_2601_12230.hermitianInvSqrt`, `Papers.arxiv_2601_12230.whitenedEdge`,
  `Papers.arxiv_2601_12230.maxLambdaCost`, `Papers.arxiv_2601_12230.dMax`,
  `Papers.arxiv_2601_12230.softCoveringCost`, `Papers.arxiv_2601_12230.argmaxStrategy`,
  `Papers.arxiv_2601_12230.mmwuGreedySeq`, `Papers.arxiv_2601_12230.softCoveringSeq`,
  `Papers.arxiv_2601_12230.softCoveringCodebook`,
  `Papers.arxiv_2601_12230.exp_neg_dMax_le_re_trace_softCoveringSeq`,
  `Papers.arxiv_2601_12230.channelOutput_sub_pinch_codebookOutput_le`,
  `Papers.arxiv_2601_12230.channelOutput_sub_codebookOutput_le`

## Formalization Notes

Lemma 6 (`\label{lem:MMWU_algorithm_peformance_quantum}`, `main.tex:381–390`; numbered Lemma 5
under separate per-environment counting) claims $E_p - E_{\mathcal{C}} \preceq 2\varepsilon E_p$
without requiring support inclusion $\mathrm{supp}(E_x) \subseteq \mathrm{supp}(E_p)$
(`main.tex:456` comments out an unproved support-inclusion reference).
`channelOutput_sub_pinch_codebookOutput_le` proves
$E_p - P E_{\mathcal{C}} P \preceq 2\varepsilon E_p$ unconditionally (where $P = \{E_p > 0\}$),
while `channelOutput_sub_codebookOutput_le` assumes
`hsupp : ∀ x, (channelOutput E p).hermitianRangeProj * E x = E x` (satisfied automatically after
$\Pi_1$-pinching in `SoftCovering.lean`). See `README.md#formalization-notes` and
`channelOutput_sub_codebookOutput_le_without_support_counterexample` in `Errata.lean`.
-/

public section

noncomputable section

open Matrix ProbabilityTheory Set
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2601_12230

/-! ### 1. Hermitian Generalized Inverse Square Root $A^{-1/2}$ and Range Projector $\{A > 0\}$ -/

section HermitianInvSqrt

variable {V : Type*} [Fintype V]

theorem re_trace_nonneg_of_posSemidef {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.trace := by
  classical
  rw [hA.isHermitian.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hA.eigenvalues_nonneg i

theorem re_trace_mono_of_le {A B : Matrix V V ℂ} (h : A ≤ B) :
    RCLike.re A.trace ≤ RCLike.re B.trace := by
  have htr := re_trace_nonneg_of_posSemidef (Matrix.le_iff.mp h)
  rwa [trace_sub, map_sub, sub_nonneg] at htr

variable [DecidableEq V]

/-- For any matrix `A : Matrix V V ℂ`, `A.hermitianRangeProj` is an orthogonal projector. -/
theorem isStarProjection_hermitianRangeProj (A : Matrix V V ℂ) :
    IsStarProjection A.hermitianRangeProj where
  isIdempotentElem := hermitianRangeProj_mul_self A
  isSelfAdjoint := (isHermitian_hermitianRangeProj A).eq

/-- The range projector of a nonzero Hermitian matrix is nonzero. -/
theorem hermitianRangeProj_ne_zero {A : Matrix V V ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0) :
    A.hermitianRangeProj ≠ 0 := by
  intro h0; have h := hermitianRangeProj_mul_eq hA; rw [h0, zero_mul] at h; exact hAne h.symm

/-- The Hermitian generalized inverse square root
$A^{-1/2} := \mathrm{cfc}((\sqrt{\cdot})^{-1})(A)$. -/
def hermitianInvSqrt (A : Matrix V V ℂ) : Matrix V V ℂ :=
  cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) A

theorem hermitianInvSqrt_def (A : Matrix V V ℂ) :
    hermitianInvSqrt A = cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) A := by rfl

@[simp, grind =]
theorem hermitianInvSqrt_zero : hermitianInvSqrt (0 : Matrix V V ℂ) = 0 := by
  simp [hermitianInvSqrt_def]

/-- The Hermitian generalized inverse square root of any matrix is positive semidefinite. -/
theorem posSemidef_hermitianInvSqrt (A : Matrix V V ℂ) : (hermitianInvSqrt A).PosSemidef := by
  rw [hermitianInvSqrt_def, ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun x _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg x)

/-- The Hermitian generalized inverse square root of any matrix is Hermitian. -/
theorem isHermitian_hermitianInvSqrt (A : Matrix V V ℂ) : (hermitianInvSqrt A).IsHermitian :=
  (posSemidef_hermitianInvSqrt A).isHermitian

/-- For a positive semidefinite matrix `A`, $(A^{-1/2})^2 = A^{-1}$ (`A.hermitianPseudoInverse`). -/
theorem hermitianInvSqrt_mul_self {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    hermitianInvSqrt A * hermitianInvSqrt A = A.hermitianPseudoInverse := by
  have hfin := A.finite_real_spectrum
  rw [hermitianInvSqrt_def, hermitianPseudoInverse_def,
    ← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  rw [← mul_inv, Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA.nonneg hx)]

/-- For a positive semidefinite matrix `A`, $A^{1/2} A^{-1/2} = \{A > 0\}$. -/
theorem cfc_sqrt_mul_hermitianInvSqrt {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A * hermitianInvSqrt A = A.hermitianRangeProj := by
  have hfin := A.finite_real_spectrum
  rw [cfc_sqrt_eq_cfc_real_sqrt hA, hermitianInvSqrt_def,
    hermitianRangeProj_eq_cfc_indicator hA.isHermitian,
    ← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
  by_cases h0 : x = 0
  · subst h0; simp
  · have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_of_le_of_ne hx0 (Ne.symm h0))
    simp [h0, mul_inv_cancel₀ hpos.ne']

/-- For a positive semidefinite matrix `A`, $A^{-1/2} A^{1/2} = \{A > 0\}$. -/
theorem hermitianInvSqrt_mul_cfc_sqrt {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    hermitianInvSqrt A * CFC.sqrt A = A.hermitianRangeProj := by
  rw [cfc_sqrt_eq_cfc_real_sqrt hA, hermitianInvSqrt_def,
    (cfc_commute_cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) Real.sqrt A).eq,
    ← cfc_sqrt_eq_cfc_real_sqrt hA, ← hermitianInvSqrt_def, cfc_sqrt_mul_hermitianInvSqrt hA]

/-- For a positive semidefinite matrix `A`, $A^{-1/2} A A^{-1/2} = \{A > 0\}$. -/
theorem hermitianInvSqrt_mul_self_mul_self {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    hermitianInvSqrt A * A * hermitianInvSqrt A = A.hermitianRangeProj := by
  have hfin := A.finite_real_spectrum
  rw [hermitianInvSqrt_def, hA.isHermitian.cfc_mul,
    hermitianRangeProj_eq_cfc_indicator hA.isHermitian,
    ← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
  by_cases h0 : x = 0
  · subst h0; simp
  · rw [mul_comm _ x, mul_assoc, ← mul_inv, Real.mul_self_sqrt hx0, mul_inv_cancel₀ h0]
    simp [h0]

/-- Left absorption of the range projector by `hermitianInvSqrt`: $\{A > 0\} A^{-1/2} = A^{-1/2}$.
-/
theorem hermitianRangeProj_mul_hermitianInvSqrt {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    A.hermitianRangeProj * hermitianInvSqrt A = hermitianInvSqrt A := by
  have hfin := A.finite_real_spectrum
  rw [hermitianRangeProj_eq_cfc_indicator hA, hermitianInvSqrt_def,
    ← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases h0 : x = 0 <;> simp [h0]

/-- Right absorption of the range projector by `hermitianInvSqrt`: $A^{-1/2} \{A > 0\} = A^{-1/2}$.
-/
theorem hermitianInvSqrt_mul_hermitianRangeProj {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    hermitianInvSqrt A * A.hermitianRangeProj = hermitianInvSqrt A := by
  have hfin := A.finite_real_spectrum
  rw [hermitianRangeProj_eq_cfc_indicator hA, hermitianInvSqrt_def,
    ← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases h0 : x = 0 <;> simp [h0]

/-- For a positive semidefinite matrix `A`, $A^{1/2} \{A > 0\} A^{1/2} = A$. -/
theorem cfc_sqrt_mul_hermitianRangeProj_mul_cfc_sqrt {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A * A.hermitianRangeProj * CFC.sqrt A = A := by
  have hfin := A.finite_real_spectrum
  conv_rhs => rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg]
  congr 1
  rw [cfc_sqrt_eq_cfc_real_sqrt hA, hermitianRangeProj_eq_cfc_indicator hA.isHermitian,
    ← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases h0 : x = 0 <;> simp [h0]

end HermitianInvSqrt

/-! ### 2. Subsection IV-A: Hypergraph Soft Covering Before Edge Assumptions -/

section BeforeEdgeAssumptions

variable {X V : Type*} [Fintype V] [DecidableEq V]

/-- Any Hermitian matrix `A : Matrix V V ℂ` on a nonempty index type `V` satisfies
`A ≤ hA.maxEigenvalue • 1` in the Loewner order. -/
theorem le_maxEigenvalue_smul_one [Nonempty V] {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    A ≤ hA.maxEigenvalue • (1 : Matrix V V ℂ) := by
  set m := hA.maxEigenvalue
  have hle : cfc (fun x : ℝ ↦ x) A ≤ cfc (fun _ : ℝ ↦ m) A := by
    refine cfc_le_cfc_of_le_on_spectrum hA (Subset.refl _) fun x hx ↦ ?_
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact hA.eigenvalues_le_maxEigenvalue i
  rwa [cfc_id' ℝ A hA.isSelfAdjoint, cfc_const m A hA.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one] at hle

/-- If a Hermitian matrix `A : Matrix V V ℂ` on a nonempty index type `V` satisfies `A ≤ c • 1`,
then `hA.maxEigenvalue ≤ c`. -/
theorem maxEigenvalue_le_of_le_smul_one [Nonempty V] {A : Matrix V V ℂ} (hA : A.IsHermitian)
    {c : ℝ} (hle : A ≤ c • (1 : Matrix V V ℂ)) : hA.maxEigenvalue ≤ c := by
  rcases hA.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨i, hi⟩
  rw [← hi]
  have hcA : (c • (1 : Matrix V V ℂ) - A).PosSemidef := Matrix.le_iff.mp hle
  set u := hA.eigenvectorBasis i
  have hu := hcA.re_dotProduct_nonneg u.ofLp
  have h1 : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hnorm : ⟪u, u⟫_ℂ = 1 := hA.eigenvectorBasis.inner_eq_one i
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hnorm
  rw [sub_mulVec, smul_mulVec, one_mulVec, hA.mulVec_eigenvectorBasis, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, h1, map_sub, RCLike.smul_re, RCLike.smul_re, RCLike.one_re,
    mul_one, mul_one, sub_nonneg] at hu
  exact hu

/-- The largest eigenvalue of a positive semidefinite matrix on a nonempty index type is
nonnegative. -/
theorem maxEigenvalue_nonneg_of_posSemidef [Nonempty V] {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    0 ≤ hA.isHermitian.maxEigenvalue := by
  rcases hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨i, hi⟩
  rw [← hi]
  exact hA.eigenvalues_nonneg i

/-! #### Definition 2 -/

section CostMatrix

variable [Fintype X]

/-- The whitened hypergraph edge $E_p^{-1/2} E_x E_p^{-1/2}$ from Definition 2. -/
def whitenedEdge (E : X → Matrix V V ℂ) (p : X → ℝ) (x : X) : Matrix V V ℂ :=
  hermitianInvSqrt (channelOutput E p) * E x * hermitianInvSqrt (channelOutput E p)

theorem whitenedEdge_def (E : X → Matrix V V ℂ) (p : X → ℝ) (x : X) :
    whitenedEdge E p x =
      hermitianInvSqrt (channelOutput E p) * E x * hermitianInvSqrt (channelOutput E p) := by rfl

/-- If `E x` is Hermitian, then `whitenedEdge E p x` is Hermitian. -/
theorem isHermitian_whitenedEdge {E : X → Matrix V V ℂ} (p : X → ℝ) {x : X}
    (hEx : (E x).IsHermitian) : (whitenedEdge E p x).IsHermitian := by
  have hS := isHermitian_hermitianInvSqrt (channelOutput E p)
  rw [IsHermitian, whitenedEdge_def, conjTranspose_mul, conjTranspose_mul, hS.eq, hEx.eq,
    Matrix.mul_assoc]

/-- If `E x` is positive semidefinite, then `whitenedEdge E p x` is positive semidefinite. -/
theorem posSemidef_whitenedEdge {E : X → Matrix V V ℂ} (p : X → ℝ) {x : X}
    (hEx : (E x).PosSemidef) : (whitenedEdge E p x).PosSemidef := by
  have hS := isHermitian_hermitianInvSqrt (channelOutput E p)
  have h := hEx.mul_mul_conjTranspose_same (hermitianInvSqrt (channelOutput E p))
  rwa [hS.eq, ← whitenedEdge_def] at h

/-- Left absorption of `(channelOutput E p).hermitianRangeProj` by `whitenedEdge E p x`. -/
theorem hermitianRangeProj_mul_whitenedEdge {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hEp : (channelOutput E p).IsHermitian) (x : X) :
    (channelOutput E p).hermitianRangeProj * whitenedEdge E p x = whitenedEdge E p x := by
  rw [whitenedEdge_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hermitianRangeProj_mul_hermitianInvSqrt hEp]

/-- Right absorption of `(channelOutput E p).hermitianRangeProj` by `whitenedEdge E p x`. -/
theorem whitenedEdge_mul_hermitianRangeProj {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hEp : (channelOutput E p).IsHermitian) (x : X) :
    whitenedEdge E p x * (channelOutput E p).hermitianRangeProj = whitenedEdge E p x := by
  rw [whitenedEdge_def, Matrix.mul_assoc, hermitianInvSqrt_mul_hermitianRangeProj hEp]

/-- The `p`-weighted sum of the whitened edges equals `(channelOutput E p).hermitianRangeProj`
($\{E_p > 0\}$) when `channelOutput E p` is positive semidefinite. -/
theorem sum_smul_whitenedEdge {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hEp : (channelOutput E p).PosSemidef) :
    ∑ x : X, p x • whitenedEdge E p x = (channelOutput E p).hermitianRangeProj := by
  calc ∑ x : X, p x • whitenedEdge E p x
      = hermitianInvSqrt (channelOutput E p) * (∑ x : X, p x • E x) *
          hermitianInvSqrt (channelOutput E p) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [whitenedEdge_def, mul_smul_comm, smul_mul_assoc]
    _ = (channelOutput E p).hermitianRangeProj := by
        rw [← channelOutput_def, hermitianInvSqrt_mul_self_mul_self hEp]

variable [Nonempty X] [Nonempty V]

/-- The maximum largest eigenvalue
$\max_{x \in \mathcal{X}} \lambda_{\max}(E_p^{-1/2} E_x E_p^{-1/2})$ of the whitened edges. -/
def maxLambdaCost (E : X → Matrix V V ℂ) (p : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : X ↦
    if h : (whitenedEdge E p x).IsHermitian then h.maxEigenvalue else 0

theorem maxLambdaCost_def (E : X → Matrix V V ℂ) (p : X → ℝ) :
    maxLambdaCost E p = Finset.univ.sup' Finset.univ_nonempty fun x : X ↦
      if h : (whitenedEdge E p x).IsHermitian then h.maxEigenvalue else 0 := by rfl

/-- The logarithmic spectral cost bound
$D_{\max} := \max_x \ln \lambda_{\max}(E_p^{-1/2} E_x E_p^{-1/2})$ from Definition 2
(`\label{def:updated_cost_matrix_MMWU}`, `\eqref{eq:def:d_max}`). -/
def dMax (E : X → Matrix V V ℂ) (p : X → ℝ) : ℝ :=
  Real.log (maxLambdaCost E p)

theorem dMax_def (E : X → Matrix V V ℂ) (p : X → ℝ) :
    dMax E p = Real.log (maxLambdaCost E p) := by rfl

/-- The normalized MMWU cost matrix $M(x) := e^{-D_{\max}} E_p^{-1/2} E_x E_p^{-1/2}$ from
Definition 2. -/
def softCoveringCost (E : X → Matrix V V ℂ) (p : X → ℝ) (x : X) : Matrix V V ℂ :=
  Real.exp (-dMax E p) • whitenedEdge E p x

theorem softCoveringCost_def (E : X → Matrix V V ℂ) (p : X → ℝ) (x : X) :
    softCoveringCost E p x = Real.exp (-dMax E p) • whitenedEdge E p x := by rfl

/-- For every `x : X` with `(E x).IsHermitian`, the largest eigenvalue of `whitenedEdge E p x` is
at most `maxLambdaCost E p`. -/
theorem maxEigenvalue_whitenedEdge_le_maxLambdaCost {E : X → Matrix V V ℂ} (p : X → ℝ) {x : X}
    (hEx : (E x).IsHermitian) :
    (isHermitian_whitenedEdge p hEx).maxEigenvalue ≤ maxLambdaCost E p := by
  have h := Finset.le_sup'
    (f := fun y : X ↦ if hy : (whitenedEdge E p y).IsHermitian then hy.maxEigenvalue else 0)
    (Finset.mem_univ x)
  simp only [isHermitian_whitenedEdge p hEx, ↓reduceDIte] at h
  exact h

/-- If every `E x` is positive semidefinite, then `0 ≤ maxLambdaCost E p`. -/
theorem maxLambdaCost_nonneg {E : X → Matrix V V ℂ} (p : X → ℝ)
    (hE : ∀ x, (E x).PosSemidef) : 0 ≤ maxLambdaCost E p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (maxEigenvalue_nonneg_of_posSemidef (posSemidef_whitenedEdge p (hE x₀))).trans
    (maxEigenvalue_whitenedEdge_le_maxLambdaCost p (hE x₀).isHermitian)

/-- For every `x : X` with `(E x).IsHermitian`,
`whitenedEdge E p x ≤ maxLambdaCost E p • 1`. -/
theorem whitenedEdge_le_maxLambdaCost_smul_one {E : X → Matrix V V ℂ} (p : X → ℝ) {x : X}
    (hEx : (E x).IsHermitian) :
    whitenedEdge E p x ≤ maxLambdaCost E p • (1 : Matrix V V ℂ) := by
  refine (le_maxEigenvalue_smul_one (isHermitian_whitenedEdge p hEx)).trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr (maxEigenvalue_whitenedEdge_le_maxLambdaCost p hEx))

/-- When `p` is a probability distribution, every `E x` is positive semidefinite, and
`channelOutput E p ≠ 0`, we have `1 ≤ maxLambdaCost E p`. -/
theorem one_le_maxLambdaCost {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE : ∀ x, (E x).PosSemidef) (hEp_ne : channelOutput E p ≠ 0) :
    1 ≤ maxLambdaCost E p := by
  have hEp : (channelOutput E p).PosSemidef := posSemidef_channelOutput hE hp.nonneg
  set P := (channelOutput E p).hermitianRangeProj
  have hP : IsStarProjection P := isStarProjection_hermitianRangeProj (channelOutput E p)
  have hPne : P ≠ 0 := hermitianRangeProj_ne_zero hEp.isHermitian hEp_ne
  have hP_pos : 0 < RCLike.re P.trace := re_trace_pos_of_isStarProjection hP hPne
  have htr_each (x : X) : RCLike.re (whitenedEdge E p x).trace ≤
      maxLambdaCost E p * RCLike.re P.trace := by
    have hle := whitenedEdge_le_maxLambdaCost_smul_one p (hE x).isHermitian
    have hconj := (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same P
    have hPW : P * whitenedEdge E p x * P = whitenedEdge E p x := by
      rw [hermitianRangeProj_mul_whitenedEdge hEp.isHermitian,
        whitenedEdge_mul_hermitianRangeProj hEp.isHermitian]
    rw [hP.isHermitian.eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      hP.isIdempotentElem.eq, hPW] at hconj
    have htr := re_trace_nonneg_of_posSemidef hconj
    rwa [trace_sub, trace_smul, map_sub, RCLike.smul_re, sub_nonneg] at htr
  have hsum_tr : RCLike.re P.trace ≤ maxLambdaCost E p * RCLike.re P.trace := by
    calc RCLike.re P.trace
        = RCLike.re (∑ x : X, p x • whitenedEdge E p x).trace := by
          rw [sum_smul_whitenedEdge hEp]
      _ = ∑ x : X, p x * RCLike.re (whitenedEdge E p x).trace := by simp [trace_sum]
      _ ≤ ∑ x : X, p x * (maxLambdaCost E p * RCLike.re P.trace) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (htr_each x) (hp.nonneg x)
      _ = maxLambdaCost E p * RCLike.re P.trace := by
          rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  exact (le_mul_iff_one_le_left hP_pos).mp hsum_tr

/-- Under `IsProbDist p`, `∀ x, (E x).PosSemidef`, and `channelOutput E p ≠ 0`, `0 ≤ dMax E p`. -/
theorem dMax_nonneg {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE : ∀ x, (E x).PosSemidef) (hEp_ne : channelOutput E p ≠ 0) :
    0 ≤ dMax E p :=
  Real.log_nonneg (one_le_maxLambdaCost hp hE hEp_ne)

/-- Under `IsProbDist p`, `∀ x, (E x).PosSemidef`, and `channelOutput E p ≠ 0`,
`Real.exp (dMax E p) = maxLambdaCost E p`. -/
theorem exp_dMax_eq_maxLambdaCost {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE : ∀ x, (E x).PosSemidef) (hEp_ne : channelOutput E p ≠ 0) :
    Real.exp (dMax E p) = maxLambdaCost E p :=
  Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_maxLambdaCost hp hE hEp_ne))

/-- Under `IsProbDist p`, `∀ x, (E x).PosSemidef`, and `channelOutput E p ≠ 0`, `dMax E p`
coincides with $\max_{x \in \mathcal{X}} \ln \lambda_{\max}(E_p^{-1/2} E_x E_p^{-1/2})$
(`\eqref{eq:def:d_max}`). -/
theorem dMax_eq_sup'_log_maxEigenvalue {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE : ∀ x, (E x).PosSemidef) (hEp_ne : channelOutput E p ≠ 0) :
    dMax E p =
      Finset.univ.sup' Finset.univ_nonempty fun x : X ↦
        Real.log (isHermitian_whitenedEdge p (hE x).isHermitian).maxEigenvalue := by
  have hb1 : 1 ≤ maxLambdaCost E p := one_le_maxLambdaCost hp hE hEp_ne
  obtain ⟨xm, _, hxm_max⟩ := Finset.exists_max_image Finset.univ
    (fun x : X ↦ (isHermitian_whitenedEdge p (hE x).isHermitian).maxEigenvalue)
    Finset.univ_nonempty
  have hmax_eq : maxLambdaCost E p =
      (isHermitian_whitenedEdge p (hE xm).isHermitian).maxEigenvalue := by
    refine le_antisymm ?_ (maxEigenvalue_whitenedEdge_le_maxLambdaCost p (hE xm).isHermitian)
    rw [maxLambdaCost_def]
    refine Finset.sup'_le _ _ fun x hx ↦ ?_
    simp only [isHermitian_whitenedEdge p (hE x).isHermitian, ↓reduceDIte]
    exact hxm_max x hx
  rw [dMax_def, hmax_eq]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun x _ ↦ ?_)
  · exact Finset.le_sup'
      (f := fun x : X ↦ Real.log (isHermitian_whitenedEdge p (hE x).isHermitian).maxEigenvalue)
      (Finset.mem_univ xm)
  · set a := (isHermitian_whitenedEdge p (hE x).isHermitian).maxEigenvalue
    set b := (isHermitian_whitenedEdge p (hE xm).isHermitian).maxEigenvalue
    have ha0 : 0 ≤ a := maxEigenvalue_nonneg_of_posSemidef (posSemidef_whitenedEdge p (hE x))
    rcases eq_or_lt_of_le ha0 with ha_eq | hapos
    · rw [← ha_eq, Real.log_zero]
      exact Real.log_nonneg (hmax_eq ▸ hb1)
    · exact Real.log_le_log hapos (hxm_max x (Finset.mem_univ x))

/-- If `E x` is positive semidefinite, then `softCoveringCost E p x` is positive semidefinite. -/
theorem posSemidef_softCoveringCost {E : X → Matrix V V ℂ} (p : X → ℝ) {x : X}
    (hEx : (E x).PosSemidef) : (softCoveringCost E p x).PosSemidef :=
  (posSemidef_whitenedEdge p hEx).smul (Real.exp_pos _).le

/-- If `E x` is Hermitian, then `softCoveringCost E p x` is Hermitian. -/
theorem isHermitian_softCoveringCost {E : X → Matrix V V ℂ} (p : X → ℝ) {x : X}
    (hEx : (E x).IsHermitian) : (softCoveringCost E p x).IsHermitian :=
  (isHermitian_whitenedEdge p hEx).smul (IsSelfAdjoint.all _)

/-- Left absorption of `(channelOutput E p).hermitianRangeProj` by `softCoveringCost E p x`. -/
theorem hermitianRangeProj_mul_softCoveringCost {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hEp : (channelOutput E p).IsHermitian) (x : X) :
    (channelOutput E p).hermitianRangeProj * softCoveringCost E p x =
      softCoveringCost E p x := by
  rw [softCoveringCost_def, mul_smul_comm, hermitianRangeProj_mul_whitenedEdge hEp]

/-- If every `E x` is positive semidefinite, then every cost matrix satisfies
`softCoveringCost E p x ≤ 1` (line 331 of `arXiv:2601.12230v1`). -/
theorem softCoveringCost_le_one_of_posSemidef {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hE : ∀ x, (E x).PosSemidef) (x : X) :
    softCoveringCost E p x ≤ 1 := by
  rcases eq_or_lt_of_le (maxLambdaCost_nonneg p hE) with hm0 | hm_pos
  · have hle := whitenedEdge_le_maxLambdaCost_smul_one p (hE x).isHermitian
    rw [← hm0, zero_smul, Matrix.le_iff] at hle
    have hsmul := hle.smul (Real.exp_pos (-dMax E p)).le
    rw [smul_sub, smul_zero, ← softCoveringCost_def, ← Matrix.le_iff] at hsmul
    exact hsmul.trans (Matrix.le_iff.mpr (by simpa using PosSemidef.one))
  · have hexp : Real.exp (-dMax E p) = (maxLambdaCost E p)⁻¹ := by
      rw [Real.exp_neg, dMax_def, Real.exp_log hm_pos]
    have hle := whitenedEdge_le_maxLambdaCost_smul_one p (hE x).isHermitian
    rw [Matrix.le_iff] at hle ⊢
    have hsmul := hle.smul (Real.exp_pos (-dMax E p)).le
    rwa [smul_sub, ← softCoveringCost_def, hexp, smul_smul, inv_mul_cancel₀ hm_pos.ne',
      one_smul] at hsmul

end CostMatrix

end BeforeEdgeAssumptions

/-! #### Definition 3 -/

section GreedyStrategy

variable {X V : Type*} [Fintype V]

section Argmax

variable [Fintype X] [Nonempty X]

/-- The greedy pure strategy $x_l := \mathrm{argmax}_{x \in \mathcal{X}} \mathrm{Tr}(F M(x))$
selected by the $\mathcal{X}$-player against mixed state `F : Matrix V V ℂ` in Definition 3. -/
def argmaxStrategy (M : X → Matrix V V ℂ) (F : Matrix V V ℂ) : X :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (fun x : X ↦ RCLike.re (F * M x).trace)
      Finset.univ_nonempty)

/-- The greedy strategy `argmaxStrategy M F` maximizes `RCLike.re (F * M x).trace` over all
`x : X`. -/
theorem le_re_trace_mul_argmaxStrategy (M : X → Matrix V V ℂ) (F : Matrix V V ℂ) (x : X) :
    RCLike.re (F * M x).trace ≤ RCLike.re (F * M (argmaxStrategy M F)).trace :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun y : X ↦ RCLike.re (F * M y).trace)
      Finset.univ_nonempty)).2 x (Finset.mem_univ x)

end Argmax

variable [DecidableEq V]

/-- Congruence of `mmwuWeight` when two strategy sequences agree on all rounds `< l`. -/
theorem mmwuWeight_congr (ε : ℝ) (M : X → Matrix V V ℂ) {x₁ x₂ : ℕ → X} {l : ℕ}
    (h : ∀ l' < l, x₁ l' = x₂ l') :
    mmwuWeight ε M x₁ l = mmwuWeight ε M x₂ l := by
  rw [mmwuWeight_def, mmwuWeight_def]
  congr 3
  exact Finset.sum_congr rfl fun l' hl' ↦ by rw [h l' (Finset.mem_range.mp hl')]

/-- Congruence of `mmwuSubspaceWeight` when two strategy sequences agree on all rounds `< l`. -/
theorem mmwuSubspaceWeight_congr (P : Matrix V V ℂ) (ε : ℝ) (M : X → Matrix V V ℂ)
    {x₁ x₂ : ℕ → X} {l : ℕ} (h : ∀ l' < l, x₁ l' = x₂ l') :
    mmwuSubspaceWeight P ε M x₁ l = mmwuSubspaceWeight P ε M x₂ l := by
  rw [mmwuSubspaceWeight_def, mmwuSubspaceWeight_def, mmwuWeight_congr ε M h]

/-- Congruence of `mmwuSubspaceState` when two strategy sequences agree on all rounds `< l`. -/
theorem mmwuSubspaceState_congr (P : Matrix V V ℂ) (ε : ℝ) (M : X → Matrix V V ℂ)
    {x₁ x₂ : ℕ → X} {l : ℕ} (h : ∀ l' < l, x₁ l' = x₂ l') :
    mmwuSubspaceState P ε M x₁ l = mmwuSubspaceState P ε M x₂ l := by
  rw [mmwuSubspaceState_def, mmwuSubspaceState_def, mmwuSubspaceWeight_congr P ε M h]

variable [Fintype X] [Nonempty X]

private def mmwuGreedyPrefix (P : Matrix V V ℂ) (ε : ℝ) (M : X → Matrix V V ℂ) : ℕ → (ℕ → X)
  | 0 => fun _ ↦ Classical.choice ‹Nonempty X›
  | l + 1 =>
    let prev := mmwuGreedyPrefix P ε M l
    Function.update prev l (argmaxStrategy M (mmwuSubspaceState P ε M prev l))

private lemma mmwuGreedyPrefix_eq_of_lt (P : Matrix V V ℂ) (ε : ℝ) (M : X → Matrix V V ℂ)
    {k : ℕ} : ∀ {m : ℕ}, k < m → mmwuGreedyPrefix P ε M m k = mmwuGreedyPrefix P ε M (k + 1) k
  | 0, h => absurd h (Nat.not_lt_zero k)
  | m + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · rw [mmwuGreedyPrefix, Function.update_of_ne hlt.ne, mmwuGreedyPrefix_eq_of_lt P ε M hlt]
    · rfl

/-- The recursive greedy MMWU pure-strategy sequence $x_0, x_1, \dots$ on subspace `P`, where at
each round `l : ℕ` the $\mathcal{X}$-player selects
`x_l = argmaxStrategy M (mmwuSubspaceState P ε M x l)` (Definition 3). -/
def mmwuGreedySeq (P : Matrix V V ℂ) (ε : ℝ) (M : X → Matrix V V ℂ) (l : ℕ) : X :=
  mmwuGreedyPrefix P ε M (l + 1) l

/-- Unfolding equation for `mmwuGreedySeq`: at round `l`, `mmwuGreedySeq P ε M l` is the greedy
best response `argmaxStrategy M` against the subspace MMWU state at round `l`. -/
theorem mmwuGreedySeq_apply (P : Matrix V V ℂ) (ε : ℝ) (M : X → Matrix V V ℂ) (l : ℕ) :
    mmwuGreedySeq P ε M l =
      argmaxStrategy M (mmwuSubspaceState P ε M (mmwuGreedySeq P ε M) l) := by
  change Function.update (mmwuGreedyPrefix P ε M l) l
      (argmaxStrategy M (mmwuSubspaceState P ε M (mmwuGreedyPrefix P ε M l) l)) l = _
  rw [Function.update_self]
  congr 1
  exact mmwuSubspaceState_congr P ε M fun l' hl' ↦ mmwuGreedyPrefix_eq_of_lt P ε M hl'

variable [Nonempty V]

/-- The greedy MMWU strategy sequence for quantum hypergraph soft covering `(V, E, p)` run on the
support subspace $\mathrm{supp}(E_p)$ (`(channelOutput E p).hermitianRangeProj`) with cost matrix
`softCoveringCost E p` (Definitions 2 and 3). -/
def softCoveringSeq (ε : ℝ) (E : X → Matrix V V ℂ) (p : X → ℝ) : ℕ → X :=
  mmwuGreedySeq (channelOutput E p).hermitianRangeProj ε (softCoveringCost E p)

theorem softCoveringSeq_def (ε : ℝ) (E : X → Matrix V V ℂ) (p : X → ℝ) :
    softCoveringSeq ε E p =
      mmwuGreedySeq (channelOutput E p).hermitianRangeProj ε (softCoveringCost E p) := by rfl

theorem softCoveringSeq_apply (ε : ℝ) (E : X → Matrix V V ℂ) (p : X → ℝ) (l : ℕ) :
    softCoveringSeq ε E p l =
      argmaxStrategy (softCoveringCost E p)
        (mmwuSubspaceState (channelOutput E p).hermitianRangeProj ε
          (softCoveringCost E p) (softCoveringSeq ε E p) l) :=
  mmwuGreedySeq_apply _ _ _ l

/-- The codebook $\mathcal{C} = (x_0, \dots, x_{L-1}) : \mathrm{Fin}\,L \to X$ of size `L` produced
by `L` rounds of the MMWU algorithm for quantum hypergraph soft covering. -/
def softCoveringCodebook (ε : ℝ) (E : X → Matrix V V ℂ) (p : X → ℝ) (L : ℕ) : Fin L → X :=
  fun l ↦ softCoveringSeq ε E p l.1

theorem softCoveringCodebook_def (ε : ℝ) (E : X → Matrix V V ℂ) (p : X → ℝ) (L : ℕ) :
    softCoveringCodebook ε E p L = fun l : Fin L ↦ softCoveringSeq ε E p l.1 := by rfl

end GreedyStrategy

/-! #### Lemma 4 & Lemma 5 -/

section Lemma4And5

variable {X V : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Nonempty X] [Nonempty V]

/-- **Lemma 4 (`\label{lem:X_strategy_MMWU}`, general state form)**: for any density matrix `F`
supported on $\mathrm{supp}(E_p)$ (`F * (channelOutput E p).hermitianRangeProj = F`), if
`IsProbDist p` and every `E x` is positive semidefinite, then the greedy strategy
`argmaxStrategy (softCoveringCost E p) F` achieves expected cost at least $e^{-D_{\max}}$. -/
theorem exp_neg_dMax_le_re_trace_argmaxStrategy {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE : ∀ x, (E x).PosSemidef) {F : Matrix V V ℂ}
    (hF : F.IsDensityMatrix) (hFP : F * (channelOutput E p).hermitianRangeProj = F) :
    Real.exp (-dMax E p) ≤
      RCLike.re (F * softCoveringCost E p (argmaxStrategy (softCoveringCost E p) F)).trace := by
  have hEp : (channelOutput E p).PosSemidef := posSemidef_channelOutput hE hp.nonneg
  set xm := argmaxStrategy (softCoveringCost E p) F
  calc Real.exp (-dMax E p)
      = Real.exp (-dMax E p) * RCLike.re (F * (channelOutput E p).hermitianRangeProj).trace := by
        rw [hFP, hF.re_trace, mul_one]
    _ = Real.exp (-dMax E p) * RCLike.re (F * ∑ x : X, p x • whitenedEdge E p x).trace := by
        rw [sum_smul_whitenedEdge hEp]
    _ = ∑ x : X, p x * RCLike.re (F * softCoveringCost E p x).trace := by
        rw [Finset.mul_sum, trace_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [softCoveringCost_def, mul_smul_comm, mul_smul_comm, trace_smul, trace_smul,
          RCLike.smul_re, RCLike.smul_re]
        ring
    _ ≤ ∑ x : X, p x * RCLike.re (F * softCoveringCost E p xm).trace :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (le_re_trace_mul_argmaxStrategy (softCoveringCost E p) F x)
            (hp.nonneg x)
    _ = RCLike.re (F * softCoveringCost E p xm).trace := by
        rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- **Lemma 4 (`\label{lem:X_strategy_MMWU}`, `\eqref{eq:sec4:X_strategy_MMWU}`)**: when
`IsProbDist p`, every `E x` is positive semidefinite, and `channelOutput E p ≠ 0`, at every round
`l : ℕ`, $\mathrm{Re}\mathrm{Tr}(F(l) M(x_l)) \ge e^{-D_{\max}}$. -/
theorem exp_neg_dMax_le_re_trace_softCoveringSeq (ε : ℝ) {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE : ∀ x, (E x).PosSemidef) (hEp_ne : channelOutput E p ≠ 0) (l : ℕ) :
    Real.exp (-dMax E p) ≤ RCLike.re
      (mmwuSubspaceState (channelOutput E p).hermitianRangeProj ε
          (softCoveringCost E p) (softCoveringSeq ε E p) l *
        softCoveringCost E p (softCoveringSeq ε E p l)).trace := by
  have hEp : (channelOutput E p).PosSemidef := posSemidef_channelOutput hE hp.nonneg
  set P := (channelOutput E p).hermitianRangeProj
  have hP : IsStarProjection P := isStarProjection_hermitianRangeProj (channelOutput E p)
  have hPne : P ≠ 0 := hermitianRangeProj_ne_zero hEp.isHermitian hEp_ne
  have hMH : ∀ l' < l, (softCoveringCost E p (softCoveringSeq ε E p l')).IsHermitian :=
    fun l' _ ↦ isHermitian_softCoveringCost p (hE _).isHermitian
  rw [softCoveringSeq_apply]
  exact exp_neg_dMax_le_re_trace_argmaxStrategy hp hE
    (isDensityMatrix_mmwuSubspaceState hP hPne ε hMH)
    (mmwuSubspaceState_mul_proj hP ε (softCoveringCost E p) (softCoveringSeq ε E p) l)

/-- **Whitened Loewner lower bound in Lemma 5 (`\eqref{eq:sec4:4_MMWU}`)**: for `ε ∈ (0, 1 / 2]`,
`IsProbDist p`, `∀ x, (E x).PosSemidef`, `0 < L`, and
$L \ge e^{D_{\max}} \ln\dim(\mathcal{V}) / \varepsilon^2$,
$(1 - 2\varepsilon)\{E_p > 0\} \preceq E_p^{-1/2} E_{\mathcal{C}} E_p^{-1/2}$. -/
theorem one_sub_two_mul_smul_hermitianRangeProj_le_whitened_codebookOutput
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE : ∀ x, (E x).PosSemidef) {L : ℕ} (hL0 : 0 < L)
    (hL : Real.exp (dMax E p) * Real.log (Fintype.card V) / ε ^ 2 ≤ L) :
    (1 - 2 * ε) • (channelOutput E p).hermitianRangeProj ≤
      hermitianInvSqrt (channelOutput E p) *
        codebookOutput E (softCoveringCodebook ε E p L) *
        hermitianInvSqrt (channelOutput E p) := by
  have hEp : (channelOutput E p).PosSemidef := posSemidef_channelOutput hE hp.nonneg
  by_cases hEp_ne : channelOutput E p = 0
  · rw [hEp_ne, hermitianRangeProj_zero, hermitianInvSqrt_zero, smul_zero, zero_mul, zero_mul]
  · set P := (channelOutput E p).hermitianRangeProj
    have hP : IsStarProjection P := isStarProjection_hermitianRangeProj (channelOutput E p)
    have hPne : P ≠ 0 := hermitianRangeProj_ne_zero hEp.isHermitian hEp_ne
    set M := softCoveringCost E p
    set x := softCoveringSeq ε E p
    have hloew := mmwuSubspace_loewner_bound hP hPne hε0 hε1 (M := M) (x := x) (L := L)
      (fun l _ ↦ posSemidef_softCoveringCost p (hE (x l)))
      (fun l _ ↦ softCoveringCost_le_one_of_posSemidef hE (x l))
      (fun l _ ↦ hermitianRangeProj_mul_softCoveringCost hEp.isHermitian (x l))
    have hsum_ge : (L : ℝ) * Real.exp (-dMax E p) ≤
        ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace := by
      calc (L : ℝ) * Real.exp (-dMax E p)
          = ∑ _l ∈ Finset.range L, Real.exp (-dMax E p) := by simp
        _ ≤ ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace :=
            Finset.sum_le_sum fun l _ ↦ exp_neg_dMax_le_re_trace_softCoveringSeq ε hp hE hEp_ne l
    have hcoef_le : (1 - ε) * ((L : ℝ) * Real.exp (-dMax E p)) - Real.log (Fintype.card V) / ε ≤
        (1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace -
          Real.log (Fintype.card V) / ε := by
      have h1ε_nonneg : 0 ≤ 1 - ε := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hsum_ge h1ε_nonneg]
    have hP_mono :
        ((1 - ε) * ((L : ℝ) * Real.exp (-dMax E p)) - Real.log (Fintype.card V) / ε) • P ≤
          ∑ l ∈ Finset.range L, M (x l) := by
      refine (?_ : _ ≤ ((1 - ε) * ∑ l ∈ Finset.range L,
          RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace -
          Real.log (Fintype.card V) / ε) • P).trans hloew
      rw [Matrix.le_iff, ← sub_smul]
      exact (posSemidef_of_isStarProjection hP).smul (sub_nonneg.mpr hcoef_le)
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
    have hsum_M : ∑ l ∈ Finset.range L, M (x l) = ((L : ℝ) * Real.exp (-dMax E p)) •
        (hermitianInvSqrt (channelOutput E p) * codebookOutput E (softCoveringCodebook ε E p L) *
          hermitianInvSqrt (channelOutput E p)) := by
      rw [softCoveringCodebook_def, codebookOutput_of_nat, mul_smul_comm, smul_mul_assoc,
        smul_smul, show (L : ℝ) * Real.exp (-dMax E p) * (L : ℝ)⁻¹ = Real.exp (-dMax E p) by
          field_simp [hL_pos.ne'], Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ rfl
    rw [hsum_M] at hP_mono
    have hscale_pos : 0 < (L : ℝ)⁻¹ * Real.exp (dMax E p) :=
      mul_pos (inv_pos.mpr hL_pos) (Real.exp_pos _)
    have hscaled :
        (1 - ε - Real.exp (dMax E p) * Real.log (Fintype.card V) / ((L : ℝ) * ε)) • P ≤
          hermitianInvSqrt (channelOutput E p) * codebookOutput E (softCoveringCodebook ε E p L) *
            hermitianInvSqrt (channelOutput E p) := by
      rw [Matrix.le_iff] at hP_mono ⊢
      have hsmul := hP_mono.smul hscale_pos.le
      have h1 : ((L : ℝ)⁻¹ * Real.exp (dMax E p)) * ((L : ℝ) * Real.exp (-dMax E p)) = 1 := by
        calc ((L : ℝ)⁻¹ * Real.exp (dMax E p)) * ((L : ℝ) * Real.exp (-dMax E p))
            = ((L : ℝ)⁻¹ * (L : ℝ)) * (Real.exp (dMax E p) * Real.exp (-dMax E p)) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hL_pos.ne', ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
      have h2 : ((L : ℝ)⁻¹ * Real.exp (dMax E p)) *
            ((1 - ε) * ((L : ℝ) * Real.exp (-dMax E p)) - Real.log (Fintype.card V) / ε) =
          1 - ε - Real.exp (dMax E p) * Real.log (Fintype.card V) / ((L : ℝ) * ε) := by
        calc ((L : ℝ)⁻¹ * Real.exp (dMax E p)) *
              ((1 - ε) * ((L : ℝ) * Real.exp (-dMax E p)) - Real.log (Fintype.card V) / ε)
            = (1 - ε) * (((L : ℝ)⁻¹ * Real.exp (dMax E p)) * ((L : ℝ) * Real.exp (-dMax E p))) -
                ((L : ℝ)⁻¹ * Real.exp (dMax E p)) * (Real.log (Fintype.card V) / ε) := by ring
          _ = 1 - ε - Real.exp (dMax E p) * Real.log (Fintype.card V) / ((L : ℝ) * ε) := by
              rw [h1, mul_one]; field_simp [hL_pos.ne', hε0.ne']
      rw [smul_sub, smul_smul, smul_smul, h1, one_smul, h2] at hsmul; exact hsmul
    have hdiv_le_ε : Real.exp (dMax E p) * Real.log (Fintype.card V) / ((L : ℝ) * ε) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hL_pos hε0)]
      have hL' := (div_le_iff₀ (pow_pos hε0 2)).mp hL
      nlinarith
    refine (?_ : (1 - 2 * ε) • P ≤
        (1 - ε - Real.exp (dMax E p) * Real.log (Fintype.card V) / ((L : ℝ) * ε)) • P).trans hscaled
    rw [Matrix.le_iff, ← sub_smul]; exact (posSemidef_of_isStarProjection hP).smul (by linarith)

/-- **Lemma 5 on $\mathrm{supp}(E_p)$**: under
the hypotheses of `one_sub_two_mul_smul_hermitianRangeProj_le_whitened_codebookOutput`,
$E_p - \{E_p > 0\} E_{\mathcal{C}} \{E_p > 0\} \preceq 2\varepsilon E_p$. -/
theorem channelOutput_sub_pinch_codebookOutput_le
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE : ∀ x, (E x).PosSemidef) {L : ℕ} (hL0 : 0 < L)
    (hL : Real.exp (dMax E p) * Real.log (Fintype.card V) / ε ^ 2 ≤ L) :
    channelOutput E p - (channelOutput E p).hermitianRangeProj *
        codebookOutput E (softCoveringCodebook ε E p L) *
        (channelOutput E p).hermitianRangeProj ≤ (2 * ε) • channelOutput E p := by
  set Ep := channelOutput E p
  set Ec := codebookOutput E (softCoveringCodebook ε E p L)
  have hEp : Ep.PosSemidef := posSemidef_channelOutput hE hp.nonneg
  have hwhitened :=
    one_sub_two_mul_smul_hermitianRangeProj_le_whitened_codebookOutput hε0 hε1 hp hE hL0 hL
  have hS : (CFC.sqrt Ep).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ep)).isHermitian
  have hconj := (Matrix.le_iff.mp hwhitened).mul_mul_conjTranspose_same (CFC.sqrt Ep)
  have h1 : CFC.sqrt Ep * (hermitianInvSqrt Ep * Ec * hermitianInvSqrt Ep) * (CFC.sqrt Ep)ᴴ =
      Ep.hermitianRangeProj * Ec * Ep.hermitianRangeProj := by
    calc CFC.sqrt Ep * (hermitianInvSqrt Ep * Ec * hermitianInvSqrt Ep) * (CFC.sqrt Ep)ᴴ
        = (CFC.sqrt Ep * hermitianInvSqrt Ep) * Ec * (hermitianInvSqrt Ep * CFC.sqrt Ep) := by
          rw [hS.eq]; simp only [Matrix.mul_assoc]
      _ = Ep.hermitianRangeProj * Ec * Ep.hermitianRangeProj := by
          rw [cfc_sqrt_mul_hermitianInvSqrt hEp, hermitianInvSqrt_mul_cfc_sqrt hEp]
  have h2 : CFC.sqrt Ep * ((1 - 2 * ε) • Ep.hermitianRangeProj) * (CFC.sqrt Ep)ᴴ =
      (1 - 2 * ε) • Ep := by
    rw [hS.eq, mul_smul_comm, smul_mul_assoc, cfc_sqrt_mul_hermitianRangeProj_mul_cfc_sqrt hEp]
  rw [mul_sub, sub_mul, h1, h2] at hconj
  rw [Matrix.le_iff]; convert hconj using 1; rw [sub_smul, one_smul]; abel

/-- **Lemma 5 (`\label{lem:MMWU_algorithm_peformance_quantum}`,
`\eqref{eq:sec4:channel_Resolvperfor_}`)**: when
`∀ x, (channelOutput E p).hermitianRangeProj * E x = E x`, for `ε ∈ (0, 1 / 2]`, `0 < L`, and
$L \ge e^{D_{\max}} \ln\dim(\mathcal{V}) / \varepsilon^2$,
$E_p - E_{\mathcal{C}} \preceq 2\varepsilon E_p$. -/
theorem channelOutput_sub_codebookOutput_le
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE : ∀ x, (E x).PosSemidef)
    (hsupp : ∀ x, (channelOutput E p).hermitianRangeProj * E x = E x)
    {L : ℕ} (hL0 : 0 < L)
    (hL : Real.exp (dMax E p) * Real.log (Fintype.card V) / ε ^ 2 ≤ L) :
    channelOutput E p - codebookOutput E (softCoveringCodebook ε E p L) ≤
      (2 * ε) • channelOutput E p := by
  set P := (channelOutput E p).hermitianRangeProj
  set Ec := codebookOutput E (softCoveringCodebook ε E p L)
  have hP : IsStarProjection P := isStarProjection_hermitianRangeProj (channelOutput E p)
  have hPEcP : P * Ec * P = Ec := by
    have hPEc : P * Ec = Ec := by
      dsimp [Ec]; rw [codebookOutput_def, mul_smul_comm, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun l _ ↦ hsupp _
    have hEcH : Ec.IsHermitian := isHermitian_codebookOutput _ fun l ↦ (hE _).isHermitian
    have hEcP : Ec * P = Ec := by
      calc Ec * P = Ecᴴ * Pᴴ := by rw [hEcH.eq, hP.isHermitian.eq]
        _ = (P * Ec)ᴴ := (conjTranspose_mul P Ec).symm
        _ = Ec := by rw [hPEc, hEcH.eq]
    rw [hPEc, hEcP]
  simpa [P, Ec, hPEcP] using channelOutput_sub_pinch_codebookOutput_le hε0 hε1 hp hE hL0 hL

end Lemma4And5

end Papers.arxiv_2601_12230
