module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Chakraborty, Varinder Kumar, "Fredholm
   Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to Half-Integer Fourier Modes",
   arXiv:2601.10753, https://arxiv.org/abs/2601.10753. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10753.WeightedScale

import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# The Canonical Diagonal Operator and Comparison with the Standard Scale

This module formalizes Sections 4 and 5 (`\label{sec:operator}` and `\label{sec:comparison}`) of
Chakraborty and Kumar, *Fredholm Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to
Half-Integer Fourier Modes* (`arXiv:2601.10753v1`):

- General weighted diagonal multiplication operators `generalDiagCLM` and `weightedDiagCLM`.
- The canonical diagonal operator $A : \ell^2(\mathbb{Z}) \supset \mathcal{D}(A) \to
  \ell^2(\mathbb{Z})$ given by $(Aa)_k = (k + \tfrac{1}{2}) a_k$ on $\mathcal{D}(A) =
  \ell^2_1(\mathbb{Z})$ (`seqDiagOp`, `seqDiagOpToL2`, `seqDiagInclL2`, `seqDiagDomain`),
  together with dense domain (`seqDiagDomain_dense`), symmetry and maximal self-adjointness
  $\mathcal{D}(A^*) = \mathcal{D}(A), A^* = A$ (`seqDiagOp_symmetric`, `seqDiagOp_selfAdjoint`),
  invertibility at $\lambda = 0$ (`seqDiagOpToL2Equiv`), and compact resolvent
  (`seqResolvent`, `isCompactOperator_seqResolvent`, Proposition 4.2 `\label{prop:A-properties}`).
- The lifted operator $\widetilde{A} = \mathcal{F}_{1/2}^{-1} \circ A \circ \mathcal{F}_{1/2} :
  H^{s+1}_{1/2} \to H^s_{1/2}$ (`liftedOp`, `liftedOpOne`, `liftedOpEquiv`, Proposition 4.6
  `\label{prop:lifted-operator}`), with $\ker(\widetilde{A}) = \{0\}$, self-adjointness on
  $H^0_{1/2}$, and compact resolvent (`liftedResolvent`, `isCompactOperator_liftedResolvent`).
- Spectral and boundary comparison with the standard Sobolev scale $H^s([0,1])$ and derivative
  operator (`StdWeightedL2Seq`, `stdDerivativeOp`, Section 5 `\label{sec:comparison}`).

## Main declarations

- `Papers.arxiv_2601_10753.generalDiagCLM`, `Papers.arxiv_2601_10753.weightedDiagCLM`:
  bounded diagonal multipliers between weighted $\ell^2$ spaces.
- `Papers.arxiv_2601_10753.seqDiagOp`, `Papers.arxiv_2601_10753.seqDiagOpToL2`,
  `Papers.arxiv_2601_10753.seqDiagDomain`: canonical diagonal operator $A$ on
  $\ell^2(\mathbb{Z})$.
- `Papers.arxiv_2601_10753.seqDiagDomain_dense`,
  `Papers.arxiv_2601_10753.seqDiagOp_selfAdjoint`,
  `Papers.arxiv_2601_10753.isCompactOperator_seqResolvent`: Proposition 4.2.
- `Papers.arxiv_2601_10753.liftedOp`, `Papers.arxiv_2601_10753.liftedOpOne`,
  `Papers.arxiv_2601_10753.liftedOpEquiv`,
  `Papers.arxiv_2601_10753.isCompactOperator_liftedResolvent`: lifted operator $\widetilde{A}$
  and Proposition 4.6.
- `Papers.arxiv_2601_10753.StdWeightedL2Seq`, `Papers.arxiv_2601_10753.stdDerivativeOp`,
  `Papers.arxiv_2601_10753.twistedDerivativeOp`: standard integer-mode Sobolev scale and
  spectral/boundary comparison (Section 5).

## Source correspondence

Corresponds to `Main.tex`:
- Definition 4.1: `seqDiagOp`, `seqDiagOpToL2`, `seqDiagInclL2`, `seqDiagDomain`.
- Proposition 4.2: `seqDiagDomain_dense`, `seqDiagOp_symmetric`,
  `seqDiagOp_selfAdjoint`, `seqResolvent`, `isCompactOperator_seqResolvent`.
- Remark 4.3: `seqDiagOpToL2Equiv`.
- Definition 4.4 & Remark 4.5: `liftedOp`, `liftedOpOne`, `liftedOp_fourierCoeff`, `liftedOpEquiv`.
- Proposition 4.6: `liftedOp_norm_le`,
  `liftedOp_symmetric`, `liftedOp_selfAdjoint`, `liftedResolvent`,
  `isCompactOperator_liftedResolvent`.
- Section 5: `StdWeightedL2Seq`, `stdDerivativeOp`,
  `stdDerivativeOp_ker_nontrivial`, `ker_stdDerivativeOp_eq_span`, `twistedDerivativeOp`,
  `ker_twistedDerivativeOp_eq_bot`, `ker_liftedOp_eq_bot`, `twistedHalfIntExp_add_one`.
-/

namespace Papers.arxiv_2601_10753

public section

open scoped ComplexConjugate ENNReal InnerProductSpace
open Filter Topology

/-! ### 1. General Weighted Diagonal Operators on $\ell^2_s(\mathbb{Z})$ -/

private lemma summable_general_diag_mul {w₁ w₂ : ℤ → ℝ}
    (hw₁ : ∀ k : ℤ, 0 < w₁ k) (hw₂ : ∀ k : ℤ, 0 < w₂ k)
    (d : ℤ → ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (hbdd : ∀ k : ℤ, w₁ k * ‖d k‖ ≤ C * w₂ k)
    (a : SequenceSpace.WeightedLp 2 w₂ hw₂ ℂ) :
    Summable fun k : ℤ ↦ (w₁ k * ‖d k * a k‖) ^ (2 : ℝ≥0∞).toReal := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine Summable.of_nonneg_of_le (fun k ↦ by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact sq_nonneg _) (fun k ↦ ?_)
    ((a.summable_mul_norm_rpow hp).mul_left (C ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul]
  have h1 : w₁ k * (‖d k‖ * ‖a k‖) ≤ C * (w₂ k * ‖a k‖) := by
    calc w₁ k * (‖d k‖ * ‖a k‖)
        = (w₁ k * ‖d k‖) * ‖a k‖ := by ring
      _ ≤ (C * w₂ k) * ‖a k‖ := mul_le_mul_of_nonneg_right (hbdd k) (norm_nonneg _)
      _ = C * (w₂ k * ‖a k‖) := by ring
  have hnonneg : 0 ≤ w₁ k * (‖d k‖ * ‖a k‖) :=
    mul_nonneg (hw₁ k).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith [mul_nonneg _hC (mul_nonneg (hw₂ k).le (norm_nonneg (a k)))]

/-- General bounded diagonal multiplication operator $(M_d a)_k = d_k a_k$ between weighted
$\ell^2$ spaces whenever $w_1(k)|d_k| \le C w_2(k)$. -/
noncomputable def generalDiagCLM {w₁ w₂ : ℤ → ℝ}
    (hw₁ : ∀ k : ℤ, 0 < w₁ k) (hw₂ : ∀ k : ℤ, 0 < w₂ k)
    (d : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ k : ℤ, w₁ k * ‖d k‖ ≤ C * w₂ k) :
    SequenceSpace.WeightedLp 2 w₂ hw₂ ℂ →L[ℂ] SequenceSpace.WeightedLp 2 w₁ hw₁ ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦
        SequenceSpace.WeightedLp.ofSummableRpow (fun k : ℤ ↦ d k * a k)
          (by norm_num) (summable_general_diag_mul hw₁ hw₂ d C hC hbdd a)
      map_add' := fun a b ↦ by
        ext k
        simp [SequenceSpace.WeightedLp.ofSummableRpow_apply, mul_add]
      map_smul' := fun c a ↦ by
        ext k
        simp only [RingHom.id_apply, SequenceSpace.WeightedLp.ofSummableRpow_apply,
          SequenceSpace.WeightedLp.smul_apply, smul_eq_mul]
        ring }
    C
    (fun a ↦ by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      let y : SequenceSpace.WeightedLp 2 w₁ hw₁ ℂ :=
        SequenceSpace.WeightedLp.ofSummableRpow (fun k : ℤ ↦ d k * a k)
          (by norm_num) (summable_general_diag_mul hw₁ hw₂ d C hC hbdd a)
      have hsq : ‖y‖ ^ 2 ≤ (C * ‖a‖) ^ 2 := by
        have h1 := y.hasSum_mul_norm_rpow hp
        have h2 := (a.hasSum_mul_norm_rpow hp).mul_left (C ^ 2)
        have hts : ∑' k : ℤ, (w₁ k * ‖y k‖) ^ (2 : ℝ≥0∞).toReal ≤
            ∑' k : ℤ, C ^ 2 * (w₂ k * ‖a k‖) ^ (2 : ℝ≥0∞).toReal := by
          refine h1.summable.tsum_le_tsum (fun k ↦ ?_) h2.summable
          simp only [y, SequenceSpace.WeightedLp.ofSummableRpow_apply, ENNReal.toReal_ofNat,
            Real.rpow_two, norm_mul]
          have h1k : w₁ k * (‖d k‖ * ‖a k‖) ≤ C * (w₂ k * ‖a k‖) := by
            calc w₁ k * (‖d k‖ * ‖a k‖)
                = (w₁ k * ‖d k‖) * ‖a k‖ := by ring
              _ ≤ (C * w₂ k) * ‖a k‖ := mul_le_mul_of_nonneg_right (hbdd k) (norm_nonneg _)
              _ = C * (w₂ k * ‖a k‖) := by ring
          have hnn : 0 ≤ w₁ k * (‖d k‖ * ‖a k‖) :=
            mul_nonneg (hw₁ k).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          nlinarith [mul_nonneg hC (mul_nonneg (hw₂ k).le (norm_nonneg (a k)))]
        rw [h1.tsum_eq, h2.tsum_eq] at hts
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow] using hts
      change ‖y‖ ≤ C * ‖a‖
      nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg a)])

@[simp]
theorem generalDiagCLM_apply {w₁ w₂ : ℤ → ℝ}
    (hw₁ : ∀ k : ℤ, 0 < w₁ k) (hw₂ : ∀ k : ℤ, 0 < w₂ k)
    (d : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ k : ℤ, w₁ k * ‖d k‖ ≤ C * w₂ k)
    (a : SequenceSpace.WeightedLp 2 w₂ hw₂ ℂ) (k : ℤ) :
    generalDiagCLM hw₁ hw₂ d C hC hbdd a k = d k * a k := by
  simp [generalDiagCLM, SequenceSpace.WeightedLp.ofSummableRpow_apply]

/-- Bounded diagonal multiplication operator $(M_d a)_k = d_k a_k$ from
$\ell^2_t(\mathbb{Z})$ to $\ell^2_s(\mathbb{Z})$. -/
noncomputable def weightedDiagCLM {s t : ℝ} (d : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ k : ℤ, twistedWeight s k * ‖d k‖ ≤ C * twistedWeight t k) :
    WeightedL2Seq t →L[ℂ] WeightedL2Seq s :=
  generalDiagCLM (twistedWeight_pos s) (twistedWeight_pos t) d C hC hbdd

@[simp]
theorem weightedDiagCLM_apply {s t : ℝ} (d : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ k : ℤ, twistedWeight s k * ‖d k‖ ≤ C * twistedWeight t k)
    (a : WeightedL2Seq t) (k : ℤ) :
    weightedDiagCLM d C hC hbdd a k = d k * a k :=
  generalDiagCLM_apply _ _ d C hC hbdd a k

/-! ### 2. The Canonical Diagonal Operator $A$ on $\ell^2(\mathbb{Z})$ (`Section 4`) -/

private lemma halfInt_abs_le_twistedWeight_one (k : ℤ) :
    twistedWeight 0 k * ‖((k : ℂ) + 1 / 2)‖ ≤ 1 * twistedWeight 1 k := by
  rw [twistedWeight_zero, one_mul, one_mul]
  have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  have hsq : |((k : ℝ) + 1 / 2)| ^ 2 ≤ (twistedWeight 1 k) ^ 2 := by
    rw [sq_abs, twistedWeight_sq, Real.rpow_one]
    exact halfInt_sq_le_one_add k
  nlinarith [abs_nonneg ((k : ℝ) + 1 / 2), (twistedWeight_pos 1 k).le]

private lemma halfInt_inv_le_sqrt_five (k : ℤ) :
    twistedWeight 1 k * ‖(((k : ℂ) + 1 / 2))⁻¹‖ ≤ Real.sqrt 5 * twistedWeight 0 k := by
  rw [twistedWeight_zero, mul_one]
  have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hge : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
    rcases le_or_gt (0 : ℤ) k with hk | hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      rw [abs_of_neg (by linarith)]
      linarith
  have habs_pos : 0 < |(k : ℝ) + 1 / 2| := by linarith
  have hsq : (twistedWeight 1 k * |(k : ℝ) + 1 / 2|⁻¹) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
    rw [mul_pow, inv_pow, sq_abs, twistedWeight_sq, Real.rpow_one,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have h4 : (1 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith
    have hpos_sq : 0 < ((k : ℝ) + 1 / 2) ^ 2 := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hpos_sq]
    linarith
  nlinarith [mul_nonneg (twistedWeight_pos 1 k).le (inv_nonneg.mpr habs_pos.le),
    Real.sqrt_nonneg 5]

private lemma halfInt_ne_zero (k : ℤ) : ((k : ℂ) + 1 / 2) ≠ 0 := by
  have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.ofReal_ne_zero]
  intro h0
  have hk : (2 : ℝ) * (k : ℝ) + 1 = 0 := by linarith
  exact absurd (by exact_mod_cast hk : (2 : ℤ) * k + 1 = 0) (by omega)

/-- The canonical diagonal operator $A : \ell^2_1(\mathbb{Z}) \to \ell^2_0(\mathbb{Z})$,
$(Aa)_k = (k + \tfrac{1}{2}) a_k$ (`Definition 4.1`). -/
noncomputable def seqDiagOp : WeightedL2Seq 1 →L[ℂ] WeightedL2Seq 0 :=
  weightedDiagCLM (fun k : ℤ ↦ (k : ℂ) + 1 / 2) 1 zero_le_one halfInt_abs_le_twistedWeight_one

@[simp]
theorem seqDiagOp_apply (a : WeightedL2Seq 1) (k : ℤ) :
    seqDiagOp a k = ((k : ℂ) + 1 / 2) * a k := by
  simp [seqDiagOp]

/-- The diagonal operator $A$ viewed as a bounded operator
$\mathcal{D}(A) = \ell^2_1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$. -/
noncomputable def seqDiagOpToL2 : WeightedL2Seq 1 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (weightedL2SeqToL2 0).toContinuousLinearEquiv.toContinuousLinearMap.comp seqDiagOp

@[simp]
theorem seqDiagOpToL2_apply (a : WeightedL2Seq 1) (k : ℤ) :
    seqDiagOpToL2 a k = ((k : ℂ) + 1 / 2) * a k := by
  simp [seqDiagOpToL2]

/-- Canonical inclusion $\mathcal{D}(A) = \ell^2_1(\mathbb{Z}) \hookrightarrow \ell^2(\mathbb{Z})$
of the domain of $A$ into $\ell^2(\mathbb{Z})$. -/
noncomputable def seqDiagInclL2 : WeightedL2Seq 1 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (weightedL2SeqToL2 0).toContinuousLinearEquiv.toContinuousLinearMap.comp (seqEmbed zero_le_one)

@[simp]
theorem seqDiagInclL2_apply (a : WeightedL2Seq 1) (k : ℤ) :
    seqDiagInclL2 a k = a k := by
  simp [seqDiagInclL2]

theorem seqDiagInclL2_injective : Function.Injective seqDiagInclL2 :=
  (weightedL2SeqToL2 0).injective.comp (seqEmbed_injective zero_le_one)

/-- The operator domain $\mathcal{D}(A) = \ell^2_1(\mathbb{Z})$ embedded as a linear
subspace of $\ell^2(\mathbb{Z})$. -/
noncomputable def seqDiagDomain : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2) :=
  LinearMap.range (seqDiagInclL2 : WeightedL2Seq 1 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)

theorem seqDiagDomain_def :
    seqDiagDomain =
      LinearMap.range (seqDiagInclL2 : WeightedL2Seq 1 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
  rfl

theorem mem_seqDiagDomain_iff (y : lp (fun _ : ℤ ↦ ℂ) 2) :
    y ∈ seqDiagDomain ↔ ∃ a : WeightedL2Seq 1, seqDiagInclL2 a = y := by
  rw [seqDiagDomain_def]
  exact LinearMap.mem_range

private lemma lp_single_inner_right (k : ℤ) (y : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪lp.single 2 k (1 : ℂ), y⟫_ℂ = y k := by
  rw [(lp.hasSum_inner (lp.single 2 k (1 : ℂ)) y).tsum_eq.symm, tsum_eq_single k]
  · simp [lp.single_apply, Pi.single_eq_same]
  · intro j hjk
    simp [lp.single_apply, Pi.single_eq_of_ne hjk]

private lemma lp_single_mem_seqDiagDomain (k : ℤ) :
    lp.single 2 k (1 : ℂ) ∈ seqDiagDomain := by
  refine ⟨SequenceSpace.WeightedLp.single 2 k 1, ?_⟩
  ext j
  simp [seqDiagInclL2_apply, SequenceSpace.WeightedLp.single_apply, lp.single_apply]

/-- **Proposition 4.2(1)**: The domain
$\mathcal{D}(A) = \ell^2_1(\mathbb{Z})$ is dense in $\ell^2(\mathbb{Z})$. -/
theorem seqDiagDomain_dense : DenseRange seqDiagInclL2 := by
  rw [DenseRange]
  have hcl : seqDiagDomain.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    ext k
    have horth := (Submodule.mem_orthogonal' _ _).mp hy (lp.single 2 k 1)
      (Submodule.le_topologicalClosure _ (lp_single_mem_seqDiagDomain k))
    rw [inner_eq_zero_symm] at horth
    rwa [lp_single_inner_right] at horth
  rw [SetLike.ext'_iff, Submodule.topologicalClosure_coe, Submodule.top_coe] at hcl
  exact dense_iff_closure_eq.mpr hcl

private lemma conj_intCast_complex (k : ℤ) : starRingEnd ℂ (k : ℂ) = (k : ℂ) := by
  rw [← Complex.ofReal_intCast, Complex.conj_ofReal]

/-- **Proposition 4.2(2a)**: $A$ is symmetric on
$\mathcal{D}(A) = \ell^2_1(\mathbb{Z})$: $\langle Aa, b \rangle_{\ell^2} =
\langle a, Ab \rangle_{\ell^2}$. -/
theorem seqDiagOp_symmetric (a b : WeightedL2Seq 1) :
    ⟪seqDiagOpToL2 a, seqDiagInclL2 b⟫_ℂ = ⟪seqDiagInclL2 a, seqDiagOpToL2 b⟫_ℂ := by
  rw [(lp.hasSum_inner (seqDiagOpToL2 a) (seqDiagInclL2 b)).tsum_eq.symm,
    (lp.hasSum_inner (seqDiagInclL2 a) (seqDiagOpToL2 b)).tsum_eq.symm]
  congr 1 with k
  simp only [seqDiagOpToL2_apply, seqDiagInclL2_apply, RCLike.inner_apply, map_mul, map_add,
    conj_intCast_complex, map_div₀, map_one, Complex.conj_ofNat]
  ring

/-- **Proposition 4.2(2b)**: $A$ is self-adjoint on
$\mathcal{D}(A) = \ell^2_1(\mathbb{Z})$. -/
theorem seqDiagOp_selfAdjoint (y z : lp (fun _ : ℤ ↦ ℂ) 2)
    (hadj : ∀ a : WeightedL2Seq 1, ⟪seqDiagOpToL2 a, y⟫_ℂ = ⟪seqDiagInclL2 a, z⟫_ℂ) :
    ∃ a : WeightedL2Seq 1, seqDiagInclL2 a = y ∧ seqDiagOpToL2 a = z := by
  have hcoord : ∀ k : ℤ, ((k : ℂ) + 1 / 2) * y k = z k := by
    intro k
    have hk := hadj (SequenceSpace.WeightedLp.single 2 k 1)
    have h1 : seqDiagOpToL2 (SequenceSpace.WeightedLp.single 2 k 1) =
        ((k : ℂ) + 1 / 2) • lp.single 2 k (1 : ℂ) := by
      ext j
      simp only [seqDiagOpToL2_apply, SequenceSpace.WeightedLp.single_apply, lp.coeFn_smul,
        Pi.smul_apply, lp.single_apply, smul_eq_mul, Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    have h2 : seqDiagInclL2 (SequenceSpace.WeightedLp.single 2 k 1) = lp.single 2 k (1 : ℂ) := by
      ext j
      simp [seqDiagInclL2_apply, SequenceSpace.WeightedLp.single_apply, lp.single_apply]
    rw [h1, h2, inner_smul_left, lp_single_inner_right, lp_single_inner_right] at hk
    have hconj : starRingEnd ℂ ((k : ℂ) + 1 / 2) = (k : ℂ) + 1 / 2 := by
      simp only [map_add, conj_intCast_complex, map_div₀, map_one, Complex.conj_ofNat]
    rwa [hconj] at hk
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_y : Summable fun k : ℤ ↦ ‖y k‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using (memℓp_gen_iff hp).mp y.2
  have hsum_z : Summable fun k : ℤ ↦ ‖z k‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using (memℓp_gen_iff hp).mp z.2
  have hsum_w : Summable fun k : ℤ ↦ (twistedWeight 1 k * ‖y k‖) ^ (2 : ℝ≥0∞).toReal := by
    refine (hsum_y.add hsum_z).congr fun k ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, twistedWeight_sq, Real.rpow_one]
    rw [← hcoord k, norm_mul]
    have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  let a : WeightedL2Seq 1 :=
    SequenceSpace.WeightedLp.ofSummableRpow (fun k : ℤ ↦ y k) (by norm_num) hsum_w
  refine ⟨a, ?_, ?_⟩
  · ext k
    simp [a, seqDiagInclL2_apply, SequenceSpace.WeightedLp.ofSummableRpow_apply]
  · ext k
    simp only [a, seqDiagOpToL2_apply, SequenceSpace.WeightedLp.ofSummableRpow_apply]
    exact hcoord k

/-- **Remark 4.3**: At $\lambda = 0$, $A : \ell^2_1(\mathbb{Z}) \simeqL[\mathbb{C}]
\ell^2(\mathbb{Z})$ is boundedly invertible ($0 \in \rho(A)$). -/
noncomputable def seqDiagOpToL2Equiv : WeightedL2Seq 1 ≃L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  ContinuousLinearEquiv.equivOfInverse
    seqDiagOpToL2
    ((weightedDiagCLM (fun k : ℤ ↦ ((k : ℂ) + 1 / 2)⁻¹) (Real.sqrt 5) (Real.sqrt_nonneg 5)
      halfInt_inv_le_sqrt_five).comp
      (weightedL2SeqToL2 0).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (fun a ↦ by
      ext k
      have h1 : seqDiagOpToL2 a = (weightedL2SeqToL2 0) (seqDiagOp a) := rfl
      have hs : ((weightedL2SeqToL2 0).symm (seqDiagOpToL2 a)) k = ((k : ℂ) + 1 / 2) * a k := by
        rw [h1, LinearIsometryEquiv.symm_apply_apply, seqDiagOp_apply]
      calc (((weightedDiagCLM (fun j : ℤ ↦ ((j : ℂ) + 1 / 2)⁻¹) (Real.sqrt 5)
              (Real.sqrt_nonneg 5) halfInt_inv_le_sqrt_five).comp
              (weightedL2SeqToL2 0).symm.toContinuousLinearEquiv.toContinuousLinearMap)
            (seqDiagOpToL2 a)) k
          = ((k : ℂ) + 1 / 2)⁻¹ * ((weightedL2SeqToL2 0).symm (seqDiagOpToL2 a)) k := rfl
        _ = ((k : ℂ) + 1 / 2)⁻¹ * (((k : ℂ) + 1 / 2) * a k) := by rw [hs]
        _ = a k := inv_mul_cancel_left₀ (halfInt_ne_zero k) (a k))
    (fun b ↦ by
      ext k
      have hs : ((weightedL2SeqToL2 0).symm b) k = b k := by
        rw [weightedL2SeqToL2_symm_apply, twistedWeight_zero, Complex.ofReal_one, inv_one, one_mul]
      calc (seqDiagOpToL2
            (((weightedDiagCLM (fun j : ℤ ↦ ((j : ℂ) + 1 / 2)⁻¹) (Real.sqrt 5)
                (Real.sqrt_nonneg 5) halfInt_inv_le_sqrt_five).comp
                (weightedL2SeqToL2 0).symm.toContinuousLinearEquiv.toContinuousLinearMap) b)) k
          = ((k : ℂ) + 1 / 2) * (((k : ℂ) + 1 / 2)⁻¹ * ((weightedL2SeqToL2 0).symm b) k) := by
              simp [seqDiagOpToL2_apply]
        _ = ((k : ℂ) + 1 / 2) * (((k : ℂ) + 1 / 2)⁻¹ * b k) := by rw [hs]
        _ = b k := mul_inv_cancel_left₀ (halfInt_ne_zero k) (b k))

/-! ### 3. Resolvent and Compactness of $(A - \lambda)^{-1}$ (`Proposition 4.2(3)`) -/

private lemma norm_halfInt_sub_tendsto_atTop (lam : ℂ) :
    Tendsto (fun k : ℤ ↦ ‖(k : ℂ) + 1 / 2 - lam‖) Filter.cofinite atTop := by
  have h1 : Tendsto (fun k : ℤ ↦ |(k : ℝ) + 1 / 2| - ‖lam‖) Filter.cofinite atTop := by
    refine tendsto_atTop_add_const_right Filter.cofinite (-‖lam‖) ?_
    rw [tendsto_atTop]
    intro B
    rw [Filter.eventually_cofinite]
    refine (Finset.Icc (-(Nat.ceil (max B 0) + 1 : ℤ))
      (Nat.ceil (max B 0) + 1)).finite_toSet.subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq, not_le] at hk
    simp only [Finset.coe_Icc, Set.mem_Icc]
    have hB : |(k : ℝ) + 1 / 2| ≤ max B 0 := le_trans hk.le (le_max_left _ _)
    have hceil : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
    rw [abs_le] at hB
    constructor
    · have : -(Nat.ceil (max B 0) + 1 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ (Nat.ceil (max B 0) + 1 : ℝ) := by linarith
      exact_mod_cast this
  refine tendsto_atTop_mono (fun k ↦ ?_) h1
  have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  calc |(k : ℝ) + 1 / 2| - ‖lam‖
      = ‖(k : ℂ) + 1 / 2‖ - ‖lam‖ := by rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(k : ℂ) + 1 / 2 - lam‖ := norm_sub_norm_le _ _

private lemma resolvent_coeff_tendsto_zero (lam : ℂ) :
    Tendsto (fun k : ℤ ↦ ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖) Filter.cofinite (𝓝 0) := by
  simp only [norm_inv]
  exact tendsto_inv_atTop_zero.comp (norm_halfInt_sub_tendsto_atTop lam)

private lemma resolvent_coeff_bdd (lam : ℂ) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℤ, ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖ ≤ M := by
  have ht := (resolvent_coeff_tendsto_zero lam).eventually (Metric.ball_mem_nhds 0 zero_lt_one)
  rw [Filter.eventually_cofinite] at ht
  let S : Finset ℤ := ht.toFinset
  refine ⟨1 + ∑ k ∈ S, ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖, by positivity, fun k ↦ ?_⟩
  by_cases hk : k ∈ S
  · have hle : ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖ ≤
        ∑ j ∈ S, ‖((j : ℂ) + 1 / 2 - lam)⁻¹‖ :=
      Finset.single_le_sum (f := fun j : ℤ ↦ ‖((j : ℂ) + 1 / 2 - lam)⁻¹‖)
        (fun j _ ↦ norm_nonneg _) hk
    linarith
  · have hk' : k ∉ {j : ℤ | ¬ ‖((j : ℂ) + 1 / 2 - lam)⁻¹‖ ∈ Metric.ball 0 1} := by
      simpa [S] using hk
    simp only [Set.mem_ofPred_eq, not_not, Metric.mem_ball, dist_zero_right,
      Real.norm_of_nonneg (norm_nonneg _)] at hk'
    have hsum_nn : 0 ≤ ∑ j ∈ S, ‖((j : ℂ) + 1 / 2 - lam)⁻¹‖ :=
      Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    linarith

private noncomputable def seqResolventZero (lam : ℂ) :
    WeightedL2Seq 0 →L[ℂ] WeightedL2Seq 0 :=
  let M := Classical.choose (resolvent_coeff_bdd lam)
  let hM := Classical.choose_spec (resolvent_coeff_bdd lam)
  weightedDiagCLM (fun k : ℤ ↦ ((k : ℂ) + 1 / 2 - lam)⁻¹) M hM.1.le (fun k ↦ by
    rw [twistedWeight_zero, one_mul, mul_one]
    exact hM.2 k)

/-- The resolvent $(A - \lambda)^{-1} : \ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ for
$\lambda \notin \{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$ (`Proposition 4.2(3)`). -/
noncomputable def seqResolvent (lam : ℂ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  ((weightedL2SeqToL2 0).toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((seqResolventZero lam).comp
      (weightedL2SeqToL2 0).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem seqResolvent_apply (lam : ℂ) (b : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    seqResolvent lam b k = ((k : ℂ) + 1 / 2 - lam)⁻¹ * b k := by
  simp [seqResolvent, seqResolventZero]

/-- The resolvent $(A - \lambda)^{-1}$ maps $\ell^2(\mathbb{Z})$ into the operator domain
$\mathcal{D}(A) = \ell^2_1(\mathbb{Z})$. -/
noncomputable def seqResolventToDomain (lam : ℂ) (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] WeightedL2Seq 1 :=
  let M := Classical.choose (resolvent_coeff_bdd lam)
  let hM := Classical.choose_spec (resolvent_coeff_bdd lam)
  have hM0 : 0 < M := hM.1
  (weightedDiagCLM (fun k : ℤ ↦ ((k : ℂ) + 1 / 2 - lam)⁻¹)
    (1 + ‖lam‖ * M + M) (by positivity)
    (fun k ↦ by
      rw [twistedWeight_zero, mul_one]
      have hne : ((k : ℂ) + 1 / 2 - lam) ≠ 0 := sub_ne_zero.mpr (hlam k)
      have hsub : ((k : ℂ) + 1 / 2) * ((k : ℂ) + 1 / 2 - lam)⁻¹ =
          1 + lam * ((k : ℂ) + 1 / 2 - lam)⁻¹ := by
        calc ((k : ℂ) + 1 / 2) * ((k : ℂ) + 1 / 2 - lam)⁻¹
            = (((k : ℂ) + 1 / 2 - lam) + lam) * ((k : ℂ) + 1 / 2 - lam)⁻¹ := by
              congr 1; ring
          _ = ((k : ℂ) + 1 / 2 - lam) * ((k : ℂ) + 1 / 2 - lam)⁻¹ +
                lam * ((k : ℂ) + 1 / 2 - lam)⁻¹ := add_mul _ _ _
          _ = 1 + lam * ((k : ℂ) + 1 / 2 - lam)⁻¹ := by rw [mul_inv_cancel₀ hne]
      have h1 : ‖((k : ℂ) + 1 / 2)‖ * ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖ ≤ 1 + ‖lam‖ * M := by
        rw [← norm_mul, hsub]
        calc ‖1 + lam * ((k : ℂ) + 1 / 2 - lam)⁻¹‖
            ≤ ‖(1 : ℂ)‖ + ‖lam * ((k : ℂ) + 1 / 2 - lam)⁻¹‖ := norm_add_le _ _
          _ = 1 + ‖lam‖ * ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖ := by rw [norm_one, norm_mul]
          _ ≤ 1 + ‖lam‖ * M := by gcongr; exact hM.2 k
      have hsq : (twistedWeight 1 k * ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖) ^ 2 ≤
          (1 + ‖lam‖ * M + M) ^ 2 := by
        rw [mul_pow, twistedWeight_sq, Real.rpow_one]
        have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        have hnormk : ‖((k : ℂ) + 1 / 2)‖ ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 := by
          rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hinv_le : ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖ ≤ M := hM.2 k
        calc (1 + ((k : ℝ) + 1 / 2) ^ 2) * ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖ ^ 2
            = (1 + ‖((k : ℂ) + 1 / 2)‖ ^ 2) * ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖ ^ 2 := by
              rw [hnormk]
          _ = ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖ ^ 2 +
                (‖((k : ℂ) + 1 / 2)‖ * ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖) ^ 2 := by ring
          _ ≤ M ^ 2 + (1 + ‖lam‖ * M) ^ 2 := by gcongr
          _ ≤ (1 + ‖lam‖ * M + M) ^ 2 := by nlinarith [hM0, norm_nonneg lam]
      nlinarith [mul_nonneg (twistedWeight_pos 1 k).le (norm_nonneg (((k : ℂ) + 1 / 2 - lam)⁻¹)),
        show 0 ≤ 1 + ‖lam‖ * M + M by positivity])).comp
    (weightedL2SeqToL2 0).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem seqResolventToDomain_apply (lam : ℂ) (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam)
    (b : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    seqResolventToDomain lam hlam b k = ((k : ℂ) + 1 / 2 - lam)⁻¹ * b k := by
  simp [seqResolventToDomain]

theorem seqDiagOp_sub_smul_resolvent (lam : ℂ) (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam)
    (b : lp (fun _ : ℤ ↦ ℂ) 2) :
    (seqDiagOpToL2 - lam • seqDiagInclL2) (seqResolventToDomain lam hlam b) = b := by
  ext k
  have hne : ((k : ℂ) + 1 / 2 - lam) ≠ 0 := sub_ne_zero.mpr (hlam k)
  simp only [sub_apply, smul_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    seqDiagOpToL2_apply, seqDiagInclL2_apply, seqResolventToDomain_apply, smul_eq_mul]
  calc ((k : ℂ) + 1 / 2) * (((k : ℂ) + 1 / 2 - lam)⁻¹ * b k) -
        lam * (((k : ℂ) + 1 / 2 - lam)⁻¹ * b k)
      = (((k : ℂ) + 1 / 2 - lam) * ((k : ℂ) + 1 / 2 - lam)⁻¹) * b k := by ring
    _ = b k := by rw [mul_inv_cancel₀ hne, one_mul]

theorem seqResolvent_sub_smul_diagOp (lam : ℂ) (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam)
    (a : WeightedL2Seq 1) :
    seqResolventToDomain lam hlam ((seqDiagOpToL2 - lam • seqDiagInclL2) a) = a := by
  ext k
  have hne : ((k : ℂ) + 1 / 2 - lam) ≠ 0 := sub_ne_zero.mpr (hlam k)
  simp only [seqResolventToDomain_apply, sub_apply, smul_apply, lp.coeFn_sub, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply, seqDiagOpToL2_apply, seqDiagInclL2_apply, smul_eq_mul]
  calc ((k : ℂ) + 1 / 2 - lam)⁻¹ * (((k : ℂ) + 1 / 2) * a k - lam * a k)
      = (((k : ℂ) + 1 / 2 - lam)⁻¹ * ((k : ℂ) + 1 / 2 - lam)) * a k := by ring
    _ = a k := by rw [inv_mul_cancel₀ hne, one_mul]

private noncomputable def seqResolventZeroRankOne (lam : ℂ) (k : ℤ) :
    WeightedL2Seq 0 →L[ℂ] WeightedL2Seq 0 :=
  (((k : ℂ) + 1 / 2 - lam)⁻¹) •
    ((SequenceSpace.WeightedLp.singleCLM ℂ (p := 2) k).comp
      (SequenceSpace.WeightedLp.evalCLM ℂ (p := 2) k))

private noncomputable def seqResolventZeroTruncate (lam : ℂ) (N : ℕ) :
    WeightedL2Seq 0 →L[ℂ] WeightedL2Seq 0 :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, seqResolventZeroRankOne lam k

private lemma seqResolventZeroTruncate_apply (lam : ℂ) (N : ℕ)
    (a : WeightedL2Seq 0) (j : ℤ) :
    seqResolventZeroTruncate lam N a j =
      if j ∈ Finset.Icc (-(N : ℤ)) N then ((j : ℂ) + 1 / 2 - lam)⁻¹ * a j else 0 := by
  classical
  simp only [seqResolventZeroTruncate, seqResolventZeroRankOne, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, SequenceSpace.WeightedLp.sum_apply,
    SequenceSpace.WeightedLp.smul_apply, SequenceSpace.WeightedLp.singleCLM_apply,
    SequenceSpace.WeightedLp.single_apply, SequenceSpace.WeightedLp.evalCLM_apply, smul_eq_mul]
  by_cases hj : j ∈ Finset.Icc (-(N : ℤ)) N
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · intro hnot
      exact absurd hj hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : j ≠ k := fun h ↦ hj (h ▸ hk)
    simp [hkj]

private lemma isCompactOperator_seqResolventZeroRankOne (lam : ℂ) (k : ℤ) :
    IsCompactOperator (seqResolventZeroRankOne lam k) := by
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  rw [LinearMap.HasFiniteRange, Submodule.fg_iff_finiteDimensional]
  have hle : LinearMap.range
      (seqResolventZeroRankOne lam k : WeightedL2Seq 0 →ₗ[ℂ] WeightedL2Seq 0) ≤
      Submodule.span ℂ {(SequenceSpace.WeightedLp.single 2 k 1 : WeightedL2Seq 0)} := by
    rintro _ ⟨a, rfl⟩
    change seqResolventZeroRankOne lam k a ∈ _
    have h1 : seqResolventZeroRankOne lam k a =
        (((k : ℂ) + 1 / 2 - lam)⁻¹ * a k) •
          (SequenceSpace.WeightedLp.single 2 k 1 : WeightedL2Seq 0) := by
      ext j
      simp [seqResolventZeroRankOne, SequenceSpace.WeightedLp.single_apply,
        SequenceSpace.WeightedLp.smul_apply, Pi.single_apply]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma isCompactOperator_seqResolventZeroTruncate (lam : ℂ) (N : ℕ) :
    IsCompactOperator (seqResolventZeroTruncate lam N) := by
  unfold seqResolventZeroTruncate
  induction Finset.Icc (-(N : ℤ)) N using Finset.induction_on with
  | empty =>
    simpa using (isCompactOperator_zero :
      IsCompactOperator (0 : WeightedL2Seq 0 → WeightedL2Seq 0))
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk]
    change IsCompactOperator
      (⇑(seqResolventZeroRankOne lam k) + ⇑(∑ x ∈ S, seqResolventZeroRankOne lam x))
    exact (isCompactOperator_seqResolventZeroRankOne lam k).add ih

private lemma isCompactOperator_seqResolventZero (lam : ℂ) :
    IsCompactOperator (seqResolventZero lam) := by
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun N : ℕ ↦ seqResolventZeroTruncate lam N)
    ?_ (Filter.Eventually.of_forall fun N ↦ isCompactOperator_seqResolventZeroTruncate lam N)
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have ht := (resolvent_coeff_tendsto_zero lam).eventually (Metric.ball_mem_nhds 0 hε2)
  rw [Filter.eventually_cofinite] at ht
  let S : Finset ℤ := ht.toFinset
  let N₀ : ℕ := S.sup Int.natAbs
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hbound : ∀ k : ℤ, k ∉ Finset.Icc (-(N : ℤ)) N →
      ‖((k : ℂ) + 1 / 2 - lam)⁻¹‖ ≤ ε / 2 := by
    intro k hk
    have hkS : k ∉ S := by
      intro hmem
      have hle1 : k.natAbs ≤ N₀ := Finset.le_sup hmem
      have hle2 : k.natAbs ≤ N := le_trans hle1 hN
      apply hk
      rw [Finset.mem_Icc]
      omega
    have hk' : k ∉ {j : ℤ | ¬ ‖((j : ℂ) + 1 / 2 - lam)⁻¹‖ ∈ Metric.ball 0 (ε / 2)} := by
      simpa [S] using hkS
    simp only [Set.mem_ofPred_eq, not_not, Metric.mem_ball, dist_zero_right,
      Real.norm_of_nonneg (norm_nonneg _)] at hk'
    exact hk'.le
  have hop : ‖seqResolventZeroTruncate lam N - seqResolventZero lam‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε2.le fun a ↦ ?_
    have hsq : ‖(seqResolventZeroTruncate lam N - seqResolventZero lam) a‖ ^ 2 ≤
        ((ε / 2) * ‖a‖) ^ 2 := by
      have hsum1 := (weightedL2Seq_hasSum_norm_sq 0
        ((seqResolventZeroTruncate lam N - seqResolventZero lam) a)).summable
      have hsum2 := (weightedL2Seq_hasSum_norm_sq 0 a).summable.mul_left ((ε / 2) ^ 2)
      calc ‖(seqResolventZeroTruncate lam N - seqResolventZero lam) a‖ ^ 2
          = ∑' k : ℤ, (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (0 : ℝ) *
              ‖((seqResolventZeroTruncate lam N - seqResolventZero lam) a) k‖ ^ 2 :=
            weightedL2Seq_norm_sq 0 _
        _ ≤ ∑' k : ℤ, (ε / 2) ^ 2 *
              ((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (0 : ℝ) * ‖a k‖ ^ 2) := by
            refine hsum1.tsum_le_tsum (fun k ↦ ?_) hsum2
            simp only [sub_apply, SequenceSpace.WeightedLp.sub_apply,
              seqResolventZeroTruncate_apply, seqResolventZero, weightedDiagCLM_apply,
              Real.rpow_zero, one_mul]
            by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
            · simp only [hk, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow]
              positivity
            · simp only [hk, ↓reduceIte, zero_sub, norm_neg, norm_mul, mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (hbound k hk) 2) (sq_nonneg _)
        _ = (ε / 2) ^ 2 * ∑' k : ℤ, (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ (0 : ℝ) * ‖a k‖ ^ 2 :=
            tsum_mul_left
        _ = ((ε / 2) * ‖a‖) ^ 2 := by
            rw [← weightedL2Seq_norm_sq 0 a, mul_pow]
    nlinarith [norm_nonneg ((seqResolventZeroTruncate lam N - seqResolventZero lam) a),
      mul_nonneg hε2.le (norm_nonneg a)]
  linarith

/-- **Proposition 4.2(3)**: For every
$\lambda \notin \{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$, the resolvent
$(A - \lambda)^{-1} : \ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ is compact. -/
theorem isCompactOperator_seqResolvent (lam : ℂ) :
    IsCompactOperator (seqResolvent lam) := by
  have h1 := (isCompactOperator_seqResolventZero lam).comp_clm
    (weightedL2SeqToL2 0).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact h1.clm_comp (weightedL2SeqToL2 0).toContinuousLinearEquiv.toContinuousLinearMap

/-! ### 4. The Lifted Operator $\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$ (`Section 4.1`) -/

private lemma halfInt_abs_le_twistedWeight_succ (s : ℝ) (k : ℤ) :
    twistedWeight s k * ‖((k : ℂ) + 1 / 2)‖ ≤ 1 * twistedWeight (s + 1) k := by
  rw [one_mul]
  have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  have hsq : (twistedWeight s k * |(k : ℝ) + 1 / 2|) ^ 2 ≤ (twistedWeight (s + 1) k) ^ 2 := by
    rw [mul_pow, sq_abs, twistedWeight_succ_sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (halfInt_sq_le_one_add k) (sq_nonneg _)
  nlinarith [mul_nonneg (twistedWeight_pos s k).le (abs_nonneg ((k : ℝ) + 1 / 2)),
    (twistedWeight_pos (s + 1) k).le]

private lemma halfInt_inv_le_sqrt_five_succ (s : ℝ) (k : ℤ) :
    twistedWeight (s + 1) k * ‖(((k : ℂ) + 1 / 2))⁻¹‖ ≤ Real.sqrt 5 * twistedWeight s k := by
  have h0 := halfInt_inv_le_sqrt_five k
  rw [twistedWeight_zero, mul_one] at h0
  have hadd : twistedWeight (s + 1) k = twistedWeight 1 k * twistedWeight s k := by
    rw [add_comm, twistedWeight_add]
  rw [hadd]
  calc twistedWeight 1 k * twistedWeight s k * ‖((k : ℂ) + 1 / 2)⁻¹‖
      = (twistedWeight 1 k * ‖((k : ℂ) + 1 / 2)⁻¹‖) * twistedWeight s k := by ring
    _ ≤ Real.sqrt 5 * twistedWeight s k :=
        mul_le_mul_of_nonneg_right h0 (twistedWeight_pos s k).le

/-- The lifted canonical operator $\widetilde{A} = \mathcal{F}_{1/2}^{-1} \circ A \circ
\mathcal{F}_{1/2} : H^{s+1}_{1/2} \to H^s_{1/2}$ (`Definition 4.4`), acting on twisted
Fourier coefficients by $(\widetilde{A}f)_k = (k + \tfrac{1}{2})\langle \psi_k, f \rangle$. -/
noncomputable def liftedOp (s : ℝ) :
    TwistedSobolevSpace (s + 1) →L[ℂ] TwistedSobolevSpace s :=
  ((twistedScaleFourierMap s).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((weightedDiagCLM (fun k : ℤ ↦ (k : ℂ) + 1 / 2) 1 zero_le_one
      (halfInt_abs_le_twistedWeight_succ s)).comp
      (twistedScaleFourierMap (s + 1)).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem liftedOp_fourierCoeff (s : ℝ) (f : TwistedSobolevSpace (s + 1)) (k : ℤ) :
    (liftedOp s f).fourierCoeff k = ((k : ℂ) + 1 / 2) * f.fourierCoeff k := by
  simp [liftedOp]

/-- **Proposition 4.6(1)**: For every $s \in \mathbb{R}$,
$\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$ is bounded with $\|\widetilde{A}\| \le 1$. -/
theorem liftedOp_norm_le (s : ℝ) : ‖liftedOp s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  have hsq : ‖liftedOp s f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [twistedSobolevSpace_norm_sq, twistedSobolevSpace_norm_sq]
    have hsum1 := (weightedL2Seq_hasSum_norm_sq s (liftedOp s f).fourierCoeff).summable
    have hsum2 := (weightedL2Seq_hasSum_norm_sq (s + 1) f.fourierCoeff).summable
    refine hsum1.tsum_le_tsum (fun k ↦ ?_) hsum2
    simp only [liftedOp_fourierCoeff, norm_mul, mul_pow]
    have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← twistedWeight_sq,
      ← twistedWeight_sq, twistedWeight_succ_sq]
    have hle : ((k : ℝ) + 1 / 2) ^ 2 * (twistedWeight s k) ^ 2 ≤
        (1 + ((k : ℝ) + 1 / 2) ^ 2) * (twistedWeight s k) ^ 2 :=
      mul_le_mul_of_nonneg_right (halfInt_sq_le_one_add k) (sq_nonneg _)
    nlinarith [sq_nonneg ‖f.fourierCoeff k‖]
  nlinarith [norm_nonneg (liftedOp s f), norm_nonneg f]

/-- Bounded inverse $\widetilde{A}^{-1} : H^s_{1/2} \to H^{s+1}_{1/2}$ of $\widetilde{A}$. -/
noncomputable def liftedOpInv (s : ℝ) :
    TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace (s + 1) :=
  ((twistedScaleFourierMap (s + 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((weightedDiagCLM (fun k : ℤ ↦ ((k : ℂ) + 1 / 2)⁻¹) (Real.sqrt 5) (Real.sqrt_nonneg 5)
      (halfInt_inv_le_sqrt_five_succ s)).comp
      (twistedScaleFourierMap s).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem liftedOpInv_fourierCoeff (s : ℝ) (g : TwistedSobolevSpace s) (k : ℤ) :
    (liftedOpInv s g).fourierCoeff k = ((k : ℂ) + 1 / 2)⁻¹ * g.fourierCoeff k := by
  simp [liftedOpInv]

/-- $\widetilde{A} : H^{s+1}_{1/2} \simeqL[\mathbb{C}] H^s_{1/2}$ is a topological linear
isomorphism for every $s \in \mathbb{R}$. -/
noncomputable def liftedOpEquiv (s : ℝ) :
    TwistedSobolevSpace (s + 1) ≃L[ℂ] TwistedSobolevSpace s :=
  ContinuousLinearEquiv.equivOfInverse
    (liftedOp s)
    (liftedOpInv s)
    (fun f ↦ by
      ext k
      simp only [liftedOpInv_fourierCoeff, liftedOp_fourierCoeff]
      exact inv_mul_cancel_left₀ (halfInt_ne_zero k) (f.fourierCoeff k))
    (fun g ↦ by
      ext k
      simp only [liftedOp_fourierCoeff, liftedOpInv_fourierCoeff]
      exact mul_inv_cancel_left₀ (halfInt_ne_zero k) (g.fourierCoeff k))

/-- Kernel elimination: $\ker(\widetilde{A}) = \{0\}$ on $H^{s+1}_{1/2}$ for every
$s \in \mathbb{R}$. -/
theorem ker_liftedOp_eq_bot (s : ℝ) :
    LinearMap.ker (liftedOp s : TwistedSobolevSpace (s + 1) →ₗ[ℂ] TwistedSobolevSpace s) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  exact (liftedOpEquiv s).injective

/-- The lifted operator $\widetilde{A} : H^1_{1/2} \to H^0_{1/2}$ on its natural domain
`Remark 4.5`. -/
noncomputable def liftedOpOne : TwistedSobolevSpace 1 →L[ℂ] TwistedSobolevSpace 0 :=
  (liftedOp 0).comp (twistedScaleEmbed (by norm_num : (0 + 1 : ℝ) ≤ 1))

@[simp]
theorem liftedOpOne_fourierCoeff (f : TwistedSobolevSpace 1) (k : ℤ) :
    (liftedOpOne f).fourierCoeff k = ((k : ℂ) + 1 / 2) * f.fourierCoeff k := by
  simp [liftedOpOne]

/-- **Proposition 4.6(2a)**: $\widetilde{A}$ is symmetric on
$H^0_{1/2}$ with domain $H^1_{1/2}$ (`Remark 4.5`). -/
theorem liftedOp_symmetric (f g : TwistedSobolevSpace 1) :
    ⟪liftedOpOne f, twistedScaleEmbed zero_le_one g⟫_ℂ =
      ⟪twistedScaleEmbed zero_le_one f, liftedOpOne g⟫_ℂ := by
  rw [twistedSobolevSpace_inner_tsum, twistedSobolevSpace_inner_tsum]
  congr 1 with k
  simp only [liftedOpOne_fourierCoeff, twistedScaleEmbed_apply, Real.rpow_zero,
    Complex.ofReal_one, one_mul, map_mul, map_add, conj_intCast_complex, map_div₀, map_one,
    Complex.conj_ofNat]
  ring

/-- **Proposition 4.6(2b)**: $\widetilde{A}$ is self-adjoint as
an unbounded operator on $H^0_{1/2}$ with domain $H^1_{1/2}$. -/
theorem liftedOp_selfAdjoint (y z : TwistedSobolevSpace 0)
    (hadj : ∀ f : TwistedSobolevSpace 1,
      ⟪liftedOpOne f, y⟫_ℂ = ⟪twistedScaleEmbed zero_le_one f, z⟫_ℂ) :
    ∃ f : TwistedSobolevSpace 1, twistedScaleEmbed zero_le_one f = y ∧ liftedOpOne f = z := by
  have hadj_seq : ∀ a : WeightedL2Seq 1,
      ⟪seqDiagOpToL2 a, weightedL2SeqToL2 0 y.fourierCoeff⟫_ℂ =
        ⟪seqDiagInclL2 a, weightedL2SeqToL2 0 z.fourierCoeff⟫_ℂ := by
    intro a
    have hf := hadj ⟨a⟩
    have h1 : ⟪liftedOpOne ⟨a⟩, y⟫_ℂ = ⟪seqDiagOpToL2 a, weightedL2SeqToL2 0 y.fourierCoeff⟫_ℂ := by
      rw [twistedSobolevSpace_inner_tsum,
        (lp.hasSum_inner (seqDiagOpToL2 a) (weightedL2SeqToL2 0 y.fourierCoeff)).tsum_eq.symm]
      congr 1 with k
      simp only [liftedOpOne_fourierCoeff, Real.rpow_zero, Complex.ofReal_one, one_mul,
        seqDiagOpToL2_apply, weightedL2SeqToL2_apply, twistedWeight_zero, RCLike.inner_apply,
        map_mul, map_add, conj_intCast_complex, map_div₀, map_one, Complex.conj_ofNat]
      exact mul_comm _ _
    have h2 : ⟪twistedScaleEmbed zero_le_one ⟨a⟩, z⟫_ℂ =
        ⟪seqDiagInclL2 a, weightedL2SeqToL2 0 z.fourierCoeff⟫_ℂ := by
      rw [twistedSobolevSpace_inner_tsum,
        (lp.hasSum_inner (seqDiagInclL2 a) (weightedL2SeqToL2 0 z.fourierCoeff)).tsum_eq.symm]
      congr 1 with k
      simp only [twistedScaleEmbed_apply, Real.rpow_zero, Complex.ofReal_one, one_mul,
        seqDiagInclL2_apply, weightedL2SeqToL2_apply, twistedWeight_zero, RCLike.inner_apply]
      ring
    rwa [← h1, ← h2]
  rcases seqDiagOp_selfAdjoint (weightedL2SeqToL2 0 y.fourierCoeff)
      (weightedL2SeqToL2 0 z.fourierCoeff) hadj_seq with ⟨a₀, ha1, ha2⟩
  refine ⟨⟨a₀⟩, ?_, ?_⟩
  · ext k
    have hk := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x k) ha1
    simpa [seqDiagInclL2_apply] using hk
  · ext k
    have hk := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x k) ha2
    simpa [seqDiagOpToL2_apply] using hk

/-- The lifted resolvent $(\widetilde{A} - \lambda)^{-1} =
\mathcal{F}_{1/2}^{-1} (A - \lambda)^{-1} \mathcal{F}_{1/2} : H^0_{1/2} \to H^0_{1/2}$
(`Proposition 4.6(3)`). -/
noncomputable def liftedResolvent (lam : ℂ) :
    TwistedSobolevSpace 0 →L[ℂ] TwistedSobolevSpace 0 :=
  ((twistedScaleFourierMap 0).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (((weightedL2SeqToL2 0).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((seqResolvent lam).comp
        (((weightedL2SeqToL2 0).toContinuousLinearEquiv.toContinuousLinearMap).comp
          (twistedScaleFourierMap 0).toContinuousLinearEquiv.toContinuousLinearMap)))

@[simp]
theorem liftedResolvent_fourierCoeff (lam : ℂ) (g : TwistedSobolevSpace 0) (k : ℤ) :
    (liftedResolvent lam g).fourierCoeff k =
      ((k : ℂ) + 1 / 2 - lam)⁻¹ * g.fourierCoeff k := by
  simp [liftedResolvent]

/-- **Proposition 4.6(3)**: For every
$\lambda \notin \{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$, the resolvent
$(\widetilde{A} - \lambda)^{-1}$ is compact on $H^0_{1/2}$. -/
theorem isCompactOperator_liftedResolvent (lam : ℂ) :
    IsCompactOperator (liftedResolvent lam) := by
  have h1 := (isCompactOperator_seqResolvent lam).comp_clm
    (((weightedL2SeqToL2 0).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (twistedScaleFourierMap 0).toContinuousLinearEquiv.toContinuousLinearMap)
  exact h1.clm_comp
    (((twistedScaleFourierMap 0).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (weightedL2SeqToL2 0).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-! ### 5. Comparison with the Standard Sobolev Scale (`Section 5`) -/

/-- Standard integer Sobolev weight $w^{\mathrm{std}}_s(k) = (1 + k^2)^{s/2}$ on $\mathbb{Z}$. -/
noncomputable def stdWeight (s : ℝ) (k : ℤ) : ℝ :=
  (1 + (k : ℝ) ^ 2) ^ (s / 2)

theorem stdWeight_pos (s : ℝ) (k : ℤ) : 0 < stdWeight s k :=
  Real.rpow_pos_of_pos (by linarith [sq_nonneg (k : ℝ)]) (s / 2)

/-- Standard weighted sequence space $\ell^2_{\mathrm{std},s}(\mathbb{Z})$ with weight
$(1 + k^2)^s$. -/
abbrev StdWeightedL2Seq (s : ℝ) :=
  SequenceSpace.WeightedLp 2 (stdWeight s) (stdWeight_pos s) ℂ

private lemma stdDeriv_bound (s : ℝ) (k : ℤ) :
    stdWeight s k * ‖((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)‖ ≤
      (2 * Real.pi) * stdWeight (s + 1) k := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hbase : 0 < 1 + (k : ℝ) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
  have hsq0 : (stdWeight s k) ^ 2 = (1 + (k : ℝ) ^ 2) ^ s := by
    rw [stdWeight, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; ring_nf
  have hsq1 : (stdWeight (s + 1) k) ^ 2 = (1 + (k : ℝ) ^ 2) ^ (s + 1) := by
    rw [stdWeight, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; ring_nf
  have hsucc : (1 + (k : ℝ) ^ 2) ^ (s + 1) =
      (1 + (k : ℝ) ^ 2) * (1 + (k : ℝ) ^ 2) ^ s := by
    rw [Real.rpow_add hbase, Real.rpow_one]; ring
  have hsq : (stdWeight s k * |2 * Real.pi * (k : ℝ)|) ^ 2 ≤
      ((2 * Real.pi) * stdWeight (s + 1) k) ^ 2 := by
    rw [mul_pow, hsq0, mul_pow, hsq1, hsucc]
    have h2 : |2 * Real.pi * (k : ℝ)| ^ 2 = (2 * Real.pi) ^ 2 * (k : ℝ) ^ 2 := by
      rw [sq_abs]; ring
    rw [h2]
    have hk : (k : ℝ) ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by linarith
    have hs_nn : 0 ≤ (1 + (k : ℝ) ^ 2) ^ s := Real.rpow_nonneg hbase.le s
    calc (1 + (k : ℝ) ^ 2) ^ s * ((2 * Real.pi) ^ 2 * (k : ℝ) ^ 2)
        = (2 * Real.pi) ^ 2 * ((k : ℝ) ^ 2 * (1 + (k : ℝ) ^ 2) ^ s) := by ring
      _ ≤ (2 * Real.pi) ^ 2 * ((1 + (k : ℝ) ^ 2) * (1 + (k : ℝ) ^ 2) ^ s) := by gcongr
  nlinarith [mul_nonneg (stdWeight_pos s k).le (abs_nonneg (2 * Real.pi * (k : ℝ))),
    mul_nonneg hpi (stdWeight_pos (s + 1) k).le]

/-- Standard periodic derivative operator
$D = i \frac{d}{dx} : \ell^2_{\mathrm{std},s+1}(\mathbb{Z}) \to
\ell^2_{\mathrm{std},s}(\mathbb{Z})$ with eigenvalues $2\pi k$ (`Section 5.1`). -/
noncomputable def stdDerivativeOp (s : ℝ) :
    StdWeightedL2Seq (s + 1) →L[ℂ] StdWeightedL2Seq s :=
  generalDiagCLM (stdWeight_pos s) (stdWeight_pos (s + 1))
    (fun k : ℤ ↦ ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ))
    (2 * Real.pi) (by positivity) (stdDeriv_bound s)

/-- **Section 5.1**: Unlike $\widetilde{A}$ (whose kernel is $\{0\}$), the standard derivative
operator $D = i \frac{d}{dx}$ has a nontrivial kernel spanned by the constant mode $k = 0$. -/
theorem stdDerivativeOp_ker_nontrivial (s : ℝ) :
    ∃ a : StdWeightedL2Seq (s + 1), a ≠ 0 ∧ stdDerivativeOp s a = 0 := by
  refine ⟨SequenceSpace.WeightedLp.single 2 0 1, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun x : StdWeightedL2Seq (s + 1) ↦ x 0) h0
    simp [SequenceSpace.WeightedLp.single_apply] at h
  · ext k
    simp only [stdDerivativeOp, generalDiagCLM_apply, SequenceSpace.WeightedLp.single_apply,
      SequenceSpace.WeightedLp.zero_apply, Pi.single_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]

/-- **Section 5.1**: The kernel of the standard periodic derivative operator $D = i \frac{d}{dx}$
is the one-dimensional space of constant functions (spanned by the $k = 0$ mode). -/
theorem ker_stdDerivativeOp_eq_span (s : ℝ) :
    LinearMap.ker (stdDerivativeOp s : StdWeightedL2Seq (s + 1) →ₗ[ℂ] StdWeightedL2Seq s) =
      Submodule.span ℂ {SequenceSpace.WeightedLp.single 2 0 1} := by
  ext a
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro ha
    refine ⟨a 0, ?_⟩
    ext k
    simp only [SequenceSpace.WeightedLp.smul_apply, SequenceSpace.WeightedLp.single_apply,
      Pi.single_apply, smul_eq_mul]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte, mul_zero]
      have hk0 := congrArg (fun x : StdWeightedL2Seq s ↦ x k) ha
      change ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * a k = 0 at hk0
      have hne : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hkR
      exact ((mul_eq_zero.mp hk0).resolve_left hne).symm
  · rintro ⟨c, rfl⟩
    ext k
    change ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
      (c • (SequenceSpace.WeightedLp.single 2 0 1 : StdWeightedL2Seq (s + 1))) k = 0
    simp only [SequenceSpace.WeightedLp.smul_apply, SequenceSpace.WeightedLp.single_apply,
      Pi.single_apply, smul_eq_mul]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]

private lemma twistedDeriv_bound (s : ℝ) (k : ℤ) :
    twistedWeight s k * ‖((2 * Real.pi * ((k : ℝ) + 1 / 2) : ℝ) : ℂ)‖ ≤
      (2 * Real.pi) * twistedWeight (s + 1) k := by
  have hcast : ((2 * Real.pi * ((k : ℝ) + 1 / 2) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) + 1 / 2) := by
    push_cast; ring
  rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := halfInt_abs_le_twistedWeight_succ s k
  rw [one_mul] at h
  calc twistedWeight s k * (2 * Real.pi * ‖(k : ℂ) + 1 / 2‖)
      = (2 * Real.pi) * (twistedWeight s k * ‖(k : ℂ) + 1 / 2‖) := by ring
    _ ≤ (2 * Real.pi) * twistedWeight (s + 1) k :=
        mul_le_mul_of_nonneg_left h (by positivity)

/-- Twisted derivative operator $D_{1/2} = i \frac{d}{dx} : \ell^2_{s+1}(\mathbb{Z}) \to
\ell^2_s(\mathbb{Z})$ with eigenvalues $2\pi (k + \tfrac{1}{2})$ (`Section 5.1`, comparison
table). -/
noncomputable def twistedDerivativeOp (s : ℝ) :
    WeightedL2Seq (s + 1) →L[ℂ] WeightedL2Seq s :=
  weightedDiagCLM (fun k : ℤ ↦ ((2 * Real.pi * ((k : ℝ) + 1 / 2) : ℝ) : ℂ))
    (2 * Real.pi) (by positivity) (twistedDeriv_bound s)

@[simp]
theorem twistedDerivativeOp_apply (s : ℝ) (a : WeightedL2Seq (s + 1)) (k : ℤ) :
    twistedDerivativeOp s a k = ((2 * Real.pi * ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * a k := by
  simp [twistedDerivativeOp]

/-- **Section 5.1**: Unlike the periodic derivative $D$, the twisted derivative operator
$D_{1/2} = i \frac{d}{dx}$ has trivial kernel $\ker(D_{1/2}) = \{0\}$ since
$2\pi(k + \tfrac{1}{2}) \neq 0$ for all $k \in \mathbb{Z}$. -/
theorem ker_twistedDerivativeOp_eq_bot (s : ℝ) :
    LinearMap.ker (twistedDerivativeOp s : WeightedL2Seq (s + 1) →ₗ[ℂ] WeightedL2Seq s) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro a b hab
  ext k
  have hk := congrArg (fun x : WeightedL2Seq s ↦ x k) hab
  change (twistedDerivativeOp s) a k = (twistedDerivativeOp s) b k at hk
  simp only [twistedDerivativeOp_apply] at hk
  have hne : ((2 * Real.pi * ((k : ℝ) + 1 / 2) : ℝ) : ℂ) ≠ 0 := by
    have hcast : ((2 * Real.pi * ((k : ℝ) + 1 / 2) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) + 1 / 2) := by
      push_cast; ring
    rw [hcast]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      (halfInt_ne_zero k)
  exact mul_left_cancel₀ hne hk

/-- **Section 5.3**: Standard Fourier modes satisfy periodic boundary behavior
$\varphi_k(x + 1) = \varphi_k(x)$, whereas twisted modes satisfy antiperiodic behavior
$\psi_k(x + 1) = -\psi_k(x)$. -/
theorem stdFourierExp_add_one (k : ℤ) (x : ℝ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑(x + 1)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑x) := by
  have h : 2 * ↑Real.pi * Complex.I * ↑k * ↑(x + 1) =
      2 * ↑Real.pi * Complex.I * ↑k * ↑x + ↑k * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Antiperiodicity $\psi_k(x + 1) = -\psi_k(x)$ of the twisted half-integer modes
(`Section 5.3`). -/
theorem twistedHalfIntExp_add_one (k : ℤ) (x : ℝ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (↑k + 1 / 2) * ↑(x + 1)) =
      -Complex.exp (2 * ↑Real.pi * Complex.I * (↑k + 1 / 2) * ↑x) := by
  have h : 2 * ↑Real.pi * Complex.I * (↑k + 1 / 2) * ↑(x + 1) =
      2 * ↑Real.pi * Complex.I * (↑k + 1 / 2) * ↑x +
        ↑k * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_pi_mul_I]
  ring

end

end Papers.arxiv_2601_10753
