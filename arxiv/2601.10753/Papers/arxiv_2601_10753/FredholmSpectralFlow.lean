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

public import PaperLib.Analysis.Spectral.CompactResolventFlow
public import Papers.arxiv_2601_10753.CanonicalUnbounded
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.ContinuousFamily

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Fredholm Theory, Perturbations, Spectral Flow, and Antiperiodic Boundary Value Problem

This module formalizes Sections 6, 7, and 8 (`\label{sec:fredholm}`,
and `\label{sec:example}`) of Chakraborty and Kumar, *Fredholm Theory on Twisted Hilbert Scales:
A Frame-Theoretic Approach to Half-Integer Fourier Modes* (`arXiv:2601.10753v1`), under standard
Lean axioms:

- **Section 6**: Closed range, trivial kernel, surjectivity, Fredholmness,
  and index zero $\mathrm{ind}(\widetilde{A}) = 0$ of $\widetilde{A} : H^{s+1}_{1/2} \to
  H^s_{1/2}$ (`liftedOp_isFredholm`, `liftedOp_index_eq_zero`, Theorem 6.1 `\label{thm:fredholm}`).
- **Section 7**: Bounded perturbation stability (`perturbedLiftedOp`,
  Theorem 7.1 `\label{thm:stability}`), unbounded perturbed family `perturbedLiftedPMapScale` with
  self-adjointness, compact resolvent, and norm-resolvent continuity (Definition 7.2), genuine
  Phillips spectral flow `twistedSpectralFlow` via `LinearPMap.spectralFlow` (Theorem 7.3
  `\label{thm:spectral-flow}`), rank-1 compact counterexample $B_t = -t P_0$ with spectral flow
  $-1 \neq 0$ (`corollary_7_4_counterexample`), and sharp repairs (`corollary_7_4_repair`,
  `corollary_7_4_repair_of_zero_mem_resolventSet`).
- **Section 8**: Unique solvability of $\widetilde{A}u = g$ in
  $H^1_{1/2}$ (`solveTwistedBVP`, `solveTwistedBVP_hasSum`, `solveTwistedBVP_hasSum_L2`),
  explicit solution $2e^{\pi i x}$ for $e^{\pi i x}$ (`solveTwistedBVP_example`,
  `twistedContinuousRep_solveTwistedBVP_example`), continuity and antiperiodicity
  (`summable_fourierCoeff_of_H1`, `twistedContinuousRep_add_one`), and $L^2$ identification
  (`twistedSobolevSpaceToTwistedHilbert_ae_eq_twistedContinuousRep`, Remark 8.2).

## Main declarations

- `Papers.arxiv_2601_10753.liftedOp_isFredholm`, `liftedOp_index_eq_zero`: Theorem 6.1.
- `Papers.arxiv_2601_10753.perturbedLiftedOp`, `perturbedLiftedOp_isFredholm`,
  `perturbedLiftedOp_index_eq_zero`: Theorem 7.1.
- `Papers.arxiv_2601_10753.perturbedLiftedPMapScale`, `perturbedLiftedPMap`,
  `twistedSpectralFlow`, `twistedSpectralFlow_eq_flowSum`,
  `twistedSpectralFlow_eq_ncard_of_eigenbasis`: Definition 7.2 & Theorem 7.3.
- `Papers.arxiv_2601_10753.corollary_7_4_counterexample`, `corollary_7_4_repair`,
  `corollary_7_4_repair_of_zero_mem_resolventSet`: Corollary 7.4.
- `Papers.arxiv_2601_10753.solveTwistedBVP`, `solveTwistedBVP_hasSum`,
  `solveTwistedBVP_hasSum_L2`, `solveTwistedBVP_example`, `twistedContinuousRep`,
  `twistedSobolevSpaceToTwistedHilbert_ae_eq_twistedContinuousRep`,
  `twistedContinuousRep_add_one`: Section 8.

## Source correspondence

Corresponds to `Main.tex`:
- Theorem 6.1: `liftedOp_isClosed_range`, `liftedOp_ker_eq_bot`,
  `liftedOp_surjective`, `liftedOp_isFredholm`, `liftedOp_index_eq_zero`.
- Theorem 7.1: `perturbedLiftedOp`,
  `isCompactOperator_comp_twistedScaleEmbedSucc`, `perturbedLiftedOp_isFredholm`,
  `perturbedLiftedOp_index_eq_zero`.
- Definition 7.2 & Theorem 7.3: `perturbedLiftedOpFamily`,
  `perturbedLiftedPMapScale`, `perturbedLiftedPMap`, `perturbedLiftedPMapScale_isSelfAdjoint`,
  `perturbedLiftedPMapScale_hasCompactResolvent`, `perturbedLiftedPMapScale_continuousOn_resolvent`,
  `twistedSpectralFlow`, `exists_twistedSpectralFlow_partition`, `twistedSpectralFlow_eq_flowSum`,
  `twistedSpectralFlow_eq_ncard_of_eigenbasis`,
  `twistedSpectralFlow_eq_ncard_of_eigenbasis_ne_zero`, `abs_twistedSpectralFlow_le_ncard_crossing`.
- Corollary 7.4: `modeZeroProjScale`, `modeZeroProj`, `counterexamplePerturbScale`,
  `counterexamplePerturb`, `perturbedLiftedPMapScale_counterexample_eigenpair`,
  `corollary_7_4_counterexample`, `perturbedLiftedOp_eigenvalue_norm_ge`,
  `corollary_7_4_repair`, `corollary_7_4_repair_of_zero_mem_resolventSet`.
- Section 8: `solveTwistedBVP`, `liftedOpOne_solveTwistedBVP`,
  `solveTwistedBVP_unique`, `solveTwistedBVP_hasSum`, `solveTwistedBVP_hasSum_L2`,
  `twistedMode_inner_example`, `solveTwistedBVP_example`, `explicit_solution_antiperiodic`,
  `summable_fourierCoeff_of_H1`, `twistedContinuousRep`,
  `twistedSobolevSpaceToTwistedHilbert_ae_eq_twistedContinuousRep`,
  `twistedContinuousRep_solveTwistedBVP_example`, `twistedContinuousRep_add_one`,
  `twistedContinuousRep_solveTwistedBVP_one_eq_neg_zero`.

## Formalization Notes

Corollary 7.4 in `Main.tex` states that
compactness of $B_t$ for all $t \in [0, 1]$ implies $\mathrm{sf}\{\widetilde{A}_t\}_{t \in [0, 1]}
= 0$. Compactness preserves the essential spectrum rather than preventing discrete eigenvalues from
crossing zero: $B_t = -t P_0$ on $H^s_{1/2}$ shifts the $k = 0$ eigenvalue from $\tfrac{1}{2}$ to
$-\tfrac{1}{2}$, giving Phillips spectral flow $-1 \ne 0$ (`corollary_7_4_counterexample`).
Requiring $\|B_t\| < \tfrac{1}{2}$ (`corollary_7_4_repair`) or $0 \in \rho(\widetilde{A}_s + B_t)$
(`corollary_7_4_repair_of_zero_mem_resolventSet`) on $[0, 1]$ yields $\mathrm{sf}\{\widetilde{A}_t\}
= 0$.
-/

namespace Papers.arxiv_2601_10753

public section

open scoped ComplexConjugate ENNReal InnerProductSpace
open Filter Topology

private lemma halfInt_ne_zero (k : ℤ) : ((k : ℂ) + 1 / 2) ≠ 0 := by
  have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.ofReal_ne_zero]; intro h0
  have hk : (2 : ℝ) * (k : ℝ) + 1 = 0 := by linarith
  exact absurd (by exact_mod_cast hk : (2 : ℤ) * k + 1 = 0) (by omega)

private lemma halfInt_real_ne_zero (k : ℤ) : (k : ℝ) + 1 / 2 ≠ 0 := by
  intro h0; have hk : (2 : ℝ) * (k : ℝ) + 1 = 0 := by linarith
  exact absurd (by exact_mod_cast hk : (2 : ℤ) * k + 1 = 0) (by omega)

private lemma half_le_abs_halfInt (k : ℤ) : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
  rcases le_or_gt (0 : ℤ) k with hk | hk
  · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [abs_of_neg (by linarith)]; linarith

private lemma fourierCoeff_add {s : ℝ} (f g : TwistedSobolevSpace s) (k : ℤ) :
    (f + g).fourierCoeff k = f.fourierCoeff k + g.fourierCoeff k := by
  simpa using congrArg (fun a : WeightedL2Seq s ↦ a k) (map_add (twistedScaleFourierMap s) f g)

private lemma fourierCoeff_smul {s : ℝ} (c : ℂ) (f : TwistedSobolevSpace s) (k : ℤ) :
    (c • f).fourierCoeff k = c * f.fourierCoeff k := by
  have h := congrArg (fun a : WeightedL2Seq s ↦ a k) (map_smul (twistedScaleFourierMap s) c f)
  simpa only [twistedScaleFourierMap_apply, SequenceSpace.WeightedLp.smul_apply,
    smul_eq_mul] using h

private lemma fourierCoeff_cast {s t : ℝ} (hst : s = t) (f : TwistedSobolevSpace s) (k : ℤ) :
    (hst ▸ f : TwistedSobolevSpace t).fourierCoeff k = f.fourierCoeff k := by
  subst hst; rfl

private lemma liftedOpInv_comp_liftedOp (s : ℝ) : (liftedOpInv s).comp (liftedOp s) = 1 := by
  ext f k
  simp only [ContinuousLinearMap.comp_apply, liftedOpInv_fourierCoeff,
    liftedOp_fourierCoeff, one_apply_eq_self]
  exact inv_mul_cancel_left₀ (halfInt_ne_zero k) (f.fourierCoeff k)

private lemma liftedOp_comp_liftedOpInv (s : ℝ) : (liftedOp s).comp (liftedOpInv s) = 1 := by
  ext g k
  simp only [ContinuousLinearMap.comp_apply, liftedOp_fourierCoeff,
    liftedOpInv_fourierCoeff, one_apply_eq_self]
  exact mul_inv_cancel_left₀ (halfInt_ne_zero k) (g.fourierCoeff k)

/-! ### 1. Fredholm Property of $\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$ (`Section 6`) -/

/-- Injectivity of $\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$. -/
theorem liftedOp_injective (s : ℝ) : Function.Injective (liftedOp s) := by
  intro f₁ f₂ hf
  have h := congrArg (liftedOpInv s) hf
  have h1 := congrArg (fun T : _ →L[ℂ] _ ↦ T f₁) (liftedOpInv_comp_liftedOp s)
  have h2 := congrArg (fun T : _ →L[ℂ] _ ↦ T f₂) (liftedOpInv_comp_liftedOp s)
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1 h2
  exact h1.symm.trans (h.trans h2)

/-- Surjectivity of $\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$ (trivial cokernel). -/
theorem liftedOp_surjective (s : ℝ) : Function.Surjective (liftedOp s) := by
  intro g; refine ⟨liftedOpInv s g, ?_⟩
  simpa using congrArg (fun T : _ →L[ℂ] _ ↦ T g) (liftedOp_comp_liftedOpInv s)

/-- Bijectivity of $\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$. -/
theorem liftedOp_bijective (s : ℝ) : Function.Bijective (liftedOp s) :=
  ⟨liftedOp_injective s, liftedOp_surjective s⟩

/-- The range of $\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$ is all of $H^s_{1/2}$. -/
theorem liftedOp_range_eq_top (s : ℝ) :
    LinearMap.range (liftedOp s : TwistedSobolevSpace (s + 1) →ₗ[ℂ] TwistedSobolevSpace s) = ⊤ :=
  LinearMap.range_eq_top.mpr (liftedOp_surjective s)

/-- Closed range of $\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$ (`Theorem 6.1(1)`). -/
theorem liftedOp_isClosed_range (s : ℝ) :
    IsClosed
      (LinearMap.range (liftedOp s : TwistedSobolevSpace (s + 1) →ₗ[ℂ] TwistedSobolevSpace s) :
        Set (TwistedSobolevSpace s)) := by
  rw [liftedOp_range_eq_top s, Submodule.top_coe]; exact isClosed_univ

/-- Trivial kernel $\ker(\widetilde{A}) = \{0\}$ (`Theorem 6.1(2)`). -/
theorem liftedOp_ker_eq_bot (s : ℝ) :
    LinearMap.ker (liftedOp s : TwistedSobolevSpace (s + 1) →ₗ[ℂ] TwistedSobolevSpace s) = ⊥ :=
  ker_liftedOp_eq_bot s

/-- **Theorem 6.1 (`\label{thm:fredholm}`, Fredholm property)**: For every $s \in \mathbb{R}$,
the canonical lifted operator $\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$ is Fredholm. -/
theorem liftedOp_isFredholm (s : ℝ) : ContinuousLinearMap.IsFredholm (liftedOp s) := by
  refine .of_isCompactOperator_comp_sub_one (S := liftedOpInv s) ?_ ?_
  · rw [liftedOpInv_comp_liftedOp s, sub_self]; simpa using (isCompactOperator_zero :
      IsCompactOperator (0 : TwistedSobolevSpace (s + 1) → TwistedSobolevSpace (s + 1)))
  · rw [liftedOp_comp_liftedOpInv s, sub_self]; simpa using (isCompactOperator_zero :
      IsCompactOperator (0 : TwistedSobolevSpace s → TwistedSobolevSpace s))

/-- **Theorem 6.1 (`\label{thm:fredholm}`, index zero)**: $\mathrm{ind}(\widetilde{A}) = 0$. -/
theorem liftedOp_index_eq_zero (s : ℝ) : ContinuousLinearMap.index (liftedOp s) = 0 :=
  ContinuousLinearMap.index_eq_zero_of_bijective (liftedOp s) (liftedOp_bijective s)

/-! ### 2. Stability under Bounded Perturbations (`Theorem 7.1`) -/

/-- Bounded perturbation $\widetilde{A}_B := \widetilde{A} + B \circ J :
H^{s+1}_{1/2} \to H^s_{1/2}$ (`Theorem 7.1`). -/
noncomputable def perturbedLiftedOp {s : ℝ}
    (B : TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) :
    TwistedSobolevSpace (s + 1) →L[ℂ] TwistedSobolevSpace s :=
  liftedOp s + B.comp (twistedScaleEmbedSucc s)

@[simp]
theorem perturbedLiftedOp_apply {s : ℝ}
    (B : TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s)
    (f : TwistedSobolevSpace (s + 1)) :
    perturbedLiftedOp B f = liftedOp s f + B (twistedScaleEmbedSucc s f) := by
  simp [perturbedLiftedOp]

/-- $B \circ J : H^{s+1}_{1/2} \to H^s_{1/2}$ is compact for bounded $B$. -/
theorem isCompactOperator_comp_twistedScaleEmbedSucc {s : ℝ}
    (B : TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) :
    IsCompactOperator (B.comp (twistedScaleEmbedSucc s)) :=
  (isCompactOperator_twistedScaleEmbedSucc s).clm_comp B

/-- **Theorem 7.1 (`\label{thm:stability}`, Fredholm stability)**: $\widetilde{A}_B$ is
Fredholm. -/
theorem perturbedLiftedOp_isFredholm {s : ℝ}
    (B : TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) :
    ContinuousLinearMap.IsFredholm (perturbedLiftedOp B) :=
  (liftedOp_isFredholm s).add_of_isCompactOperator (isCompactOperator_comp_twistedScaleEmbedSucc B)

/-- **Theorem 7.1 (`\label{thm:stability}`, index invariance)**:
$\mathrm{ind}(\widetilde{A}_B) = 0$. -/
theorem perturbedLiftedOp_index_eq_zero {s : ℝ}
    (B : TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) :
    ContinuousLinearMap.index (perturbedLiftedOp B) = 0 := by
  rw [perturbedLiftedOp, ContinuousLinearMap.index_add_of_isCompactOperator
      (liftedOp_isFredholm s) (isCompactOperator_comp_twistedScaleEmbedSucc B),
    liftedOp_index_eq_zero]

/-! ### 3. Continuous Families and Genuine Phillips Spectral Flow (`Definition 7.2`,
`Theorem 7.3`) -/

/-- One-parameter family $\widetilde{A}_t := \widetilde{A} + B_t \circ J :
H^{s+1}_{1/2} \to H^s_{1/2}$ (`Definition 7.2`). -/
noncomputable def perturbedLiftedOpFamily {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (t : ℝ) :
    TwistedSobolevSpace (s + 1) →L[ℂ] TwistedSobolevSpace s :=
  perturbedLiftedOp (B t)

@[simp]
theorem perturbedLiftedOpFamily_apply {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (t : ℝ)
    (f : TwistedSobolevSpace (s + 1)) :
    perturbedLiftedOpFamily B t f = perturbedLiftedOp (B t) f := by
  simp [perturbedLiftedOpFamily]

/-- Every operator $\widetilde{A}_t$ in the perturbed family is Fredholm. -/
theorem perturbedLiftedOpFamily_isFredholm {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (t : ℝ) :
    ContinuousLinearMap.IsFredholm (perturbedLiftedOpFamily B t) :=
  perturbedLiftedOp_isFredholm (B t)

/-- Every operator $\widetilde{A}_t$ in the perturbed family has Fredholm index zero. -/
theorem perturbedLiftedOpFamily_index_eq_zero {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (t : ℝ) :
    ContinuousLinearMap.index (perturbedLiftedOpFamily B t) = 0 :=
  perturbedLiftedOp_index_eq_zero (B t)

/-- If $B_t$ is symmetric on $H^0_{1/2}$, then $\widetilde{A}_t$ is symmetric on
$H^1_{1/2} \subset H^0_{1/2}$. -/
theorem perturbedLiftedOpFamily_symmetric
    {B : ℝ → TwistedSobolevSpace 0 →L[ℂ] TwistedSobolevSpace 0}
    (hB : ∀ t, ∀ x y : TwistedSobolevSpace 0, ⟪B t x, y⟫_ℂ = ⟪x, B t y⟫_ℂ)
    (t : ℝ) (f g : TwistedSobolevSpace (0 + 1)) :
    ⟪perturbedLiftedOpFamily B t f, twistedScaleEmbedSucc 0 g⟫_ℂ =
      ⟪twistedScaleEmbedSucc 0 f, perturbedLiftedOpFamily B t g⟫_ℂ := by
  have hl (x : TwistedSobolevSpace (0 + 1)) : liftedOpOne ((zero_add (1 : ℝ)) ▸ x) = liftedOp 0 x :=
    by ext k; simp only [liftedOpOne_fourierCoeff, liftedOp_fourierCoeff, fourierCoeff_cast]
  have hj (x : TwistedSobolevSpace (0 + 1)) :
      twistedScaleEmbed zero_le_one ((zero_add (1 : ℝ)) ▸ x) = twistedScaleEmbedSucc 0 x := by
    ext k; simp only [twistedScaleEmbed_apply, twistedScaleEmbedSucc_apply, fourierCoeff_cast]
  simp only [perturbedLiftedOpFamily_apply, perturbedLiftedOp_apply, inner_add_left,
    inner_add_right]
  rw [← hl f, ← hl g, ← hj f, ← hj g, liftedOp_symmetric, hj f, hj g, hB t]

/-- Unbounded perturbed family $\widetilde{A}_t = B_t + \widetilde{A}_s :
H^s_{1/2} \supset H^{s+1}_{1/2} \to H^s_{1/2}$ (`Definition 7.2`). -/
@[expose] noncomputable def perturbedLiftedPMapScale {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (t : ℝ) :
    TwistedSobolevSpace s →ₗ.[ℂ] TwistedSobolevSpace s :=
  (B t).toLinearMap +ᵥ liftedPMapScale s

/-- Unbounded perturbed family $\widetilde{A}_t = B_t + \widetilde{A} :
H^0_{1/2} \supset H^1_{1/2} \to H^0_{1/2}$ at base scale $s = 0$ (`Definition 7.2`). -/
@[expose] noncomputable def perturbedLiftedPMap
    (B : ℝ → TwistedSobolevSpace 0 →L[ℂ] TwistedSobolevSpace 0) (t : ℝ) :
    TwistedSobolevSpace 0 →ₗ.[ℂ] TwistedSobolevSpace 0 :=
  (B t).toLinearMap +ᵥ liftedPMap

@[simp]
theorem perturbedLiftedPMapScale_domain_eq {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (t : ℝ) :
    (perturbedLiftedPMapScale B t).domain = (liftedPMapScale s).domain :=
  rfl

theorem perturbedLiftedPMapScale_zero
    (B : ℝ → TwistedSobolevSpace 0 →L[ℂ] TwistedSobolevSpace 0) (t : ℝ) :
    perturbedLiftedPMapScale B t = perturbedLiftedPMap B t := by
  rw [perturbedLiftedPMapScale, perturbedLiftedPMap, liftedPMapScale_zero]

/-- On $H^{s+1}_{1/2} \subset H^s_{1/2}$, `perturbedLiftedPMapScale B t` coincides with
`perturbedLiftedOpFamily B t`. -/
theorem perturbedLiftedPMapScale_apply {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (t : ℝ)
    (f : TwistedSobolevSpace (s + 1))
    (hx : twistedScaleEmbed (by linarith : s ≤ s + 1) f ∈
      (perturbedLiftedPMapScale B t).domain) :
    perturbedLiftedPMapScale B t ⟨twistedScaleEmbed (by linarith : s ≤ s + 1) f, hx⟩ =
      perturbedLiftedOpFamily B t f := by
  have hx' : twistedScaleEmbed (by linarith : s ≤ s + 1) f ∈ (liftedPMapScale s).domain :=
    (perturbedLiftedPMapScale_domain_eq B t) ▸ hx
  change ((B t).toLinearMap +ᵥ liftedPMapScale s)
      ⟨twistedScaleEmbed (by linarith : s ≤ s + 1) f, hx⟩ = _
  rw [LinearPMap.vadd_apply]
  change B t (twistedScaleEmbed (by linarith : s ≤ s + 1) f) +
      liftedPMapScale s ⟨twistedScaleEmbed (by linarith : s ≤ s + 1) f, hx'⟩ =
    liftedOp s f + B t (twistedScaleEmbedSucc s f)
  rw [liftedPMapScale_apply s f hx', twistedScaleEmbedSucc_eq s, add_comm]

/-- Self-adjointness of `perturbedLiftedPMapScale B t` whenever `B t` is self-adjoint
(`Theorem 7.3`). -/
theorem perturbedLiftedPMapScale_isSelfAdjoint {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (t : ℝ)
    (hBt : IsSelfAdjoint (B t)) :
    IsSelfAdjoint (perturbedLiftedPMapScale B t) :=
  LinearPMap.isSelfAdjoint_perturb_bounded (liftedPMapScale_isSelfAdjoint s) hBt

/-- Compact resolvent of `perturbedLiftedPMapScale B t` (`Theorem 7.3`). -/
theorem perturbedLiftedPMapScale_hasCompactResolvent {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (t : ℝ) :
    (perturbedLiftedPMapScale B t).HasCompactResolvent :=
  LinearPMap.hasCompactResolvent_perturb_bounded (liftedPMapScale_isSelfAdjoint s)
    (liftedPMapScale_hasCompactResolvent s)

/-- Norm resolvent continuity of `t ↦ (perturbedLiftedPMapScale B t).resolvent z`
(`Theorem 7.3`). -/
theorem perturbedLiftedPMapScale_continuousOn_resolvent {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) (S : Set ℝ) (z : ℂ)
    (hB : ContinuousOn B S) (hres : ∀ t ∈ S, z ∈ (perturbedLiftedPMapScale B t).resolventSet) :
    ContinuousOn (fun t ↦ (perturbedLiftedPMapScale B t).resolvent z) S :=
  (LinearPMap.continuousOn_resolvent_vadd (liftedPMapScale s) z).comp hB fun t ht ↦ hres t ht

/-- **Theorem 7.3**: Genuine Phillips spectral flow
$\mathrm{sf}\{\widetilde{A}_t\}_{t \in [0,1]}$ of $t \mapsto B_t + \widetilde{A}_s$ on
$H^s_{1/2}$. -/
noncomputable def twistedSpectralFlow {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) : ℤ :=
  LinearPMap.spectralFlow (liftedPMapScale s) B

theorem twistedSpectralFlow_def {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s) :
    twistedSpectralFlow B = LinearPMap.spectralFlow (liftedPMapScale s) B := by
  rw [twistedSpectralFlow]

/-- Existence of an admissible Phillips spectral-flow partition on $[0, 1]$ (`Theorem 7.3`). -/
theorem exists_twistedSpectralFlow_partition {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s)
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (B t)) :
    Nonempty (LinearPMap.SpectralFlowPartition (liftedPMapScale s) B 0 1) :=
  LinearPMap.exists_spectralFlowPartition (liftedPMapScale_isSelfAdjoint s)
    (liftedPMapScale_hasCompactResolvent s) zero_le_one hBcont hBsa

/-- Partition and cutoff independence for `twistedSpectralFlow` (`Theorem 7.3`). -/
theorem twistedSpectralFlow_eq_flowSum {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s)
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (B t))
    (P : LinearPMap.SpectralFlowPartition (liftedPMapScale s) B 0 1) :
    twistedSpectralFlow B = P.flowSum := by
  rw [twistedSpectralFlow_def]
  exact LinearPMap.spectralFlow_eq_flowSum (liftedPMapScale_isSelfAdjoint s)
    (liftedPMapScale_hasCompactResolvent s) hBcont hBsa P

/-- Eigenbasis crossing formula for `twistedSpectralFlow` on `twistedSobolevBasis s`
(`Theorem 7.3`). -/
theorem twistedSpectralFlow_eq_ncard_of_eigenbasis {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s)
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (B t)) (μ : ℤ → ℝ → ℝ)
    (hcont : ∀ k : ℤ, ContinuousOn (μ k) (Set.Icc 0 1))
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℤ,
      ∃ hk : twistedSobolevBasis s k ∈ (perturbedLiftedPMapScale B t).domain,
        perturbedLiftedPMapScale B t ⟨twistedSobolevBasis s k, hk⟩ =
          (μ k t : ℂ) • twistedSobolevBasis s k)
    (hfin : {k : ℤ | ∃ t ∈ Set.Icc (0 : ℝ) 1, μ k t = 0}.Finite) :
    twistedSpectralFlow B =
      ({k : ℤ | μ k 0 < 0 ∧ 0 ≤ μ k 1}.ncard : ℤ) -
        ({k : ℤ | 0 ≤ μ k 0 ∧ μ k 1 < 0}.ncard : ℤ) := by
  rw [twistedSpectralFlow_def]
  exact LinearPMap.spectralFlow_eq_ncard_of_eigenbasis (liftedPMapScale_isSelfAdjoint s)
    (liftedPMapScale_hasCompactResolvent s) hBcont hBsa (twistedSobolevBasis s) μ hcont heig hfin

/-- Eigenbasis crossing formula when $0$ is not an eigenvalue at $t = 0, 1$ (`Theorem 7.3`). -/
theorem twistedSpectralFlow_eq_ncard_of_eigenbasis_ne_zero {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s)
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (B t)) (μ : ℤ → ℝ → ℝ)
    (hcont : ∀ k : ℤ, ContinuousOn (μ k) (Set.Icc 0 1))
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℤ,
      ∃ hk : twistedSobolevBasis s k ∈ (perturbedLiftedPMapScale B t).domain,
        perturbedLiftedPMapScale B t ⟨twistedSobolevBasis s k, hk⟩ =
          (μ k t : ℂ) • twistedSobolevBasis s k)
    (hfin : {k : ℤ | ∃ t ∈ Set.Icc (0 : ℝ) 1, μ k t = 0}.Finite)
    (hne : ∀ k : ℤ, μ k 0 ≠ 0 ∧ μ k 1 ≠ 0) :
    twistedSpectralFlow B =
      ({k : ℤ | μ k 0 < 0 ∧ 0 < μ k 1}.ncard : ℤ) -
        ({k : ℤ | 0 < μ k 0 ∧ μ k 1 < 0}.ncard : ℤ) := by
  rw [twistedSpectralFlow_def, LinearPMap.spectralFlow_def]
  exact LinearPMap.spectralFlowOn_eq_ncard_of_eigenbasis_ne_zero (liftedPMapScale_isSelfAdjoint s)
    (liftedPMapScale_hasCompactResolvent s) zero_le_one hBcont hBsa (twistedSobolevBasis s)
    μ hcont heig hfin hne

/-- Crossing-count bound $|\mathrm{sf}\{\widetilde{A}_t\}| \le \#\{k : \exists t \in [0, 1],\,
\mu_k(t) = 0\}$ (`Theorem 7.3`). -/
theorem abs_twistedSpectralFlow_le_ncard_crossing {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s)
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (B t)) (μ : ℤ → ℝ → ℝ)
    (hcont : ∀ k : ℤ, ContinuousOn (μ k) (Set.Icc 0 1))
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℤ,
      ∃ hk : twistedSobolevBasis s k ∈ (perturbedLiftedPMapScale B t).domain,
        perturbedLiftedPMapScale B t ⟨twistedSobolevBasis s k, hk⟩ =
          (μ k t : ℂ) • twistedSobolevBasis s k)
    (hfin : {k : ℤ | ∃ t ∈ Set.Icc (0 : ℝ) 1, μ k t = 0}.Finite) :
    |(twistedSpectralFlow B : ℝ)| ≤
      ({k : ℤ | ∃ t ∈ Set.Icc (0 : ℝ) 1, μ k t = 0}.ncard : ℝ) := by
  rw [twistedSpectralFlow_def, LinearPMap.spectralFlow_def]
  exact LinearPMap.abs_spectralFlowOn_le_ncard_crossing_of_eigenbasis
    (liftedPMapScale_isSelfAdjoint s) (liftedPMapScale_hasCompactResolvent s) zero_le_one
    hBcont hBsa (twistedSobolevBasis s) μ hcont heig hfin

/-! ### 4. Corollary 7.4: Rank-One Counterexample and Small-Perturbation Repair -/

private lemma inner_twistedSobolevBasis (s : ℝ) (k : ℤ) (f : TwistedSobolevSpace s) :
    ⟪twistedSobolevBasis s k, f⟫_ℂ = (twistedWeight s k : ℂ) * f.fourierCoeff k := by
  rw [twistedSobolevSpace_inner_tsum, tsum_eq_single k]
  · rw [twistedSobolevBasis_fourierCoeff]
    simp only [↓reduceIte, Complex.conj_ofReal]
    have hmul : (((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s : ℝ) : ℂ) =
        (twistedWeight s k : ℂ) * (twistedWeight s k : ℂ) := by
      rw [← sq, ← Complex.ofReal_pow, twistedWeight_sq]
    have hwt : twistedWeight s k * twistedWeight (-s) k = 1 := by
      rw [← twistedWeight_add, add_neg_cancel, twistedWeight_zero]
    calc (((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s : ℝ) : ℂ) *
          ((twistedWeight (-s) k : ℂ) * f.fourierCoeff k)
        = (twistedWeight s k : ℂ) * ((twistedWeight s k * twistedWeight (-s) k : ℝ) : ℂ) *
            f.fourierCoeff k := by rw [hmul]; push_cast; ring
      _ = (twistedWeight s k : ℂ) * f.fourierCoeff k := by rw [hwt, Complex.ofReal_one, mul_one]
  · intro m hm; rw [twistedSobolevBasis_fourierCoeff]; simp [hm]

/-- Orthogonal projection $P_0$ onto the fundamental twisted mode $\psi_0$ in $H^s_{1/2}$. -/
noncomputable def modeZeroProjScale (s : ℝ) :
    TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s :=
  InnerProductSpace.rankOne ℂ (twistedSobolevBasis s 0) (twistedSobolevBasis s 0)

@[simp]
theorem modeZeroProjScale_apply (s : ℝ) (f : TwistedSobolevSpace s) :
    modeZeroProjScale s f = (f.fourierCoeff 0) • twistedSobolevMode s 0 := by
  have hwt : (twistedWeight s 0 : ℂ) * (twistedWeight (-s) 0 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← twistedWeight_add, add_neg_cancel, twistedWeight_zero,
      Complex.ofReal_one]
  rw [modeZeroProjScale, InnerProductSpace.rankOne_apply, inner_twistedSobolevBasis,
    twistedSobolevBasis_apply, smul_smul, mul_right_comm, hwt, one_mul]

private lemma modeZeroProjScale_basis (s : ℝ) (k : ℤ) :
    modeZeroProjScale s (twistedSobolevBasis s k) =
      if k = 0 then twistedSobolevBasis s 0 else 0 := by
  rw [modeZeroProjScale, InnerProductSpace.rankOne_apply,
    orthonormal_iff_ite.mp (twistedSobolevBasis s).orthonormal 0 k]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, Ne.symm hk]

/-- `modeZeroProjScale s` has rank one and is therefore compact on $H^s_{1/2}$. -/
theorem isCompactOperator_modeZeroProjScale (s : ℝ) :
    IsCompactOperator (modeZeroProjScale s) := by
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  rw [LinearMap.HasFiniteRange, Submodule.fg_iff_finiteDimensional]
  have hle : LinearMap.range
      (modeZeroProjScale s : TwistedSobolevSpace s →ₗ[ℂ] TwistedSobolevSpace s) ≤
      Submodule.span ℂ {twistedSobolevMode s 0} := by
    rintro _ ⟨f, rfl⟩; change modeZeroProjScale s f ∈ _; rw [modeZeroProjScale_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- `modeZeroProjScale s` is self-adjoint on $H^s_{1/2}$. -/
theorem isSelfAdjoint_modeZeroProjScale (s : ℝ) : IsSelfAdjoint (modeZeroProjScale s) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  let P := InnerProductSpace.rankOne ℂ (twistedSobolevBasis s 0) (twistedSobolevBasis s 0)
  change ⟪P f, g⟫_ℂ = ⟪f, P g⟫_ℂ
  simp only [P, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]
  rw [inner_conj_symm, mul_comm]

/-- Orthogonal projection $P_0 f = \langle \psi_0, f \rangle \psi_0$ on $H^0_{1/2}$. -/
noncomputable def modeZeroProj : TwistedSobolevSpace 0 →L[ℂ] TwistedSobolevSpace 0 :=
  modeZeroProjScale 0

@[simp]
theorem modeZeroProj_apply (f : TwistedSobolevSpace 0) :
    modeZeroProj f = (f.fourierCoeff 0) • twistedSobolevMode 0 0 :=
  modeZeroProjScale_apply 0 f

/-- `modeZeroProj` has rank one and is therefore compact on $H^0_{1/2}$. -/
theorem isCompactOperator_modeZeroProj : IsCompactOperator modeZeroProj :=
  isCompactOperator_modeZeroProjScale 0

/-- `modeZeroProj` is symmetric (self-adjoint) on $H^0_{1/2}$. -/
theorem modeZeroProj_symmetric (f g : TwistedSobolevSpace 0) :
    ⟪modeZeroProj f, g⟫_ℂ = ⟪f, modeZeroProj g⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_modeZeroProjScale 0)) f g

/-- The rank-one compact self-adjoint perturbation family $B_t = -t P_0$ on $H^s_{1/2}$. -/
noncomputable def counterexamplePerturbScale (s t : ℝ) :
    TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s :=
  (-(t : ℂ)) • modeZeroProjScale s

/-- The rank-one compact self-adjoint perturbation family $B_t = -t P_0$ on $H^0_{1/2}$. -/
noncomputable def counterexamplePerturb (t : ℝ) :
    TwistedSobolevSpace 0 →L[ℂ] TwistedSobolevSpace 0 :=
  counterexamplePerturbScale 0 t

/-- $t \mapsto B_t = -t P_0$ is operator-norm continuous on $H^s_{1/2}$. -/
theorem continuous_counterexamplePerturbScale (s : ℝ) :
    Continuous (counterexamplePerturbScale s) := by
  unfold counterexamplePerturbScale; fun_prop

/-- $t \mapsto B_t = -t P_0$ is operator-norm continuous on $H^0_{1/2}$. -/
theorem continuous_counterexamplePerturb : Continuous counterexamplePerturb :=
  continuous_counterexamplePerturbScale 0

/-- For every $s, t \in \mathbb{R}$, $B_t = -t P_0$ is compact on $H^s_{1/2}$. -/
theorem isCompactOperator_counterexamplePerturbScale (s t : ℝ) :
    IsCompactOperator (counterexamplePerturbScale s t) := by
  change IsCompactOperator (⇑((-(t : ℂ)) • modeZeroProjScale s))
  rw [FunLike.coe_smul]
  exact (isCompactOperator_modeZeroProjScale s).smul (-(t : ℂ))

/-- For every $t \in \mathbb{R}$, $B_t = -t P_0$ is compact on $H^0_{1/2}$. -/
theorem isCompactOperator_counterexamplePerturb (t : ℝ) :
    IsCompactOperator (counterexamplePerturb t) :=
  isCompactOperator_counterexamplePerturbScale 0 t

/-- For every $s, t \in \mathbb{R}$, $B_t = -t P_0$ is self-adjoint on $H^s_{1/2}$. -/
theorem isSelfAdjoint_counterexamplePerturbScale (s t : ℝ) :
    IsSelfAdjoint (counterexamplePerturbScale s t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_modeZeroProjScale s)
  change ⟪((-(t : ℂ)) • modeZeroProjScale s) f, g⟫_ℂ =
    ⟪f, ((-(t : ℂ)) • modeZeroProjScale s) g⟫_ℂ
  simp only [smul_apply, inner_smul_left, inner_smul_right, map_neg, Complex.conj_ofReal]
  rw [show ⟪modeZeroProjScale s f, g⟫_ℂ = ⟪f, modeZeroProjScale s g⟫_ℂ from hsym f g]

/-- For every $t \in \mathbb{R}$, $B_t = -t P_0$ is self-adjoint (symmetric) on $H^0_{1/2}$. -/
theorem counterexamplePerturb_symmetric (t : ℝ) (f g : TwistedSobolevSpace 0) :
    ⟪counterexamplePerturb t f, g⟫_ℂ = ⟪f, counterexamplePerturb t g⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_counterexamplePerturbScale 0 t)) f g

/-- On the fundamental mode $\psi_0 \in H^1_{1/2}$, $(\widetilde{A} + B_t J)\psi_0 =
(\tfrac{1}{2} - t)\psi_0$. -/
theorem perturbedLiftedOpFamily_counterexample_modeZero (t : ℝ) :
    perturbedLiftedOpFamily counterexamplePerturb t (twistedSobolevMode (0 + 1) 0) =
      ((1 / 2 - t : ℝ) : ℂ) • twistedSobolevMode 0 0 := by
  ext k
  rw [perturbedLiftedOpFamily_apply, perturbedLiftedOp_apply, fourierCoeff_add,
    liftedOp_fourierCoeff, counterexamplePerturb, counterexamplePerturbScale, smul_apply,
    fourierCoeff_smul, modeZeroProjScale_apply, twistedScaleEmbedSucc_apply, fourierCoeff_smul,
    fourierCoeff_smul, twistedSobolevMode_fourierCoeff, twistedSobolevMode_fourierCoeff]
  by_cases hk : k = 0
  · subst hk
    simp only [twistedSobolevMode_fourierCoeff, ↓reduceIte, Int.cast_zero, zero_add, mul_one,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  · simp [hk]

/-- Full eigenbasis diagonalization of $B_t + \widetilde{A}_s$ on `twistedSobolevBasis s`:
eigenvalue $\tfrac{1}{2} - t$ at $k = 0$ and $k + \tfrac{1}{2}$ at $k \neq 0$. -/
theorem perturbedLiftedPMapScale_counterexample_eigenpair (s t : ℝ) (k : ℤ) :
    perturbedLiftedPMapScale (counterexamplePerturbScale s) t
      ⟨twistedSobolevBasis s k, twistedSobolevBasis_mem_domain s k⟩ =
      (((if k = 0 then (1 / 2 - t : ℝ) else (k : ℝ) + 1 / 2) : ℝ) : ℂ) •
        twistedSobolevBasis s k := by
  change ((counterexamplePerturbScale s t).toLinearMap +ᵥ liftedPMapScale s)
      ⟨twistedSobolevBasis s k, twistedSobolevBasis_mem_domain s k⟩ = _
  rw [LinearPMap.vadd_apply]
  change counterexamplePerturbScale s t (twistedSobolevBasis s k) +
      liftedPMapScale s ⟨twistedSobolevBasis s k, twistedSobolevBasis_mem_domain s k⟩ = _
  rw [liftedPMapScale_twistedSobolevBasis s k, counterexamplePerturbScale, smul_apply,
    modeZeroProjScale_basis]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, Int.cast_zero, zero_add, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [← add_smul]; congr 1; ring
  · simp only [hk, ↓reduceIte, smul_zero, zero_add, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- **Counterexample to Corollary 7.4**: Compactness of $B_t$ for all $t \in [0, 1]$ does
*not* imply $\mathrm{sf}\{\widetilde{A}_t\}_{t \in [0,1]} = 0$. For $B_t = -t P_0$ on $H^s_{1/2}$,
the $k = 0$ eigenvalue $\tfrac{1}{2} - t$ crosses zero downward, yielding Phillips spectral flow
$-1 \neq 0$. -/
theorem corollary_7_4_counterexample (s : ℝ) :
    ∃ (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s),
      Continuous B ∧ (∀ t, IsCompactOperator (B t)) ∧ (∀ t, IsSelfAdjoint (B t)) ∧
      (∀ t, perturbedLiftedPMapScale B t
          ⟨twistedSobolevBasis s 0, twistedSobolevBasis_mem_domain s 0⟩ =
        ((1 / 2 - t : ℝ) : ℂ) • twistedSobolevBasis s 0) ∧
      twistedSpectralFlow B = -1 ∧ twistedSpectralFlow B ≠ 0 := by
  let μ : ℤ → ℝ → ℝ := fun k t ↦ if k = 0 then (1 / 2 - t : ℝ) else (k : ℝ) + 1 / 2
  have hcont : ∀ k : ℤ, ContinuousOn (μ k) (Set.Icc 0 1) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk
      have h0 : μ 0 = fun t ↦ (1 / 2 - t : ℝ) := by ext t; simp [μ]
      rw [h0]; exact (continuous_const.sub continuous_id).continuousOn
    · have hk' : μ k = fun _ ↦ (k : ℝ) + 1 / 2 := by ext t; simp [μ, hk]
      rw [hk']; exact continuousOn_const
  have hfin : {k : ℤ | ∃ t ∈ Set.Icc (0 : ℝ) 1, μ k t = 0}.Finite := by
    refine (Set.finite_singleton (0 : ℤ)).subset fun k ⟨t, _, ht⟩ ↦ ?_
    by_contra hk0; simp only [Set.mem_singleton_iff] at hk0
    dsimp only [μ] at ht; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0] at ht
    exact halfInt_real_ne_zero k ht
  have hflow : twistedSpectralFlow (counterexamplePerturbScale s) = -1 := by
    rw [twistedSpectralFlow_eq_ncard_of_eigenbasis (counterexamplePerturbScale s)
      (continuous_counterexamplePerturbScale s).continuousOn
      (fun t _ ↦ isSelfAdjoint_counterexamplePerturbScale s t) μ hcont
      (fun t _ k ↦ ⟨twistedSobolevBasis_mem_domain s k,
        perturbedLiftedPMapScale_counterexample_eigenpair s t k⟩)
      hfin]
    have hempty : {k : ℤ | μ k 0 < 0 ∧ 0 ≤ μ k 1} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      by_cases hk : k = 0
      · subst hk; simp [μ]
      · simp [μ, hk]
    have hsing : {k : ℤ | 0 ≤ μ k 0 ∧ μ k 1 < 0} = {0} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, h1⟩; by_contra hk
        dsimp only [μ] at h0 h1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk] at h0 h1; linarith
      · rintro rfl; simp only [μ, ↓reduceIte]; norm_num
    rw [hempty, hsing, Set.ncard_empty, Set.ncard_singleton]; norm_num
  refine ⟨counterexamplePerturbScale s, continuous_counterexamplePerturbScale s,
    isCompactOperator_counterexamplePerturbScale s,
    isSelfAdjoint_counterexamplePerturbScale s, fun t ↦ ?_, hflow, by rw [hflow]; norm_num⟩
  simpa using perturbedLiftedPMapScale_counterexample_eigenpair s t 0

private lemma half_norm_embed_le_norm_liftedOp {s : ℝ} (v : TwistedSobolevSpace (s + 1)) :
    (1 / 2 : ℝ) * ‖twistedScaleEmbed (by linarith : s ≤ s + 1) v‖ ≤ ‖liftedOp s v‖ := by
  have hsq : ((1 / 2 : ℝ) * ‖twistedScaleEmbed (by linarith : s ≤ s + 1) v‖) ^ 2 ≤
      ‖liftedOp s v‖ ^ 2 := by
    rw [mul_pow, twistedSobolevSpace_norm_sq, twistedSobolevSpace_norm_sq, ← tsum_mul_left]
    have hsum1 := ((weightedL2Seq_hasSum_norm_sq s
      (twistedScaleEmbed (by linarith : s ≤ s + 1) v).fourierCoeff).summable).mul_left
      ((1 / 2 : ℝ) ^ 2)
    refine hsum1.tsum_le_tsum (fun k ↦ ?_)
      (weightedL2Seq_hasSum_norm_sq s (liftedOp s v).fourierCoeff).summable
    simp only [twistedScaleEmbed_apply, liftedOp_fourierCoeff, norm_mul, mul_pow]
    have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hge : (1 / 2 : ℝ) ^ 2 ≤ |(k : ℝ) + 1 / 2| ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (half_le_abs_halfInt k) 2
    have hnn : 0 ≤ (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖v.fourierCoeff k‖ ^ 2 := by positivity
    calc (1 / 2 : ℝ) ^ 2 * ((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖v.fourierCoeff k‖ ^ 2)
        ≤ |(k : ℝ) + 1 / 2| ^ 2 * ((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * ‖v.fourierCoeff k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hge hnn
      _ = (1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s * (|(k : ℝ) + 1 / 2| ^ 2 * ‖v.fourierCoeff k‖ ^ 2) := by
          ring
  nlinarith [norm_nonneg (twistedScaleEmbed (by linarith : s ≤ s + 1) v),
    norm_nonneg (liftedOp s v)]

/-- Spectral gap lower bound: any eigenvalue $\lambda$ of $\widetilde{A}_B = \widetilde{A} + B J$
satisfies $|\lambda| \ge \tfrac{1}{2} - \|B\|$. -/
theorem perturbedLiftedOp_eigenvalue_norm_ge {s : ℝ}
    (B : TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s)
    {v : TwistedSobolevSpace (s + 1)} (hv : v ≠ 0) {lam : ℂ}
    (heig : perturbedLiftedOp B v = lam • twistedScaleEmbedSucc s v) :
    1 / 2 - ‖B‖ ≤ ‖lam‖ := by
  let J : TwistedSobolevSpace (s + 1) →L[ℂ] TwistedSobolevSpace s :=
    twistedScaleEmbed (by linarith : s ≤ s + 1)
  have hjv_ne : J v ≠ 0 := fun h0 ↦ hv
    (twistedScaleEmbed_injective (by linarith : s ≤ s + 1) (h0.trans (map_zero _).symm))
  have heig' : liftedOp s v + B (J v) = lam • J v := by
    simpa only [perturbedLiftedOp_apply, twistedScaleEmbedSucc_eq s] using heig
  have hupper : ‖liftedOp s v‖ ≤ (‖lam‖ + ‖B‖) * ‖J v‖ := by
    rw [eq_sub_of_add_eq heig']
    calc ‖lam • J v - B (J v)‖
        ≤ ‖lam • J v‖ + ‖B (J v)‖ := norm_sub_le _ _
      _ ≤ ‖lam‖ * ‖J v‖ + ‖B‖ * ‖J v‖ := by
          rw [norm_smul]; exact add_le_add_right (B.le_opNorm (J v)) (‖lam‖ * ‖J v‖)
      _ = (‖lam‖ + ‖B‖) * ‖J v‖ := by ring
  have hhalf : 1 / 2 ≤ ‖lam‖ + ‖B‖ :=
    le_of_mul_le_mul_right ((half_norm_embed_le_norm_liftedOp v).trans hupper)
      (norm_pos_iff.mpr hjv_ne)
  linarith

/-- **Repair of Corollary 7.4**: If $B$ is continuous and self-adjoint on $[0, 1]$ with
$\|B_t\| < \tfrac{1}{2}$ for all $t \in [0, 1]$, then $\mathrm{sf}\{\widetilde{A}_t\}_{t \in [0,1]}
= 0$. -/
theorem corollary_7_4_repair {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s)
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (B t))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖B t‖ < 1 / 2) :
    twistedSpectralFlow B = 0 := by
  refine LinearPMap.spectralFlow_eq_zero_of_norm_mul_lt_one (liftedPMapScale_isSelfAdjoint s)
    (liftedPMapScale_hasCompactResolvent s) hBcont hBsa (zero_mem_liftedPMapScale_resolventSet s)
    fun t ht ↦ ?_
  calc ‖B t‖ * ‖(liftedPMapScale s).resolvent 0‖
      ≤ ‖B t‖ * 2 := mul_le_mul_of_nonneg_left (norm_liftedPMapScale_resolvent_zero_le s)
        (norm_nonneg (B t))
    _ < (1 / 2) * 2 := by linarith [hB t ht]
    _ = 1 := by norm_num

/-- **Repair of Corollary 7.4 (resolvent criterion)**: If $B$ is continuous and self-adjoint on
$[0, 1]$ and $0 \in \rho(\widetilde{A}_s + B_t)$ for all $t \in [0, 1]$, then
$\mathrm{sf}\{\widetilde{A}_t\}_{t \in [0,1]} = 0$. -/
theorem corollary_7_4_repair_of_zero_mem_resolventSet {s : ℝ}
    (B : ℝ → TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s)
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (B t))
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (0 : ℂ) ∈ (perturbedLiftedPMapScale B t).resolventSet) :
    twistedSpectralFlow B = 0 :=
  LinearPMap.spectralFlow_eq_zero_of_zero_mem_resolventSet (liftedPMapScale_isSelfAdjoint s)
    (liftedPMapScale_hasCompactResolvent s) hBcont hBsa h0

/-! ### 5. Antiperiodic Boundary Value Problem (`Section 8`) -/

/-- The unique solution operator $g \mapsto u = \widetilde{A}^{-1} g \in H^1_{1/2}$ for the
antiperiodic boundary value problem $\widetilde{A} u = g$ with $g \in H^0_{1/2}$
(`Section 8.2`). -/
noncomputable def solveTwistedBVP (g : TwistedSobolevSpace 0) : TwistedSobolevSpace 1 :=
  (zero_add (1 : ℝ)) ▸ liftedOpInv 0 g

@[simp]
theorem solveTwistedBVP_fourierCoeff (g : TwistedSobolevSpace 0) (k : ℤ) :
    (solveTwistedBVP g).fourierCoeff k = ((k : ℂ) + 1 / 2)⁻¹ * g.fourierCoeff k := by
  simp only [solveTwistedBVP, fourierCoeff_cast, liftedOpInv_fourierCoeff]

/-- Existence of solution (`Section 8.2`): $u = \widetilde{A}^{-1} g$ satisfies
$\widetilde{A} u = g$. -/
theorem liftedOpOne_solveTwistedBVP (g : TwistedSobolevSpace 0) :
    liftedOpOne (solveTwistedBVP g) = g := by
  ext k
  simp only [liftedOpOne_fourierCoeff, solveTwistedBVP_fourierCoeff]
  exact mul_inv_cancel_left₀ (halfInt_ne_zero k) (g.fourierCoeff k)

/-- Uniqueness of solution (`Section 8.2`): any $u \in H^1_{1/2}$ with $\widetilde{A} u = g$
equals $\widetilde{A}^{-1} g$. -/
theorem solveTwistedBVP_unique (g : TwistedSobolevSpace 0) (u : TwistedSobolevSpace 1)
    (hu : liftedOpOne u = g) :
    u = solveTwistedBVP g := by
  ext k
  have hk := congrArg (fun x : TwistedSobolevSpace 0 ↦ x.fourierCoeff k) hu
  simp only [liftedOpOne_fourierCoeff] at hk
  rw [solveTwistedBVP_fourierCoeff, ← hk]
  exact (inv_mul_cancel_left₀ (halfInt_ne_zero k) (u.fourierCoeff k)).symm

private lemma inner_twistedMode_twistedSobolevZeroEquiv (g : TwistedSobolevSpace 0) (k : ℤ) :
    ⟪twistedMode k, (twistedSobolevZeroEquiv g : L2UnitInterval)⟫_ℂ = g.fourierCoeff k := by
  rw [← twistedFourierMap_apply, twistedSobolevZeroEquiv_apply,
    twistedFourierMap_toTwistedHilbert]

/-- Spectral series expansion of the unique solution $u = \widetilde{A}^{-1} g$ in $H^1_{1/2}$
(`Section 8.2`): $u = \sum_{k \in \mathbb{Z}} \frac{\langle g, \psi_k \rangle}{k + 1/2} \psi_k$. -/
theorem solveTwistedBVP_hasSum (g : TwistedSobolevSpace 0) :
    HasSum
      (fun k : ℤ ↦
        (⟪twistedMode k, (twistedSobolevZeroEquiv g : L2UnitInterval)⟫_ℂ /
          ((k : ℂ) + 1 / 2)) • twistedSobolevMode 1 k)
      (solveTwistedBVP g) := by
  refine ((twistedSobolevBasis 1).hasSum_repr (solveTwistedBVP g)).congr_fun fun k ↦ ?_
  rw [HilbertBasis.repr_apply_apply, inner_twistedSobolevBasis, twistedSobolevBasis_apply,
    smul_smul, solveTwistedBVP_fourierCoeff, inner_twistedMode_twistedSobolevZeroEquiv]
  have hwt : (twistedWeight 1 k : ℂ) * (twistedWeight (-1) k : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← twistedWeight_add, add_neg_cancel, twistedWeight_zero,
      Complex.ofReal_one]
  congr 1
  rw [div_eq_mul_inv, mul_comm (g.fourierCoeff k), show (twistedWeight 1 k : ℂ) *
      (((k : ℂ) + 1 / 2)⁻¹ * g.fourierCoeff k) * (twistedWeight (-1) k : ℂ) =
    ((twistedWeight 1 k : ℂ) * (twistedWeight (-1) k : ℂ)) *
      (((k : ℂ) + 1 / 2)⁻¹ * g.fourierCoeff k) by ring, hwt, one_mul]

/-- Spectral series expansion of $u = \widetilde{A}^{-1} g$ inside $L^2([0,1], dx)$ (`Section 8.2`):
$u = \sum_{k \in \mathbb{Z}} \frac{\langle g, \psi_k \rangle}{k + 1/2} \psi_k$ in $L^2([0,1])$. -/
theorem solveTwistedBVP_hasSum_L2 (g : TwistedSobolevSpace 0) :
    HasSum
      (fun k : ℤ ↦
        (⟪twistedMode k, (twistedSobolevZeroEquiv g : L2UnitInterval)⟫_ℂ /
          ((k : ℂ) + 1 / 2)) • twistedMode k)
      (twistedSobolevSpaceToTwistedHilbert zero_le_one (solveTwistedBVP g) : L2UnitInterval) := by
  have hrep := (Submodule.subtypeL TwistedHilbertSpace).hasSum
    (twistedHilbertBasis.hasSum_repr
      (twistedSobolevSpaceToTwistedHilbert zero_le_one (solveTwistedBVP g)))
  refine hrep.congr_fun fun k ↦ ?_
  simp only [Submodule.coe_subtypeL, Submodule.coe_subtype, map_smul,
    HilbertBasis.repr_apply_apply, Submodule.coe_inner, twistedHilbertBasis_apply,
    ← twistedFourierMap_apply, twistedSobolevZeroEquiv_apply, twistedFourierMap_toTwistedHilbert,
    solveTwistedBVP_fourierCoeff, div_eq_mul_inv, mul_comm]

/-- Explicit twisted Fourier coefficients of $g(x) = e^{\pi i x} = \psi_0(x)$
(`Section 8.3`): $\langle \psi_k, g \rangle = 1$ if $k = 0$ and $0$ if $k \ne 0$. -/
theorem twistedMode_inner_example (k : ℤ) :
    ⟪twistedMode k, (twistedSobolevZeroEquiv (twistedSobolevMode 0 0) : L2UnitInterval)⟫_ℂ =
      if k = 0 then 1 else 0 := by
  rw [← twistedFourierMap_apply, twistedSobolevZeroEquiv_apply,
    twistedFourierMap_toTwistedHilbert, twistedSobolevMode_fourierCoeff]

/-- Explicit solution for $g = \psi_0$ ($g(x) = e^{\pi i x}$, `Section 8.3`):
$u = \widetilde{A}^{-1}\psi_0 = 2 \psi_0$. -/
theorem solveTwistedBVP_example :
    solveTwistedBVP (twistedSobolevMode 0 0) = (2 : ℂ) • twistedSobolevMode 1 0 := by
  ext k; rw [solveTwistedBVP_fourierCoeff, fourierCoeff_smul, twistedSobolevMode_fourierCoeff,
    twistedSobolevMode_fourierCoeff]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, Int.cast_zero, zero_add]; norm_num
  · simp [hk]

/-- Explicit antiperiodic boundary evaluation (`Section 8.4`): $u(x) = 2e^{\pi i x}$ satisfies
$u(1) = 2e^{\pi i} = -2 = -u(0)$. -/
theorem explicit_solution_antiperiodic :
    (2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (0 + 1 / 2 : ℂ) * 1) =
      -((2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (0 + 1 / 2 : ℂ) * 0)) := by
  have h := twistedHalfIntExp_add_one 0 0
  simp only [Int.cast_zero, zero_add, Complex.ofReal_one, Complex.ofReal_zero] at h ⊢; rw [h]; ring

private lemma summable_nat_inv_one_add_halfInt_sq :
    Summable (fun n : ℕ ↦ (1 + ((n : ℝ) + 1 / 2) ^ 2)⁻¹) := by
  rw [← summable_nat_add_iff 1]
  have hp2 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp2
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [Real.rpow_two, inv_le_inv₀ (by positivity) (by positivity)]; nlinarith

private lemma summable_inv_one_add_halfInt_sq :
    Summable (fun k : ℤ ↦ (1 + ((k : ℝ) + 1 / 2) ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨summable_nat_inv_one_add_halfInt_sq,
    (summable_nat_add_iff 1).mp (summable_nat_inv_one_add_halfInt_sq.congr fun n ↦ by
      push_cast; congr 2; ring)⟩

/-- Absolute summability of the twisted Fourier series (`Remark 8.2`): every $u \in H^1_{1/2}$
has $(\langle \psi_k, u \rangle)_{k \in \mathbb{Z}} \in \ell^1(\mathbb{Z})$. -/
theorem summable_fourierCoeff_of_H1 (u : TwistedSobolevSpace 1) : Summable u.fourierCoeff := by
  refine Summable.of_norm ?_
  have hsum1 : Summable (fun k : ℤ ↦ (1 + ((k : ℝ) + 1 / 2) ^ 2) * ‖u.fourierCoeff k‖ ^ 2) := by
    simpa [Real.rpow_one] using (weightedL2Seq_hasSum_norm_sq 1 u.fourierCoeff).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((hsum1.add summable_inv_one_add_halfInt_sq).mul_left (1 / 2 : ℝ))
  have hw_pos : 0 < twistedWeight 1 k := twistedWeight_pos 1 k
  have hw_sq : (twistedWeight 1 k) ^ 2 = 1 + ((k : ℝ) + 1 / 2) ^ 2 := by
    rw [twistedWeight_sq, Real.rpow_one]
  have ham := two_mul_le_add_sq (twistedWeight 1 k * ‖u.fourierCoeff k‖) (twistedWeight 1 k)⁻¹
  have h1 : 2 * ‖u.fourierCoeff k‖ =
      2 * (twistedWeight 1 k * ‖u.fourierCoeff k‖) * (twistedWeight 1 k)⁻¹ := by
    calc 2 * ‖u.fourierCoeff k‖
        = 2 * ((twistedWeight 1 k * (twistedWeight 1 k)⁻¹) * ‖u.fourierCoeff k‖) := by
          rw [mul_inv_cancel₀ hw_pos.ne', one_mul]
      _ = 2 * (twistedWeight 1 k * ‖u.fourierCoeff k‖) * (twistedWeight 1 k)⁻¹ := by ring
  rw [mul_pow, inv_pow, hw_sq] at ham; linarith

/-- Continuous Fourier representative $x \mapsto \sum_{k \in \mathbb{Z}} \langle \psi_k, u \rangle
e^{2\pi i (k + 1/2) x}$ of an element $u \in H^1_{1/2}$ (`Remark 8.2`). -/
noncomputable def twistedContinuousRep (u : TwistedSobolevSpace 1) (x : ℝ) : ℂ :=
  ∑' k : ℤ, u.fourierCoeff k * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (x : ℂ))

private lemma norm_twistedHalfIntExp (k : ℤ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (x : ℂ)).re = 0 := by
    rw [show 2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (x : ℂ) =
      ((2 * Real.pi * ((k : ℝ) + 1 / 2) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
  rw [hre, Real.exp_zero]

private lemma norm_twistedTerm (c : ℂ) (k : ℤ) (x : ℝ) :
    ‖c * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (x : ℂ))‖ = ‖c‖ := by
  rw [norm_mul, norm_twistedHalfIntExp, mul_one]

/-- Continuity of the Fourier series representative of any $u \in H^1_{1/2}$ (`Remark 8.2`). -/
theorem continuous_twistedContinuousRep (u : TwistedSobolevSpace 1) :
    Continuous (twistedContinuousRep u) :=
  continuous_tsum (fun _ ↦ by fun_prop) (summable_fourierCoeff_of_H1 u).norm
    fun k x ↦ (norm_twistedTerm (u.fourierCoeff k) k x).le

private lemma finset_sum_twistedMode_ae (u : TwistedSobolevSpace 1) (S : Finset ℤ) :
    ((∑ k ∈ S, u.fourierCoeff k • twistedMode k : L2UnitInterval) : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun x ↦ ∑ k ∈ S,
        u.fourierCoeff k * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (x : ℂ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 unitIntervalMeasure] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [MeasureTheory.Lp.coeFn_add (u.fourierCoeff a • twistedMode a)
        (∑ k ∈ S, u.fourierCoeff k • twistedMode k),
      MeasureTheory.Lp.coeFn_smul (u.fourierCoeff a) (twistedMode a),
      twistedMode_apply_ae a, ih] with x hadd hsmul hmode hS
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
    rw [hadd, hsmul, hmode, hS, Finset.sum_insert ha]

private lemma tsum_split_finset {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    (f : ℤ → α) (hf : Summable (fun k ↦ ‖f k‖)) (S : Finset ℤ) :
    ∑' k : ℤ, f k = (∑ k ∈ S, f k) + ∑' k : ℤ, (if k ∈ S then 0 else f k) := by
  classical
  have hbd : ∀ P : ℤ → Prop, [DecidablePred P] →
      Summable (fun k : ℤ ↦ if P k then f k else 0) := fun P _ ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by split_ifs <;> simp) hf)
  have hadd := ((hbd (· ∈ S)).tsum_add (hbd (· ∉ S))).symm
  have hsum_fn : (fun k : ℤ ↦ (if k ∈ S then f k else 0) + (if k ∉ S then f k else 0)) = f := by
    ext k; by_cases hk : k ∈ S <;> simp [hk]
  have hfin : ∑' k : ℤ, (if k ∈ S then f k else 0) = ∑ k ∈ S, f k := by
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  have hfin2 : (fun k : ℤ ↦ if k ∉ S then f k else 0) = (fun k : ℤ ↦ if k ∈ S then 0 else f k) :=
    by ext k; by_cases hk : k ∈ S <;> simp [hk]
  rw [hsum_fn, hfin, hfin2] at hadd; exact hadd.symm

/-- **Remark 8.2 ($L^2$ identification)**: For every $u \in H^1_{1/2}$, its canonical image in
$H_{1/2} \subset L^2([0,1], dx)$ equals its continuous Fourier representative
`twistedContinuousRep u` almost everywhere with respect to `unitIntervalMeasure`. -/
theorem twistedSobolevSpaceToTwistedHilbert_ae_eq_twistedContinuousRep
    (u : TwistedSobolevSpace 1) :
    ((twistedSobolevSpaceToTwistedHilbert zero_le_one u : TwistedHilbertSpace) :
      L2UnitInterval) =ᵐ[unitIntervalMeasure] twistedContinuousRep u := by
  classical
  have hsum_norm : Summable (fun k : ℤ ↦ ‖u.fourierCoeff k‖) := (summable_fourierCoeff_of_H1 u).norm
  have hmemLp : MeasureTheory.MemLp (twistedContinuousRep u) 2 unitIntervalMeasure := by
    refine MeasureTheory.MemLp.of_bound (continuous_twistedContinuousRep u).aestronglyMeasurable
      (∑' k : ℤ, ‖u.fourierCoeff k‖) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx_sum : Summable (fun k : ℤ ↦ ‖u.fourierCoeff k *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (x : ℂ))‖) := by
      simpa only [norm_twistedTerm] using hsum_norm
    refine (norm_tsum_le_tsum_norm hx_sum).trans_eq ?_
    congr 1 with k; exact norm_twistedTerm (u.fourierCoeff k) k x
  let gLp : L2UnitInterval := hmemLp.toLp (twistedContinuousRep u)
  let uLp : L2UnitInterval := (twistedSobolevSpaceToTwistedHilbert zero_le_one u : L2UnitInterval)
  have hu_hasSum : HasSum (fun k : ℤ ↦ u.fourierCoeff k • twistedMode k) uLp := by
    have hrep := (Submodule.subtypeL TwistedHilbertSpace).hasSum
      (twistedHilbertBasis.hasSum_repr (twistedSobolevSpaceToTwistedHilbert zero_le_one u))
    refine hrep.congr_fun fun k ↦ ?_
    simp only [Submodule.coe_subtypeL, Submodule.coe_subtype, map_smul,
      HilbertBasis.repr_apply_apply, Submodule.coe_inner, twistedHilbertBasis_apply,
      ← twistedFourierMap_apply, twistedFourierMap_toTwistedHilbert]
  have hg_hasSum : HasSum (fun k : ℤ ↦ u.fourierCoeff k • twistedMode k) gLp := by
    change Tendsto (fun S : Finset ℤ ↦ ∑ k ∈ S, u.fourierCoeff k • twistedMode k) atTop (𝓝 gLp)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let tailBd : Finset ℤ → ℝ := fun S ↦ ∑' k : ℤ, if k ∈ S then 0 else ‖u.fourierCoeff k‖
    have htail_eq : ∀ S : Finset ℤ,
        tailBd S = (∑' k : ℤ, ‖u.fourierCoeff k‖) - ∑ k ∈ S, ‖u.fourierCoeff k‖ := fun S ↦ by
      have hsp := tsum_split_finset (fun k ↦ ‖u.fourierCoeff k‖)
        (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hsum_norm) S
      dsimp only [tailBd]; linarith
    have htail_tend : Tendsto tailBd atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' k : ℤ, ‖u.fourierCoeff k‖)).sub hsum_norm.hasSum
      rw [sub_self] at hsub; exact hsub.congr fun S ↦ (htail_eq S).symm
    let C : ℝ := ((unitIntervalMeasure Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
    have hbound : ∀ S : Finset ℤ,
        ‖(∑ k ∈ S, u.fourierCoeff k • twistedMode k) - gLp‖ ≤ C * tailBd S := fun S ↦ by
      have hae_le : ∀ᵐ x ∂unitIntervalMeasure,
          ‖((∑ k ∈ S, u.fourierCoeff k • twistedMode k - gLp : L2UnitInterval) : ℝ → ℂ) x‖ ≤
            tailBd S := by
        filter_upwards [MeasureTheory.Lp.coeFn_sub
            (∑ k ∈ S, u.fourierCoeff k • twistedMode k) gLp,
          finset_sum_twistedMode_ae u S, hmemLp.coeFn_toLp] with x hsub hsum hto
        simp only [Pi.sub_apply] at hsub; rw [hsub, hsum, hto]
        let fn : ℤ → ℂ := fun k ↦ u.fourierCoeff k *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (x : ℂ))
        have hfn_norm : Summable (fun k : ℤ ↦ ‖fn k‖) := by
          simpa only [fn, norm_twistedTerm] using hsum_norm
        have hsub_eq : (∑ k ∈ S, fn k) - twistedContinuousRep u x =
            -(∑' k : ℤ, if k ∈ S then 0 else fn k) := by
          change (∑ k ∈ S, fn k) - ∑' k : ℤ, fn k = -(∑' k : ℤ, if k ∈ S then 0 else fn k)
          rw [tsum_split_finset fn hfn_norm S]; ring
        rw [hsub_eq, norm_neg]
        refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ by split_ifs <;> simp) hfn_norm)).trans_eq ?_
        congr 1 with k
        by_cases hk : k ∈ S
        · simp [hk]
        · simp only [hk, ↓reduceIte, fn, norm_twistedTerm]
      have heLp := MeasureTheory.eLpNorm_le_of_ae_bound (p := 2)
        (MeasureTheory.Lp.aestronglyMeasurable _) hae_le
      rw [MeasureTheory.Lp.norm_def]
      have hfin_meas : unitIntervalMeasure Set.univ ≠ ⊤ :=
        (MeasureTheory.measure_lt_top unitIntervalMeasure Set.univ).ne
      have htail_nn : 0 ≤ tailBd S := tsum_nonneg fun k ↦ by split_ifs <;> positivity
      have hprod_ne : unitIntervalMeasure Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
          ENNReal.ofReal (tailBd S) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin_meas)
          ENNReal.ofReal_ne_top
      calc (MeasureTheory.eLpNorm _ 2 unitIntervalMeasure).toReal
          ≤ (unitIntervalMeasure Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
              ENNReal.ofReal (tailBd S)).toReal := ENNReal.toReal_mono hprod_ne heLp
        _ = C * tailBd S := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal htail_nn]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa [mul_zero] using htail_tend.const_mul C)
  change (uLp : ℝ → ℂ) =ᵐ[unitIntervalMeasure] twistedContinuousRep u
  rw [hu_hasSum.unique hg_hasSum]; exact hmemLp.coeFn_toLp

/-- Explicit continuous representative for $g(x) = e^{\pi i x} = \psi_0(x)$ (`Section 8.3`):
`twistedContinuousRep (solveTwistedBVP (twistedSobolevMode 0 0)) x = 2 * exp (π i x)`. -/
theorem twistedContinuousRep_solveTwistedBVP_example (x : ℝ) :
    twistedContinuousRep (solveTwistedBVP (twistedSobolevMode 0 0)) x =
      2 * Complex.exp (Real.pi * Complex.I * x) := by
  rw [solveTwistedBVP_example, twistedContinuousRep, tsum_eq_single (0 : ℤ)]
  · simp only [fourierCoeff_smul, twistedSobolevMode_fourierCoeff, ↓reduceIte, mul_one,
      Int.cast_zero, zero_add]; congr 2; ring
  · intro k hk; simp [fourierCoeff_smul, twistedSobolevMode_fourierCoeff, hk]

/-- **Remark 8.2 (Automatic antiperiodic boundary behavior)**: For every $u \in H^1_{1/2}$
(and in particular for the unique solution $u = \widetilde{A}^{-1}g$ of $\widetilde{A}u = g$),
its continuous representative satisfies $u(x + 1) = -u(x)$ for all $x \in \mathbb{R}$. -/
theorem twistedContinuousRep_add_one (u : TwistedSobolevSpace 1) (x : ℝ) :
    twistedContinuousRep u (x + 1) = -twistedContinuousRep u x := by
  unfold twistedContinuousRep
  rw [show (fun k : ℤ ↦ u.fourierCoeff k *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * ((x + 1 : ℝ) : ℂ))) =
      (fun k : ℤ ↦ -(u.fourierCoeff k *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * (x : ℂ)))) by
    ext k; rw [twistedHalfIntExp_add_one k x]; ring, tsum_neg]

/-- **Remark 8.2 (`u(1) = -u(0)`)**: Every $u \in H^1_{1/2}$ satisfies $u(1) = -u(0)$. -/
theorem twistedContinuousRep_one_eq_neg_zero (u : TwistedSobolevSpace 1) :
    twistedContinuousRep u 1 = -twistedContinuousRep u 0 := by
  simpa using twistedContinuousRep_add_one u 0

/-- **Remark 8.2 ($u = \widetilde{A}^{-1}g$ satisfies $u(1) = -u(0)$)**: The continuous
representative of the unique solution $u = \widetilde{A}^{-1}g$ automatically satisfies the
antiperiodic boundary condition $u(1) = -u(0)$. -/
theorem twistedContinuousRep_solveTwistedBVP_one_eq_neg_zero (g : TwistedSobolevSpace 0) :
    twistedContinuousRep (solveTwistedBVP g) 1 = -twistedContinuousRep (solveTwistedBVP g) 0 :=
  twistedContinuousRep_one_eq_neg_zero (solveTwistedBVP g)

end

end Papers.arxiv_2601_10753
