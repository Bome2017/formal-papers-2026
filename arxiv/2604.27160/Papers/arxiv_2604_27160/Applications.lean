module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gnewuch, Peter Kritzer, Klaus
   Ritter, "Embeddings of Reproducing Kernel Hilbert Spaces with General Weights",
   arXiv:2604.27160 (v1), https://arxiv.org/abs/2604.27160v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27160.Embeddings
public import Papers.arxiv_2604_27160.AppendicesBC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Application to Computational Problems

Formalization of Section 5 of Michael Gnewuch, Peter Kritzer, and
Klaus Ritter, *Embeddings of Reproducing Kernel Hilbert Spaces with General Weights*
(`arXiv:2604.27160v1`), establishing deterministic and randomized worst-case error criteria,
function-evaluation-based algorithms, upper error transfer bounds (Section 5.1, Corollary
`\ref{c1}`), lower error transfer bounds for completely monotone and general weights (Section 5.2,
Lemmas `\ref{l22}`, `\ref{l24}`, Corollary `\ref{c2}`, Remark `\ref{r20}`), and a joint
intended-domain non-vacuity witness on $[0, 1]^{\mathbb{N}_+}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_27160.detWorstCaseError`,
  `Papers.arxiv_2604_27160.detWorstCaseError_eq_opNorm`,
  `Papers.arxiv_2604_27160.detWorstCaseError_comp_le`: deterministic worst-case error, operator
  norm identity, and contraction transfer.
* `Papers.arxiv_2604_27160.randWorstCaseErrorENNReal`,
  `Papers.arxiv_2604_27160.randWorstCaseError`,
  `Papers.arxiv_2604_27160.randWorstCaseErrorENNReal_const`,
  `Papers.arxiv_2604_27160.randWorstCaseError_const`,
  `Papers.arxiv_2604_27160.ennreal_ofReal_randWorstCaseError_eq`: randomized worst-case error
  in `[0, ∞]` and `ℝ`, compatibility with deterministic algorithms, and Lebesgue/Bochner equality.
* `Papers.arxiv_2604_27160.IsPointEvalBased`,
  `Papers.arxiv_2604_27160.isPointEvalBased_iff_forall_eqOn`,
  `Papers.arxiv_2604_27160.IsPointEvalBased.comp_restrict`: linear algorithms based on finite
  function evaluations and restriction invariance.
* `Papers.arxiv_2604_27160.upperDomain_subset`, `Papers.arxiv_2604_27160.upperEmbedCLM`,
  `Papers.arxiv_2604_27160.cor_upperErrorBound_det`,
  `Papers.arxiv_2604_27160.cor_upperErrorBound_randENNReal`,
  `Papers.arxiv_2604_27160.cor_upperErrorBound_rand`: Section 5.1 contractive restriction map
  $\mathfrak{i}^\uparrow$ and Corollary `\ref{c1}`.
* `Papers.arxiv_2604_27160.lowerDomain_subset`, `Papers.arxiv_2604_27160.lowerEmbedCLM`,
  `Papers.arxiv_2604_27160.lemma_lowerEmbed`,
  `Papers.arxiv_2604_27160.lowerConeDomain_subset`,
  `Papers.arxiv_2604_27160.lowerConeEmbedCLM`,
  `Papers.arxiv_2604_27160.lemma_lowerConeEmbed`,
  `Papers.arxiv_2604_27160.cor_lowerErrorBound_det`,
  `Papers.arxiv_2604_27160.cor_lowerErrorBound_randENNReal`,
  `Papers.arxiv_2604_27160.cor_lowerErrorBound_rand`,
  `Papers.arxiv_2604_27160.remark_maximalLowerCone_lowerErrorBound`: Section 5.2 contractive
  restriction maps $\mathfrak{i}^\downarrow$, Lemmas `\ref{l22}` and `\ref{l24}`, Corollary
  `\ref{c2}`, and maximal lower-cone Remark `\ref{r20}`.
* `Papers.arxiv_2604_27160.appWitnessKernelLower`,
  `Papers.arxiv_2604_27160.appWitnessKernelUpper`,
  `Papers.arxiv_2604_27160.appWitnessWeight`,
  `Papers.arxiv_2604_27160.joint_application_witness`: joint intended-domain non-vacuity
  witness on $d = \infty$, $D = [0, 1]$, demonstrating necessity of the shift $1 + l$.

## Source correspondence

`Gnewuch_Kritzer_Ritter_2026.tex` (`arXiv:2604.27160v1`),
Section 5 (`\label{Sec:Application}`, lines 2575–2985):
* Computational setting and worst-case errors (lines 2638–2726): `detWorstCaseError`,
  `randWorstCaseErrorENNReal`, `randWorstCaseError`, `IsPointEvalBased`.
* Section 5.1 (lines 2727–2792): `upperEmbedCLM`, `upperEmbed_properties`, Corollary `\ref{c1}`
  (`cor_upperErrorBound_det`, `cor_upperErrorBound_randENNReal`, `cor_upperErrorBound_rand`);
  Remark `\ref{r21}` (lines 2793–2824) connects to Section 3.4 weight-decay results in
  `WeightDecay.lean` (Proposition `\ref{le:decay_POD}`, Corollary `\ref{le:decay_prod}`,
  Proposition `\ref{le:decay_FO}`).
* Section 5.2 (`\label{s5:1}`, lines 2826–2985): Lemma `\ref{l22}` (`lowerEmbedCLM`,
  `lemma_lowerEmbed`), Lemma `\ref{l24}` (`lowerConeEmbedCLM`, `lemma_lowerConeEmbed`),
  Corollary `\ref{c2}` (`cor_lowerErrorBound_det`, `cor_lowerErrorBound_randENNReal`,
  `cor_lowerErrorBound_rand`), and Remark `\ref{r20}` (`remark_maximalLowerCone_lowerErrorBound`).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_27160

/-! ### 1. Deterministic and Randomized Worst-Case Errors -/

/-- Deterministic worst-case error of a continuous linear algorithm `A : H →L[𝕜] G` approximating
a continuous linear solution operator `S : H →L[𝕜] G`:
$\mathrm{err}(A, S, K) = \sup_{\|f\|_H \le 1} \|S f - A f\|_G$. -/
def detWorstCaseError {𝕜 H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A S : H →L[𝕜] G) : ℝ :=
  sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = ‖S f - A f‖}

theorem detWorstCaseError_def {𝕜 H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A S : H →L[𝕜] G) :
    detWorstCaseError A S = sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = ‖S f - A f‖} := by rfl

/-- The unit-ball deterministic error set is nonempty (`0` belongs to it via `f = 0`). -/
theorem nonempty_detWorstCaseErrorSet {𝕜 H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A S : H →L[𝕜] G) :
    ({r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = ‖S f - A f‖}).Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- The unit-ball deterministic error set is bounded above by `‖S - A‖`. -/
theorem bddAbove_detWorstCaseErrorSet {𝕜 H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A S : H →L[𝕜] G) :
    BddAbove {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = ‖S f - A f‖} := by
  refine ⟨‖S - A‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact ((S - A).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf)

/-- Deterministic worst-case error is non-negative. -/
theorem detWorstCaseError_nonneg {𝕜 H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A S : H →L[𝕜] G) : 0 ≤ detWorstCaseError A S :=
  le_csSup (bddAbove_detWorstCaseErrorSet A S) ⟨0, by simp, by simp⟩

/-- Deterministic worst-case error equals the operator norm `‖S - A‖`. -/
@[simp]
theorem detWorstCaseError_eq_opNorm {𝕜 H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A S : H →L[𝕜] G) : detWorstCaseError A S = ‖S - A‖ := by
  apply le_antisymm
  · refine csSup_le (nonempty_detWorstCaseErrorSet A S) ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ((S - A).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf)
  · refine ContinuousLinearMap.opNorm_le_bound _ (detWorstCaseError_nonneg A S) fun f ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hf_pos
    · have hfz : ‖(S - A) f‖ ≤ 0 := by
        simpa [← hf0] using (S - A).le_opNorm f
      have : ‖(S - A) f‖ = 0 := le_antisymm hfz (norm_nonneg _)
      rw [this, ← hf0, mul_zero]
    · let g : H := ((‖f‖⁻¹ : ℝ) : 𝕜) • f
      have hg_norm : ‖g‖ ≤ 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hf_pos.le),
          inv_mul_cancel₀ hf_pos.ne']
      have hle : ‖(S - A) g‖ ≤ detWorstCaseError A S :=
        le_csSup (bddAbove_detWorstCaseErrorSet A S) ⟨g, hg_norm, rfl⟩
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hf_pos.le),
        inv_mul_le_iff₀ hf_pos] at hle
      simpa [mul_comm] using hle

/-- Contraction transfer for deterministic worst-case error: precomposing `A` and `S` with a
contractive linear map `J` (`‖J‖ ≤ 1`) does not increase `detWorstCaseError`. -/
theorem detWorstCaseError_comp_le {𝕜 H₁ H₂ G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A S : H₂ →L[𝕜] G) {J : H₁ →L[𝕜] H₂} (hJ : ‖J‖ ≤ 1) :
    detWorstCaseError (A.comp J) (S.comp J) ≤ detWorstCaseError A S := by
  rw [detWorstCaseError_eq_opNorm, detWorstCaseError_eq_opNorm,
    show S.comp J - A.comp J = (S - A).comp J from (ContinuousLinearMap.sub_comp S A J).symm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hJ)

/-- Totalization-free `ℝ≥0∞`-valued randomized worst-case error of a randomized linear algorithm
`A : Ω → H →L[𝕜] G` approximating `S : H →L[𝕜] G` over a measure space `(Ω, P)`:
$\sup_{\|f\|_H \le 1} (\int_\Omega \|S f - A(\omega) f\|_G^2 \, \mathrm{d}P(\omega))^{1/2}$. -/
def randWorstCaseErrorENNReal {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (A : Ω → H →L[𝕜] G) (S : H →L[𝕜] G) : ℝ≥0∞ :=
  ⨆ (f : H) (_ : ‖f‖ ≤ 1), (∫⁻ ω, ENNReal.ofReal (‖S f - A ω f‖ ^ 2) ∂P) ^ (1 / 2 : ℝ)

theorem randWorstCaseErrorENNReal_def {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (A : Ω → H →L[𝕜] G) (S : H →L[𝕜] G) :
    randWorstCaseErrorENNReal P A S =
      ⨆ (f : H) (_ : ‖f‖ ≤ 1),
        (∫⁻ ω, ENNReal.ofReal (‖S f - A ω f‖ ^ 2) ∂P) ^ (1 / 2 : ℝ) := by rfl

/-- When `A` is deterministic (`fun _ ↦ A₀`) on a probability space, `randWorstCaseErrorENNReal`
coincides with `ENNReal.ofReal (detWorstCaseError A₀ S)`. -/
theorem randWorstCaseErrorENNReal_const {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) [IsProbabilityMeasure P] (A₀ S : H →L[𝕜] G) :
    randWorstCaseErrorENNReal P (fun _ ↦ A₀) S = ENNReal.ofReal (detWorstCaseError A₀ S) := by
  have hterm : ∀ f : H,
      (∫⁻ _, ENNReal.ofReal (‖S f - A₀ f‖ ^ 2) ∂P) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ‖S f - A₀ f‖ := fun f ↦ by
    rw [MeasureTheory.lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]
  rw [randWorstCaseErrorENNReal_def]
  simp_rw [hterm]
  have hle : (⨆ (f : H) (_ : ‖f‖ ≤ 1), ENNReal.ofReal ‖S f - A₀ f‖) ≤
      ENNReal.ofReal (detWorstCaseError A₀ S) :=
    iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal <|
      le_csSup (bddAbove_detWorstCaseErrorSet A₀ S) ⟨f, hf, rfl⟩
  have hne_top : (⨆ (f : H) (_ : ‖f‖ ≤ 1), ENNReal.ofReal ‖S f - A₀ f‖) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine le_antisymm hle ?_
  refine ENNReal.ofReal_le_of_le_toReal <| csSup_le (nonempty_detWorstCaseErrorSet A₀ S) ?_
  rintro _ ⟨f, hf, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp (le_iSup₂_of_le f hf le_rfl)

/-- Contraction transfer for `randWorstCaseErrorENNReal`: precomposing with a contraction
`J : H₁ →L[𝕜] H₂` (`‖J‖ ≤ 1`) does not increase `randWorstCaseErrorENNReal` (no integrability
hypotheses needed). -/
theorem randWorstCaseErrorENNReal_comp_le {Ω 𝕜 H₁ H₂ G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (A : Ω → H₂ →L[𝕜] G) (S : H₂ →L[𝕜] G)
    {J : H₁ →L[𝕜] H₂} (hJ : ‖J‖ ≤ 1) :
    randWorstCaseErrorENNReal P (fun ω ↦ (A ω).comp J) (S.comp J) ≤
      randWorstCaseErrorENNReal P A S := by
  rw [randWorstCaseErrorENNReal_def, randWorstCaseErrorENNReal_def]
  refine iSup₂_le fun f hf ↦ ?_
  have hJf : ‖J f‖ ≤ 1 :=
    (J.le_opNorm f).trans ((mul_le_of_le_one_left (norm_nonneg f) hJ).trans hf)
  exact le_iSup₂_of_le (J f) hJf le_rfl

/-- Real-valued Bochner-expectation randomized worst-case error of `A : Ω → H →L[𝕜] G`
approximating `S : H →L[𝕜] G` over `(Ω, P)`:
$\mathrm{err}(A, S, K) = \sup_{\|f\|_H \le 1} (\int_\Omega \|S f - A(\omega) f\|_G^2 \,
\mathrm{d}P(\omega))^{1/2}$. -/
def randWorstCaseError {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (A : Ω → H →L[𝕜] G) (S : H →L[𝕜] G) : ℝ :=
  sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = Real.sqrt (∫ ω, ‖S f - A ω f‖ ^ 2 ∂P)}

theorem randWorstCaseError_def {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (A : Ω → H →L[𝕜] G) (S : H →L[𝕜] G) :
    randWorstCaseError P A S =
      sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = Real.sqrt (∫ ω, ‖S f - A ω f‖ ^ 2 ∂P)} := by rfl

/-- The unit-ball randomized error set is nonempty (`0` belongs to it via `f = 0`). -/
theorem nonempty_randWorstCaseErrorSet {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (A : Ω → H →L[𝕜] G) (S : H →L[𝕜] G) :
    ({r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = Real.sqrt (∫ ω, ‖S f - A ω f‖ ^ 2 ∂P)}).Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- Real-valued randomized worst-case error is always non-negative. -/
theorem randWorstCaseError_nonneg {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (A : Ω → H →L[𝕜] G) (S : H →L[𝕜] G) :
    0 ≤ randWorstCaseError P A S :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)

/-- On a probability space, square-integrability of `‖A ω‖` together with `AEStronglyMeasurable`
evaluations `ω ↦ A ω f` implies integrability of `ω ↦ ‖S f - A ω f‖ ^ 2` for every `f : H`. -/
theorem integrable_sq_sub_of_integrable_opNorm_sq {Ω 𝕜 H G : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → H →L[𝕜] G} (S : H →L[𝕜] G)
    (hA_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P)
    (hA_meas : ∀ f : H, AEStronglyMeasurable (fun ω ↦ A ω f) P) :
    ∀ f : H, Integrable (fun ω ↦ ‖S f - A ω f‖ ^ 2) P := fun f ↦ by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖S f - A ω f‖ ^ 2) P :=
    ((aestronglyMeasurable_const.sub (hA_meas f)).norm).pow 2
  have hdom : Integrable (fun ω ↦ 2 * ‖S f‖ ^ 2 + 2 * ‖f‖ ^ 2 * ‖A ω‖ ^ 2) P :=
    (integrable_const _).add (hA_int.const_mul _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖S f - A ω f‖ ≤ ‖S f‖ + ‖A ω‖ * ‖f‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl ((A ω).le_opNorm f))
  have hlo : -(‖S f‖ + ‖A ω‖ * ‖f‖) ≤ ‖S f - A ω f‖ := by
    have h1 := norm_nonneg (S f - A ω f)
    have h2 := norm_nonneg (S f)
    have h3 := mul_nonneg (norm_nonneg (A ω)) (norm_nonneg f)
    linarith
  have hsq : ‖S f - A ω f‖ ^ 2 ≤ (‖S f‖ + ‖A ω‖ * ‖f‖) ^ 2 := sq_le_sq' hlo htri
  nlinarith [sq_nonneg (‖S f‖ - ‖A ω‖ * ‖f‖)]

/-- On a probability space, square-integrability of `‖A ω‖` together with `AEStronglyMeasurable`
evaluations `ω ↦ A ω f` guarantees that the unit-ball randomized error set is bounded above. -/
theorem bddAbove_randWorstCaseErrorSet {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → H →L[𝕜] G} (S : H →L[𝕜] G)
    (hA_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P)
    (hA_meas : ∀ f : H, AEStronglyMeasurable (fun ω ↦ A ω f) P) :
    BddAbove {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = Real.sqrt (∫ ω, ‖S f - A ω f‖ ^ 2 ∂P)} := by
  let M : ℝ := 2 * ‖S‖ ^ 2 + 2 * ∫ ω, ‖A ω‖ ^ 2 ∂P
  refine ⟨Real.sqrt M, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  have hint : Integrable (fun ω ↦ ‖S f - A ω f‖ ^ 2) P :=
    integrable_sq_sub_of_integrable_opNorm_sq S hA_int hA_meas f
  have hdom_int : Integrable (fun ω ↦ 2 * ‖S‖ ^ 2 + 2 * ‖A ω‖ ^ 2) P :=
    (integrable_const _).add (hA_int.const_mul 2)
  have hpt : ∀ ω : Ω, ‖S f - A ω f‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * ‖A ω‖ ^ 2 := fun ω ↦ by
    have htri : ‖S f - A ω f‖ ≤ ‖S‖ + ‖A ω‖ := by
      calc ‖S f - A ω f‖ ≤ ‖S f‖ + ‖A ω f‖ := norm_sub_le _ _
        _ ≤ ‖S‖ * ‖f‖ + ‖A ω‖ * ‖f‖ := add_le_add (S.le_opNorm f) ((A ω).le_opNorm f)
        _ ≤ ‖S‖ + ‖A ω‖ :=
            add_le_add (mul_le_of_le_one_right (norm_nonneg _) hf)
              (mul_le_of_le_one_right (norm_nonneg _) hf)
    have hlo : -(‖S‖ + ‖A ω‖) ≤ ‖S f - A ω f‖ := by
      linarith [norm_nonneg (S f - A ω f), norm_nonneg S, norm_nonneg (A ω)]
    have hsq : ‖S f - A ω f‖ ^ 2 ≤ (‖S‖ + ‖A ω‖) ^ 2 := sq_le_sq' hlo htri
    linarith [sq_nonneg (‖S‖ - ‖A ω‖)]
  calc ∫ ω, ‖S f - A ω f‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * ‖S‖ ^ 2 + 2 * ‖A ω‖ ^ 2) ∂P :=
        integral_mono hint hdom_int hpt
    _ = (∫ _ : Ω, 2 * ‖S‖ ^ 2 ∂P) + ∫ ω, 2 * ‖A ω‖ ^ 2 ∂P :=
        integral_add (integrable_const _) (hA_int.const_mul 2)
    _ = M := by
        rw [integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Under `BddAbove` and pointwise square-integrability,
`ENNReal.ofReal (randWorstCaseError P A S)` equals `randWorstCaseErrorENNReal P A S`. -/
theorem ennreal_ofReal_randWorstCaseError_eq_of_integrable {Ω 𝕜 H G : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (A : Ω → H →L[𝕜] G) (S : H →L[𝕜] G)
    (h_bdd : BddAbove {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = Real.sqrt (∫ ω, ‖S f - A ω f‖ ^ 2 ∂P)})
    (h_int : ∀ f : H, Integrable (fun ω ↦ ‖S f - A ω f‖ ^ 2) P) :
    ENNReal.ofReal (randWorstCaseError P A S) = randWorstCaseErrorENNReal P A S := by
  have hterm : ∀ f : H,
      (∫⁻ ω, ENNReal.ofReal (‖S f - A ω f‖ ^ 2) ∂P) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (∫ ω, ‖S f - A ω f‖ ^ 2 ∂P)) := fun f ↦ by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (h_int f)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ← Real.sqrt_eq_rpow]
  rw [randWorstCaseErrorENNReal_def]
  simp_rw [hterm]
  have hle : (⨆ (f : H) (_ : ‖f‖ ≤ 1), ENNReal.ofReal (Real.sqrt (∫ ω, ‖S f - A ω f‖ ^ 2 ∂P))) ≤
      ENNReal.ofReal (randWorstCaseError P A S) :=
    iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal <| le_csSup h_bdd ⟨f, hf, rfl⟩
  have hne_top : (⨆ (f : H) (_ : ‖f‖ ≤ 1),
      ENNReal.ofReal (Real.sqrt (∫ ω, ‖S f - A ω f‖ ^ 2 ∂P))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine le_antisymm (ENNReal.ofReal_le_of_le_toReal <|
    csSup_le (nonempty_randWorstCaseErrorSet P A S) ?_) hle
  rintro _ ⟨f, hf, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp (le_iSup₂_of_le f hf le_rfl)

/-- On a probability space, under `Integrable (fun ω ↦ ‖A ω‖ ^ 2) P` and `AEStronglyMeasurable`
evaluations `ω ↦ A ω f`,
`ENNReal.ofReal (randWorstCaseError P A S) = randWorstCaseErrorENNReal P A S`. -/
theorem ennreal_ofReal_randWorstCaseError_eq {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → H →L[𝕜] G) (S : H →L[𝕜] G)
    (hA_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P)
    (hA_meas : ∀ f : H, AEStronglyMeasurable (fun ω ↦ A ω f) P) :
    ENNReal.ofReal (randWorstCaseError P A S) = randWorstCaseErrorENNReal P A S :=
  ennreal_ofReal_randWorstCaseError_eq_of_integrable P A S
    (bddAbove_randWorstCaseErrorSet S hA_int hA_meas)
    (integrable_sq_sub_of_integrable_opNorm_sq S hA_int hA_meas)

/-- On a probability space, the real-valued randomized worst-case error of a deterministic
algorithm `fun _ ↦ A₀` equals `detWorstCaseError A₀ S`. -/
theorem randWorstCaseError_const {Ω 𝕜 H G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) [IsProbabilityMeasure P] (A₀ S : H →L[𝕜] G) :
    randWorstCaseError P (fun _ ↦ A₀) S = detWorstCaseError A₀ S := by
  rw [randWorstCaseError_def, detWorstCaseError_def]
  congr 1
  ext r
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [integral_const, probReal_univ, one_smul, Real.sqrt_sq (norm_nonneg _)]

/-- Contraction transfer for `randWorstCaseError` assuming boundedness of the target error set. -/
theorem randWorstCaseError_comp_le_of_bddAbove {Ω 𝕜 H₁ H₂ G : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (A : Ω → H₂ →L[𝕜] G) (S : H₂ →L[𝕜] G)
    {J : H₁ →L[𝕜] H₂} (hJ : ‖J‖ ≤ 1)
    (h_bdd : BddAbove {r : ℝ | ∃ g : H₂, ‖g‖ ≤ 1 ∧ r = Real.sqrt (∫ ω, ‖S g - A ω g‖ ^ 2 ∂P)}) :
    randWorstCaseError P (fun ω ↦ (A ω).comp J) (S.comp J) ≤ randWorstCaseError P A S := by
  refine csSup_le_csSup h_bdd (nonempty_randWorstCaseErrorSet P _ _) ?_
  rintro r ⟨f, hf, rfl⟩
  refine ⟨J f, (J.le_opNorm f).trans ((mul_le_of_le_one_left (norm_nonneg f) hJ).trans hf), rfl⟩

/-- Contraction transfer for `randWorstCaseError` on a probability space under
square-integrability of `‖A ω‖` and `AEStronglyMeasurable` point evaluations `ω ↦ A ω g`. -/
theorem randWorstCaseError_comp_le {Ω 𝕜 H₁ H₂ G : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → H₂ →L[𝕜] G) (S : H₂ →L[𝕜] G)
    {J : H₁ →L[𝕜] H₂} (hJ : ‖J‖ ≤ 1)
    (hA_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P)
    (hA_meas : ∀ g : H₂, AEStronglyMeasurable (fun ω ↦ A ω g) P) :
    randWorstCaseError P (fun ω ↦ (A ω).comp J) (S.comp J) ≤ randWorstCaseError P A S :=
  randWorstCaseError_comp_le_of_bddAbove P A S hJ (bddAbove_randWorstCaseErrorSet S hA_int hA_meas)

/-- A continuous linear operator `A : H →L[𝕜] G` on a scalar RKHS `H` over `Z` is based on
function evaluations if it factors through evaluation on a finite point set `pts : Finset Z`. -/
def IsPointEvalBased {𝕜 Z H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H Z 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A : H →L[𝕜] G) : Prop :=
  ∃ (pts : Finset Z) (L : (pts → 𝕜) →ₗ[𝕜] G), ∀ f : H, A f = L (fun x ↦ f x.1)

theorem isPointEvalBased_def {𝕜 Z H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H Z 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A : H →L[𝕜] G) :
    IsPointEvalBased A ↔
      ∃ (pts : Finset Z) (L : (pts → 𝕜) →ₗ[𝕜] G), ∀ f : H, A f = L (fun x ↦ f x.1) := Iff.rfl

@[simp, grind =]
theorem isPointEvalBased_iff {𝕜 Z H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H Z 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A : H →L[𝕜] G) :
    IsPointEvalBased A ↔
      ∃ (pts : Finset Z) (L : (pts → 𝕜) →ₗ[𝕜] G), ∀ f : H, A f = L (fun x ↦ f x.1) := Iff.rfl

/-- Characterization of `IsPointEvalBased A`: `A` depends only on the values of `f` on some
finite set `pts : Finset Z`. -/
theorem isPointEvalBased_iff_forall_eqOn {𝕜 Z H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H Z 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (A : H →L[𝕜] G) :
    IsPointEvalBased A ↔
      ∃ pts : Finset Z, ∀ f g : H, (∀ x ∈ pts, f x = g x) → A f = A g := by
  constructor
  · rintro ⟨pts, L, hL⟩
    refine ⟨pts, fun f g hfg ↦ ?_⟩
    rw [hL f, hL g]
    congr 1
    exact funext fun x ↦ hfg x.1 x.2
  · rintro ⟨pts, hpts⟩
    let ev : H →ₗ[𝕜] (pts → 𝕜) :=
      LinearMap.pi fun x : pts ↦ (RKHS.eval H x.1).toLinearMap
    have hker : LinearMap.ker ev ≤ LinearMap.ker A.toLinearMap := fun f hf ↦ by
      rw [LinearMap.mem_ker]
      have hzero : ∀ x ∈ pts, f x = (0 : H) x := fun x hx ↦ by
        have hfx := congrFun (LinearMap.mem_ker.mp hf) ⟨x, hx⟩
        simpa [ev] using hfx
      simpa using hpts f 0 hzero
    let A_bar : (H ⧸ LinearMap.ker ev) →ₗ[𝕜] G :=
      Submodule.liftQ (LinearMap.ker ev) A.toLinearMap hker
    let L₀ : LinearMap.range ev →ₗ[𝕜] G :=
      A_bar.comp ev.quotKerEquivRange.symm.toLinearMap
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range ev)
    have hinj : Function.Injective (LinearMap.range ev).subtype := Subtype.val_injective
    have hQ' : IsCompl (LinearMap.range (LinearMap.range ev).subtype) Q := by
      rwa [Submodule.range_subtype]
    let proj : (pts → 𝕜) →ₗ[𝕜] LinearMap.range ev :=
      LinearMap.linearProjOfIsCompl Q (LinearMap.range ev).subtype hinj hQ'
    refine ⟨pts, L₀.comp proj, fun f ↦ ?_⟩
    have hmem : ev f ∈ LinearMap.range ev := ⟨f, rfl⟩
    have hproj : proj (ev f) = ⟨ev f, hmem⟩ :=
      LinearMap.linearProjOfIsCompl_apply_left (q := Q) (i := (LinearMap.range ev).subtype)
        hinj hQ' ⟨ev f, hmem⟩
    have hev_eq : (fun x : pts ↦ f x.1) = ev f := by
      ext x
      simp [ev]
    rw [hev_eq, LinearMap.comp_apply, hproj]
    change A f = A_bar (ev.quotKerEquivRange.symm ⟨ev f, hmem⟩)
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl

/-- Precomposing a function-evaluation-based algorithm `A_up : H₂ →L[𝕜] G` with a restriction /
embedding map `J : H₁ →L[𝕜] H₂` along `ι : Z₂ → Z₁` (`∀ f x, J f x = f (ι x)`) preserves
`IsPointEvalBased`. -/
theorem IsPointEvalBased.comp_restrict {𝕜 Z₁ Z₂ H₁ H₂ G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z₁ 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ Z₂ 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {A_up : H₂ →L[𝕜] G} (hA : IsPointEvalBased A_up)
    {J : H₁ →L[𝕜] H₂} {ι : Z₂ → Z₁} (hJ : ∀ f (x : Z₂), J f x = f (ι x)) :
    IsPointEvalBased (A_up.comp J) := by
  classical
  obtain ⟨pts, L, hL⟩ := hA
  let pts₁ : Finset Z₁ := pts.image ι
  let R : (pts₁ → 𝕜) →ₗ[𝕜] (pts → 𝕜) :=
    { toFun := fun v x ↦ v ⟨ι x.1, Finset.mem_image_of_mem ι x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨pts₁, L.comp R, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, hL (J f), LinearMap.comp_apply]
  exact congrArg L (funext fun x ↦ hJ f x.1)

/-! ### 2. Section 5.1: Upper Error Bounds and Corollary `\ref{c1}` -/

section UpperBounds

variable {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
variable {k l : D → D → 𝕜} (hk : Matrix.PosSemidef k)
variable (hl : Matrix.PosSemidef l)
variable {C_up : ℝ}
variable (hinc_up : ∀ f : KernelSpace k hk,
  ∃ g : KernelSpace (fun x y ↦ 1 + l x y) (RKHS.posSemidef_const_one_add hl), ⇑g = ⇑f)
variable (hC_up_sup : sSup {r : ℝ | ∃ (f : KernelSpace k hk)
  (g : KernelSpace (fun x y ↦ 1 + l x y) (RKHS.posSemidef_const_one_add hl)),
  ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ C_up)
variable {γ : Subset d → ℝ} (hγ : IsSummableWeight C_up γ)

include hk hl hinc_up hC_up_sup hγ

/-- Domain inclusion $\mathfrak{Z}^{\gamma^\uparrow, l} \subseteq \mathfrak{Z}^{\gamma, k}$
under univariate kernel inclusion and $\gamma \in \mathcal{S}_{d, C^\uparrow}$. -/
theorem upperDomain_subset : maxDomain d (sumOp C_up γ) l ⊆ maxDomain d γ k :=
  (superpos_restrict_contractive hk hl hinc_up hC_up_sup hγ).1

/-- Canonical contractive restriction/embedding map $\mathfrak{i}^\uparrow \colon H(K) \to
H(L^\uparrow)$. -/
def upperEmbedCLM :
    SuperposSpace d γ k hk hγ.isWeight →L[𝕜]
      SuperposSpace d (sumOp C_up γ) l hl (sumOp_isWeight hγ.isWeight) :=
  (superpos_restrict_contractive hk hl hinc_up hC_up_sup hγ).2.2.choose

@[simp, grind =]
theorem upperEmbedCLM_apply
    (f : SuperposSpace d γ k hk hγ.isWeight) (x : maxDomain d (sumOp C_up γ) l) :
    upperEmbedCLM hk hl hinc_up hC_up_sup hγ f x =
      f ⟨x.1, upperDomain_subset hk hl hinc_up hC_up_sup hγ x.2⟩ :=
  (superpos_restrict_contractive hk hl hinc_up hC_up_sup hγ).2.2.choose_spec.1 f x

/-- Operator norm bound `‖upperEmbedCLM ...‖ ≤ 1`. -/
theorem opNorm_upperEmbedCLM_le_one :
    ‖upperEmbedCLM hk hl hinc_up hC_up_sup hγ‖ ≤ 1 :=
  (superpos_restrict_contractive hk hl hinc_up hC_up_sup hγ).2.2.choose_spec.2

/-- Uniqueness of `upperEmbedCLM`: any continuous linear map preserving pointwise values on
$\mathfrak{Z}^{\gamma^\uparrow, l}$ equals `upperEmbedCLM`. -/
theorem eq_upperEmbedCLM
    {T : SuperposSpace d γ k hk hγ.isWeight →L[𝕜]
      SuperposSpace d (sumOp C_up γ) l hl (sumOp_isWeight hγ.isWeight)}
    (hT : ∀ f (x : maxDomain d (sumOp C_up γ) l),
      T f x = f ⟨x.1, upperDomain_subset hk hl hinc_up hC_up_sup hγ x.2⟩) :
    T = upperEmbedCLM hk hl hinc_up hC_up_sup hγ :=
  RKHS.clm_coe_eq_comp_unique
    (fun x : maxDomain d (sumOp C_up γ) l ↦
      (⟨x.1, upperDomain_subset hk hl hinc_up hC_up_sup hγ x.2⟩ : maxDomain d γ k))
    hT (upperEmbedCLM_apply hk hl hinc_up hC_up_sup hγ)

/-- Upper-embedding setup properties: nonemptiness transfer, positivity `0 < C_up`, nontriviality
of `KernelSpace k hk` and `KernelSpace l hl`, domain inclusion
$\mathfrak{Z}^{\gamma^\uparrow, l} \subseteq \mathfrak{Z}^{\gamma, k}$, restriction inclusion
$H(K) \sqsubseteq H(L^\uparrow)$, and contractivity `‖upperEmbedCLM ...‖ ≤ 1`. -/
theorem upperEmbed_properties (hk_ne : k ≠ 0) (hl_ne : l ≠ 0)
    (hZ_up : (maxDomain d (sumOp C_up γ) l).Nonempty) :
    (maxDomain d γ k).Nonempty ∧
      0 < C_up ∧
      Nontrivial (KernelSpace k hk) ∧
      Nontrivial (KernelSpace l hl) ∧
      maxDomain d (sumOp C_up γ) l ⊆ maxDomain d γ k ∧
      (∀ f : SuperposSpace d γ k hk hγ.isWeight,
        ∃ g : SuperposSpace d (sumOp C_up γ) l hl (sumOp_isWeight hγ.isWeight),
          ∀ x : maxDomain d (sumOp C_up γ) l,
            g x = f ⟨x.1, upperDomain_subset hk hl hinc_up hC_up_sup hγ x.2⟩) ∧
      ‖upperEmbedCLM hk hl hinc_up hC_up_sup hγ‖ ≤ 1 :=
  let hsub := upperDomain_subset hk hl hinc_up hC_up_sup hγ
  have hrem := remark_univariate_inclusion hk hk_ne hl hinc_up hC_up_sup
  ⟨hZ_up.mono hsub, hrem.2.2.2.2.2, hrem.1, (nontrivial_kernelSpace_iff l hl).mpr hl_ne, hsub,
    fun f ↦ ⟨upperEmbedCLM hk hl hinc_up hC_up_sup hγ f,
      upperEmbedCLM_apply hk hl hinc_up hC_up_sup hγ f⟩,
    opNorm_upperEmbedCLM_le_one hk hl hinc_up hC_up_sup hγ⟩

/-- If `A_up : H(L^\uparrow) →L[𝕜] G` is based on function evaluations, then so is
`A_up.comp (upperEmbedCLM ...)` on `H(K)`. -/
theorem isPointEvalBased_comp_upperEmbedCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {A_up : SuperposSpace d (sumOp C_up γ) l hl (sumOp_isWeight hγ.isWeight) →L[𝕜] G}
    (hA : IsPointEvalBased A_up) :
    IsPointEvalBased (A_up.comp (upperEmbedCLM hk hl hinc_up hC_up_sup hγ)) :=
  hA.comp_restrict (upperEmbedCLM_apply hk hl hinc_up hC_up_sup hγ)

/-- Upper error transfer (deterministic case): for `S = S_up.comp i_up` and `A = A_up.comp i_up`
where `i_up = upperEmbedCLM ...`,
$\mathrm{err}(A, S, K) \le \mathrm{err}(A^\uparrow, S^\uparrow, L^\uparrow)$. -/
theorem cor_upperErrorBound_det {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S_up A_up : SuperposSpace d (sumOp C_up γ) l hl (sumOp_isWeight hγ.isWeight) →L[𝕜] G)
    {S A : SuperposSpace d γ k hk hγ.isWeight →L[𝕜] G}
    (hS : S = S_up.comp (upperEmbedCLM hk hl hinc_up hC_up_sup hγ))
    (hA : A = A_up.comp (upperEmbedCLM hk hl hinc_up hC_up_sup hγ)) :
    detWorstCaseError A S ≤ detWorstCaseError A_up S_up := by
  subst hS hA
  exact detWorstCaseError_comp_le A_up S_up
    (opNorm_upperEmbedCLM_le_one hk hl hinc_up hC_up_sup hγ)

/-- Upper error transfer (`ℝ≥0∞` randomized case): for `S = S_up.comp i_up` and
`A ω = (A_up ω).comp i_up`, $\mathrm{err}(A, S, K) \le \mathrm{err}(A^\uparrow, S^\uparrow,
L^\uparrow)$ in `[0, ∞]` with no integrability assumptions. -/
theorem cor_upperErrorBound_randENNReal {Ω G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω)
    (S_up : SuperposSpace d (sumOp C_up γ) l hl (sumOp_isWeight hγ.isWeight) →L[𝕜] G)
    (A_up : Ω → SuperposSpace d (sumOp C_up γ) l hl (sumOp_isWeight hγ.isWeight) →L[𝕜] G)
    {S : SuperposSpace d γ k hk hγ.isWeight →L[𝕜] G}
    {A : Ω → SuperposSpace d γ k hk hγ.isWeight →L[𝕜] G}
    (hS : S = S_up.comp (upperEmbedCLM hk hl hinc_up hC_up_sup hγ))
    (hA : ∀ ω, A ω = (A_up ω).comp (upperEmbedCLM hk hl hinc_up hC_up_sup hγ)) :
    randWorstCaseErrorENNReal P A S ≤ randWorstCaseErrorENNReal P A_up S_up := by
  have hAeq : A = fun ω ↦ (A_up ω).comp (upperEmbedCLM hk hl hinc_up hC_up_sup hγ) :=
    funext hA
  subst hS hAeq
  exact randWorstCaseErrorENNReal_comp_le P A_up S_up
    (opNorm_upperEmbedCLM_le_one hk hl hinc_up hC_up_sup hγ)

/-- Upper error transfer (`ℝ`-valued randomized case): under
`Integrable (fun ω ↦ ‖A_up ω‖ ^ 2) P` and `AEStronglyMeasurable` point evaluations
`ω ↦ A_up ω g` on a probability space, `randWorstCaseError P A S ≤ randWorstCaseError P A_up S_up`.
-/
theorem cor_upperErrorBound_rand {Ω G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S_up : SuperposSpace d (sumOp C_up γ) l hl (sumOp_isWeight hγ.isWeight) →L[𝕜] G)
    (A_up : Ω → SuperposSpace d (sumOp C_up γ) l hl (sumOp_isWeight hγ.isWeight) →L[𝕜] G)
    (hA_int : Integrable (fun ω ↦ ‖A_up ω‖ ^ 2) P)
    (hA_meas : ∀ g, AEStronglyMeasurable (fun ω ↦ A_up ω g) P)
    {S : SuperposSpace d γ k hk hγ.isWeight →L[𝕜] G}
    {A : Ω → SuperposSpace d γ k hk hγ.isWeight →L[𝕜] G}
    (hS : S = S_up.comp (upperEmbedCLM hk hl hinc_up hC_up_sup hγ))
    (hA : ∀ ω, A ω = (A_up ω).comp (upperEmbedCLM hk hl hinc_up hC_up_sup hγ)) :
    randWorstCaseError P A S ≤ randWorstCaseError P A_up S_up := by
  have hAeq : A = fun ω ↦ (A_up ω).comp (upperEmbedCLM hk hl hinc_up hC_up_sup hγ) :=
    funext hA
  subst hS hAeq
  exact randWorstCaseError_comp_le P A_up S_up
    (opNorm_upperEmbedCLM_le_one hk hl hinc_up hC_up_sup hγ) hA_int hA_meas

end UpperBounds

/-! ### 3. Section 5.2: Lower Error Bounds, Lemmas `\ref{l22}` & `\ref{l24}`,
Corollary `\ref{c2}`, and Remark `\ref{r20}` -/

private lemma invSumOp_isSummableWeight_and_sumOp_le {d : Dim} {C : ℝ} (hC : 0 < C)
    {γ : Subset d → ℝ} (hγ : IsCompletelyMonotone γ) :
    IsSummableWeight C (invSumOp C γ) ∧ ∀ u, sumOp C (invSumOp C γ) u ≤ γ u := by
  cases d with
  | fin n =>
    exact ⟨isSummableWeight_fin_iff.mpr (invSumOp_isWeight hγ),
      fun u ↦ by rw [sumOp_invSumOp_fin hC γ]⟩
  | inf =>
    obtain ⟨hS, _, hle⟩ := invSumOp_isSummableWeight_and_sumOp_invSumOp_inf hC hγ
    exact ⟨hS, hle⟩

section LowerBounds

variable {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
variable {k l : D → D → 𝕜} (hk : Matrix.PosSemidef k)
variable (hl : Matrix.PosSemidef l)
variable {C_lo : ℝ} (hC_lo : 0 < C_lo)
variable (hinc_lo : ∀ f : KernelSpace l hl,
  ∃ g : KernelSpace (fun x y ↦ 1 + k x y) (RKHS.posSemidef_const_one_add hk), ⇑g = ⇑f)
variable (hC_lo_sup : sSup {r : ℝ | ∃ (f : KernelSpace l hl)
  (g : KernelSpace (fun x y ↦ 1 + k x y) (RKHS.posSemidef_const_one_add hk)),
  ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ C_lo)

section LowerCM

variable {γ : Subset d → ℝ} (hγ : IsCompletelyMonotone γ)

include hk hl hC_lo hinc_lo hC_lo_sup hγ

private theorem lowerEmbed_exists :
    ∃ hsub : maxDomain d γ k ⊆ maxDomain d (invSumOp C_lo γ) l,
      ∃ T : SuperposSpace d (invSumOp C_lo γ) l hl (invSumOp_isWeight hγ) →L[𝕜]
          SuperposSpace d γ k hk hγ.isWeight,
        (∀ f (x : maxDomain d γ k), T f x = f ⟨x.1, hsub x.2⟩) ∧ ‖T‖ ≤ 1 := by
  obtain ⟨hS_lo, hle_up⟩ := invSumOp_isSummableWeight_and_sumOp_le hC_lo hγ
  obtain ⟨hsub₁, _, T₁, hT₁_coe, hT₁_norm⟩ :=
    superpos_restrict_contractive hl hk hinc_lo hC_lo_sup hS_lo
  obtain ⟨hsub₂, T₂, hT₂_coe, hT₂_norm⟩ :=
    superpos_mono_weight hk (sumOp_isWeight hS_lo.isWeight) hγ.isWeight hle_up
  refine ⟨hsub₂.trans hsub₁, T₂.comp T₁, fun f x ↦ ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hT₂_coe, hT₁_coe]
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul hT₂_norm hT₁_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Domain inclusion $\mathfrak{Z}^{\gamma, k} \subseteq \mathfrak{Z}^{\gamma^\downarrow, l}$
for completely monotone $\gamma \in \mathcal{M}_d$. -/
theorem lowerDomain_subset : maxDomain d γ k ⊆ maxDomain d (invSumOp C_lo γ) l :=
  (lowerEmbed_exists hk hl hC_lo hinc_lo hC_lo_sup hγ).choose

/-- Nonemptiness transfer $\mathfrak{Z}^{\gamma, k} \neq \emptyset \implies
\mathfrak{Z}^{\gamma^\downarrow, l} \neq \emptyset$ for completely monotone $\gamma$. -/
theorem nonempty_maxDomain_invSumOp (hZ_k : (maxDomain d γ k).Nonempty) :
    (maxDomain d (invSumOp C_lo γ) l).Nonempty :=
  hZ_k.mono (lowerDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ)

/-- Canonical contractive restriction/embedding map
$\mathfrak{i}^\downarrow \colon H(L^\downarrow) \to H(K)$ for $\gamma \in \mathcal{M}_d$. -/
def lowerEmbedCLM :
    SuperposSpace d (invSumOp C_lo γ) l hl (invSumOp_isWeight hγ) →L[𝕜]
      SuperposSpace d γ k hk hγ.isWeight :=
  (lowerEmbed_exists hk hl hC_lo hinc_lo hC_lo_sup hγ).choose_spec.choose

@[simp, grind =]
theorem lowerEmbedCLM_apply
    (f : SuperposSpace d (invSumOp C_lo γ) l hl (invSumOp_isWeight hγ)) (x : maxDomain d γ k) :
    lowerEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ f x =
      f ⟨x.1, lowerDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ x.2⟩ :=
  (lowerEmbed_exists hk hl hC_lo hinc_lo hC_lo_sup hγ).choose_spec.choose_spec.1 f x

/-- Operator norm bound `‖lowerEmbedCLM ...‖ ≤ 1`. -/
theorem opNorm_lowerEmbedCLM_le_one :
    ‖lowerEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ‖ ≤ 1 :=
  (lowerEmbed_exists hk hl hC_lo hinc_lo hC_lo_sup hγ).choose_spec.choose_spec.2

/-- Uniqueness of `lowerEmbedCLM`: any continuous linear map preserving pointwise values on
$\mathfrak{Z}^{\gamma, k}$ equals `lowerEmbedCLM`. -/
theorem eq_lowerEmbedCLM
    {T : SuperposSpace d (invSumOp C_lo γ) l hl (invSumOp_isWeight hγ) →L[𝕜]
      SuperposSpace d γ k hk hγ.isWeight}
    (hT : ∀ f (x : maxDomain d γ k),
      T f x = f ⟨x.1, lowerDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ x.2⟩) :
    T = lowerEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ :=
  RKHS.clm_coe_eq_comp_unique
    (fun x : maxDomain d γ k ↦
      (⟨x.1, lowerDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ x.2⟩ :
        maxDomain d (invSumOp C_lo γ) l))
    hT (lowerEmbedCLM_apply hk hl hC_lo hinc_lo hC_lo_sup hγ)

/-- Lower embedding for completely monotone weights $\gamma \in \mathcal{M}_d$:
$\mathfrak{Z}^{\gamma, k} \subseteq \mathfrak{Z}^{\gamma^\downarrow, l}$,
$\mathfrak{Z}^{\gamma^\downarrow, l} \neq \emptyset$, $H(L^\downarrow) \sqsubseteq H(K)$, and
the restriction map $\mathfrak{i}^\downarrow \colon H(L^\downarrow) \to H(K)$ has norm at most
`1`. -/
theorem lemma_lowerEmbed (hZ_k : (maxDomain d γ k).Nonempty) :
    maxDomain d γ k ⊆ maxDomain d (invSumOp C_lo γ) l ∧
      (maxDomain d (invSumOp C_lo γ) l).Nonempty ∧
      (∀ f : SuperposSpace d (invSumOp C_lo γ) l hl (invSumOp_isWeight hγ),
        ∃ g : SuperposSpace d γ k hk hγ.isWeight,
          ∀ x : maxDomain d γ k,
            g x = f ⟨x.1, lowerDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ x.2⟩) ∧
      ‖lowerEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ‖ ≤ 1 :=
  ⟨lowerDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ,
    nonempty_maxDomain_invSumOp hk hl hC_lo hinc_lo hC_lo_sup hγ hZ_k,
    fun f ↦ ⟨lowerEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ f,
      lowerEmbedCLM_apply hk hl hC_lo hinc_lo hC_lo_sup hγ f⟩,
    opNorm_lowerEmbedCLM_le_one hk hl hC_lo hinc_lo hC_lo_sup hγ⟩

end LowerCM

section LowerCone

variable {γ γ_star : Subset d → ℝ} (hγ : IsWeight γ)
variable (hγ_star : IsCompletelyMonotone γ_star) (hle : γ_star ≤ γ)

include hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle

private theorem lowerConeEmbed_exists :
    ∃ hsub : maxDomain d γ k ⊆ maxDomain d (invSumOp C_lo γ_star) l,
      ∃ T : SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star) →L[𝕜]
          SuperposSpace d γ k hk hγ,
        (∀ f (x : maxDomain d γ k), T f x = f ⟨x.1, hsub x.2⟩) ∧ ‖T‖ ≤ 1 := by
  obtain ⟨hsub_mono, T_mono, hT_mono_coe, hT_mono_norm⟩ :=
    superpos_mono_weight hk hγ_star.isWeight hγ hle
  let hsub_lo := lowerDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ_star
  let T_lo := lowerEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ_star
  refine ⟨hsub_mono.trans hsub_lo, T_mono.comp T_lo, fun f x ↦ ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hT_mono_coe, lowerEmbedCLM_apply]
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul hT_mono_norm
        (opNorm_lowerEmbedCLM_le_one hk hl hC_lo hinc_lo hC_lo_sup hγ_star)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Domain inclusion $\mathfrak{Z}^{\gamma, k} \subseteq \mathfrak{Z}^{\gamma_*^\downarrow, l}$
for any $\gamma_* \in \mathcal{M}_d$ with $\gamma_* \le \gamma$. -/
theorem lowerConeDomain_subset : maxDomain d γ k ⊆ maxDomain d (invSumOp C_lo γ_star) l :=
  (lowerConeEmbed_exists hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle).choose

/-- Nonemptiness transfer $\mathfrak{Z}^{\gamma, k} \neq \emptyset \implies
\mathfrak{Z}^{\gamma_*^\downarrow, l} \neq \emptyset$ for $\gamma_* \in \mathcal{M}_d$,
$\gamma_* \le \gamma$. -/
theorem nonempty_maxDomain_invSumOp_cone (hZ_k : (maxDomain d γ k).Nonempty) :
    (maxDomain d (invSumOp C_lo γ_star) l).Nonempty :=
  hZ_k.mono (lowerConeDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)

/-- Canonical contractive restriction/embedding map $\mathfrak{i}^\downarrow \colon
H(L^\downarrow_*) \to H(K)$ for $\gamma \in \mathcal{W}_d$ and $\gamma_* \in \mathcal{M}_d$
with $\gamma_* \le \gamma$. -/
def lowerConeEmbedCLM :
    SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star) →L[𝕜]
      SuperposSpace d γ k hk hγ :=
  (lowerConeEmbed_exists hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle).choose_spec.choose

@[simp, grind =]
theorem lowerConeEmbedCLM_apply
    (f : SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star))
    (x : maxDomain d γ k) :
    lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle f x =
      f ⟨x.1, lowerConeDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle x.2⟩ :=
  (lowerConeEmbed_exists hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star
    hle).choose_spec.choose_spec.1 f x

/-- Operator norm bound `‖lowerConeEmbedCLM ...‖ ≤ 1`. -/
theorem opNorm_lowerConeEmbedCLM_le_one :
    ‖lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle‖ ≤ 1 :=
  (lowerConeEmbed_exists hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star
    hle).choose_spec.choose_spec.2

/-- Uniqueness of `lowerConeEmbedCLM`. -/
theorem eq_lowerConeEmbedCLM
    {T : SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star) →L[𝕜]
      SuperposSpace d γ k hk hγ}
    (hT : ∀ f (x : maxDomain d γ k), T f x = f ⟨x.1,
      lowerConeDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle x.2⟩) :
    T = lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle :=
  RKHS.clm_coe_eq_comp_unique
    (fun x : maxDomain d γ k ↦
      (⟨x.1, lowerConeDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle x.2⟩ :
        maxDomain d (invSumOp C_lo γ_star) l))
    hT (lowerConeEmbedCLM_apply hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)

/-- Lower embedding for general weights $\gamma \in \mathcal{W}_d$ via a minorant
$\gamma_* \in \mathcal{M}_d$ with $\gamma_* \le \gamma$: $\mathfrak{Z}^{\gamma, k} \subseteq
\mathfrak{Z}^{\gamma_*^\downarrow, l}$, $\mathfrak{Z}^{\gamma_*^\downarrow, l} \neq \emptyset$,
$H(L^\downarrow_*) \sqsubseteq H(K)$, and the restriction map $\mathfrak{i}^\downarrow \colon
H(L^\downarrow_*) \to H(K)$ has norm at most `1`. -/
theorem lemma_lowerConeEmbed (hZ_k : (maxDomain d γ k).Nonempty) :
    maxDomain d γ k ⊆ maxDomain d (invSumOp C_lo γ_star) l ∧
      (maxDomain d (invSumOp C_lo γ_star) l).Nonempty ∧
      (∀ f : SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star),
        ∃ g : SuperposSpace d γ k hk hγ,
          ∀ x : maxDomain d γ k, g x = f ⟨x.1,
            lowerConeDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle x.2⟩) ∧
      ‖lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle‖ ≤ 1 :=
  ⟨lowerConeDomain_subset hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle,
    nonempty_maxDomain_invSumOp_cone hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle hZ_k,
    fun f ↦ ⟨lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle f,
      lowerConeEmbedCLM_apply hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle f⟩,
    opNorm_lowerConeEmbedCLM_le_one hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle⟩

/-- If `A : H(K) →L[𝕜] G` is based on function evaluations, then so is
`A.comp (lowerConeEmbedCLM ...)` on `H(L^\downarrow_*)`. -/
theorem isPointEvalBased_comp_lowerConeEmbedCLM {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {A : SuperposSpace d γ k hk hγ →L[𝕜] G} (hA : IsPointEvalBased A) :
    IsPointEvalBased
      (A.comp (lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)) :=
  hA.comp_restrict
    (lowerConeEmbedCLM_apply hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)

/-- Lower error transfer (deterministic case): for `S_lo = S.comp i_lo` and
`A_lo = A.comp i_lo` where `i_lo = lowerConeEmbedCLM ...`,
$\mathrm{err}(A^\downarrow, S^\downarrow, L^\downarrow_*) \le \mathrm{err}(A, S, K)$. -/
theorem cor_lowerErrorBound_det {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S A : SuperposSpace d γ k hk hγ →L[𝕜] G)
    {S_lo A_lo : SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star) →L[𝕜] G}
    (hS : S_lo = S.comp (lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle))
    (hA : A_lo = A.comp (lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)) :
    detWorstCaseError A_lo S_lo ≤ detWorstCaseError A S := by
  subst hS hA
  exact detWorstCaseError_comp_le A S
    (opNorm_lowerConeEmbedCLM_le_one hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)

/-- Lower error transfer (`ℝ≥0∞` randomized case): for `S_lo = S.comp i_lo` and
`A_lo ω = (A ω).comp i_lo`, $\mathrm{err}(A^\downarrow, S^\downarrow, L^\downarrow_*) \le
\mathrm{err}(A, S, K)$ in `[0, ∞]`. -/
theorem cor_lowerErrorBound_randENNReal {Ω G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) (S : SuperposSpace d γ k hk hγ →L[𝕜] G)
    (A : Ω → SuperposSpace d γ k hk hγ →L[𝕜] G)
    {S_lo : SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star) →L[𝕜] G}
    {A_lo :
      Ω → SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star) →L[𝕜] G}
    (hS : S_lo = S.comp (lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle))
    (hA : ∀ ω, A_lo ω =
      (A ω).comp (lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)) :
    randWorstCaseErrorENNReal P A_lo S_lo ≤ randWorstCaseErrorENNReal P A S := by
  have hAeq : A_lo = fun ω ↦
      (A ω).comp (lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle) :=
    funext hA
  subst hS hAeq
  exact randWorstCaseErrorENNReal_comp_le P A S
    (opNorm_lowerConeEmbedCLM_le_one hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)

/-- Lower error transfer (`ℝ`-valued randomized case): under `Integrable (fun ω ↦ ‖A ω‖ ^ 2) P`
and `AEStronglyMeasurable` point evaluations `ω ↦ A ω f` on a probability space,
`randWorstCaseError P A_lo S_lo ≤ randWorstCaseError P A S`. -/
theorem cor_lowerErrorBound_rand {Ω G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : SuperposSpace d γ k hk hγ →L[𝕜] G)
    (A : Ω → SuperposSpace d γ k hk hγ →L[𝕜] G)
    (hA_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P)
    (hA_meas : ∀ f, AEStronglyMeasurable (fun ω ↦ A ω f) P)
    {S_lo : SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star) →L[𝕜] G}
    {A_lo :
      Ω → SuperposSpace d (invSumOp C_lo γ_star) l hl (invSumOp_isWeight hγ_star) →L[𝕜] G}
    (hS : S_lo = S.comp (lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle))
    (hA : ∀ ω, A_lo ω =
      (A ω).comp (lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)) :
    randWorstCaseError P A_lo S_lo ≤ randWorstCaseError P A S := by
  have hAeq : A_lo = fun ω ↦
      (A ω).comp (lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle) :=
    funext hA
  subst hS hAeq
  exact randWorstCaseError_comp_le P A S
    (opNorm_lowerConeEmbedCLM_le_one hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle)
    hA_int hA_meas

end LowerCone

include hk hl hC_lo hinc_lo hC_lo_sup

/-- When $\gamma_* = \gamma$ is completely monotone, `lowerConeEmbedCLM` agrees with
`lowerEmbedCLM`. -/
theorem lowerConeEmbedCLM_eq_lowerEmbedCLM {γ : Subset d → ℝ} (hγ : IsCompletelyMonotone γ) :
    lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ.isWeight hγ le_rfl =
      lowerEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ :=
  eq_lowerEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ fun f x ↦
    lowerConeEmbedCLM_apply hk hl hC_lo hinc_lo hC_lo_sup hγ.isWeight hγ le_rfl f x

/-- Existence of a maximal completely monotone minorant for lower error transfer: for any
non-completely-monotone weight $\gamma \in \mathcal{W}_d \setminus \mathcal{M}_d$ under
domain nonemptiness and lower kernel inclusion, there exists a maximal element
$\gamma_* \in \Gamma = \{\widetilde{\gamma} \in \mathcal{M}_d : \widetilde{\gamma} \le \gamma\}$
(`γ_* < γ`) yielding a contractive lower embedding and deterministic error bound. -/
theorem remark_maximalLowerCone_lowerErrorBound {γ : Subset d → ℝ} (hγ : IsWeight γ)
    (hnot : ¬ IsCompletelyMonotone γ) (hZ_k : (maxDomain d γ k).Nonempty) :
    ∃ (γ_star : Subset d → ℝ) (hγ_star : IsCompletelyMonotone γ_star) (hle : γ_star ≤ γ),
      Maximal (· ∈ cmLowerCone γ) γ_star ∧ γ_star < γ ∧
      (maxDomain d (invSumOp C_lo γ_star) l).Nonempty ∧
      ‖lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle‖ ≤ 1 ∧
      ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
        (S A : SuperposSpace d γ k hk hγ →L[𝕜] G),
        let i_lo := lowerConeEmbedCLM hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle
        detWorstCaseError (A.comp i_lo) (S.comp i_lo) ≤ detWorstCaseError A S := by
  obtain ⟨γ_star, hmax, hlt⟩ := exists_maximal_cmLowerCone hγ hnot
  obtain ⟨hγ_star, hle⟩ := mem_cmLowerCone_iff.mp hmax.prop
  refine ⟨γ_star, hγ_star, hle, hmax, hlt,
    nonempty_maxDomain_invSumOp_cone hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle hZ_k,
    opNorm_lowerConeEmbedCLM_le_one hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle,
    fun S A ↦ cor_lowerErrorBound_det hk hl hC_lo hinc_lo hC_lo_sup hγ hγ_star hle
      S A rfl rfl⟩

end LowerBounds

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness on `[0, 1]^ℕ+` -/

/-- Lower univariate witness kernel $l(x, y) = x y$ on $[0, 1] \times [0, 1]$. -/
def appWitnessKernelLower (x y : unitInterval) : ℝ := (x : ℝ) * (y : ℝ)

theorem appWitnessKernelLower_def :
    appWitnessKernelLower = fun x y : unitInterval ↦ (x : ℝ) * (y : ℝ) := by rfl

@[simp, grind =]
theorem appWitnessKernelLower_apply (x y : unitInterval) :
    appWitnessKernelLower x y = (x : ℝ) * (y : ℝ) := by rfl

/-- Upper univariate witness kernel $k(x, y) = 1 + x y$ on $[0, 1] \times [0, 1]$. -/
def appWitnessKernelUpper (x y : unitInterval) : ℝ := 1 + (x : ℝ) * (y : ℝ)

theorem appWitnessKernelUpper_def :
    appWitnessKernelUpper = fun x y : unitInterval ↦ 1 + (x : ℝ) * (y : ℝ) := by rfl

@[simp, grind =]
theorem appWitnessKernelUpper_apply (x y : unitInterval) :
    appWitnessKernelUpper x y = 1 + (x : ℝ) * (y : ℝ) := by rfl

/-- Geometric product weights $\gamma_u = \prod_{j \in u} 4^{-j}$ on $\mathcal{U}_\infty$. -/
def appWitnessWeight (u : Subset .inf) : ℝ := ∏ j ∈ u, (4 : ℝ)⁻¹ ^ (j.1 : ℕ)

theorem appWitnessWeight_def :
    appWitnessWeight = fun u : Subset .inf ↦ ∏ j ∈ u, (4 : ℝ)⁻¹ ^ (j.1 : ℕ) := by rfl

@[simp, grind =]
theorem appWitnessWeight_apply (u : Subset .inf) :
    appWitnessWeight u = ∏ j ∈ u, (4 : ℝ)⁻¹ ^ (j.1 : ℕ) := by rfl

private lemma summable_quarter_pow_pnat : Summable fun j : ℕ+ ↦ (4 : ℝ)⁻¹ ^ (j : ℕ) := by
  have hgeom : Summable fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))
  refine (Equiv.pnatEquivNat.summable_iff.mpr hgeom).congr fun j ↦ ?_
  change (4 : ℝ)⁻¹ ^ (j.natPred + 1) = (4 : ℝ)⁻¹ ^ (j : ℕ)
  rw [PNat.natPred_add_one]

private lemma tsum_quarter_pow_pnat : (∑' j : ℕ+, (4 : ℝ)⁻¹ ^ (j : ℕ)) = 1 / 3 := by
  have h1 : (∑' n : ℕ, (4 : ℝ)⁻¹ ^ (n + 1)) = 1 / 3 := by
    rw [show (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 1)) = fun n ↦ (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n from
        funext fun n ↦ by ring,
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have h2 : (∑' j : ℕ+, (4 : ℝ)⁻¹ ^ (j : ℕ)) = ∑' n : ℕ, (4 : ℝ)⁻¹ ^ (n + 1) := by
    rw [← Equiv.pnatEquivNat.tsum_eq]
    exact tsum_congr fun j ↦ by
      change (4 : ℝ)⁻¹ ^ (j : ℕ) = (4 : ℝ)⁻¹ ^ (j.natPred + 1)
      rw [PNat.natPred_add_one]
  rw [h2, h1]

private lemma diffOp_prod_of_disjoint_inf (a : Coord .inf → ℝ) {u v : Subset .inf}
    (huv : Disjoint u v) :
    diffOp v (fun w ↦ ∏ j ∈ w, a j) u = (∏ j ∈ u, a j) * ∏ j ∈ v, (1 - a j) := by
  induction v using Finset.induction_on generalizing u with
  | empty => simp
  | @insert s v hs ih =>
    have hsu : s ∉ u := Finset.disjoint_right.mp huv (Finset.mem_insert_self s v)
    have huv' : Disjoint u v := huv.mono_right (Finset.subset_insert s v)
    have hsuv' : Disjoint (insert s u) v := Finset.disjoint_insert_left.mpr ⟨hs, huv'⟩
    rw [diffOp_insert, ih huv', ih hsuv', Finset.prod_insert hsu, Finset.prod_insert hs]
    ring

private lemma one_sub_sum_le_prod_one_sub {α : Type*} (s : Finset α) {a : α → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hxs : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hx01 := ha x (Finset.mem_insert_self x s)
    have hs_prod : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hxs i hi).2
    have hstep := mul_le_mul_of_nonneg_left (ih hxs) (sub_nonneg.mpr hx01.2)
    have hprod_sum : 0 ≤ a x * ∑ i ∈ s, a i :=
      mul_nonneg hx01.1 (Finset.sum_nonneg fun i hi ↦ (hxs i hi).1)
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    linarith

private lemma hinc_and_sup_of_isContractivelyContained {D : Type*}
    {m₁ m₂ : D → D → ℝ} (hm₁ : Matrix.PosSemidef m₁) (hm₂ : Matrix.PosSemidef m₂)
    (hcc : IsContractivelyContained ℝ (KernelSpace m₁ hm₁) (KernelSpace m₂ hm₂)) :
    (∀ f : KernelSpace m₁ hm₁, ∃ g : KernelSpace m₂ hm₂, ⇑g = ⇑f) ∧
      sSup {r : ℝ | ∃ (f : KernelSpace m₁ hm₁) (g : KernelSpace m₂ hm₂),
        ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ 1 := by
  have hall := isContractivelyContained_iff_forall_exists_coe_eq_and_norm_le.mp hcc
  refine ⟨fun f ↦ let ⟨g, hg, _⟩ := hall f; ⟨g, hg⟩,
    csSup_le ⟨0, 0, 0, by simp, by ext; simp, by simp⟩ ?_⟩
  rintro _ ⟨f, g, hf, hfg, rfl⟩
  obtain ⟨g', hg', hg'_norm⟩ := hall f
  have heq : g = g' := RKHS.ext fun x ↦ congrFun (hfg.trans hg'.symm) x
  rw [heq]
  exact hg'_norm.trans hf

/-- Joint non-vacuity witness for upper and lower worst-case error transfer on $d = \infty$,
$D = [0, 1]$, and $\mathbb{R}$: for $k(x, y) = 1 + x y$, $l(x, y) = x y$,
$\gamma_u = \prod_{j \in u} 4^{-j}$, $C^\uparrow = C^\downarrow = 1$, and
$S f = f(\mathbf{1}) - f(\mathbf{0})$:
1. Both kernels are nonzero positive semidefinite;
2. $H(k) \subseteq H(1 + l)$ with unit-ball `sSup ≤ 1`, whereas $H(k) \not\subseteq H(l)$
   (showing the additive constant `1` in `1 + l` is genuinely necessary);
3. $H(l) \subseteq H(1 + k)$ with unit-ball `sSup ≤ 1`;
4. $\gamma \in \mathcal{M}_\infty \cap \mathcal{S}_{\infty, 1}$,
   $\mathfrak{Z}^{\gamma, k} = \mathfrak{Z}^{\gamma^\uparrow, l} = [0, 1]^{\mathbb{N}_+}$,
   $S \neq 0$ with $0 < \mathrm{err}(0, S, K)$, and both upper and lower error transfer bounds
   instantiate non-vacuously with $0 < \mathrm{err}(0, S^\downarrow, L^\downarrow) \le
   \mathrm{err}(0, S, K) \le \mathrm{err}(0, S^\uparrow, L^\uparrow)$. -/
theorem joint_application_witness :
    let k := appWitnessKernelUpper
    let l := appWitnessKernelLower
    let γ := appWitnessWeight
    ∃ (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l)
      (hγ_cm : IsCompletelyMonotone γ) (hγ_sum : IsSummableWeight 1 γ)
      (hinc_up : ∀ f : KernelSpace k hk,
        ∃ g : KernelSpace (fun x y ↦ 1 + l x y) (RKHS.posSemidef_const_one_add hl), ⇑g = ⇑f)
      (hC_up_sup : sSup {r : ℝ | ∃ (f : KernelSpace k hk)
        (g : KernelSpace (fun x y ↦ 1 + l x y) (RKHS.posSemidef_const_one_add hl)),
        ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ 1)
      (hinc_lo : ∀ f : KernelSpace l hl,
        ∃ g : KernelSpace (fun x y ↦ 1 + k x y) (RKHS.posSemidef_const_one_add hk), ⇑g = ⇑f)
      (hC_lo_sup : sSup {r : ℝ | ∃ (f : KernelSpace l hl)
        (g : KernelSpace (fun x y ↦ 1 + k x y) (RKHS.posSemidef_const_one_add hk)),
        ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ 1),
      k ≠ 0 ∧ l ≠ 0 ∧
      (¬ ∀ f : KernelSpace k hk, ∃ g : KernelSpace l hl, ⇑g = ⇑f) ∧
      maxDomain .inf γ k = Set.univ ∧
      maxDomain .inf (sumOp 1 γ) l = Set.univ ∧
      (∃ (S : SuperposSpace .inf γ k hk hγ_cm.isWeight →L[ℝ] ℝ)
        (S_up : SuperposSpace .inf (sumOp 1 γ) l hl (sumOp_isWeight hγ_cm.isWeight) →L[ℝ] ℝ),
        let i_up := upperEmbedCLM hk hl hinc_up hC_up_sup hγ_sum
        let i_lo := lowerConeEmbedCLM hk hl zero_lt_one hinc_lo hC_lo_sup hγ_cm.isWeight hγ_cm
          le_rfl
        S ≠ 0 ∧ S = S_up.comp i_up ∧
        0 < detWorstCaseError (0 : _) (S.comp i_lo) ∧
        detWorstCaseError (0 : _) (S.comp i_lo) ≤ detWorstCaseError (0 : _) S ∧
        0 < detWorstCaseError (0 : _) S ∧
        detWorstCaseError (0 : _) S ≤ detWorstCaseError (0 : _) S_up) := by
  intro k l γ
  have hl_psd : Matrix.PosSemidef l :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun x : unitInterval ↦ (x : ℝ)) fun x y ↦ by
      simp [l, RCLike.inner_apply, mul_comm]
  have hk_eq_one_add_l : k = fun x y : unitInterval ↦ 1 + l x y := by
    ext x y; simp [k, l]
  have hk_psd : Matrix.PosSemidef k := hk_eq_one_add_l ▸ RKHS.posSemidef_const_one_add hl_psd
  have hk_ne : k ≠ 0 := fun h0 ↦ by have h := congrFun (congrFun h0 0) 0; simp [k] at h
  have hl_ne : l ≠ 0 := fun h0 ↦ by have h := congrFun (congrFun h0 1) 1; simp [l] at h
  have hup_cc : IsContractivelyContained ℝ (KernelSpace k hk_psd)
      (KernelSpace (fun x y ↦ 1 + l x y) (RKHS.posSemidef_const_one_add hl_psd)) := by
    rw [isContractivelyContained_kernelSpace_iff hk_psd (RKHS.posSemidef_const_one_add hl_psd)]
    have hzero : (fun x y : unitInterval ↦ 1 + l x y) - k = 0 := by
      ext x y; simp [k, l]
    exact hzero ▸ Matrix.PosSemidef.zero
  obtain ⟨hinc_up, hC_up_sup⟩ := hinc_and_sup_of_isContractivelyContained
    hk_psd (RKHS.posSemidef_const_one_add hl_psd) hup_cc
  have hlo_cc : IsContractivelyContained ℝ (KernelSpace l hl_psd)
      (KernelSpace (fun x y ↦ 1 + k x y) (RKHS.posSemidef_const_one_add hk_psd)) := by
    rw [isContractivelyContained_kernelSpace_iff hl_psd (RKHS.posSemidef_const_one_add hk_psd)]
    have htwo : (fun x y : unitInterval ↦ 1 + k x y) - l = fun _ _ ↦ (2 : ℝ) := by
      ext x y; simp [k, l]; ring
    rw [htwo]
    exact TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : unitInterval ↦ Real.sqrt 2) fun _ _ ↦ by
      simp
  obtain ⟨hinc_lo, hC_lo_sup⟩ := hinc_and_sup_of_isContractivelyContained
    hl_psd (RKHS.posSemidef_const_one_add hk_psd) hlo_cc
  have hnot_sub : ¬ ∀ f : KernelSpace k hk_psd, ∃ g : KernelSpace l hl_psd, ⇑g = ⇑f := by
    intro hsub
    obtain ⟨g, hg⟩ := hsub (RKHS.kerFun (KernelSpace k hk_psd) 0 1)
    have hker_l_zero : RKHS.kerFun (KernelSpace l hl_psd) 0 1 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← inner_self_eq_norm_sq (𝕜 := ℝ),
        RKHS.kerFun_inner, RKHS.kerFun_apply, kernel_kernelSpace]
      simp [l]
    have hg0 : g 0 = 0 := by
      have h1 : ⟪RKHS.kerFun (KernelSpace l hl_psd) 0 1, g⟫_ℝ = 0 := by
        rw [hker_l_zero, inner_zero_left]
      simpa [RKHS.kerFun_inner, RCLike.inner_apply] using h1
    have hf0 : (RKHS.kerFun (KernelSpace k hk_psd) 0 1) 0 = 1 := by
      rw [RKHS.kerFun_apply, kernel_kernelSpace]; simp [k]
    have h01 := congrFun hg 0
    rw [hg0, hf0] at h01
    norm_num at h01
  let a : Coord .inf → ℝ := fun j ↦ (4 : ℝ)⁻¹ ^ (j.1 : ℕ)
  have ha01 : ∀ j : Coord .inf, 0 ≤ a j ∧ a j ≤ 1 := fun j ↦
    ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
  have hγ_cm : IsCompletelyMonotone γ := isCompletelyMonotone_of_diffOp_nonneg fun u v ↦ by
    by_cases huv : Disjoint u v
    · rw [show γ = fun w ↦ ∏ j ∈ w, a j from by ext w; simp [γ, a],
        diffOp_prod_of_disjoint_inf a huv]
      exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (ha01 j).1)
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (ha01 j).2)
    · rw [diffOp_eq_zero_of_not_disjoint _ huv]
  have ha_sum : Summable a :=
    (summable_quarter_pow_pnat.comp_injective
      (Subtype.val_injective : Function.Injective fun j : Coord .inf ↦ j.1)).congr fun j ↦ rfl
  have h2a_sum : Summable (fun j : Coord .inf ↦ 2 * a j) := ha_sum.mul_left 2
  have hprod_sum : Summable γ :=
    (summable_finsetProd_of_summable_nonneg (fun j ↦ (ha01 j).1) ha_sum).congr fun u ↦ by
      simp [γ, a]
  have h2prod_sum : Summable (fun v : Subset .inf ↦ 2 ^ v.card * γ v) :=
    (summable_finsetProd_of_summable_nonneg (fun j ↦ mul_nonneg zero_le_two (ha01 j).1)
      h2a_sum).congr fun u ↦ by simp [γ, a, Finset.prod_mul_distrib, Finset.prod_const]
  have hγ_sum : IsSummableWeight 1 γ :=
    isSummableWeight_one_iff_summable.mpr ⟨hγ_cm.isWeight, hprod_sum⟩
  have hsumOp_sum : Summable (sumOp 1 γ) := by
    have hnn_lhs : ∀ u : Subset .inf, 0 ≤ 1 ^ u.card * sumOp 1 γ u := fun u ↦ by
      simpa using sumOp_nonneg (C := 1) hγ_cm.isWeight u
    have hnn_rhs : ∀ v : Subset .inf, 0 ≤ (1 + 1 : ℝ) ^ v.card * 1 ^ (2 * v.card) * γ v :=
      fun v ↦ mul_nonneg (by positivity) (hγ_cm.nonneg v)
    have h_eq := tsum_pow_card_mul_sumOp_ennreal (q := 1) (C := 1) zero_le_one hγ_sum
    have h_ne_top : (∑' v : Subset .inf,
        ENNReal.ofReal ((1 + 1 : ℝ) ^ v.card * 1 ^ (2 * v.card) * γ v)) ≠ ⊤ := by
      have h_eq_sum : Summable (fun v : Subset .inf ↦
          (1 + 1 : ℝ) ^ v.card * 1 ^ (2 * v.card) * γ v) :=
        h2prod_sum.congr fun v ↦ by norm_num
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn_rhs h_eq_sum]
      exact ENNReal.ofReal_ne_top
    rw [← h_eq] at h_ne_top
    let g : Subset .inf → NNReal := fun u ↦ ⟨1 ^ u.card * sumOp 1 γ u, hnn_lhs u⟩
    have hcoef_l : (fun u : Subset .inf ↦ ENNReal.ofReal (1 ^ u.card * sumOp 1 γ u)) =
        fun u ↦ (g u : ℝ≥0∞) :=
      funext fun u ↦ ENNReal.ofReal_eq_coe_nnreal (hnn_lhs u)
    rw [hcoef_l, ENNReal.tsum_coe_ne_top_iff_summable_coe] at h_ne_top
    exact (show Summable fun u ↦ 1 ^ u.card * sumOp 1 γ u from h_ne_top).congr fun u ↦ by simp
  have hZ_k_univ : maxDomain .inf γ k = Set.univ := by
    ext x
    simp only [mem_maxDomain_iff, Set.mem_univ, iff_true]
    refine Summable.of_nonneg_of_le
      (fun u ↦
        mul_nonneg (hγ_cm.nonneg u) (coordProdKernel_diag_eq_ofReal_prod_re hk_psd u x).2.2)
      (fun u ↦ ?_) h2prod_sum
    rw [(coordProdKernel_diag_eq_ofReal_prod_re hk_psd u x).2.1, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hγ_cm.nonneg u)
    rw [← Finset.prod_const (2 : ℝ)]
    refine Finset.prod_le_prod₀ (fun j _ ↦ (posSemidef_diag_eq_ofReal_re hk_psd (x j)).2)
      fun j _ ↦ ?_
    simp only [RCLike.re_to_real, k, appWitnessKernelUpper_apply]
    have hx01 := (x j).2
    nlinarith [hx01.1, hx01.2]
  have hZ_up_univ : maxDomain .inf (sumOp 1 γ) l = Set.univ := by
    ext x
    simp only [mem_maxDomain_iff, Set.mem_univ, iff_true]
    refine Summable.of_nonneg_of_le
      (fun u ↦ mul_nonneg (sumOp_nonneg hγ_cm.isWeight u)
        (coordProdKernel_diag_eq_ofReal_prod_re hl_psd u x).2.2)
      (fun u ↦ ?_) hsumOp_sum
    rw [(coordProdKernel_diag_eq_ofReal_prod_re hl_psd u x).2.1]
    refine (mul_le_mul_of_nonneg_left ?_ (sumOp_nonneg hγ_cm.isWeight u)).trans_eq (mul_one _)
    refine Finset.prod_le_one₀ (fun j _ ↦ (posSemidef_diag_eq_ofReal_re hl_psd (x j)).2)
      fun j _ ↦ ?_
    simp only [RCLike.re_to_real, l, appWitnessKernelLower_apply]
    have hx01 := (x j).2
    nlinarith [hx01.1, hx01.2]
  refine ⟨hk_psd, hl_psd, hγ_cm, hγ_sum, hinc_up, hC_up_sup, hinc_lo, hC_lo_sup,
    hk_ne, hl_ne, hnot_sub, hZ_k_univ, hZ_up_univ, ?_⟩
  let i_up := upperEmbedCLM hk_psd hl_psd hinc_up hC_up_sup hγ_sum
  let i_lo := lowerConeEmbedCLM hk_psd hl_psd zero_lt_one hinc_lo hC_lo_sup
    hγ_cm.isWeight hγ_cm le_rfl
  let x₁ : maxDomain .inf γ k := ⟨fun _ ↦ 1, by rw [hZ_k_univ]; trivial⟩
  let x₀ : maxDomain .inf γ k := ⟨fun _ ↦ 0, by rw [hZ_k_univ]; trivial⟩
  let x₁_up : maxDomain .inf (sumOp 1 γ) l := ⟨fun _ ↦ 1, by rw [hZ_up_univ]; trivial⟩
  let x₀_up : maxDomain .inf (sumOp 1 γ) l := ⟨fun _ ↦ 0, by rw [hZ_up_univ]; trivial⟩
  let S : SuperposSpace .inf γ k hk_psd hγ_cm.isWeight →L[ℝ] ℝ :=
    RKHS.eval _ x₁ - RKHS.eval _ x₀
  let S_up : SuperposSpace .inf (sumOp 1 γ) l hl_psd (sumOp_isWeight hγ_cm.isWeight) →L[ℝ] ℝ :=
    RKHS.eval _ x₁_up - RKHS.eval _ x₀_up
  have hS_comp : S = S_up.comp i_up := by
    ext f
    simp [S, S_up, i_up, x₁, x₀, x₁_up, x₀_up, upperEmbedCLM_apply]
  have hS_pos_val : (4 : ℝ)⁻¹ ≤ S (RKHS.kerFun _ x₁ 1) := by
    have heval : S (RKHS.kerFun _ x₁ 1) =
        superposKernel .inf γ k x₁ x₁ - superposKernel .inf γ k x₀ x₁ := by
      simp [S, RKHS.kerFun_apply, kernel_kernelSpace]
    rw [heval, superposKernel_apply, superposKernel_apply,
      ← (summable_superposKernel hk_psd hγ_cm.isWeight x₁ x₁).1.tsum_sub
        (summable_superposKernel hk_psd hγ_cm.isWeight x₀ x₁).1]
    have hdiff_sum : Summable fun u : Subset .inf ↦
        γ u * coordProdKernel k u x₁.1 x₁.1 - γ u * coordProdKernel k u x₀.1 x₁.1 :=
      (summable_superposKernel hk_psd hγ_cm.isWeight x₁ x₁).1.sub
        (summable_superposKernel hk_psd hγ_cm.isWeight x₀ x₁).1
    have hterm_nn : ∀ u : Subset .inf,
        0 ≤ γ u * coordProdKernel k u x₁.1 x₁.1 - γ u * coordProdKernel k u x₀.1 x₁.1 :=
      fun u ↦ by
      have h1 : coordProdKernel k u x₁.1 x₁.1 = (2 : ℝ) ^ u.card := by
        simp [coordProdKernel_apply, k, x₁]; norm_num
      have h0 : coordProdKernel k u x₀.1 x₁.1 = 1 := by
        simp [coordProdKernel_apply, k, x₀, x₁]
      rw [h1, h0, ← mul_sub]
      exact mul_nonneg (hγ_cm.nonneg u) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    have hsingle := hdiff_sum.le_tsum {Coord.mkInf 1} fun u _ ↦ hterm_nn u
    have hval1 : γ {Coord.mkInf 1} * coordProdKernel k {Coord.mkInf 1} x₁.1 x₁.1 -
        γ {Coord.mkInf 1} * coordProdKernel k {Coord.mkInf 1} x₀.1 x₁.1 = (4 : ℝ)⁻¹ := by
      simp [γ, coordProdKernel_apply, k, x₁, x₀]; norm_num
    rwa [hval1] at hsingle
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg DFunLike.coe h0) (RKHS.kerFun _ x₁ 1)
    simp only [zero_apply] at h
    linarith
  have hS_err_pos : 0 < detWorstCaseError (0 : _) S := by
    rw [detWorstCaseError_eq_opNorm, sub_zero]
    exact norm_pos_iff.mpr hS_ne
  have hx₁_lo_mem : x₁.1 ∈ maxDomain .inf (invSumOp 1 γ) l :=
    lowerConeDomain_subset hk_psd hl_psd zero_lt_one hinc_lo hC_lo_sup
      hγ_cm.isWeight hγ_cm le_rfl x₁.2
  let x₁_lo : maxDomain .inf (invSumOp 1 γ) l := ⟨x₁.1, hx₁_lo_mem⟩
  have hinv1_ge : (1 : ℝ) / 6 ≤ invSumOp 1 γ {Coord.mkInf 1} := by
    let u₁ : Subset .inf := {Coord.mkInf 1}
    have ht : ∀ s : ℕ+, (1 : ℝ) / 6 ≤ diffOp (prefixSet .inf (Coord.mkInf s) \ u₁) γ u₁ := by
      intro s
      rw [show γ = fun w ↦ ∏ j ∈ w, a j from by ext w; simp [γ, a],
        diffOp_prod_of_disjoint_inf a disjoint_sdiff_self_right]
      have ha_u₁ : (∏ j ∈ u₁, a j) = 4⁻¹ := by simp [u₁, a]
      have hprod_ge : (2 : ℝ) / 3 ≤
          ∏ j ∈ prefixSet .inf (Coord.mkInf s) \ u₁, (1 - a j) := by
        have hsum_le : ∑ j ∈ prefixSet .inf (Coord.mkInf s) \ u₁, a j ≤ 1 / 3 := by
          rw [← Finset.sum_image (f := fun k : ℕ+ ↦ (4 : ℝ)⁻¹ ^ (k : ℕ))
            (g := fun j : Coord .inf ↦ j.1) fun _ _ _ _ h ↦ Subtype.ext h]
          exact (summable_quarter_pow_pnat.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq
            tsum_quarter_pow_pnat
        linarith [one_sub_sum_le_prod_one_sub (prefixSet .inf (Coord.mkInf s) \ u₁)
          fun j _ ↦ ha01 j]
      rw [ha_u₁]
      linarith
    rw [invSumOp_inf, one_pow, inv_one, one_mul]
    exact ge_of_tendsto' (tendsto_diffOp_sdiff_prefixSet hγ_cm u₁ u₁) ht
  have hSlo_ne : S.comp i_lo ≠ 0 := by
    intro h0
    have hval := congrFun (congrArg DFunLike.coe h0) (RKHS.kerFun _ x₁_lo 1)
    simp only [zero_apply, ContinuousLinearMap.comp_apply, i_lo] at hval
    have heval : S (i_lo (RKHS.kerFun _ x₁_lo 1)) =
        superposKernel .inf (invSumOp 1 γ) l x₁_lo x₁_lo -
          superposKernel .inf (invSumOp 1 γ) l ⟨x₀.1,
            lowerConeDomain_subset hk_psd hl_psd zero_lt_one hinc_lo hC_lo_sup
              hγ_cm.isWeight hγ_cm le_rfl x₀.2⟩ x₁_lo := by
      simp [S, i_lo, x₁_lo, lowerConeEmbedCLM_apply, RKHS.kerFun_apply, kernel_kernelSpace]
    have hsum_lo := (summable_superposKernel hl_psd (invSumOp_isWeight hγ_cm) x₁_lo x₁_lo).1
    have hsum_lo0 := (summable_superposKernel hl_psd (invSumOp_isWeight hγ_cm)
      ⟨x₀.1, lowerConeDomain_subset hk_psd hl_psd zero_lt_one hinc_lo hC_lo_sup
        hγ_cm.isWeight hγ_cm le_rfl x₀.2⟩ x₁_lo).1
    rw [heval, superposKernel_apply, superposKernel_apply, ← hsum_lo.tsum_sub hsum_lo0] at hval
    have hterm_nn : ∀ u : Subset .inf,
        0 ≤ invSumOp 1 γ u * coordProdKernel l u x₁_lo.1 x₁_lo.1 -
          invSumOp 1 γ u * coordProdKernel l u x₀.1 x₁_lo.1 := fun u ↦ by
      by_cases hu : u = ∅
      · subst hu; simp
      · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hu
        have h0u : coordProdKernel l u x₀.1 x₁_lo.1 = 0 := by
          rw [coordProdKernel_apply]
          exact Finset.prod_eq_zero hj (by simp [l, x₀])
        have h1u : coordProdKernel l u x₁_lo.1 x₁_lo.1 = 1 := by
          simp [coordProdKernel_apply, l, x₁_lo, x₁]
        rw [h0u, h1u, mul_one, mul_zero, sub_zero]
        exact invSumOp_nonneg hγ_cm u
    have hle := (hsum_lo.sub hsum_lo0).le_tsum {Coord.mkInf 1} fun u _ ↦ hterm_nn u
    have hval1 :
        invSumOp 1 γ {Coord.mkInf 1} * coordProdKernel l {Coord.mkInf 1} x₁_lo.1 x₁_lo.1 -
          invSumOp 1 γ {Coord.mkInf 1} * coordProdKernel l {Coord.mkInf 1} x₀.1 x₁_lo.1 =
            invSumOp 1 γ {Coord.mkInf 1} := by
      simp [coordProdKernel_apply, l, x₁_lo, x₁, x₀]
    have hle' : invSumOp 1 γ {Coord.mkInf 1} ≤
        ∑' u : Subset .inf, (invSumOp 1 γ u * coordProdKernel l u x₁_lo.1 x₁_lo.1 -
          invSumOp 1 γ u * coordProdKernel l u x₀.1 x₁_lo.1) := by
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hle
      rwa [hval1] at hle
    have hval' : (0 : ℝ) =
        ∑' u : Subset .inf, (invSumOp 1 γ u * coordProdKernel l u x₁_lo.1 x₁_lo.1 -
          invSumOp 1 γ u * coordProdKernel l u x₀.1 x₁_lo.1) := by
      simpa using hval.symm
    linarith
  have hSlo_err_pos : 0 < detWorstCaseError (0 : _) (S.comp i_lo) := by
    rw [detWorstCaseError_eq_opNorm, sub_zero]
    exact norm_pos_iff.mpr hSlo_ne
  refine ⟨S, S_up, hS_ne, hS_comp, hSlo_err_pos,
    cor_lowerErrorBound_det hk_psd hl_psd zero_lt_one hinc_lo hC_lo_sup
      hγ_cm.isWeight hγ_cm le_rfl S 0 rfl rfl,
    hS_err_pos,
    cor_upperErrorBound_det hk_psd hl_psd hinc_up hC_up_sup
      hγ_sum S_up 0 hS_comp rfl⟩

end Papers.arxiv_2604_27160
