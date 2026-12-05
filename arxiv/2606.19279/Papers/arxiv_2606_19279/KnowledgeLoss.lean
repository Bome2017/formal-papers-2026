module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Romero Schellhorn, Till Mossakowski,
   Björn Gehrke, "NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics
   for Neurosymbolic Learning", arXiv:2606.19279 (v1), https://arxiv.org/abs/2606.19279.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19279.TrainingBatch
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Mathlib.Algebra.BigOperators.Expect

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Knowledge Loss $\widehat{L}(\theta)$, Mini-Batch Unbiasedness, and Differentiability

This module formalizes the knowledge loss $\widehat{L}(\theta)$ of Section 5
(Training with Monads, lines 450–467), the inferential convex loss combination of Section 6
(Inference and Evaluation, lines 523–527), batched evaluation and unbiased mini-batch estimation
from Appendix A (Categorical Background, Proposition 2, Pointwise evaluation, lines 666–668), and
total Fréchet differentiability and $C^\infty$ / analytic smoothness (`ContDiff ℝ (⊤ : WithTop ℕ∞)`)
of log-space convolution and the MNIST knowledge loss from Daniel Romero Schellhorn, Till
Mossakowski, and Björn Gehrke, *NeSyCat Torch: A Differentiable Tensor Implementation of
Categorical Semantics for Neurosymbolic Learning* (`arXiv:2606.19279v1`).

## Main declarations

- **Knowledge loss $\widehat{L}(\theta)$ (Section 5, lines 450–456 and Appendix A, lines 666–667)**:
  - `Papers.arxiv_2606_19279.sampleNegLogTruth`,
    `Papers.arxiv_2606_19279.knowledgeLoss`,
    `Papers.arxiv_2606_19279.sampleNegLogTruth_nonneg`,
    `Papers.arxiv_2606_19279.knowledgeLoss_nonneg`,
    `Papers.arxiv_2606_19279.knowledgeLoss_eq_neg_log_prod`,
    `Papers.arxiv_2606_19279.knowledgeLoss_from_semBatched`,
    `Papers.arxiv_2606_19279.knowledgeLoss_from_semBatched_sum`.
- **Mini-batch loss and general unbiasedness (Appendix A, lines 667–668)**:
  - `Papers.arxiv_2606_19279.miniBatchLoss`,
    `Papers.arxiv_2606_19279.miniBatchLoss_eq_expect_sampleNegLogTruth`,
    `Papers.arxiv_2606_19279.miniBatchLoss_eq_sum_sampleNegLogTruth`,
    `Papers.arxiv_2606_19279.expect_singleSample_miniBatchLoss_eq_knowledgeLoss`,
    `Papers.arxiv_2606_19279.expect_cyclic_miniBatchLoss_eq_knowledgeLoss`,
    `Papers.arxiv_2606_19279.expect_withReplacement_miniBatchLoss_eq_knowledgeLoss`,
    `Papers.arxiv_2606_19279.pmf_uniform_withReplacement_miniBatchLoss_eq_knowledgeLoss`,
    `Papers.arxiv_2606_19279.expect_embedding_miniBatchLoss_eq_knowledgeLoss`,
    `Papers.arxiv_2606_19279.subsetLoss`,
    `Papers.arxiv_2606_19279.expect_powersetCard_subsetLoss_eq_knowledgeLoss`:
    batched mini-batch loss and exact unbiasedness proofs across single-sample ($B = 1$),
    bijective cyclic shifts, uniform with-replacement $B$-tuples (`Fin B → Fin N` and
    `PMF.uniformOfFinset`), ordered without-replacement embeddings (`Fin B ↪ Fin N`), and
    unordered $B$-element subsets (`Finset.powersetCard B Finset.univ`).
- **Combined inferential objective (Section 6, lines 523–527)**:
  - `Papers.arxiv_2606_19279.combinedTrainingLoss`,
    `Papers.arxiv_2606_19279.combinedTrainingLoss_distantSupervision`,
    `Papers.arxiv_2606_19279.combinedTrainingLoss_dataOnly`,
    `Papers.arxiv_2606_19279.combinedTrainingLoss_nonneg`.
- **Differentiability and smoothness of log-convolution and MNIST knowledge loss (Section 4,
  lines 439–445 and Section 6, lines 529–530)**:
  - `Papers.arxiv_2606_19279.logConvPairMap`,
    `Papers.arxiv_2606_19279.finSumFiber`,
    `Papers.arxiv_2606_19279.hasFDerivAt_logConv`,
    `Papers.arxiv_2606_19279.contDiff_logConv`,
    `Papers.arxiv_2606_19279.negLogSoftmax_logConv_eq`,
    `Papers.arxiv_2606_19279.contDiff_negLogSoftmax_logConv`,
    `Papers.arxiv_2606_19279.contDiff_mnistKnowledgeLoss`,
    `Papers.arxiv_2606_19279.differentiable_mnistKnowledgeLoss`,
    `Papers.arxiv_2606_19279.contDiff_mnistCombinedTrainingLoss`,
    `Papers.arxiv_2606_19279.mnistKnowledgeLoss_nondegenerate_witness`.

## Source correspondence

- `nesy2026-paper.tex`:
  - Section 4 (The Running Example: MNIST Addition, lines 439–445) and Section 6
    (Inference and Evaluation, lines 529–530): `hasFDerivAt_logConv`, `contDiff_logConv`,
    `negLogSoftmax_logConv_eq`, `contDiff_negLogSoftmax_logConv`, `contDiff_mnistKnowledgeLoss`,
    `differentiable_mnistKnowledgeLoss`, `contDiff_mnistCombinedTrainingLoss`.
  - Section 5 (Training with Monads, lines 450–467, Equation line 452):
    `sampleNegLogTruth`, `knowledgeLoss`, `knowledgeLoss_nonneg`, `knowledgeLoss_eq_neg_log_prod`.
  - Section 6 (Inference and Evaluation, lines 523–527):
    `combinedTrainingLoss`, `combinedTrainingLoss_distantSupervision`,
    `combinedTrainingLoss_dataOnly`, `combinedTrainingLoss_nonneg`.
  - Appendix A (Categorical Background, Proposition 2, Pointwise evaluation, lines 666–668):
    `knowledgeLoss_from_semBatched`, `miniBatchLoss`,
    `expect_singleSample_miniBatchLoss_eq_knowledgeLoss`,
    `expect_cyclic_miniBatchLoss_eq_knowledgeLoss`,
    `expect_withReplacement_miniBatchLoss_eq_knowledgeLoss`,
    `pmf_uniform_withReplacement_miniBatchLoss_eq_knowledgeLoss`,
    `expect_embedding_miniBatchLoss_eq_knowledgeLoss`,
    `expect_powersetCard_subsetLoss_eq_knowledgeLoss`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2606_19279

/-! ### 1. Knowledge Loss $\widehat{L}(\theta)$ (Section 5, lines 450–467) -/

section KnowledgeLossDef

variable {S : Type}

/-- Per-sample negative log-truth $-\log \varphi_\theta(s)$ assigned to sample $s \in S$ by a
probabilistic truth evaluation $\varphi_\theta : S \to \mathcal{D}(\mathbb{B})$ (Section 5,
lines 451–455). -/
@[expose] noncomputable def sampleNegLogTruth (φ : S → Dist Bool) (s : S) : ℝ :=
  -Real.log (φ s true)

@[simp, grind =]
lemma sampleNegLogTruth_def (φ : S → Dist Bool) (s : S) :
    sampleNegLogTruth φ s = -Real.log (φ s true) := rfl

/-- The knowledge loss $\widehat{L}(\theta) = \frac{1}{N} \sum_{i=1}^N -\log \varphi_\theta(s_i)$,
the uniform empirical average (`𝔼 i : Fin N`) of per-sample negative log-truths over an
$N$-element dataset $s : \underline{N} \to S$ (Section 5, Equation line 452). -/
@[expose] noncomputable def knowledgeLoss {N : ℕ} (φ : S → Dist Bool) (samples : Fin N → S) : ℝ :=
  𝔼 i : Fin N, sampleNegLogTruth φ (samples i)

lemma knowledgeLoss_def {N : ℕ} (φ : S → Dist Bool) (samples : Fin N → S) :
    knowledgeLoss φ samples =
      (∑ i : Fin N, -Real.log (φ (samples i) true)) / (N : ℝ) := by
  rw [knowledgeLoss, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rfl

/-- Every per-sample negative log-truth $-\log \varphi_\theta(s)(\mathbf{True})$ is nonnegative. -/
theorem sampleNegLogTruth_nonneg (φ : S → Dist Bool) (s : S) :
    0 ≤ sampleNegLogTruth φ s := by
  rw [sampleNegLogTruth_def, neg_nonneg]
  exact Real.log_nonpos ((φ s).nonneg true) ((φ s).le_one true)

/-- The knowledge loss $\widehat{L}(\theta)$ is always nonnegative. -/
theorem knowledgeLoss_nonneg {N : ℕ} (φ : S → Dist Bool) (samples : Fin N → S) :
    0 ≤ knowledgeLoss φ samples :=
  Finset.expect_nonneg fun i _ ↦ sampleNegLogTruth_nonneg φ (samples i)

/-- Equivalence between knowledge-loss minimization (empirical risk minimization) and maximum
likelihood on the logical evidence (Section 5, lines 455–456): when
$\varphi_\theta(s_i)(\mathbf{True}) > 0$ for all $i \in \underline{N}$,
$$\widehat{L}(\theta) =
  -\frac{1}{N} \log \left(\prod_{i=1}^N \varphi_\theta(s_i)(\mathbf{True})\right).$$ -/
theorem knowledgeLoss_eq_neg_log_prod {N : ℕ} (φ : S → Dist Bool) (samples : Fin N → S)
    (hpos : ∀ i : Fin N, 0 < φ (samples i) true) :
    knowledgeLoss φ samples =
      -Real.log (∏ i : Fin N, φ (samples i) true) / (N : ℝ) := by
  rw [knowledgeLoss_def, Finset.sum_neg_distrib,
    Real.log_prod (fun i _ ↦ ne_of_gt (hpos i))]

/-- Appendix A corollary of Proposition 2 (Pointwise evaluation, lines 666–667):
averaging the negative log-truths extracted via $\mathrm{ev}_i$ from one batched run
`semBatched I φ samples` over $B = \mathrm{Fin}\,N$ equals the knowledge loss
$\widehat{L}(\theta)$. -/
theorem knowledgeLoss_from_semBatched {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N : ℕ} (samples : Batch (Fin N) (I.Valuation Γ)) :
    (𝔼 i : Fin N, -Real.log ((BatchT.ev i (semBatched I φ samples) : Dist Bool) true)) =
      knowledgeLoss (sem I φ) (fun i ↦ Id.run (samples.run i)) := by
  rw [knowledgeLoss]
  refine Finset.expect_congr rfl fun i _ ↦ ?_
  rw [ev_semBatched, sampleNegLogTruth_def]

/-- Explicit sum-and-division form of `knowledgeLoss_from_semBatched`. -/
theorem knowledgeLoss_from_semBatched_sum {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N : ℕ} (samples : Batch (Fin N) (I.Valuation Γ)) :
    (∑ i : Fin N, -Real.log ((BatchT.ev i (semBatched I φ samples) : Dist Bool) true)) /
        (N : ℝ) =
      knowledgeLoss (sem I φ) (fun i ↦ Id.run (samples.run i)) := by
  have h := knowledgeLoss_from_semBatched I φ samples
  rwa [Fintype.expect_eq_sum_div_card, Fintype.card_fin] at h

end KnowledgeLossDef

/-! ### 2. Mini-Batch Loss and Unbiasedness (Section 5 & Appendix A, lines 666–668) -/

section MiniBatchUnbiasedness

/-- Mini-batch knowledge loss $\widehat{L}_{\mathrm{batch}}(\theta) = \frac{1}{B} \sum_{b \in
\underline{B}} -\log(\llbracket \varphi \rrbracket^{\mathcal{B}\mathcal{D}}(s \circ \pi)(b))$ on
a mini-batch $\pi : \underline{B} \to \underline{N}$ of $B$ sample indices evaluated together in
one batched run (Section 5, lines 474–475 and Appendix A, lines 667–668). -/
@[expose] noncomputable def miniBatchLoss {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N B : ℕ}
    (samples : Fin N → I.Valuation Γ) (π : Fin B → Fin N) : ℝ :=
  𝔼 b : Fin B,
    -Real.log
      ((BatchT.ev b (semBatched I φ (ReaderT.mk fun b' ↦ samples (π b'))) : Dist Bool) true)

/-- By Proposition 2 (`ev_semBatched`), the mini-batch loss computed from one batched run on
$s \circ \pi$ equals the expectation over $b \in \underline{B}$ of the per-sample negative
log-truths at $\pi(b)$. -/
@[simp]
theorem miniBatchLoss_eq_expect_sampleNegLogTruth {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N B : ℕ}
    (samples : Fin N → I.Valuation Γ) (π : Fin B → Fin N) :
    miniBatchLoss I φ samples π =
      𝔼 b : Fin B, sampleNegLogTruth (sem I φ) (samples (π b)) := by
  rw [miniBatchLoss]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [ev_semBatched]
  rfl

/-- Explicit sum-and-division form of `miniBatchLoss_eq_expect_sampleNegLogTruth`. -/
theorem miniBatchLoss_eq_sum_sampleNegLogTruth {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N B : ℕ}
    (samples : Fin N → I.Valuation Γ) (π : Fin B → Fin N) :
    miniBatchLoss I φ samples π =
      (∑ b : Fin B, sampleNegLogTruth (sem I φ) (samples (π b))) / (B : ℝ) := by
  rw [miniBatchLoss_eq_expect_sampleNegLogTruth, Fintype.expect_eq_sum_div_card, Fintype.card_fin]

/-- Single-sample mini-batch ($B = 1$) unbiasedness: averaging over $i \in \underline{N}$ yields
the exact full-sample knowledge loss $\widehat{L}(\theta)$. -/
theorem expect_singleSample_miniBatchLoss_eq_knowledgeLoss {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N : ℕ} (samples : Fin N → I.Valuation Γ) :
    (𝔼 i : Fin N, miniBatchLoss I φ samples (fun _ : Fin 1 ↦ i)) =
      knowledgeLoss (sem I φ) samples := by
  simp [knowledgeLoss]

/-- Unbiasedness over any bijective family of batch index shifts `shift : Fin N → Fin B → Fin N`
(e.g., cyclic epochs) for any nonempty mini-batch size $B \ge 1$ (`[NeZero B]`). -/
theorem expect_cyclic_miniBatchLoss_eq_knowledgeLoss {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N B : ℕ} [NeZero B]
    (samples : Fin N → I.Valuation Γ) (shift : Fin N → Fin B → Fin N)
    (hbij : ∀ b : Fin B, Function.Bijective (fun i : Fin N ↦ shift i b)) :
    (𝔼 i : Fin N, miniBatchLoss I φ samples (shift i)) =
      knowledgeLoss (sem I φ) samples := by
  simp_rw [miniBatchLoss_eq_expect_sampleNegLogTruth]
  rw [Finset.expect_comm]
  have hinner : ∀ b : Fin B,
      (𝔼 i : Fin N, sampleNegLogTruth (sem I φ) (samples (shift i b))) =
        knowledgeLoss (sem I φ) samples := fun b ↦ by
    simpa [knowledgeLoss] using
      (Fintype.expect_equiv (Equiv.ofBijective _ (hbij b))
        (fun i ↦ sampleNegLogTruth (sem I φ) (samples (shift i b)))
        (fun j ↦ sampleNegLogTruth (sem I φ) (samples j)) (fun _ ↦ rfl))
  simp_rw [hinner]
  exact Finset.expect_const Finset.univ_nonempty _

private lemma expect_pi_eval {N B : ℕ} [NeZero N] (f : Fin N → ℝ) (b : Fin B) :
    (𝔼 π : Fin B → Fin N, f (π b)) = 𝔼 i : Fin N, f i := by
  classical
  let i₀ : Fin N := ⟨0, Nat.pos_of_neZero N⟩
  let fiber : Fin N → Finset (Fin B → Fin N) :=
    fun i ↦ Finset.univ.filter fun π : Fin B → Fin N ↦ π b = i
  let swapAt (i : Fin N) (π : Fin B → Fin N) : Fin B → Fin N :=
    fun j ↦ if j = b then Equiv.swap i₀ i (π b) else π j
  have hcard : ∀ i : Fin N, (fiber i).card = (fiber i₀).card := fun i ↦ by
    refine Finset.card_bij (fun π _ ↦ swapAt i π) ?_ ?_ ?_
    · intro π hπ
      have hpb : π b = i := (Finset.mem_filter.mp hπ).2
      simp [fiber, swapAt, hpb]
    · intro π₁ hπ₁ π₂ hπ₂ heq
      funext j
      by_cases hj : j = b
      · subst hj
        have h1 : π₁ j = i := (Finset.mem_filter.mp hπ₁).2
        have h2 : π₂ j = i := (Finset.mem_filter.mp hπ₂).2
        exact h1.trans h2.symm
      · have hhj := congrFun heq j
        simpa [swapAt, hj] using hhj
    · intro π hπ
      have hpb : π b = i₀ := (Finset.mem_filter.mp hπ).2
      refine ⟨swapAt i π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [swapAt, hpb]
      · funext j
        by_cases hj : j = b
        · subst hj
          simp [swapAt, hpb]
        · simp [swapAt, hj]
  have htot : (Fintype.card (Fin B → Fin N) : ℝ) =
      (N : ℝ) * ((fiber i₀).card : ℝ) := by
    have hsum : (∑ i : Fin N, (fiber i).card) = Fintype.card (Fin B → Fin N) := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones]
      calc
        ∑ i : Fin N, (fiber i).card
          = ∑ i : Fin N, ∑ _π ∈ fiber i, (1 : ℕ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ _π : Fin B → Fin N, (1 : ℕ) :=
              Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin B → Fin N)))
                (t := (Finset.univ : Finset (Fin N)))
                (fun π _ ↦ Finset.mem_univ (π b)) (fun _ ↦ (1 : ℕ))
    have hconst : ∑ i : Fin N, (fiber i).card = N * (fiber i₀).card := by
      simp_rw [hcard]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hnat : Fintype.card (Fin B → Fin N) = N * (fiber i₀).card := hsum.symm.trans hconst
    exact_mod_cast hnat
  have hsum_eval : ∑ π : Fin B → Fin N, f (π b) =
      ((fiber i₀).card : ℝ) * ∑ i : Fin N, f i := by
    calc
      ∑ π : Fin B → Fin N, f (π b)
        = ∑ i : Fin N, ∑ π ∈ fiber i, f (π b) :=
            (Finset.sum_fiberwise_of_maps_to
              (fun (π : Fin B → Fin N) _ ↦ Finset.mem_univ (π b))
              (fun π ↦ f (π b))).symm
      _ = ∑ i : Fin N, ((fiber i).card : ℝ) * f i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]),
              Finset.sum_const, nsmul_eq_mul]
      _ = ((fiber i₀).card : ℝ) * ∑ i : Fin N, f i := by
            simp_rw [hcard]
            rw [Finset.mul_sum]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcard0 : (Fintype.card (Fin B → Fin N) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    hsum_eval, htot]
  have hf0 : (fiber i₀).card ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, mul_zero] at htot
    exact hcard0 htot
  have hf0' : ((fiber i₀).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf0
  field_simp [hN0, hf0']

/-- Appendix A unbiasedness of mini-batch estimation (`lines 667–668`, "a mini-batch gives an
unbiased estimate of $\widehat{L}$") for arbitrary mini-batch size $B \ge 1$ (`[NeZero B]`) and
dataset size $N \ge 1$ (`[NeZero N]`) under uniform with-replacement sampling
$\pi \in \underline{N}^{\underline{B}}$:
$$\mathbb{E}_{\pi : \mathrm{Fin}\,B \to \mathrm{Fin}\,N}\bigl[\widehat{L}_{\mathrm{batch}}
(\theta, \pi)\bigr] = \widehat{L}(\theta).$$ -/
theorem expect_withReplacement_miniBatchLoss_eq_knowledgeLoss {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N B : ℕ} [NeZero N] [NeZero B]
    (samples : Fin N → I.Valuation Γ) :
    (𝔼 π : Fin B → Fin N, miniBatchLoss I φ samples π) =
      knowledgeLoss (sem I φ) samples := by
  simp_rw [miniBatchLoss_eq_expect_sampleNegLogTruth]
  rw [Finset.expect_comm]
  have hinner : ∀ b : Fin B,
      (𝔼 π : Fin B → Fin N, sampleNegLogTruth (sem I φ) (samples (π b))) =
        knowledgeLoss (sem I φ) samples := fun b ↦
    expect_pi_eval (fun i ↦ sampleNegLogTruth (sem I φ) (samples i)) b
  simp_rw [hinner]
  exact Finset.expect_const Finset.univ_nonempty _

section
open PaperLib

/-- `PMF.uniformOfFinset` probabilistic expectation version of
`expect_withReplacement_miniBatchLoss_eq_knowledgeLoss`: integrating `miniBatchLoss` against the
uniform `PMF` over `Fin B → Fin N` equals `knowledgeLoss (sem I φ) samples`. -/
theorem pmf_uniform_withReplacement_miniBatchLoss_eq_knowledgeLoss {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N B : ℕ} [NeZero N] [NeZero B]
    (samples : Fin N → I.Valuation Γ) :
    (∑' π : Fin B → Fin N,
      ((PMF.uniformOfFinset (Finset.univ : Finset (Fin B → Fin N)) Finset.univ_nonempty)
        π).toReal * miniBatchLoss I φ samples π) =
      knowledgeLoss (sem I φ) samples := by
  rw [tsum_fintype]
  have hterm : ∀ π : Fin B → Fin N,
      ((PMF.uniformOfFinset (Finset.univ : Finset (Fin B → Fin N)) Finset.univ_nonempty)
        π).toReal * miniBatchLoss I φ samples π =
        miniBatchLoss I φ samples π / (Fintype.card (Fin B → Fin N) : ℝ) := fun π ↦ by
    rw [PaperLib.PMF.uniformOfFinset_def, _root_.PMF.ofFinset_apply,
      Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_univ π)),
      Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  simp_rw [hterm, ← Finset.sum_div, ← Fintype.expect_eq_sum_div_card]
  exact expect_withReplacement_miniBatchLoss_eq_knowledgeLoss I φ samples

end

private lemma expect_embedding_eval {N B : ℕ} [NeZero N] (hBN : B ≤ N)
    (f : Fin N → ℝ) (b : Fin B) :
    (𝔼 π : Fin B ↪ Fin N, f (π b)) = 𝔼 i : Fin N, f i := by
  classical
  let i₀ : Fin N := ⟨0, Nat.pos_of_neZero N⟩
  let fiber : Fin N → Finset (Fin B ↪ Fin N) :=
    fun i ↦ Finset.univ.filter fun π : Fin B ↪ Fin N ↦ π b = i
  let swapEmb (i : Fin N) (π : Fin B ↪ Fin N) : Fin B ↪ Fin N :=
    π.trans (Equiv.swap i₀ i).toEmbedding
  have hcard : ∀ i : Fin N, (fiber i).card = (fiber i₀).card := fun i ↦ by
    refine Finset.card_bij (fun π _ ↦ swapEmb i π) ?_ ?_ ?_
    · intro π hπ
      have hpb : π b = i := (Finset.mem_filter.mp hπ).2
      simp [fiber, swapEmb, hpb]
    · intro π₁ _ π₂ _ heq
      refine Function.Embedding.ext fun j ↦ ?_
      have hhj := congrFun (congrArg (fun e : Fin B ↪ Fin N ↦ (e : Fin B → Fin N)) heq) j
      exact (Equiv.swap i₀ i).injective (by simpa [swapEmb] using hhj)
    · intro π hπ
      have hpb : π b = i₀ := (Finset.mem_filter.mp hπ).2
      refine ⟨swapEmb i π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [swapEmb, hpb]
      · refine Function.Embedding.ext fun j ↦ ?_
        simp [swapEmb]
  have hne : Nonempty (Fin B ↪ Fin N) := ⟨Fin.castLEEmb hBN⟩
  have htot : (Fintype.card (Fin B ↪ Fin N) : ℝ) =
      (N : ℝ) * ((fiber i₀).card : ℝ) := by
    have hsum : (∑ i : Fin N, (fiber i).card) = Fintype.card (Fin B ↪ Fin N) := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones]
      calc
        ∑ i : Fin N, (fiber i).card
          = ∑ i : Fin N, ∑ _π ∈ fiber i, (1 : ℕ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ _π : Fin B ↪ Fin N, (1 : ℕ) :=
              Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin B ↪ Fin N)))
                (t := (Finset.univ : Finset (Fin N)))
                (fun π _ ↦ Finset.mem_univ (π b)) (fun _ ↦ (1 : ℕ))
    have hconst : ∑ i : Fin N, (fiber i).card = N * (fiber i₀).card := by
      simp_rw [hcard]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hnat : Fintype.card (Fin B ↪ Fin N) = N * (fiber i₀).card := hsum.symm.trans hconst
    exact_mod_cast hnat
  have hsum_eval : ∑ π : Fin B ↪ Fin N, f (π b) =
      ((fiber i₀).card : ℝ) * ∑ i : Fin N, f i := by
    calc
      ∑ π : Fin B ↪ Fin N, f (π b)
        = ∑ i : Fin N, ∑ π ∈ fiber i, f (π b) :=
            (Finset.sum_fiberwise_of_maps_to
              (fun (π : Fin B ↪ Fin N) _ ↦ Finset.mem_univ (π b))
              (fun π ↦ f (π b))).symm
      _ = ∑ i : Fin N, ((fiber i).card : ℝ) * f i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]),
              Finset.sum_const, nsmul_eq_mul]
      _ = ((fiber i₀).card : ℝ) * ∑ i : Fin N, f i := by
            simp_rw [hcard]
            rw [Finset.mul_sum]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcard0 : (Fintype.card (Fin B ↪ Fin N) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    hsum_eval, htot]
  have hf0 : (fiber i₀).card ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, mul_zero] at htot
    exact hcard0 htot
  have hf0' : ((fiber i₀).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf0
  field_simp [hN0, hf0']

/-- General uniform without-replacement mini-batch unbiasedness over ordered $B$-tuples
`π : Fin B ↪ Fin N` of distinct sample indices (`1 ≤ B ≤ N`):
$$\mathbb{E}_{\pi : \mathrm{Fin}\,B \hookrightarrow \mathrm{Fin}\,N}
\bigl[\widehat{L}_{\mathrm{batch}}(\theta, \pi)\bigr] = \widehat{L}(\theta).$$ -/
theorem expect_embedding_miniBatchLoss_eq_knowledgeLoss {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N B : ℕ} [NeZero B] (hBN : B ≤ N)
    (samples : Fin N → I.Valuation Γ) :
    (𝔼 π : Fin B ↪ Fin N, miniBatchLoss I φ samples π) =
      knowledgeLoss (sem I φ) samples := by
  have : NeZero N := ⟨by
    have hB : 0 < B := Nat.pos_of_neZero B
    omega⟩
  simp_rw [miniBatchLoss_eq_expect_sampleNegLogTruth]
  rw [Finset.expect_comm]
  have hinner : ∀ b : Fin B,
      (𝔼 π : Fin B ↪ Fin N, sampleNegLogTruth (sem I φ) (samples (π b))) =
        knowledgeLoss (sem I φ) samples := fun b ↦
    expect_embedding_eval hBN (fun i ↦ sampleNegLogTruth (sem I φ) (samples i)) b
  simp_rw [hinner]
  exact Finset.expect_const Finset.univ_nonempty _

/-- Mean negative log-truth over an unordered subset $S \subseteq \underline{N}$ of sample
indices (for without-replacement mini-batching over `Finset.powersetCard`). -/
@[expose] noncomputable def subsetLoss {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N : ℕ}
    (samples : Fin N → I.Valuation Γ) (S : Finset (Fin N)) : ℝ :=
  𝔼 i ∈ S, sampleNegLogTruth (sem I φ) (samples i)

/-- General uniform without-replacement mini-batch unbiasedness over unordered $B$-element
subsets `S ∈ (Finset.univ : Finset (Fin N)).powersetCard B` (`1 ≤ B ≤ N`):
$$\mathbb{E}_{S \in \binom{\underline{N}}{B}}\bigl[\widehat{L}_{\mathrm{subset}}
(\theta, S)\bigr] = \widehat{L}(\theta).$$ -/
theorem expect_powersetCard_subsetLoss_eq_knowledgeLoss {sig : DomainSignature}
    (I : DomainInterpretation sig Dist) {Γ : List (TarskiType sig.Dom)}
    (φ : MonadicFormula sig Γ) {N B : ℕ} [NeZero B] (hBN : B ≤ N)
    (samples : Fin N → I.Valuation Γ) :
    (𝔼 S ∈ (Finset.univ : Finset (Fin N)).powersetCard B, subsetLoss I φ samples S) =
      knowledgeLoss (sem I φ) samples := by
  classical
  have : NeZero N := ⟨by
    have hB : 0 < B := Nat.pos_of_neZero B
    omega⟩
  let P : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard B
  have hPne : P.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hBN)
  let i₀ : Fin N := ⟨0, Nat.pos_of_neZero N⟩
  let subFiber : Fin N → Finset (Finset (Fin N)) := fun i ↦ P.filter (i ∈ ·)
  have hcard_sub : ∀ i : Fin N, (subFiber i).card = (subFiber i₀).card := fun i ↦ by
    refine Finset.card_bij (fun S _ ↦ S.map (Equiv.swap i₀ i).toEmbedding) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSP, hiS⟩
      have hScard : S.card = B := (Finset.mem_powersetCard.mp hSP).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · simpa using hScard
      · refine Finset.mem_map.mpr ⟨i, hiS, ?_⟩
        simp
    · intro S₁ _ S₂ _ heq
      have hswap : ∀ S : Finset (Fin N),
          (S.map (Equiv.swap i₀ i).toEmbedding).map (Equiv.swap i₀ i).toEmbedding = S := fun S ↦ by
        rw [Finset.map_map]
        ext y
        simp
      have h12 := congrArg (fun T : Finset (Fin N) ↦ T.map (Equiv.swap i₀ i).toEmbedding) heq
      rw [hswap S₁, hswap S₂] at h12
      exact h12
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSP, hi₀S⟩
      have hScard : S.card = B := (Finset.mem_powersetCard.mp hSP).2
      refine ⟨S.map (Equiv.swap i₀ i).toEmbedding, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa using hScard⟩, ?_⟩, ?_⟩
      · refine Finset.mem_map.mpr ⟨i₀, hi₀S, by simp⟩
      · rw [Finset.map_map]
        ext y
        simp
  let f : Fin N → ℝ := fun i ↦ sampleNegLogTruth (sem I φ) (samples i)
  have hsum_count : ∑ i : Fin N, (subFiber i).card = P.card * B := by
    have hswap : (∑ i : Fin N, ∑ S ∈ P, (if i ∈ S then (1 : ℕ) else 0)) =
        ∑ S ∈ P, ∑ i : Fin N, (if i ∈ S then (1 : ℕ) else 0) := Finset.sum_comm
    have hlhs : (∑ i : Fin N, (subFiber i).card) =
        ∑ i : Fin N, ∑ S ∈ P, (if i ∈ S then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_filter]
    have hrhs : (∑ S ∈ P, ∑ i : Fin N, (if i ∈ S then (1 : ℕ) else 0)) = P.card * B := by
      calc
        (∑ S ∈ P, ∑ i : Fin N, (if i ∈ S then (1 : ℕ) else 0))
          = ∑ S ∈ P, S.card := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1
              ext i
              simp
        _ = ∑ _S ∈ P, B := Finset.sum_congr rfl fun S hS ↦ (Finset.mem_powersetCard.mp hS).2
        _ = P.card * B := by rw [Finset.sum_const, smul_eq_mul]
    exact hlhs.trans (hswap.trans hrhs)
  have hconst_count : ∑ i : Fin N, (subFiber i).card = N * (subFiber i₀).card := by
    simp_rw [hcard_sub]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrel : (P.card : ℝ) * (B : ℝ) = (N : ℝ) * ((subFiber i₀).card : ℝ) := by
    exact_mod_cast hsum_count.symm.trans hconst_count
  have hsum_loss : (∑ S ∈ P, subsetLoss I φ samples S) =
      (((subFiber i₀).card : ℝ) * ∑ i : Fin N, f i) / (B : ℝ) := by
    have hsub : ∀ S ∈ P, subsetLoss I φ samples S = (∑ i ∈ S, f i) / (B : ℝ) := by
      intro S hS
      rw [subsetLoss, Finset.expect_eq_sum_div_card, (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_div]
    congr 1
    calc
      ∑ S ∈ P, ∑ i ∈ S, f i
        = ∑ S ∈ P, ∑ i : Fin N, (if i ∈ S then f i else 0) := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext i; simp) (fun _ _ ↦ rfl)
      _ = ∑ i : Fin N, ∑ S ∈ P, (if i ∈ S then f i else 0) := Finset.sum_comm
      _ = ∑ i : Fin N, ((subFiber i).card : ℝ) * f i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ((subFiber i₀).card : ℝ) * ∑ i : Fin N, f i := by
            simp_rw [hcard_sub]
            rw [Finset.mul_sum]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hP0 : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPne.card_ne_zero
  rw [Finset.expect_eq_sum_div_card, knowledgeLoss, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin]
  change (∑ S ∈ P, subsetLoss I φ samples S) / (P.card : ℝ) = (∑ i : Fin N, f i) / (N : ℝ)
  rw [hsum_loss, div_div, mul_comm (B : ℝ) (P.card : ℝ), hrel]
  have hf0 : (subFiber i₀).card ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, mul_zero] at hrel
    exact mul_ne_zero hP0 hB0 hrel
  have hf0' : ((subFiber i₀).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf0
  field_simp [hN0, hf0']

end MiniBatchUnbiasedness

/-! ### 3. Combined Inferential Loss Objective (Section 6, lines 523–527) -/

section CombinedObjective

/-- Inferential convex combination of the knowledge loss $\widehat{L}(\theta)$ and data loss
$L_{\mathrm{data}}$ with weight $\alpha \in [0, 1]$ (Section 6, lines 523–525). -/
@[expose] def combinedTrainingLoss (α L_know L_data : ℝ) : ℝ :=
  α * L_know + (1 - α) * L_data

/-- Under pure distant supervision ($\alpha = 1$, as in MNIST addition where no digit labels are
used), the combined training objective reduces purely to the knowledge loss $\widehat{L}(\theta)$
(Section 6, lines 525–527). -/
@[simp]
theorem combinedTrainingLoss_distantSupervision (L_know L_data : ℝ) :
    combinedTrainingLoss 1 L_know L_data = L_know := by
  simp [combinedTrainingLoss]

/-- Under pure data supervision ($\alpha = 0$), the combined training objective reduces purely to
the data loss $L_{\mathrm{data}}$. -/
@[simp]
theorem combinedTrainingLoss_dataOnly (L_know L_data : ℝ) :
    combinedTrainingLoss 0 L_know L_data = L_data := by
  simp [combinedTrainingLoss]

/-- Nonnegativity of `combinedTrainingLoss α L_know L_data` whenever $\alpha \in [0, 1]$ and
both losses are nonnegative. -/
theorem combinedTrainingLoss_nonneg {α L_know L_data : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : 0 ≤ L_know) (hD : 0 ≤ L_data) :
    0 ≤ combinedTrainingLoss α L_know L_data := by
  rw [combinedTrainingLoss]
  exact add_nonneg (mul_nonneg hα0 hK) (mul_nonneg (sub_nonneg.mpr hα1) hD)

end CombinedObjective

/-! ### 4. Total Fréchet Differentiability and $C^\infty$ Smoothness of Log-Convolution and
MNIST Knowledge Loss (Section 4, lines 439–445 & Section 6, lines 529–530) -/

section Smoothness

/-- Continuous linear map projecting a pair of logit vectors
$(z_1, z_2) \in \mathbb{R}^n \times \mathbb{R}^m$ onto the pairwise logit sums
$p \mapsto z_1(p_1) + z_2(p_2)$ over `Fin n × Fin m`. -/
@[expose] noncomputable def logConvPairMap (n m : ℕ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin n × Fin m → ℝ) :=
  ContinuousLinearMap.pi fun p : Fin n × Fin m ↦
    (ContinuousLinearMap.proj p.1).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) +
      (ContinuousLinearMap.proj p.2).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))

@[simp, grind =]
lemma logConvPairMap_apply (n m : ℕ) (z : (Fin n → ℝ) × (Fin m → ℝ)) (p : Fin n × Fin m) :
    logConvPairMap n m z p = z.1 p.1 + z.2 p.2 := rfl

/-- Fiber $\{(i, k) \in \underline{n} \times \underline{m} \mid i + k = s\}$ over a sum
index $s \in \underline{n + m - 1}$. -/
@[expose] def finSumFiber {n m : ℕ} [NeZero n] [NeZero m] (s : Fin (n + m - 1)) :
    Finset (Fin n × Fin m) :=
  Finset.univ.filter fun p : Fin n × Fin m ↦ finSum p = s

private lemma finSumFiber_nonempty {n m : ℕ} [NeZero n] [NeZero m] (s : Fin (n + m - 1)) :
    (finSumFiber s).Nonempty :=
  fiber_finSum_nonempty s

private lemma logConv_eq_logSumExp_comp {n m : ℕ} [NeZero n] [NeZero m]
    (s : Fin (n + m - 1)) :
    (fun z : (Fin n → ℝ) × (Fin m → ℝ) ↦ logConv z.1 z.2 s) =
      (finSumFiber s).logSumExp ∘ logConvPairMap n m := by
  ext z
  exact logConv_def z.1 z.2 s

/-- Total Fréchet derivative of `fun z : (Fin n → ℝ) × (Fin m → ℝ) ↦ logConv z.1 z.2 s`
(Section 4, lines 439–445 and Section 6, lines 529–530): differentiating `logConv` distributes the
softmax posterior weights over the fiber $\{(i, k) \mid i + k = s\}$. -/
theorem hasFDerivAt_logConv {n m : ℕ} [NeZero n] [NeZero m] (s : Fin (n + m - 1))
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    HasFDerivAt (fun w : (Fin n → ℝ) × (Fin m → ℝ) ↦ logConv w.1 w.2 s)
      ((∑ p ∈ finSumFiber s,
          (finSumFiber s).softmax (logConvPairMap n m z) p •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) p).comp
        (logConvPairMap n m)) z := by
  rw [logConv_eq_logSumExp_comp s]
  exact (Finset.hasFDerivAt_logSumExp (finSumFiber_nonempty s) (logConvPairMap n m z)).comp z
    (logConvPairMap n m).hasFDerivAt

/-- `logConv` is smooth / real-analytic (`ContDiff ℝ k` for every $k \in \mathbb{N} \cup
\{\infty, \omega\}$, in particular `k = ⊤`) in the joint digit logit vectors `(z₁, z₂)`. -/
theorem contDiff_logConv {n m : ℕ} [NeZero n] [NeZero m] (s : Fin (n + m - 1))
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : (Fin n → ℝ) × (Fin m → ℝ) ↦ logConv z.1 z.2 s) := by
  rw [logConv_eq_logSumExp_comp s]
  exact (Finset.contDiff_logSumExp (finSumFiber_nonempty s)).comp (logConvPairMap n m).contDiff

/-- Log-sum-exp identity for single-pair MNIST negative log-truth decoded via softmax
(Section 4, lines 439–446 and Section 5, line 452):
$$-\log \mathrm{softmax}(z_1 *_{\log} z_2)(s) =
\mathrm{logsumexp}(z_1 *_{\log} z_2) - (z_1 *_{\log} z_2)(s).$$ -/
theorem negLogSoftmax_logConv_eq (z₁ z₂ : Fin 10 → ℝ) (s : Fin 19) :
    -Real.log (decSoftmax (Tens.ofFun (logConv z₁ z₂)) s) =
      (Finset.univ : Finset (Fin 19)).logSumExp (logConv z₁ z₂) - logConv z₁ z₂ s := by
  have hfun : (⇑(Tens.ofFun (logConv z₁ z₂)) : Fin 19 → ℝ) = logConv z₁ z₂ :=
    funext (Tens.ofFun_apply (logConv z₁ z₂))
  rw [decSoftmax_apply, hfun, Finset.log_softmax Finset.univ_nonempty]
  ring

/-- The single-pair negative log-truth `-Real.log (decSoftmax (Tens.ofFun (logConv z.1 z.2)) s)`
is smooth (`ContDiff ℝ k` for every $k : \mathrm{WithTop}\,\mathbb{N}\infty$, including $C^\infty$
and real-analytic $\omega$) in `z : (Fin 10 → ℝ) × (Fin 10 → ℝ)`. -/
theorem contDiff_negLogSoftmax_logConv (s : Fin 19) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦
      -Real.log (decSoftmax (Tens.ofFun (logConv z.1 z.2)) s)) := by
  simp_rw [negLogSoftmax_logConv_eq]
  have hvec : ContDiff ℝ k (fun z : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ logConv z.1 z.2) :=
    contDiff_pi.mpr fun s' ↦ contDiff_logConv (n := 10) (m := 10) s'
  exact ((Finset.contDiff_logSumExp (Finset.univ_nonempty (α := Fin 19))).comp hvec).sub
    (contDiff_logConv (n := 10) (m := 10) s)

/-- Smoothness (`ContDiff ℝ k`) of the full $N$-sample MNIST addition knowledge loss
$\theta \mapsto \widehat{L}(\theta)$ for any smooth neural digit-logit architecture
`logits : Θ → Image → Fin 10 → ℝ` over a normed parameter space `Θ` (Section 4, lines 439–446,
Section 5, lines 450–456, and Section 6, lines 529–530). -/
theorem contDiff_mnistKnowledgeLoss {Θ Image : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {N : ℕ} (logits : Θ → Image → Fin 10 → ℝ) {k : WithTop ℕ∞}
    (hlogits : ∀ img : Image, ContDiff ℝ k fun θ : Θ ↦ logits θ img)
    (samples : Fin N → Image × Image × Fin 19) :
    ContDiff ℝ k fun θ : Θ ↦
      knowledgeLoss
        (sem (mnistInterpretation Image (fun img ↦ decSoftmax (Tens.ofFun (logits θ img))))
          mnistAdditionFormula)
        (fun i ↦ .cons (samples i).1 (.cons (samples i).2.1 (.cons (samples i).2.2.1 .nil))) := by
  have hfn : (fun θ : Θ ↦
      knowledgeLoss
        (sem (mnistInterpretation Image (fun img ↦ decSoftmax (Tens.ofFun (logits θ img))))
          mnistAdditionFormula)
        (fun i ↦ .cons (samples i).1 (.cons (samples i).2.1 (.cons (samples i).2.2.1 .nil)))) =
      fun θ : Θ ↦
        (∑ i : Fin N,
          -Real.log (decSoftmax (Tens.ofFun
            (logConv (logits θ (samples i).1) (logits θ (samples i).2.1)))
            (samples i).2.2)) / (N : ℝ) := by
    ext θ
    rw [knowledgeLoss_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← decSoftmax_logConv_apply_eq_sem_dist (logits θ) (samples i).1 (samples i).2.1
      (samples i).2.2]
  rw [hfn]
  refine (ContDiff.sum fun i _ ↦ ?_).div_const (N : ℝ)
  exact (contDiff_negLogSoftmax_logConv (samples i).2.2).comp
    ((hlogits (samples i).1).prodMk (hlogits (samples i).2.1))

/-- Full Fréchet differentiability of the $N$-sample MNIST addition knowledge loss $\theta \mapsto
\widehat{L}(\theta)$ whenever `logits · img` is differentiable (`ContDiff ℝ 1`, or via
`contDiff_mnistKnowledgeLoss` with `k = 1`). -/
theorem differentiable_mnistKnowledgeLoss {Θ Image : Type} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {N : ℕ} (logits : Θ → Image → Fin 10 → ℝ)
    (hlogits : ∀ img : Image, ContDiff ℝ 1 fun θ : Θ ↦ logits θ img)
    (samples : Fin N → Image × Image × Fin 19) :
    Differentiable ℝ fun θ : Θ ↦
      knowledgeLoss
        (sem (mnistInterpretation Image (fun img ↦ decSoftmax (Tens.ofFun (logits θ img))))
          mnistAdditionFormula)
        (fun i ↦ .cons (samples i).1 (.cons (samples i).2.1 (.cons (samples i).2.2.1 .nil))) :=
  (contDiff_mnistKnowledgeLoss logits hlogits samples).differentiable one_ne_zero

/-- Smoothness (`ContDiff ℝ k`) of the combined training objective `combinedTrainingLoss α`
pairing the MNIST addition knowledge loss with any smooth data loss `L_data : Θ → ℝ`
(Section 6, lines 523–527). -/
theorem contDiff_mnistCombinedTrainingLoss {Θ Image : Type} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {N : ℕ} (α : ℝ) (logits : Θ → Image → Fin 10 → ℝ)
    (L_data : Θ → ℝ) {k : WithTop ℕ∞}
    (hlogits : ∀ img : Image, ContDiff ℝ k fun θ : Θ ↦ logits θ img)
    (hdata : ContDiff ℝ k L_data)
    (samples : Fin N → Image × Image × Fin 19) :
    ContDiff ℝ k fun θ : Θ ↦
      combinedTrainingLoss α
        (knowledgeLoss
          (sem (mnistInterpretation Image (fun img ↦ decSoftmax (Tens.ofFun (logits θ img))))
            mnistAdditionFormula)
          (fun i ↦ .cons (samples i).1 (.cons (samples i).2.1 (.cons (samples i).2.2.1 .nil))))
        (L_data θ) := by
  simp only [combinedTrainingLoss]
  exact (contDiff_const.mul (contDiff_mnistKnowledgeLoss logits hlogits samples)).add
    (contDiff_const.mul hdata)

end Smoothness

section NondegenerateWitness

/-- Unconditional non-degenerate joint-hypothesis witness (`N = 4`, `B = 2`, non-constant linear
logits over `Θ = ℝ`, `Image = Fin 2`) exercising `contDiff_mnistKnowledgeLoss`,
`differentiable_mnistKnowledgeLoss`, `knowledgeLoss_eq_neg_log_prod`, and all mini-batch
unbiasedness theorems simultaneously on valid MNIST addition data. -/
theorem mnistKnowledgeLoss_nondegenerate_witness :
    let logits : ℝ → Fin 2 → Fin 10 → ℝ :=
      fun θ img d ↦ θ * ((img.1 : ℝ) + (d.1 : ℝ))
    let dig (θ : ℝ) (img : Fin 2) : Dist (Fin 10) := decSoftmax (Tens.ofFun (logits θ img))
    let I (θ : ℝ) := mnistInterpretation (Fin 2) (dig θ)
    let samples : Fin 4 → Fin 2 × Fin 2 × Fin 19 :=
      ![(0, 0, 0), (0, 1, 5), (1, 0, 9), (1, 1, 18)]
    let vals (θ : ℝ) (i : Fin 4) : (I θ).Valuation mnistCtx :=
      .cons (samples i).1 (.cons (samples i).2.1 (.cons (samples i).2.2.1 .nil))
    let shift : Fin 4 → Fin 2 → Fin 4 :=
      fun i b ↦ i + ⟨b.1, by omega⟩
    (ContDiff ℝ (⊤ : WithTop ℕ∞) fun θ : ℝ ↦
        knowledgeLoss (sem (I θ) mnistAdditionFormula) (vals θ)) ∧
      (Differentiable ℝ fun θ : ℝ ↦
        knowledgeLoss (sem (I θ) mnistAdditionFormula) (vals θ)) ∧
      (∀ θ : ℝ,
        knowledgeLoss (sem (I θ) mnistAdditionFormula) (vals θ) =
          -Real.log (∏ i : Fin 4,
            sem (I θ) mnistAdditionFormula (vals θ i) true) / (4 : ℝ)) ∧
      (∀ θ : ℝ,
        (𝔼 i : Fin 4, miniBatchLoss (I θ) mnistAdditionFormula (vals θ) (shift i)) =
          knowledgeLoss (sem (I θ) mnistAdditionFormula) (vals θ)) ∧
      (∀ θ : ℝ,
        (𝔼 π : Fin 2 ↪ Fin 4, miniBatchLoss (I θ) mnistAdditionFormula (vals θ) π) =
          knowledgeLoss (sem (I θ) mnistAdditionFormula) (vals θ)) := by
  intro logits dig I samples vals shift
  have hlogits : ∀ {k : WithTop ℕ∞} (img : Fin 2),
      ContDiff ℝ k fun θ : ℝ ↦ logits θ img := by
    intro k img
    rw [contDiff_pi]
    intro d
    exact contDiff_id.mul contDiff_const
  refine ⟨contDiff_mnistKnowledgeLoss logits (hlogits (k := (⊤ : WithTop ℕ∞))) samples,
    differentiable_mnistKnowledgeLoss logits (hlogits (k := 1)) samples,
    fun θ ↦ knowledgeLoss_eq_neg_log_prod _ (vals θ) (fun i ↦ ?_),
    fun θ ↦ expect_cyclic_miniBatchLoss_eq_knowledgeLoss (I θ) mnistAdditionFormula (vals θ)
      shift (fun b ↦ (Equiv.addRight (⟨b.1, by omega⟩ : Fin 4)).bijective),
    fun θ ↦ expect_embedding_miniBatchLoss_eq_knowledgeLoss (I θ) mnistAdditionFormula
      (by decide : 2 ≤ 4) (vals θ)⟩
  rw [← decSoftmax_logConv_apply_eq_sem_dist (logits θ) (samples i).1 (samples i).2.1
    (samples i).2.2]
  have hfun : (⇑(Tens.ofFun (logConv (logits θ (samples i).1) (logits θ (samples i).2.1))) :
      Fin 19 → ℝ) = logConv (logits θ (samples i).1) (logits θ (samples i).2.1) :=
    funext (Tens.ofFun_apply _)
  rw [decSoftmax_apply, hfun, Finset.softmax_apply]
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun s' _ ↦ Real.exp_pos _) Finset.univ_nonempty)

end NondegenerateWitness

end Papers.arxiv_2606_19279
