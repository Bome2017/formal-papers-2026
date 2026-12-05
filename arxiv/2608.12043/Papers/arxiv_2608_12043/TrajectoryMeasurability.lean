module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_12043.TrajectorySpace

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic

/-!
# Strong Measurability and $L^2$-Integrability of S-Dual-OHM Iterates (`arXiv:2608.12043`)

Establishes joint strong measurability criteria for stochastic operator oracles and proves
inductively that S-Dual-OHM iterates $x_k(\omega)$, step evaluations
$\mathbb{F}_{\mathcal{B}_k}(x_k(\omega))$, and stochastic errors $e_k(\omega)$ are strongly
measurable and $L^2$-integrable for all $k < N$:

- Sufficient criteria for joint strong measurability of a stochastic oracle
  $(x, \xi) \mapsto \widehat{\mathbb{F}}(x; \xi)$: Carathéodory continuity on separable spaces
  (`Papers.arxiv_2608_12043.stronglyMeasurable_uncurry_of_continuous`), additive noise
  (`Papers.arxiv_2608_12043.stronglyMeasurable_uncurry_additiveNoise`), and countable/finite-sum
  sample spaces (`Papers.arxiv_2608_12043.stronglyMeasurable_uncurry_of_countable`).
- Continuity and $L^2$-composition preservation for $(1 / L)$-cocoercive operators
  (`Papers.arxiv_2608_12043.continuous_of_isCocoercive`,
  `Papers.arxiv_2608_12043.integrable_norm_comp_sq_of_isCocoercive`).
- Inductive proof of strong measurability and square-integrability of $x_k(\omega)$,
  $\mathbb{F}_{\mathcal{B}_k}(x_k(\omega))$, and $e_k(\omega)$ for all $k < N$
  (`Papers.arxiv_2608_12043.sDualOHM_stronglyMeasurable_and_L2`,
  `Papers.arxiv_2608_12043.sDualOHM_stronglyMeasurable`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHM_sq`,
  `Papers.arxiv_2608_12043.sDualOHMStepF_stronglyMeasurable`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHMStepF_sq`,
  `Papers.arxiv_2608_12043.sDualOHMError_stronglyMeasurable`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHMError_sq`).

## Main declarations

- `Papers.arxiv_2608_12043.stronglyMeasurable_uncurry_of_continuous`,
  `Papers.arxiv_2608_12043.stronglyMeasurable_uncurry_additiveNoise`,
  `Papers.arxiv_2608_12043.stronglyMeasurable_uncurry_of_countable`
- `Papers.arxiv_2608_12043.continuous_of_isCocoercive`,
  `Papers.arxiv_2608_12043.integrable_norm_comp_sq_of_isCocoercive`
- `Papers.arxiv_2608_12043.sDualOHM_stronglyMeasurable_and_L2`,
  `Papers.arxiv_2608_12043.sDualOHM_stronglyMeasurable`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHM_sq`,
  `Papers.arxiv_2608_12043.sDualOHMStepF_stronglyMeasurable`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHMStepF_sq`,
  `Papers.arxiv_2608_12043.sDualOHMError_stronglyMeasurable`,
  `Papers.arxiv_2608_12043.integrable_norm_sDualOHMError_sq`

## Source correspondence

- Sections 4.1, 4.2, and Appendix A (`arxiv.tex`, lines 393–417, 661, 834–844):
  rigorous measure-theoretic justification of measurability and $L^2$-integrability of the
  S-Dual-OHM trajectory.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators ENNReal NNReal

/-! ### Sufficient Criteria for Joint Strong Measurability of Stochastic Oracles -/

section JointMeasurabilityCriteria

/-- Carathéodory criterion on any separable real normed space (such as
`EuclideanSpace ℝ (Fin d)`): if $\widehat{F}(\cdot; \xi)$ is continuous for every $\xi$ and
$\widehat{F}(x; \cdot)$ is strongly measurable for every $x$, then `Function.uncurry Fhat` is
strongly measurable. -/
theorem stronglyMeasurable_uncurry_of_continuous {E Ξ : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ξ] {Fhat : E → Ξ → E}
    (hcont : ∀ ξ : Ξ, Continuous (fun x : E ↦ Fhat x ξ))
    (hmeas : ∀ x : E, StronglyMeasurable (Fhat x)) :
    StronglyMeasurable (Function.uncurry Fhat) :=
  stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont hmeas

/-- Additive noise criterion: if $F : E \to E$ is continuous (e.g., cocoercive) and
$\zeta : \Xi \to E$ is strongly measurable, then `(x, ξ) ↦ F x + ζ ξ` is jointly strongly
measurable on any separable real normed space with Borel structure. -/
theorem stronglyMeasurable_uncurry_additiveNoise {E Ξ : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] {F : E → E} {ζ : Ξ → E}
    (hF : Continuous F) (hζ : StronglyMeasurable ζ) :
    StronglyMeasurable (Function.uncurry fun x ξ ↦ F x + ζ ξ) :=
  (hF.stronglyMeasurable.comp_measurable measurable_fst).add (hζ.comp_measurable measurable_snd)

/-- Countable/finite-sum criterion: if $\Xi$ is countable with measurable singletons and each
sample operator $\widehat{F}(\cdot; \xi)$ is continuous, then `Function.uncurry Fhat` is jointly
strongly measurable. -/
theorem stronglyMeasurable_uncurry_of_countable {E Ξ : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] [Countable Ξ] [MeasurableSingletonClass Ξ] {Fhat : E → Ξ → E}
    (hcont : ∀ ξ : Ξ, Continuous (fun x : E ↦ Fhat x ξ)) :
    StronglyMeasurable (Function.uncurry Fhat) := by
  have hswap : StronglyMeasurable (Function.uncurry fun ξ x ↦ Fhat x ξ) :=
    MeasureTheory.stronglyMeasurable_uncurry_of_countable fun ξ ↦ (hcont ξ).stronglyMeasurable
  exact hswap.comp_measurable measurable_swap

/-- A $(1 / L)$-cocoercive operator ($L > 0$) is $L$-Lipschitz, hence continuous. -/
theorem continuous_of_isCocoercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {F : E → E} (hF : IsCocoercive (1 / L) F) :
    Continuous F :=
  (hF.lipschitzWith (one_div_pos.mpr hL)).continuous

end JointMeasurabilityCriteria

/-! ### Helper Lemmas for Composition and Coordinate Splitting -/

section Helpers

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a $(1 / L)$-cocoercive operator $F$ ($L > 0$), $F \circ X$ is $L^2$-integrable whenever
$X$ is $L^2$-integrable on a finite measure space. -/
theorem integrable_norm_comp_sq_of_isCocoercive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {L : ℝ} (hL : 0 < L) {F : E → E} (hF : IsCocoercive (1 / L) F)
    {X : Ω → E} (hX_m : AEStronglyMeasurable X μ) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖F (X ω)‖ ^ 2) μ := by
  have hLip : ∀ x : E, ‖F x - F 0‖ ≤ L * ‖x‖ := fun x ↦ by
    have h := hF.norm_sub_le (one_div_pos.mpr hL) x 0
    simpa only [one_div, inv_inv, sub_zero] using h
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖F (X ω)‖ ^ 2) μ :=
    ((continuous_of_isCocoercive hL hF).comp_aestronglyMeasurable hX_m).norm.pow 2
  have hdom : Integrable (fun ω ↦ 2 * L ^ 2 * ‖X ω‖ ^ 2 + 2 * ‖F 0‖ ^ 2) μ :=
    (hX_sq.const_mul (2 * L ^ 2)).add (integrable_const (2 * ‖F 0‖ ^ 2))
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖F (X ω)‖ ≤ ‖F (X ω) - F 0‖ + ‖F 0‖ := by
    have heq : F (X ω) = (F (X ω) - F 0) + F 0 := by abel
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  have h1 : ‖F (X ω)‖ ^ 2 ≤ 2 * ‖F (X ω) - F 0‖ ^ 2 + 2 * ‖F 0‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖F (X ω) - F 0‖ - ‖F 0‖)]
  have h2 : ‖F (X ω) - F 0‖ ^ 2 ≤ L ^ 2 * ‖X ω‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hLip (X ω)) 2
    linarith [mul_pow L ‖X ω‖ 2]
  nlinarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- Composition of a jointly strongly measurable stochastic oracle with a strongly measurable random
state $X$ and a measurable batch coordinate. -/
private lemma stronglyMeasurable_miniBatchOp_comp {Ω : Type*} [MeasurableSpace Ω] {B : ℕ}
    {Fhat : E → Ξ → E} (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    {X : Ω → E} (hX : StronglyMeasurable X)
    {bat : Ω → Fin B → Ξ} (hbat : Measurable bat) :
    StronglyMeasurable (fun ω ↦ miniBatchOp Fhat (X ω) (bat ω)) := by
  simp_rw [miniBatchOp_def]
  refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦ ?_).const_smul _
  have hpair : Measurable (fun ω ↦ (X ω, bat ω b)) :=
    hX.measurable.prodMk ((measurable_pi_apply b).comp hbat)
  exact hFhat.comp_measurable hpair

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise second-moment bound for `miniBatchOp Fhat x`:
$\int \|\mathbb{F}_{\mathcal{B}}(x)\|^2 d\mu_B \le 2 \frac{\sigma^2}{B} + 2 \|F(x)\|^2$. -/
private lemma integral_norm_miniBatchOp_sq_le [CompleteSpace E] {B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : E → E} {Fhat : E → Ξ → E} {σ : ℝ}
    (horacle : IsStochasticOracle F Fhat ν σ) (x : E) :
    ∫ batch, ‖miniBatchOp (B := B) Fhat x batch‖ ^ 2 ∂(miniBatchMeasure B ν) ≤
      2 * (σ ^ 2 / (B : ℝ)) + 2 * ‖F x‖ ^ 2 := by
  let μB := miniBatchMeasure B ν
  have herr_sq : Integrable (fun batch ↦ ‖miniBatchOp (B := B) Fhat x batch - F x‖ ^ 2) μB :=
    integrable_norm_sub_sq (aestronglyMeasurable_miniBatchOp horacle x) aestronglyMeasurable_const
      (integrable_norm_sq_miniBatchOp horacle x) (integrable_const _)
  have hdom : Integrable (fun batch ↦
      2 * ‖miniBatchOp (B := B) Fhat x batch - F x‖ ^ 2 + 2 * ‖F x‖ ^ 2) μB :=
    (herr_sq.const_mul 2).add (integrable_const (2 * ‖F x‖ ^ 2))
  have hpt : ∀ batch : Fin B → Ξ,
      ‖miniBatchOp (B := B) Fhat x batch‖ ^ 2 ≤
        2 * ‖miniBatchOp (B := B) Fhat x batch - F x‖ ^ 2 + 2 * ‖F x‖ ^ 2 := by
    intro batch
    have htri : ‖miniBatchOp (B := B) Fhat x batch‖ ≤
        ‖miniBatchOp (B := B) Fhat x batch - F x‖ + ‖F x‖ := by
      have heq : miniBatchOp (B := B) Fhat x batch =
          (miniBatchOp (B := B) Fhat x batch - F x) + F x := by abel
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖miniBatchOp (B := B) Fhat x batch - F x‖ - ‖F x‖)]
  have hmono : ∫ batch, ‖miniBatchOp (B := B) Fhat x batch‖ ^ 2 ∂μB ≤
      ∫ batch, (2 * ‖miniBatchOp (B := B) Fhat x batch - F x‖ ^ 2 + 2 * ‖F x‖ ^ 2) ∂μB :=
    integral_mono (integrable_norm_sq_miniBatchOp horacle x) hdom hpt
  rw [integral_add (herr_sq.const_mul 2) (integrable_const (2 * ‖F x‖ ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  have hvar := integral_norm_miniBatchOp_sub_sq_le hB horacle x
  linarith

/-- Key $L^2$-step lemma via Tonelli (`integrable_prod_iff'`): if a strongly measurable $L^2$ state
$X$ on `sDualOHMMeasure (n + 1) B ν` does not depend on coordinate `i : Fin (n + 1)`, then
`ω ↦ ‖miniBatchOp Fhat (X ω) (ω i)‖ ^ 2` is integrable on `sDualOHMMeasure (n + 1) B ν`. -/
private lemma integrable_norm_miniBatchOp_at_coord_sq [CompleteSpace E] {n B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (i : Fin (n + 1)) {X : (Fin (n + 1) → Fin B → Ξ) → E}
    (hX_m : StronglyMeasurable X)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) (sDualOHMMeasure (n + 1) B ν))
    (hX_indep : ∀ ω_rest b₁ b₂, X (i.insertNth b₁ ω_rest) = X (i.insertNth b₂ ω_rest)) :
    Integrable (fun ω ↦ ‖miniBatchOp Fhat (X ω) (ω i)‖ ^ 2) (sDualOHMMeasure (n + 1) B ν) := by
  let μB := miniBatchMeasure B ν
  let e : ((Fin B → Ξ) × (Fin n → Fin B → Ξ)) ≃ᵐ (Fin (n + 1) → Fin B → Ξ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin B → Ξ) i).symm
  have hmp : MeasurePreserving e (μB.prod (sDualOHMMeasure n B ν))
      (sDualOHMMeasure (n + 1) B ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μB) i).symm
  have hnonempty : Nonempty (Fin B → Ξ) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact IsProbabilityMeasure.ne_zero μB (Measure.eq_zero_of_isEmpty _)
  obtain ⟨b₀⟩ := hnonempty
  let X₀ : (Fin n → Fin B → Ξ) → E := fun ω_rest ↦ X (e (b₀, ω_rest))
  have hX₀_eq : ∀ p : (Fin B → Ξ) × (Fin n → Fin B → Ξ), X (e p) = X₀ p.2 := fun p ↦
    hX_indep p.2 p.1 b₀
  have hX₀_m : StronglyMeasurable X₀ :=
    hX_m.comp_measurable (e.measurable.comp (measurable_const.prodMk measurable_id))
  have hX₀_sq : Integrable (fun ω_rest ↦ ‖X₀ ω_rest‖ ^ 2) (sDualOHMMeasure n B ν) := by
    have hcomp : Integrable (fun p : (Fin B → Ξ) × (Fin n → Fin B → Ξ) ↦ ‖X (e p)‖ ^ 2)
        (μB.prod (sDualOHMMeasure n B ν)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hX_sq
    have heq : (fun p : (Fin B → Ξ) × (Fin n → Fin B → Ξ) ↦ ‖X (e p)‖ ^ 2) =
        fun p ↦ ‖X₀ p.2‖ ^ 2 := by
      ext p
      rw [hX₀_eq p]
    rw [heq] at hcomp
    have hproj := hcomp.prod_right_ae
    have : (ae μB).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μB)
    exact hproj.exists.choose_spec
  have hFX₀_sq : Integrable (fun ω_rest ↦ ‖F (X₀ ω_rest)‖ ^ 2) (sDualOHMMeasure n B ν) :=
    integrable_norm_comp_sq_of_isCocoercive hL hF hX₀_m.aestronglyMeasurable hX₀_sq
  let ψ : (Fin B → Ξ) × (Fin n → Fin B → Ξ) → ℝ :=
    fun p ↦ ‖miniBatchOp Fhat (X₀ p.2) p.1‖ ^ 2
  have hψ_m : StronglyMeasurable ψ :=
    (stronglyMeasurable_miniBatchOp_comp hFhat (hX₀_m.comp_measurable measurable_snd)
      measurable_fst).norm.pow 2
  have hψ_int_prod : Integrable ψ (μB.prod (sDualOHMMeasure n B ν)) := by
    rw [integrable_prod_iff' hψ_m.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun ω_rest ↦
      integrable_norm_sq_miniBatchOp horacle (X₀ ω_rest), ?_⟩
    have hmeas_int : AEStronglyMeasurable (fun ω_rest ↦ ∫ b, ‖ψ (b, ω_rest)‖ ∂μB)
        (sDualOHMMeasure n B ν) :=
      hψ_m.norm.integral_prod_left'.aestronglyMeasurable
    have hdom : Integrable (fun ω_rest ↦ 2 * (σ ^ 2 / (B : ℝ)) + 2 * ‖F (X₀ ω_rest)‖ ^ 2)
        (sDualOHMMeasure n B ν) :=
      (integrable_const _).add (hFX₀_sq.const_mul 2)
    refine hdom.mono' hmeas_int (Filter.Eventually.of_forall fun ω_rest ↦ ?_)
    have hnonneg : 0 ≤ ∫ b, ‖ψ (b, ω_rest)‖ ∂μB := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    have hsimp : ∀ b, ‖ψ (b, ω_rest)‖ = ‖miniBatchOp Fhat (X₀ ω_rest) b‖ ^ 2 := fun b ↦
      Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [hsimp]
    exact integral_norm_miniBatchOp_sq_le hB horacle (X₀ ω_rest)
  have hψ_eq : (fun p : (Fin B → Ξ) × (Fin n → Fin B → Ξ) ↦
      ‖miniBatchOp Fhat (X (e p)) ((e p) i)‖ ^ 2) = ψ := by
    ext p
    have hei : (e p) i = p.1 := by
      change (i.insertNth (α := fun _ : Fin (n + 1) ↦ Fin B → Ξ) p.1 p.2) i = p.1
      exact Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) i p.1 p.2
    rw [hX₀_eq p, hei]
  rw [← hψ_eq] at hψ_int_prod
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hψ_int_prod

end Helpers

/-! ### Strong Measurability and $L^2$-Integrability of S-Dual-OHM Iterates -/

section TrajectoryL2

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- Simultaneous induction proving strong measurability and $L^2$-integrability of S-Dual-OHM
iterates $x_k(\omega)$ and their stochastic operator evaluations for all $k < N$. -/
theorem sDualOHM_stronglyMeasurable_and_L2 {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) :
    ∀ k : ℕ, k < N →
      StronglyMeasurable (sDualOHM (N := N) (B := B) α F Fhat x₀ k) ∧
      Integrable (fun ω ↦ ‖sDualOHM (N := N) (B := B) α F Fhat x₀ k ω‖ ^ 2)
        (sDualOHMMeasure N B ν) ∧
      StronglyMeasurable
        (fun ω ↦ sDualOHMStepF (N := N) (B := B) F Fhat ω k (sDualOHM α F Fhat x₀ k ω)) ∧
      Integrable
        (fun ω ↦ ‖sDualOHMStepF (N := N) (B := B) F Fhat ω k (sDualOHM α F Fhat x₀ k ω)‖ ^ 2)
        (sDualOHMMeasure N B ν) := by
  intro k hkN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hX : StronglyMeasurable (sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k) ∧
        Integrable (fun ω ↦ ‖sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω‖ ^ 2)
          (sDualOHMMeasure (n + 1) B ν) := by
      cases k with
      | zero =>
        exact ⟨stronglyMeasurable_const,
          by simpa only [sDualOHM_zero] using (integrable_const (‖x₀‖ ^ 2))⟩
      | succ m =>
        have hstepT_m : ∀ t < m + 1,
            StronglyMeasurable (fun ω ↦ sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t
              (sDualOHM α F Fhat x₀ t ω)) := fun t ht ↦ by
          have ⟨hxm, _, hfm, _⟩ := ih t (by omega) (by omega)
          have heq : (fun ω ↦ sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t
              (sDualOHM α F Fhat x₀ t ω)) =
              fun ω ↦ sDualOHM α F Fhat x₀ t ω -
                α • sDualOHMStepF F Fhat ω t (sDualOHM α F Fhat x₀ t ω) := by
            ext ω
            exact sDualOHMStepT_eq α F Fhat ω t _
          rw [heq]
          exact hxm.sub (hfm.const_smul α)
        have hstepT_sq : ∀ t < m + 1,
            Integrable (fun ω ↦ ‖sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t
              (sDualOHM α F Fhat x₀ t ω)‖ ^ 2) (sDualOHMMeasure (n + 1) B ν) := fun t ht ↦ by
          have ⟨hxm, hxsq, hfm, hfsq⟩ := ih t (by omega) (by omega)
          have heq : (fun ω ↦ ‖sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t
              (sDualOHM α F Fhat x₀ t ω)‖ ^ 2) =
              fun ω ↦ ‖sDualOHM α F Fhat x₀ t ω -
                α • sDualOHMStepF F Fhat ω t (sDualOHM α F Fhat x₀ t ω)‖ ^ 2 := by
            ext ω
            rw [sDualOHMStepT_eq]
          rw [heq]
          refine integrable_norm_sub_sq hxm.aestronglyMeasurable
            (hfm.const_smul α).aestronglyMeasurable hxsq ?_
          have hsmul : (fun ω : Fin (n + 1) → Fin B → Ξ ↦
              ‖α • sDualOHMStepF F Fhat ω t (sDualOHM α F Fhat x₀ t ω)‖ ^ 2) =
              fun ω ↦ α ^ 2 * ‖sDualOHMStepF F Fhat ω t (sDualOHM α F Fhat x₀ t ω)‖ ^ 2 := by
            ext ω
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [hsmul]
          exact hfsq.const_mul (α ^ 2)
        have hconv_eq : sDualOHM (N := n + 1) (B := B) α F Fhat x₀ (m + 1) =
            fun ω ↦ (1 / ((n + 1 : ℕ) : ℝ)) • x₀ +
              ∑ t ∈ Finset.range (m + 1), dualOHMWeight (n + 1) (m + 1) t •
                sDualOHMStepT α F Fhat ω t (sDualOHM α F Fhat x₀ t ω) := by
          ext ω
          exact dualOHMSeq_eq_convex_comb (sDualOHMStepT α F Fhat ω) x₀ (by omega) hkN
        rw [hconv_eq]
        have hsum_m : StronglyMeasurable (fun ω ↦
            ∑ t ∈ Finset.range (m + 1), dualOHMWeight (n + 1) (m + 1) t •
              sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t (sDualOHM α F Fhat x₀ t ω)) :=
          Finset.stronglyMeasurable_fun_sum _ fun t ht ↦
            (hstepT_m t (Finset.mem_range.mp ht)).const_smul _
        have hsum_sq : Integrable (fun ω ↦
            ‖∑ t ∈ Finset.range (m + 1), dualOHMWeight (n + 1) (m + 1) t •
              sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t (sDualOHM α F Fhat x₀ t ω)‖ ^ 2)
            (sDualOHMMeasure (n + 1) B ν) :=
          integrable_norm_sum_smul_sq (Finset.range (m + 1)) (dualOHMWeight (n + 1) (m + 1))
            (fun t ω ↦ sDualOHMStepT α F Fhat ω t (sDualOHM α F Fhat x₀ t ω))
            (fun t ht ↦ (hstepT_m t (Finset.mem_range.mp ht)).aestronglyMeasurable)
            (fun t ht ↦ hstepT_sq t (Finset.mem_range.mp ht))
        exact ⟨stronglyMeasurable_const.add hsum_m,
          integrable_norm_add_sq aestronglyMeasurable_const hsum_m.aestronglyMeasurable
            (integrable_const _) hsum_sq⟩
    let kidx : Fin (n + 1) := ⟨k, hkN⟩
    have hstepF_eq : (fun ω : Fin (n + 1) → Fin B → Ξ ↦
        sDualOHMStepF F Fhat ω k (sDualOHM α F Fhat x₀ k ω)) =
        fun ω ↦ miniBatchOp Fhat (sDualOHM α F Fhat x₀ k ω) (ω kidx) := by
      ext ω
      exact sDualOHMStepF_of_lt F Fhat ω hkN _
    have hF_m : StronglyMeasurable
        (fun ω ↦ sDualOHMStepF (N := n + 1) (B := B) F Fhat ω k (sDualOHM α F Fhat x₀ k ω)) := by
      rw [hstepF_eq]
      exact stronglyMeasurable_miniBatchOp_comp hFhat hX.1 (measurable_pi_apply kidx)
    have hF_sq : Integrable
        (fun ω ↦
          ‖sDualOHMStepF (N := n + 1) (B := B) F Fhat ω k (sDualOHM α F Fhat x₀ k ω)‖ ^ 2)
        (sDualOHMMeasure (n + 1) B ν) := by
      have hsq_eq : (fun ω : Fin (n + 1) → Fin B → Ξ ↦
          ‖sDualOHMStepF F Fhat ω k (sDualOHM α F Fhat x₀ k ω)‖ ^ 2) =
          fun ω ↦ ‖miniBatchOp Fhat (sDualOHM α F Fhat x₀ k ω) (ω kidx)‖ ^ 2 := by
        ext ω
        rw [sDualOHMStepF_of_lt F Fhat ω hkN]
      rw [hsq_eq]
      exact integrable_norm_miniBatchOp_at_coord_sq hB hL horacle hF hFhat kidx hX.1 hX.2
        fun ω_rest b₁ b₂ ↦ sDualOHM_insertNth_indep α F Fhat x₀ kidx le_rfl ω_rest b₁ b₂
    exact ⟨hX.1, hX.2, hF_m, hF_sq⟩

/-- Strong measurability of S-Dual-OHM iterate $x_k(\omega)$ for $k < N$. -/
theorem sDualOHM_stronglyMeasurable {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) {k : ℕ} (hkN : k < N) :
    StronglyMeasurable (sDualOHM (N := N) (B := B) α F Fhat x₀ k) :=
  (sDualOHM_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ k hkN).1

/-- Square-integrability of S-Dual-OHM iterate $x_k(\omega)$ for $k < N$. -/
theorem integrable_norm_sDualOHM_sq {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) {k : ℕ} (hkN : k < N) :
    Integrable (fun ω ↦ ‖sDualOHM (N := N) (B := B) α F Fhat x₀ k ω‖ ^ 2)
      (sDualOHMMeasure N B ν) :=
  (sDualOHM_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ k hkN).2.1

/-- Strong measurability of $\mathbb{F}_{\mathcal{B}_k}(x_k(\omega))$ for $k < N$. -/
theorem sDualOHMStepF_stronglyMeasurable {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) {k : ℕ} (hkN : k < N) :
    StronglyMeasurable
      (fun ω ↦ sDualOHMStepF (N := N) (B := B) F Fhat ω k (sDualOHM α F Fhat x₀ k ω)) :=
  (sDualOHM_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ k hkN).2.2.1

/-- Square-integrability of $\mathbb{F}_{\mathcal{B}_k}(x_k(\omega))$ for $k < N$. -/
theorem integrable_norm_sDualOHMStepF_sq {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) {k : ℕ} (hkN : k < N) :
    Integrable
      (fun ω ↦
        ‖sDualOHMStepF (N := N) (B := B) F Fhat ω k (sDualOHM α F Fhat x₀ k ω)‖ ^ 2)
      (sDualOHMMeasure N B ν) :=
  (sDualOHM_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ k hkN).2.2.2

/-- Strong measurability of the oracle error $e_k(\omega)$ for $k < N$. -/
theorem sDualOHMError_stronglyMeasurable {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) {k : ℕ} (hkN : k < N) :
    StronglyMeasurable (sDualOHMError (N := N) (B := B) α F Fhat x₀ k) := by
  have ⟨hxm, _, hfm, _⟩ := sDualOHM_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ k hkN
  exact hfm.sub ((continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxm)

/-- Square-integrability of the oracle error $e_k(\omega)$ for $k < N$. -/
theorem integrable_norm_sDualOHMError_sq {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L σ : ℝ} (α : ℝ) (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) {k : ℕ} (hkN : k < N) :
    Integrable (fun ω ↦ ‖sDualOHMError (N := N) (B := B) α F Fhat x₀ k ω‖ ^ 2)
      (sDualOHMMeasure N B ν) := by
  have ⟨hxm, hxsq, hfm, hfsq⟩ :=
    sDualOHM_stronglyMeasurable_and_L2 hB α hL horacle hF hFhat x₀ k hkN
  exact integrable_norm_sub_sq hfm.aestronglyMeasurable
    ((continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxm).aestronglyMeasurable hfsq
    (integrable_norm_comp_sq_of_isCocoercive hL hF hxm.aestronglyMeasurable hxsq)

end TrajectoryL2

end Papers.arxiv_2608_12043
