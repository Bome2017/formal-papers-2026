module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2608_18522.ChannelModel
public import Papers.arxiv_2608_18522.Defs
public import Papers.arxiv_2608_18522.Identifiability

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Minimal Exact Latent Dimension and Variable-Rate Payload Bounds

Formalization of Theorem A.1 and Corollary A.1 in Appendix A ("When Is Path-Based Feedback
Minimal?") of `arXiv:2608.18522v1`, proved under standard Lean axioms:

1. **Theorem A.1 (Minimal Exact Latent Dimension)**: chain-rule Jacobian identity
   $J_d J_e J_{\phi_K} = J_{\phi_K}$ (`fderiv_decoder_comp_encoder_comp_realSynthesisMap`),
   latent-dimension lower bound $4K \le m$ (`theorem_A1_minimal_latent_dim`), exact
   $4K$-scalar attainment via `PathEntry.ofCoords` (`theorem_A1_attainment`,
   `theorem_A1_attainment_of_identifiable`), and strict monotonicity and smoothness of
   $\psi = \arcsin(u)$ on $(-1, 1)$ (`strictMonoOn_effectiveAngle`,
   `strictMonoOn_effectiveAngle_Ioo`, `hasDerivAt_effectiveAngle`, `pos_deriv_effectiveAngle`,
   `contDiffOn_effectiveAngle`).
2. **Corollary A.1 (Variable-Rate Advantage)**: fixed-width lower bound
   $4K_{\max} \le m_{\mathrm{fixed}}$ (`corollary_A1_fixed_width_bound`,
   `corollary_A1_fixed_width_bound_of_family`, `corollary_A1_fixed_width_bound_of_array`),
   pointwise strict payload savings for $K < K_{\max}$ (`corollary_A1_pointwise_strict`,
   `corollary_A1_pointwise_strict_lt_fixed`), boundary equality at $K = K_{\max}$
   (`corollary_A1_pointwise_eq_at_max`), empirical sample-average savings
   (`empirical_realPayloadSize_eq`, `corollary_A1_expected_payload_empirical`), and
   probability-space expected payload savings $\mathbb{E}[P_{\mathrm{path}}] = 4\mathbb{E}[K] <
   4K_{\max}$ whenever $\Pr[K < K_{\max}] > 0$ (`expected_realPayloadSize_eq`,
   `corollary_A1_expected_payload_prob`).

## Main declarations

- `fderiv_decoder_comp_encoder_comp_realSynthesisMap`: chain-rule Jacobian identity
  $J_d \circ J_e \circ J_{\phi_K} = J_{\phi_K}$ for locally exact differentiable codecs.
- `theorem_A1_minimal_latent_dim`, `theorem_A1_attainment`,
  `theorem_A1_attainment_of_identifiable`: minimal exact latent dimension $4K \le m$ and
  exact $4K$-scalar attainment by physical path tuples.
- `strictMonoOn_effectiveAngle`, `strictMonoOn_effectiveAngle_Ioo`, `hasDerivAt_effectiveAngle`,
  `pos_deriv_effectiveAngle`, `contDiffOn_effectiveAngle`: regularity and strict monotonicity of
  $\psi = \arcsin(u)$.
- `corollary_A1_fixed_width_bound`, `corollary_A1_fixed_width_bound_of_family`,
  `corollary_A1_fixed_width_bound_of_array`, `corollary_A1_pointwise_strict`,
  `corollary_A1_pointwise_strict_lt_fixed`, `corollary_A1_pointwise_eq_at_max`,
  `empirical_realPayloadSize_eq`, `corollary_A1_expected_payload_empirical`,
  `expected_realPayloadSize_eq`, `corollary_A1_expected_payload_prob`: fixed-width lower bounds
  and pointwise, empirical, and probabilistic variable-rate payload bounds.

## Source correspondence

Formalizes `Sections/Appendix_A.tex` (lines 74–171):

- Theorem A.1 (`\label{eq:app_exact_ae}`, lines 76–121):
  `fderiv_decoder_comp_encoder_comp_realSynthesisMap`, `theorem_A1_minimal_latent_dim`,
  `theorem_A1_attainment`, `theorem_A1_attainment_of_identifiable`,
  `strictMonoOn_effectiveAngle`, `strictMonoOn_effectiveAngle_Ioo`,
  `hasDerivAt_effectiveAngle`, `pos_deriv_effectiveAngle`, `contDiffOn_effectiveAngle`.
- Corollary A.1 (`\label{eq:app_fixed_width_bound}`,
  lines 125–160):
  `corollary_A1_fixed_width_bound`, `corollary_A1_fixed_width_bound_of_family`,
  `corollary_A1_fixed_width_bound_of_array`, `corollary_A1_pointwise_strict`,
  `corollary_A1_pointwise_strict_lt_fixed`, `corollary_A1_pointwise_eq_at_max`,
  `empirical_realPayloadSize_eq`, `corollary_A1_expected_payload_empirical`,
  `expected_realPayloadSize_eq`, `corollary_A1_expected_payload_prob`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_18522

/-! ### 1. Theorem A.1: Minimal Exact Latent Dimension and Attainment -/

/-- Chain-rule Jacobian identity `J_d ∘ J_e ∘ J_{φ_K} = J_{φ_K}` for any differentiable encoder
`e` and decoder `d` that exactly reconstruct `φ_K` on a neighborhood of `ϑ`. -/
theorem fderiv_decoder_comp_encoder_comp_realSynthesisMap
    {N_r N_t K m : ℕ} {ϑ : EuclideanSpace ℝ (Fin (4 * K))}
    {e : EuclideanSpace ℝ (Fin (2 * N_r * N_t)) → EuclideanSpace ℝ (Fin m)}
    {d : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (2 * N_r * N_t))}
    {U : Set (EuclideanSpace ℝ (Fin (4 * K)))} (hU : U ∈ nhds ϑ)
    (he : DifferentiableAt ℝ e (realSynthesisMap N_r N_t K ϑ))
    (hd : DifferentiableAt ℝ d (e (realSynthesisMap N_r N_t K ϑ)))
    (hrec : ∀ ϑ' ∈ U, d (e (realSynthesisMap N_r N_t K ϑ')) = realSynthesisMap N_r N_t K ϑ') :
    (fderiv ℝ d (e (realSynthesisMap N_r N_t K ϑ))).comp
        ((fderiv ℝ e (realSynthesisMap N_r N_t K ϑ)).comp
          (fderiv ℝ (realSynthesisMap N_r N_t K) ϑ)) =
      fderiv ℝ (realSynthesisMap N_r N_t K) ϑ := by
  have hfderiv_eq : fderiv ℝ (fun ϑ' ↦ d (e (realSynthesisMap N_r N_t K ϑ'))) ϑ =
      fderiv ℝ (realSynthesisMap N_r N_t K) ϑ :=
    (Filter.eventuallyEq_of_mem hU hrec).fderiv_eq
  have hφ := differentiableAt_realSynthesisMap N_r N_t K ϑ
  have hcomp1 : fderiv ℝ (fun ϑ' ↦ d (e (realSynthesisMap N_r N_t K ϑ'))) ϑ =
      (fderiv ℝ d (e (realSynthesisMap N_r N_t K ϑ))).comp
        (fderiv ℝ (fun ϑ' ↦ e (realSynthesisMap N_r N_t K ϑ')) ϑ) :=
    fderiv_comp ϑ hd (he.comp ϑ hφ)
  have hcomp2 : fderiv ℝ (fun ϑ' ↦ e (realSynthesisMap N_r N_t K ϑ')) ϑ =
      (fderiv ℝ e (realSynthesisMap N_r N_t K ϑ)).comp
        (fderiv ℝ (realSynthesisMap N_r N_t K) ϑ) :=
    fderiv_comp ϑ he hφ
  rw [hcomp1, hcomp2] at hfderiv_eq
  exact hfderiv_eq

/-- Minimal exact latent dimension: if `ϑ` is locally identifiable (`IsLocallyIdentifiable`) and
`(e, d)` is a differentiable encoder-decoder pair with `m`-dimensional real latent space that
reconstructs `φ_K` on a neighborhood `U ∈ nhds ϑ`, then `4 * K ≤ m`. -/
theorem theorem_A1_minimal_latent_dim
    {N_r N_t K m : ℕ} {ϑ : EuclideanSpace ℝ (Fin (4 * K))}
    (hId : IsLocallyIdentifiable N_r N_t K ϑ)
    {e : EuclideanSpace ℝ (Fin (2 * N_r * N_t)) → EuclideanSpace ℝ (Fin m)}
    {d : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (2 * N_r * N_t))}
    {U : Set (EuclideanSpace ℝ (Fin (4 * K)))} (hU : U ∈ nhds ϑ)
    (he : DifferentiableAt ℝ e (realSynthesisMap N_r N_t K ϑ))
    (hd : DifferentiableAt ℝ d (e (realSynthesisMap N_r N_t K ϑ)))
    (hrec : ∀ ϑ' ∈ U, d (e (realSynthesisMap N_r N_t K ϑ')) = realSynthesisMap N_r N_t K ϑ') :
    4 * K ≤ m := by
  let Jφ := (fderiv ℝ (realSynthesisMap N_r N_t K) ϑ).toLinearMap
  let Je := (fderiv ℝ e (realSynthesisMap N_r N_t K ϑ)).toLinearMap
  let Jd := (fderiv ℝ d (e (realSynthesisMap N_r N_t K ϑ))).toLinearMap
  have hlin : Jd.comp (Je.comp Jφ) = Jφ := by
    simpa [Jφ, Je, Jd, ContinuousLinearMap.coe_comp] using congrArg
      ContinuousLinearMap.toLinearMap
      (fderiv_decoder_comp_encoder_comp_realSynthesisMap hU he hd hrec)
  calc 4 * K = Module.finrank ℝ (LinearMap.range Jφ) := hId.finrank_fderiv_eq.symm
    _ = Module.finrank ℝ (LinearMap.range (Jd.comp (Je.comp Jφ))) := by rw [hlin]
    _ ≤ Module.finrank ℝ (LinearMap.range Jd) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range (Je.comp Jφ) Jd)
    _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.finrank_range_le Jd
    _ = m := finrank_euclideanSpace_fin

/-- Exact `4K`-coordinate attainment: whenever all direction coordinates lie in `[-1, 1]`, the
`K`-tuple of `PathEntry` values has `realPayloadSize K = 4 * K` and reconstructs
`pathSynthesisMap N_r N_t K ϑ` identically. -/
theorem theorem_A1_attainment (N_r N_t K : ℕ) (ϑ : EuclideanSpace ℝ (Fin (4 * K)))
    (hr : ∀ k, pathParamRx K ϑ k ∈ Set.Icc (-1 : ℝ) 1)
    (ht : ∀ k, pathParamTx K ϑ k ∈ Set.Icc (-1 : ℝ) 1) :
    let paths : Fin K → PathEntry :=
      fun k ↦ PathEntry.ofCoords (pathParamGain K ϑ k) (pathParamRx K ϑ k) (pathParamTx K ϑ k)
    realPayloadSize K = 4 * K ∧
      reconstructChannel N_r N_t K paths = pathSynthesisMap N_r N_t K ϑ := by
  refine ⟨realPayloadSize_apply K, ?_⟩
  rw [pathSynthesisMap_def]
  exact reconstructChannel_ofCoords N_r N_t K
    (pathParamGain K ϑ) (pathParamRx K ϑ) (pathParamTx K ϑ) hr ht

/-- Exact `4K`-coordinate attainment specialized to any locally identifiable channel parameter
vector `ϑ`, recovering both the complex channel matrix and its real vectorization. -/
theorem theorem_A1_attainment_of_identifiable {N_r N_t K : ℕ}
    {ϑ : EuclideanSpace ℝ (Fin (4 * K))} (hId : IsLocallyIdentifiable N_r N_t K ϑ) :
    let paths : Fin K → PathEntry :=
      fun k ↦ PathEntry.ofCoords (pathParamGain K ϑ k) (pathParamRx K ϑ k) (pathParamTx K ϑ k)
    realPayloadSize K = 4 * K ∧
      reconstructChannel N_r N_t K paths = pathSynthesisMap N_r N_t K ϑ ∧
      realVecMatrix N_r N_t (reconstructChannel N_r N_t K paths) =
        realSynthesisMap N_r N_t K ϑ := by
  obtain ⟨hsize, hrec⟩ := theorem_A1_attainment N_r N_t K ϑ
    (fun k ↦ Set.Ioo_subset_Icc_self (hId.rx_mem_Ioo k))
    (fun k ↦ Set.Ioo_subset_Icc_self (hId.tx_mem_Ioo k))
  exact ⟨hsize, hrec, by rw [hrec, realSynthesisMap_def]⟩

/-- Strict monotonicity of the effective spatial angle `ψ = arcsin(u)` on `[-1, 1]`. -/
theorem strictMonoOn_effectiveAngle :
    StrictMonoOn effectiveAngle (Set.Icc (-1 : ℝ) 1) := fun x hx y hy hxy ↦ by
  rw [effectiveAngle_apply, effectiveAngle_apply]; exact Real.strictMonoOn_arcsin hx hy hxy

/-- Strict monotonicity of the effective spatial angle `ψ = arcsin(u)` on the interior
`(-1, 1)`. -/
theorem strictMonoOn_effectiveAngle_Ioo :
    StrictMonoOn effectiveAngle (Set.Ioo (-1 : ℝ) 1) :=
  strictMonoOn_effectiveAngle.mono Set.Ioo_subset_Icc_self

/-- Positive derivative `dψ/du = (√(1 - u^2))⁻¹` of the effective spatial angle `ψ = arcsin(u)`
at every interior point `u ∈ (-1, 1)`. -/
theorem hasDerivAt_effectiveAngle {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt effectiveAngle (Real.sqrt (1 - u ^ 2))⁻¹ u := by
  have hcongr : effectiveAngle = Real.arcsin := by ext x; exact effectiveAngle_apply x
  rw [hcongr, ← one_div]; exact Real.hasDerivAt_arcsin (ne_of_gt hu.1) (ne_of_lt hu.2)

/-- Strict positivity of the coordinate-change derivative `dψ/du = (√(1 - u^2))⁻¹` on
`(-1, 1)`. -/
theorem pos_deriv_effectiveAngle {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < deriv effectiveAngle u := by
  rw [(hasDerivAt_effectiveAngle hu).deriv, inv_pos, Real.sqrt_pos]; nlinarith [hu.1, hu.2]

/-- Smoothness (`C^∞`) of `effectiveAngle` on the interior `(-1, 1)` of the unaliased field of
view. -/
theorem contDiffOn_effectiveAngle :
    ContDiffOn ℝ (⊤ : ℕ∞) effectiveAngle (Set.Ioo (-1 : ℝ) 1) := by
  have hcongr : effectiveAngle = Real.arcsin := by ext x; exact effectiveAngle_apply x
  rw [hcongr]
  exact Real.contDiffOn_arcsin.mono fun u hu hmem ↦ by
    rcases hmem with rfl | rfl <;> linarith [hu.1, hu.2]

/-! ### 2. Corollary A.1: Variable Path Count Versus Fixed-Width Autoencoder -/

/-- Fixed-width latent dimension lower bound: if a differentiable fixed-width autoencoder `(e, d)`
of latent dimension `m_fixed` locally reconstructs around a locally identifiable `K_max`-path
parameter vector `ϑ_max`, then `4 * K_max ≤ m_fixed`. -/
theorem corollary_A1_fixed_width_bound
    {N_r N_t K_max m_fixed : ℕ} {ϑ_max : EuclideanSpace ℝ (Fin (4 * K_max))}
    (hId : IsLocallyIdentifiable N_r N_t K_max ϑ_max)
    {e : EuclideanSpace ℝ (Fin (2 * N_r * N_t)) → EuclideanSpace ℝ (Fin m_fixed)}
    {d : EuclideanSpace ℝ (Fin m_fixed) → EuclideanSpace ℝ (Fin (2 * N_r * N_t))}
    {U : Set (EuclideanSpace ℝ (Fin (4 * K_max)))} (hU : U ∈ nhds ϑ_max)
    (he : DifferentiableAt ℝ e (realSynthesisMap N_r N_t K_max ϑ_max))
    (hd : DifferentiableAt ℝ d (e (realSynthesisMap N_r N_t K_max ϑ_max)))
    (hrec : ∀ ϑ' ∈ U,
      d (e (realSynthesisMap N_r N_t K_max ϑ')) = realSynthesisMap N_r N_t K_max ϑ') :
    4 * K_max ≤ m_fixed :=
  theorem_A1_minimal_latent_dim hId hU he hd hrec

/-- Fixed-width latent dimension lower bound across a variable-path family `1 ≤ K ≤ K_max`: any
differentiable fixed-width autoencoder `(e, d)` that locally reconstructs every identifiable
`K`-path channel with `1 ≤ K ≤ K_max` satisfies `4 * K_max ≤ m_fixed` whenever an identifiable
`K_max`-path channel exists. -/
theorem corollary_A1_fixed_width_bound_of_family
    {N_r N_t K_max m_fixed : ℕ} (hK : 1 ≤ K_max)
    (hEx : ∃ ϑ_max : EuclideanSpace ℝ (Fin (4 * K_max)),
      IsLocallyIdentifiable N_r N_t K_max ϑ_max)
    {e : EuclideanSpace ℝ (Fin (2 * N_r * N_t)) → EuclideanSpace ℝ (Fin m_fixed)}
    {d : EuclideanSpace ℝ (Fin m_fixed) → EuclideanSpace ℝ (Fin (2 * N_r * N_t))}
    (hfamily : ∀ K : ℕ, 1 ≤ K → K ≤ K_max →
      ∀ ϑ : EuclideanSpace ℝ (Fin (4 * K)), IsLocallyIdentifiable N_r N_t K ϑ →
        DifferentiableAt ℝ e (realSynthesisMap N_r N_t K ϑ) ∧
        DifferentiableAt ℝ d (e (realSynthesisMap N_r N_t K ϑ)) ∧
        ∃ U ∈ nhds ϑ, ∀ ϑ' ∈ U,
          d (e (realSynthesisMap N_r N_t K ϑ')) = realSynthesisMap N_r N_t K ϑ') :
    4 * K_max ≤ m_fixed := by
  obtain ⟨ϑ_max, hId⟩ := hEx
  obtain ⟨he, hd, U, hU, hrec⟩ := hfamily K_max hK le_rfl ϑ_max hId
  exact corollary_A1_fixed_width_bound hId hU he hd hrec

/-- Fixed-width latent dimension lower bound across `1 ≤ K ≤ K_max` on any MIMO array satisfying
`2 * K_max ≤ N_r` and `2 ≤ N_t`: any differentiable fixed-width autoencoder `(e, d)` that locally
reconstructs every identifiable `K`-path channel with `1 ≤ K ≤ K_max` satisfies
`4 * K_max ≤ m_fixed`. -/
theorem corollary_A1_fixed_width_bound_of_array
    {N_r N_t K_max m_fixed : ℕ} (hK : 1 ≤ K_max)
    (hNr : 2 * K_max ≤ N_r) (hNt : 2 ≤ N_t)
    {e : EuclideanSpace ℝ (Fin (2 * N_r * N_t)) → EuclideanSpace ℝ (Fin m_fixed)}
    {d : EuclideanSpace ℝ (Fin m_fixed) → EuclideanSpace ℝ (Fin (2 * N_r * N_t))}
    (hfamily : ∀ K : ℕ, 1 ≤ K → K ≤ K_max →
      ∀ ϑ : EuclideanSpace ℝ (Fin (4 * K)), IsLocallyIdentifiable N_r N_t K ϑ →
        DifferentiableAt ℝ e (realSynthesisMap N_r N_t K ϑ) ∧
        DifferentiableAt ℝ d (e (realSynthesisMap N_r N_t K ϑ)) ∧
        ∃ U ∈ nhds ϑ, ∀ ϑ' ∈ U,
          d (e (realSynthesisMap N_r N_t K ϑ')) = realSynthesisMap N_r N_t K ϑ') :
    4 * K_max ≤ m_fixed :=
  corollary_A1_fixed_width_bound_of_family hK
    (exists_isLocallyIdentifiable_of_two_mul_le hNr hNt) hfamily

/-- Pointwise strict payload savings: every channel with `K < K_max` paths uses strictly fewer
real coordinates than the `K_max`-path payload (`4 * K < 4 * K_max`). -/
theorem corollary_A1_pointwise_strict {K K_max : ℕ} (hK : K < K_max) :
    realPayloadSize K < realPayloadSize K_max := by simp only [realPayloadSize_apply]; omega

/-- Pointwise strict payload savings against any fixed-width latent satisfying
`4 * K_max ≤ m_fixed`: for every `K < K_max`, `realPayloadSize K < m_fixed`. -/
theorem corollary_A1_pointwise_strict_lt_fixed {K K_max m_fixed : ℕ}
    (hK : K < K_max) (hm : 4 * K_max ≤ m_fixed) :
    realPayloadSize K < m_fixed := by simp only [realPayloadSize_apply]; omega

/-- Boundary equality at `K = K_max`: at the maximum path count `K_max`, the path payload equals
the `4 * K_max` lower bound. -/
theorem corollary_A1_pointwise_eq_at_max (K_max : ℕ) :
    realPayloadSize K_max = 4 * K_max := realPayloadSize_apply K_max

/-- Empirical sample-average identity `P̄_path = 4 K̄` over any finite sample of `N` channels. -/
theorem empirical_realPayloadSize_eq (N : ℕ) (K : Fin N → ℕ) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, (realPayloadSize (K i) : ℝ)) =
      4 * ((N : ℝ)⁻¹ * ∑ i : Fin N, (K i : ℝ)) := by
  have hsum : (∑ i : Fin N, (realPayloadSize (K i) : ℝ)) = 4 * ∑ i : Fin N, (K i : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [realPayloadSize_apply]
  rw [hsum]; ring

private lemma realPayloadSize_mono {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    (realPayloadSize K₁ : ℝ) ≤ (realPayloadSize K₂ : ℝ) := by
  exact_mod_cast (by simp [realPayloadSize_apply]; omega : realPayloadSize K₁ ≤ realPayloadSize K₂)

private lemma realPayloadSize_le_cast {K m : ℕ} (h : 4 * K ≤ m) :
    (realPayloadSize K : ℝ) ≤ (m : ℝ) := by
  exact_mod_cast (by simp [realPayloadSize_apply]; omega : realPayloadSize K ≤ m)

private lemma realPayloadSize_cast_fun {α : Type*} (K : α → ℕ) :
    (fun a ↦ (realPayloadSize (K a) : ℝ)) = fun a ↦ (4 : ℝ) * (K a : ℝ) := by
  ext a; simp [realPayloadSize_apply]

/-- Empirical sample-average payload savings: over any nonempty finite sample of `N ≥ 1` channels
with `K i ≤ K_max` for all `i` and `K i₀ < K_max` for at least one sample `i₀`, the empirical
average path payload equals `4 * K̄` and is strictly less than both `realPayloadSize K_max` and
any fixed latent width `m_fixed ≥ 4 * K_max`. -/
theorem corollary_A1_expected_payload_empirical {N : ℕ} (hN : 1 ≤ N)
    (K : Fin N → ℕ) (K_max m_fixed : ℕ)
    (hle : ∀ i : Fin N, K i ≤ K_max)
    (hlt : ∃ i₀ : Fin N, K i₀ < K_max)
    (hm : 4 * K_max ≤ m_fixed) :
    (((N : ℝ)⁻¹ * ∑ i : Fin N, (realPayloadSize (K i) : ℝ)) =
        4 * ((N : ℝ)⁻¹ * ∑ i : Fin N, (K i : ℝ))) ∧
      (((N : ℝ)⁻¹ * ∑ i : Fin N, (realPayloadSize (K i) : ℝ)) <
        (realPayloadSize K_max : ℝ)) ∧
      (((N : ℝ)⁻¹ * ∑ i : Fin N, (realPayloadSize (K i) : ℝ)) < (m_fixed : ℝ)) := by
  obtain ⟨i₀, hi₀⟩ := hlt
  have hsum_lt : (∑ i : Fin N, (realPayloadSize (K i) : ℝ)) <
      ∑ _ : Fin N, (realPayloadSize K_max : ℝ) :=
    Finset.sum_lt_sum (fun i _ ↦ realPayloadSize_mono (hle i))
      ⟨i₀, Finset.mem_univ i₀, by exact_mod_cast corollary_A1_pointwise_strict hi₀⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt_max :
      (N : ℝ)⁻¹ * ∑ i : Fin N, (realPayloadSize (K i) : ℝ) < (realPayloadSize K_max : ℝ) := by
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, (realPayloadSize (K i) : ℝ)
        < (N : ℝ)⁻¹ * ((N : ℝ) * (realPayloadSize K_max : ℝ)) :=
          mul_lt_mul_of_pos_left (by simpa using hsum_lt) (inv_pos.mpr hNpos)
      _ = (realPayloadSize K_max : ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]
  exact ⟨empirical_realPayloadSize_eq N K, hlt_max,
    lt_of_lt_of_le hlt_max (realPayloadSize_le_cast hm)⟩

/-- Probability-space expected payload identity `E[P_path] = 4 * E[K]`. -/
theorem expected_realPayloadSize_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (K : Ω → ℕ) :
    (∫ ω, (realPayloadSize (K ω) : ℝ) ∂μ) = 4 * ∫ ω, (K ω : ℝ) ∂μ := by
  rw [realPayloadSize_cast_fun]; exact MeasureTheory.integral_const_mul 4 _

/-- Probability-space expected payload savings: on any probability space `(Ω, μ)` where `K` is
integrable, `K ω ≤ K_max` almost surely, and `μ {ω | K ω < K_max} > 0`, the expected path payload
satisfies `E[P_path] = 4 * E[K]` and is strictly smaller than `realPayloadSize K_max` and any
fixed latent width `m_fixed ≥ 4 * K_max`. -/
theorem corollary_A1_expected_payload_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : Ω → ℕ) (K_max m_fixed : ℕ)
    (hInt : MeasureTheory.Integrable (fun ω ↦ (K ω : ℝ)) μ)
    (hle : ∀ᵐ ω ∂μ, K ω ≤ K_max)
    (hlt : 0 < μ {ω | K ω < K_max})
    (hm : 4 * K_max ≤ m_fixed) :
    (∫ ω, (realPayloadSize (K ω) : ℝ) ∂μ = 4 * ∫ ω, (K ω : ℝ) ∂μ) ∧
      (∫ ω, (realPayloadSize (K ω) : ℝ) ∂μ < (realPayloadSize K_max : ℝ)) ∧
      (∫ ω, (realPayloadSize (K ω) : ℝ) ∂μ < (m_fixed : ℝ)) := by
  have hInt_payload : MeasureTheory.Integrable (fun ω ↦ (realPayloadSize (K ω) : ℝ)) μ := by
    rw [realPayloadSize_cast_fun]; exact hInt.const_mul 4
  have hInt_const : MeasureTheory.Integrable (fun _ : Ω ↦ (realPayloadSize K_max : ℝ)) μ :=
    MeasureTheory.integrable_const _
  let diff : Ω → ℝ := fun ω ↦ (realPayloadSize K_max : ℝ) - (realPayloadSize (K ω) : ℝ)
  have hdiff_pos : 0 < ∫ ω, diff ω ∂μ :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (hle.mono fun ω hω ↦ sub_nonneg.mpr (realPayloadSize_mono hω))
      (hInt_const.sub hInt_payload)).mpr (lt_of_lt_of_le hlt (MeasureTheory.measure_mono
        fun ω hω ↦ Function.mem_support.mpr (sub_ne_zero.mpr (ne_of_gt
          (by exact_mod_cast corollary_A1_pointwise_strict hω)))))
  have hint_sub :
      (∫ ω, diff ω ∂μ) = (realPayloadSize K_max : ℝ) - ∫ ω, (realPayloadSize (K ω) : ℝ) ∂μ := by
    change (∫ ω, ((fun _ ↦ (realPayloadSize K_max : ℝ)) ω -
      (fun ω ↦ (realPayloadSize (K ω) : ℝ)) ω) ∂μ) = _
    rw [MeasureTheory.integral_sub hInt_const hInt_payload, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
  have hlt_max : (∫ ω, (realPayloadSize (K ω) : ℝ) ∂μ) < (realPayloadSize K_max : ℝ) := by
    linarith
  exact ⟨expected_realPayloadSize_eq μ K, hlt_max,
    lt_of_lt_of_le hlt_max (realPayloadSize_le_cast hm)⟩

end Papers.arxiv_2608_18522
