module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2601_17166.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# First-Order Diffusion Calculus, Entropy Dissipation, and Intrinsic Distance

This module formalizes the first-order diffusion calculus of Section 2 and the intrinsic
diffusion pseudo-distance of Section 3.1 of Amandip Sangha, *Recovering Riemannian Geometry from
Diffusion* (`arXiv:2601.17166`):

* **Multivariate chain rule (Lemma 2.3)**: for any smooth function
  `Φ : (Fin m → ℝ) → ℝ` and smooth components `f : Fin m → M → ℝ`,
  `Γ(Φ ∘ F, g)(x) = ∑ i, ∂_i Φ(F(x)) * Γ(f_i, g)(x)`.
* **Equivalence with the generator formula (Proposition 2.4)** and **Dirichlet integration by
  parts**: for smooth `f, g` whose pointwise/`L^2` actions agree (`f, g, fg ∈ Dom(L)` or
  `f, g ∈ core`), `Γ(f, g) = (1 / 2) * (L(f g) - f * L g - g * L f)`; for `f, g ∈ C_c^∞(M)`,
  `∫ L(f g) dμ = 0`, `E(f, g) = ∫ Γ(f, g) dμ = - ∫ f * L g dμ`, and `Γ(f, f) ≥ 0` everywhere
  together with Cauchy–Schwarz for `Γ`.
* **Information-theoretic dissipation (`\eqref{eq:MI-monotone}`, `\eqref{eq:ID-identity}`)**:
  data-processing monotonicity of mutual information along Markov kernels, binary entropy
  differentiation, and the exact conditional-entropy dissipation identity
  `(d/dt) H(B | Y_t) = + ∫ Γ(u_t) / (u_t (1 - u_t)) dμ ≥ 0` (and `(d/dt) I(B; Y_t) ≤ 0`) for
  smooth solutions of `∂_t u_t = L u_t` with `0 < u_t < 1`.
* **Intrinsic diffusion distance (Section 3.1, `\eqref{eq:dual-dGamma}`)**: reflexivity, symmetry,
  and triangle inequality (`PseudoEMetricSpace` structure) of `intrinsicDiffusionEdist C`.

## Main declarations

* `Papers.arxiv_2601_17166.FirstOrderDiffusionCalculus.gamma_comp_fin`
* `Papers.arxiv_2601_17166.FirstOrderDiffusionCalculus.gamma_eq_generator_formula_of_inDomain`
* `Papers.arxiv_2601_17166.FirstOrderDiffusionCalculus.gamma_eq_generator_formula`
* `Papers.arxiv_2601_17166.DiffusionSemigroup.integral_generator_mul_eq_zero`
* `FirstOrderDiffusionCalculus.integral_gamma_eq_neg_integral_mul_generator`
  (in `Papers.arxiv_2601_17166`)
* `Papers.arxiv_2601_17166.FirstOrderDiffusionCalculus.dirichletForm_eq_integral_gamma`
* `Papers.arxiv_2601_17166.FirstOrderDiffusionCalculus.gamma_self_nonneg`
* `Papers.arxiv_2601_17166.FirstOrderDiffusionCalculus.sq_gamma_le_mul_gamma`
* `Papers.arxiv_2601_17166.mutualInfo_diffusion_monotone`
* `Papers.arxiv_2601_17166.binaryEntropy`, `Papers.arxiv_2601_17166.hasDerivAt_binaryEntropy`
* `Papers.arxiv_2601_17166.hasDerivAt_conditionalEntropy_diffusion`
* `Papers.arxiv_2601_17166.hasDerivAt_mutualInfo_diffusion`
* `Papers.arxiv_2601_17166.intrinsicDiffusionEdist_self`
* `Papers.arxiv_2601_17166.intrinsicDiffusionEdist_comm`
* `Papers.arxiv_2601_17166.intrinsicDiffusionEdist_triangle`
* `Papers.arxiv_2601_17166.intrinsicPseudoEMetricSpace`

## Source correspondence

* `main.tex` (`arXiv:2601.17166v1`):
  * Lemma 2.3 (`\label{lem:multichain}`, lines 262–346):
    `FirstOrderDiffusionCalculus.gamma_comp_fin`.
  * Proposition 2.4 (lines 349–403):
    `FirstOrderDiffusionCalculus.gamma_eq_generator_formula_of_inDomain`,
    `FirstOrderDiffusionCalculus.gamma_eq_generator_formula`,
    `FirstOrderDiffusionCalculus.integral_gamma_eq_neg_integral_mul_generator`,
    `FirstOrderDiffusionCalculus.dirichletForm_eq_integral_gamma`.
  * Subsections 2.3–2.5 (`\eqref{eq:MI-monotone}` lines 513–516; `\eqref{eq:ID-identity}` lines
    553–559): `mutualInfo_diffusion_monotone`, `binaryEntropy`, `hasDerivAt_binaryEntropy`,
    `hasDerivAt_conditionalEntropy_diffusion`, `hasDerivAt_mutualInfo_diffusion`.
  * Section 3.1 (`\eqref{eq:dual-dGamma}`, lines 594–605):
    `intrinsicDiffusionEdist_self`, `intrinsicDiffusionEdist_comm`,
    `intrinsicDiffusionEdist_triangle`, `intrinsicPseudoEMetricSpace`.

## Formalization notes

* Section 2.5 (`\eqref{eq:ID-identity}`, `main.tex` lines 553–559): the source prints a minus sign
  on the right-hand side of `(d/dt) H(B | Y_t)`. Differentiating `-∫ (u log u + (1 - u) log(1 - u))`
  against `∂_t u = L u`, integrating by parts via `∫ φ(u) L u dμ = - ∫ Γ(φ(u), u) dμ` with
  `φ(p) = log((1 - p) / p)`, and applying the chain rule with `φ'(p) = -1 / (p (1 - p))` yields
  the positive sign `(d/dt) H(B | Y_t) = + ∫ Γ(u_t) / (u_t (1 - u_t)) dμ ≥ 0`, and correspondingly
  `(d/dt) I(B; Y_t) = - ∫ Γ(u_t) / (u_t (1 - u_t)) dμ ≤ 0`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal ProbabilityTheory

noncomputable section

namespace Papers.arxiv_2601_17166

/-! ### 1. Multivariate chain rule (Lemma 2.3) -/

section MultivariateChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

/-- **Multivariate smooth chain rule (Lemma 2.3).** For every smooth `Φ : (Fin m → ℝ) → ℝ`, every
family `f : Fin m → M → ℝ` of smooth functions, and every `g : M → ℝ` in `C^∞(M)`,
`Γ(Φ ∘ F, g)(x) = ∑ i, ∂_i Φ(F(x)) * Γ(f_i, g)(x)`. -/
theorem FirstOrderDiffusionCalculus.gamma_comp_fin {m : ℕ} {Φ : (Fin m → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {f : Fin m → M → ℝ} (hf : ∀ i : Fin m, ContMDiff I 𝓘(ℝ) ∞ (f i))
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : M) :
    C.gamma (fun y ↦ Φ (fun i ↦ f i y)) g x =
      ∑ i : Fin m, fderiv ℝ Φ (fun j ↦ f j x) (Pi.single i 1) * C.gamma (f i) g x := by
  let F : M → (Fin m → ℝ) := fun y i ↦ f i y
  let l : M → ℝ :=
    fun y ↦ Φ (F x) + ∑ i : Fin m, fderiv ℝ Φ (F x) (Pi.single i 1) * (f i y - f i x)
  let R : M → ℝ := fun y ↦ Φ (F y) - l y
  have hF : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ F :=
    contMDiff_pi_module_iff.2 hf
  have hΦF : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Φ (F y)) :=
    hΦ.comp_contMDiff hF
  have hl : ContMDiff I 𝓘(ℝ) ∞ l :=
    contMDiff_const.add
      (ContMDiff.sum fun i _ ↦ contMDiff_const.mul ((hf i).sub contMDiff_const))
  have hR : ContMDiff I 𝓘(ℝ) ∞ R := hΦF.sub hl
  have hne0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hF_mdiff : MDifferentiableAt I 𝓘(ℝ, Fin m → ℝ) F x := (hF x).mdifferentiableAt hne0
  have hf_mdiff : ∀ i : Fin m, MDiffAt (f i) x := fun i ↦ (hf i x).mdifferentiableAt hne0
  have hΦ_diff : DifferentiableAt ℝ Φ (F x) :=
    hΦ.contDiffAt.differentiableAt hne0
  have hm_ΦF : mvfderiv I (fun y ↦ Φ (F y)) x = (fderiv ℝ Φ (F x)).comp (mvfderiv I F x) := by
    ext v
    exact TauCeti.mvfderiv_comp_apply_of_differentiableAt hΦ_diff hF_mdiff v
  have hm_l : mvfderiv I l x =
      ∑ i : Fin m, (fderiv ℝ Φ (F x) (Pi.single i 1)) • mvfderiv I (f i) x := by
    have hsum_mdiff : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        MDiffAt (fun y ↦ fderiv ℝ Φ (F x) (Pi.single i 1) * (f i y - f i x)) x :=
      fun i _ ↦ (contMDiff_const.mul ((hf i).sub contMDiff_const) x).mdifferentiableAt hne0
    have hl_add : l = (fun _ ↦ Φ (F x)) +
        fun y ↦ ∑ i : Fin m, fderiv ℝ Φ (F x) (Pi.single i 1) * (f i y - f i x) := rfl
    have hsum_eq : MDiffAt
        (fun y ↦ ∑ i : Fin m, fderiv ℝ Φ (F x) (Pi.single i 1) * (f i y - f i x)) x :=
      ContMDiffAt.mdifferentiableAt
        (ContMDiffAt.sum fun i _ ↦ contMDiffAt_const.mul ((hf i x).sub contMDiffAt_const))
        hne0
    rw [hl_add, mvfderiv_add (contMDiffAt_const.mdifferentiableAt hne0) hsum_eq,
      mvfderiv_const, zero_add, TauCeti.mvfderiv_fun_sum hsum_mdiff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change mvfderiv I (fderiv ℝ Φ (F x) (Pi.single i 1) • fun y ↦ f i y - f i x) x = _
    rw [TauCeti.mvfderiv_const_smul_field]
    congr 1
    have hsub : (fun y ↦ f i y - f i x) = f i - fun _ ↦ f i x := rfl
    rw [hsub, mvfderiv_sub (hf_mdiff i) (contMDiffAt_const.mdifferentiableAt hne0),
      mvfderiv_const, sub_zero]
  have hm_eq : mvfderiv I (fun y ↦ Φ (F y)) x = mvfderiv I l x := by
    ext v
    rw [hm_ΦF, ContinuousLinearMap.comp_apply, hm_l]
    have hpi : mvfderiv I F x v = ∑ i : Fin m, Pi.single i (mvfderiv I (f i) x v) := by
      ext j
      have hj := TauCeti.mvfderiv_apply hF_mdiff j
      have hjv := DFunLike.congr_fun hj v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hjv
      rw [← hjv, Finset.sum_apply]
      change ((d% (f j) x) v) = ∑ i : Fin m, Pi.single i ((d% (f i) x) v) j
      have hsum : (∑ i : Fin m, Pi.single i ((d% (f i) x) v) j) = ((d% (f j) x) v) := by
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro i _ hij
          rw [Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij]
        · intro hj_not
          exact absurd (Finset.mem_univ j) hj_not
      exact hsum.symm
    rw [hpi, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : Pi.single i (mvfderiv I (f i) x v) = mvfderiv I (f i) x v • Pi.single i (1 : ℝ) := by
      ext j
      rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
      split_ifs <;> ring
    rw [hs, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hm_R : mvfderiv I R x = mvfderiv I (0 : M → ℝ) x := by
    have hΦF_mdiff : MDiffAt (fun y ↦ Φ (F y)) x := (hΦF x).mdifferentiableAt hne0
    have hl_mdiff : MDiffAt l x := (hl x).mdifferentiableAt hne0
    have hR_def : R = (fun y ↦ Φ (F y)) - l := rfl
    rw [hR_def, mvfderiv_sub hΦF_mdiff hl_mdiff, hm_eq, sub_self, mvfderiv_zero]
  have hR_gamma : C.gamma R g x = 0 := by
    have hconst0 : (0 : M → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    have hm_R0 : mvfderiv I R x = mvfderiv I (fun _ : M ↦ (0 : ℝ)) x := by
      simpa only [hconst0] using hm_R
    rw [C.gamma_jet_mvfderiv hR contMDiff_const hg hg hm_R0 rfl, C.gamma_const_left 0 hg,
      Pi.zero_apply]
  have hl_eq : C.gamma (fun y ↦ Φ (F y)) g x = C.gamma l g x := by
    have hsplit : (fun y ↦ Φ (F y)) = R + l := by
      ext y
      simp [R]
    rw [hsplit, C.gamma_add_left hR hl hg, Pi.add_apply, hR_gamma, zero_add]
  rw [hl_eq]
  have hterm : ∀ i : Fin m,
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ fderiv ℝ Φ (F x) (Pi.single i 1) * (f i y - f i x)) :=
    fun i ↦ contMDiff_const.mul ((hf i).sub contMDiff_const)
  have hl_add : l = (fun _ ↦ Φ (F x)) +
      fun y ↦ ∑ i : Fin m, fderiv ℝ Φ (F x) (Pi.single i 1) * (f i y - f i x) := rfl
  rw [hl_add, C.gamma_add_left contMDiff_const (ContMDiff.sum fun i _ ↦ hterm i) hg,
    Pi.add_apply, C.gamma_const_left _ hg, Pi.zero_apply, zero_add,
    C.gamma_finset_sum_left Finset.univ (fun i _ ↦ hterm i) hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul_eq : (fun y ↦ fderiv ℝ Φ (F x) (Pi.single i 1) * (f i y - f i x)) =
      fderiv ℝ Φ (F x) (Pi.single i 1) • (f i - fun _ ↦ f i x) := rfl
  have hsub_smooth : ContMDiff I 𝓘(ℝ) ∞ (f i - fun _ ↦ f i x) := (hf i).sub contMDiff_const
  change C.gamma (fderiv ℝ Φ (F x) (Pi.single i 1) • (f i - fun _ ↦ f i x)) g x = _
  rw [C.gamma_smul_left _ hsub_smooth hg, Pi.smul_apply, smul_eq_mul,
    C.gamma_sub_left (hf i) contMDiff_const hg, Pi.sub_apply, C.gamma_const_left _ hg,
    Pi.zero_apply, sub_zero]

end MultivariateChainRule

/-! ### 2. Generator equivalence (Proposition 2.4), Dirichlet IBP, and positivity of `Γ` -/

section GeneratorAndIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

/-- **Generator formula (general `L^2` domain version of Proposition 2.4).** If `f, g ∈ C^∞(M)`
have `f, g, f * g ∈ L^2(μ)` and lie in `Dom(L)` with continuous `L`-values `Lf, Lg, Lfg` matching
`l2Generator` `μ`-a.e., and the semigroup quotient `\eqref{eq:Gamma-semigroup}` converges pointwise
to `C.gamma f g`, then `C.gamma f g x = (1 / 2) * (Lfg x - f x * Lg x - g x * Lf x)` everywhere on
`M` (assuming `I.Boundaryless` and `BorelSpace M` so `P.smoothMeasure` has full support). -/
theorem FirstOrderDiffusionCalculus.gamma_eq_generator_formula_of_inDomain
    [I.Boundaryless] [BorelSpace M]
    {f g Lf Lg Lfg : M → ℝ}
    (hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f) (hg_smooth : ContMDiff I 𝓘(ℝ) ∞ g)
    (hLf_cont : Continuous Lf) (hLg_cont : Continuous Lg) (hLfg_cont : Continuous Lfg)
    (hf_mem : MemLp f 2 μ) (hg_mem : MemLp g 2 μ) (hfg_mem : MemLp (f * g) 2 μ)
    (hf_dom : inL2GeneratorDomain P.l2Semigroup (hf_mem.toLp f))
    (hg_dom : inL2GeneratorDomain P.l2Semigroup (hg_mem.toLp g))
    (hfg_dom : inL2GeneratorDomain P.l2Semigroup (hfg_mem.toLp (f * g)))
    (hLf_ae : (l2Generator P.l2Semigroup (hf_mem.toLp f) : M → ℝ) =ᵐ[μ] Lf)
    (hLg_ae : (l2Generator P.l2Semigroup (hg_mem.toLp g) : M → ℝ) =ᵐ[μ] Lg)
    (hLfg_ae : (l2Generator P.l2Semigroup (hfg_mem.toLp (f * g)) : M → ℝ) =ᵐ[μ] Lfg)
    (hlim : semigroupCarreDuChampTendsto P.semigroup f g (C.gamma f g)) :
    ∀ x : M, C.gamma f g x = (1 / 2 : ℝ) * (Lfg x - f x * Lg x - g x * Lf x) := by
  let _ : Measure.IsOpenPosMeasure μ := P.smoothMeasure.isOpenPosMeasure
  let u := hf_mem.toLp f
  let v := hg_mem.toLp g
  let w := hfg_mem.toLp (f * g)
  let q : ℝ → M → ℝ := fun t x ↦
    (1 / (2 * t)) * (P.semigroup t (f * g) x - P.semigroup t f x * P.semigroup t g x)
  let rhs : M → ℝ := fun x ↦ (1 / 2 : ℝ) * (Lfg x - f x * Lg x - g x * Lf x)
  let seq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by positivity
  have hseq_tendsto : Tendsto seq atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hseq_pos⟩
  have hpt : ∀ x : M, Tendsto (fun n ↦ q (seq n) x) atTop (𝓝 (C.gamma f g x)) :=
    fun x ↦ ((semigroupCarreDuChampTendsto_def P.semigroup f g (C.gamma f g)).1 hlim x).comp
      hseq_tendsto
  let df : ℝ → M → ℝ := fun t x ↦ t⁻¹ * (P.semigroup t f x - f x)
  let dg : ℝ → M → ℝ := fun t x ↦ t⁻¹ * (P.semigroup t g x - g x)
  let dfg : ℝ → M → ℝ := fun t x ↦ t⁻¹ * (P.semigroup t (f * g) x - (f * g) x)
  have hT_df : ∀ t > 0, (df t) =ᵐ[μ] (t⁻¹ • (P.l2Semigroup t u - u) : Lp ℝ 2 μ) := fun t ht ↦ by
    have hae := P.l2Semigroup_ae_eq ht.le hf_mem
    have hu := hf_mem.coeFn_toLp
    have hlp : (t⁻¹ • (P.l2Semigroup t u - u) : Lp ℝ 2 μ) =ᵐ[μ]
        fun x ↦ t⁻¹ * ((P.l2Semigroup t u : M → ℝ) x - (u : M → ℝ) x) := by
      filter_upwards [Lp.coeFn_smul t⁻¹ (P.l2Semigroup t u - u),
        Lp.coeFn_sub (P.l2Semigroup t u) u] with x hx1 hx2
      simp only [hx1, hx2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    filter_upwards [hae, hu, hlp] with x h1 h2 h3
    rw [h3, h1, h2]
  have hT_dg : ∀ t > 0, (dg t) =ᵐ[μ] (t⁻¹ • (P.l2Semigroup t v - v) : Lp ℝ 2 μ) := fun t ht ↦ by
    have hae := P.l2Semigroup_ae_eq ht.le hg_mem
    have hv := hg_mem.coeFn_toLp
    have hlp : (t⁻¹ • (P.l2Semigroup t v - v) : Lp ℝ 2 μ) =ᵐ[μ]
        fun x ↦ t⁻¹ * ((P.l2Semigroup t v : M → ℝ) x - (v : M → ℝ) x) := by
      filter_upwards [Lp.coeFn_smul t⁻¹ (P.l2Semigroup t v - v),
        Lp.coeFn_sub (P.l2Semigroup t v) v] with x hx1 hx2
      simp only [hx1, hx2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    filter_upwards [hae, hv, hlp] with x h1 h2 h3
    rw [h3, h1, h2]
  have hT_dfg : ∀ t > 0, (dfg t) =ᵐ[μ] (t⁻¹ • (P.l2Semigroup t w - w) : Lp ℝ 2 μ) :=
    fun t ht ↦ by
      have hae := P.l2Semigroup_ae_eq ht.le hfg_mem
      have hw := hfg_mem.coeFn_toLp
      have hlp : (t⁻¹ • (P.l2Semigroup t w - w) : Lp ℝ 2 μ) =ᵐ[μ]
          fun x ↦ t⁻¹ * ((P.l2Semigroup t w : M → ℝ) x - (w : M → ℝ) x) := by
        filter_upwards [Lp.coeFn_smul t⁻¹ (P.l2Semigroup t w - w),
          Lp.coeFn_sub (P.l2Semigroup t w) w] with x hx1 hx2
        simp only [hx1, hx2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      filter_upwards [hae, hw, hlp] with x h1 h2 h3
      rw [h3, h1, h2]
  have hinM_df : TendstoInMeasure μ (fun n ↦ df (seq n)) atTop Lf := by
    have hLp : Tendsto (fun n ↦ (seq n)⁻¹ • (P.l2Semigroup (seq n) u - u)) atTop
        (𝓝 (l2Generator P.l2Semigroup u)) :=
      (tendsto_l2Generator hf_dom).comp hseq_tendsto
    exact (tendstoInMeasure_of_tendsto_Lp hLp).congr (fun n ↦ (hT_df (seq n) (hseq_pos n)).symm)
      hLf_ae
  have hinM_dg : TendstoInMeasure μ (fun n ↦ dg (seq n)) atTop Lg := by
    have hLp : Tendsto (fun n ↦ (seq n)⁻¹ • (P.l2Semigroup (seq n) v - v)) atTop
        (𝓝 (l2Generator P.l2Semigroup v)) :=
      (tendsto_l2Generator hg_dom).comp hseq_tendsto
    exact (tendstoInMeasure_of_tendsto_Lp hLp).congr (fun n ↦ (hT_dg (seq n) (hseq_pos n)).symm)
      hLg_ae
  have hinM_dfg : TendstoInMeasure μ (fun n ↦ dfg (seq n)) atTop Lfg := by
    have hLp : Tendsto (fun n ↦ (seq n)⁻¹ • (P.l2Semigroup (seq n) w - w)) atTop
        (𝓝 (l2Generator P.l2Semigroup w)) :=
      (tendsto_l2Generator hfg_dom).comp hseq_tendsto
    exact (tendstoInMeasure_of_tendsto_Lp hLp).congr (fun n ↦ (hT_dfg (seq n) (hseq_pos n)).symm)
      hLfg_ae
  obtain ⟨ns1, hns1_mono, hae1⟩ := hinM_df.exists_seq_tendsto_ae
  obtain ⟨ns2, hns2_mono, hae2⟩ := (hinM_dg.comp hns1_mono.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ns3, hns3_mono, hae3⟩ :=
    ((hinM_dfg.comp hns1_mono.tendsto_atTop).comp hns2_mono.tendsto_atTop).exists_seq_tendsto_ae
  let ns : ℕ → ℕ := fun k ↦ ns1 (ns2 (ns3 k))
  have hae1' : ∀ᵐ x ∂μ, Tendsto (fun k ↦ df (seq (ns k)) x) atTop (𝓝 (Lf x)) := by
    filter_upwards [hae1] with x hx
    exact (hx.comp hns2_mono.tendsto_atTop).comp hns3_mono.tendsto_atTop
  have hae2' : ∀ᵐ x ∂μ, Tendsto (fun k ↦ dg (seq (ns k)) x) atTop (𝓝 (Lg x)) := by
    filter_upwards [hae2] with x hx
    exact hx.comp hns3_mono.tendsto_atTop
  have hae3' : ∀ᵐ x ∂μ, Tendsto (fun k ↦ dfg (seq (ns k)) x) atTop (𝓝 (Lfg x)) := hae3
  have hae_eq : (C.gamma f g) =ᵐ[μ] rhs := by
    filter_upwards [hae1', hae2', hae3'] with x hx1 hx2 hx3
    have hpt_sub : Tendsto (fun k ↦ q (seq (ns k)) x) atTop (𝓝 (C.gamma f g x)) :=
      (hpt x).comp ((hns1_mono.comp hns2_mono).comp hns3_mono).tendsto_atTop
    have hseq_sub : Tendsto (fun k ↦ seq (ns k)) atTop (𝓝 0) :=
      (tendsto_nhdsWithin_iff.1 hseq_tendsto).1.comp
        ((hns1_mono.comp hns2_mono).comp hns3_mono).tendsto_atTop
    have hq_id : ∀ k : ℕ, q (seq (ns k)) x =
        (1 / 2 : ℝ) * (dfg (seq (ns k)) x - f x * dg (seq (ns k)) x - g x * df (seq (ns k)) x -
          seq (ns k) * (df (seq (ns k)) x * dg (seq (ns k)) x)) := by
      intro k
      have hne : seq (ns k) ≠ 0 := (hseq_pos (ns k)).ne'
      simp only [q, df, dg, dfg, Pi.mul_apply]
      field_simp [hne]
      ring
    have hrhs_tendsto : Tendsto (fun k ↦ q (seq (ns k)) x) atTop (𝓝 (rhs x)) := by
      simp_rw [hq_id]
      have hlim4 : Tendsto (fun k ↦ seq (ns k) * (df (seq (ns k)) x * dg (seq (ns k)) x))
          atTop (𝓝 (0 * (Lf x * Lg x))) :=
        hseq_sub.mul (hx1.mul hx2)
      rw [zero_mul] at hlim4
      have hlim123 : Tendsto
          (fun k ↦ dfg (seq (ns k)) x - f x * dg (seq (ns k)) x - g x * df (seq (ns k)) x)
          atTop (𝓝 (Lfg x - f x * Lg x - g x * Lf x)) :=
        (hx3.sub (tendsto_const_nhds.mul hx2)).sub (tendsto_const_nhds.mul hx1)
      have hcomb := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hlim123.sub hlim4)
      simpa only [rhs, sub_zero] using hcomb
    exact tendsto_nhds_unique hpt_sub hrhs_tendsto
  have hcont_gamma : Continuous (C.gamma f g) := (C.gamma_smooth hf_smooth hg_smooth).continuous
  have hcont_rhs : Continuous rhs :=
    continuous_const.mul ((hLfg_cont.sub (hf_smooth.continuous.mul hLg_cont)).sub
      (hg_smooth.continuous.mul hLf_cont))
  exact fun x ↦ congrFun ((hcont_gamma.ae_eq_iff_eq μ hcont_rhs).1 hae_eq) x

/-- **Proposition 2.4 (`P.core` specialization).** For all `f, g ∈ P.core`,
`Γ(f, g)(x) = (1 / 2) * (L(f g)(x) - f(x) * L g(x) - g(x) * L f(x))` everywhere on `M`. -/
theorem FirstOrderDiffusionCalculus.gamma_eq_generator_formula
    [I.Boundaryless] [BorelSpace M] {f g : M → ℝ} (hf : f ∈ P.core) (hg : g ∈ P.core) (x : M) :
    C.gamma f g x =
      (1 / 2 : ℝ) * (P.generator (f * g) x - f x * P.generator g x - g x * P.generator f x) :=
  C.gamma_eq_generator_formula_of_inDomain
    (P.core_smooth hf) (P.core_smooth hg)
    (P.core_smooth (P.core_generator hf)).continuous
    (P.core_smooth (P.core_generator hg)).continuous
    (P.core_smooth (P.core_generator (P.core_mul hf hg))).continuous
    (P.core_memLp hf) (P.core_memLp hg) (P.core_memLp (P.core_mul hf hg))
    (P.core_inDomain hf) (P.core_inDomain hg) (P.core_inDomain (P.core_mul hf hg))
    (P.core_l2Generator_ae hf) (P.core_l2Generator_ae hg) (P.core_l2Generator_ae (P.core_mul hf hg))
    (C.tendsto_core hf hg) x

/-- `P.generator 0 = 0` everywhere on `M`. -/
theorem DiffusionSemigroup.generator_zero
    [I.Boundaryless] [BorelSpace M] (P : DiffusionSemigroup I M μ) :
    P.generator 0 = 0 := by
  let _ : Measure.IsOpenPosMeasure μ := P.smoothMeasure.isOpenPosMeasure
  have h0_core : (0 : M → ℝ) ∈ P.core :=
    P.cc_mem_core contMDiff_const HasCompactSupport.zero
  have h0_mem := P.core_memLp h0_core
  have h0_lp : h0_mem.toLp (0 : M → ℝ) = 0 := by
    ext1
    exact (MemLp.coeFn_toLp h0_mem).trans (Lp.coeFn_zero ℝ 2 μ).symm
  have h0_gen : l2Generator P.l2Semigroup (h0_mem.toLp (0 : M → ℝ)) = 0 := by
    rw [h0_lp]
    refine l2Generator_eq_of_tendsto ?_
    have hfun : (fun t : ℝ ↦ t⁻¹ • (P.l2Semigroup t 0 - 0)) = fun _ ↦ (0 : Lp ℝ 2 μ) := by
      ext t
      simp [map_zero, smul_zero]
    rw [hfun]
    exact tendsto_const_nhds
  have hae : P.generator 0 =ᵐ[μ] (0 : M → ℝ) := by
    have h1 := (P.core_l2Generator_ae h0_core).symm
    rw [h0_gen] at h1
    exact h1.trans (Lp.coeFn_zero ℝ 2 μ)
  have hcont : Continuous (P.generator 0) :=
    (P.generator_smooth (contMDiff_const (c := (0 : ℝ)))).continuous
  exact (hcont.ae_eq_iff_eq μ continuous_zero).1 hae

/-- For any `f ∈ C^∞(M)`, `P.generator f` vanishes outside `tsupport f`. -/
theorem DiffusionSemigroup.generator_eq_zero_of_notMem_tsupport
    [I.Boundaryless] [BorelSpace M] (P : DiffusionSemigroup I M μ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M} (hx : x ∉ tsupport f) :
    P.generator f x = 0 := by
  have hev : f =ᶠ[𝓝 x] (0 : M → ℝ) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hgen0 := P.generator_local hf (contMDiff_const (c := (0 : ℝ))) hev
  change P.generator f x = P.generator 0 x at hgen0
  rw [hgen0, P.generator_zero, Pi.zero_apply]

/-- Symmetry of `P.generator` with respect to `∫ ... ∂μ` on `P.core`. -/
theorem DiffusionSemigroup.integral_generator_mul_eq_left
    (P : DiffusionSemigroup I M μ) {f g : M → ℝ} (hf : f ∈ P.core) (hg : g ∈ P.core) :
    ∫ x, f x * P.generator g x ∂μ = ∫ x, P.generator f x * g x ∂μ := by
  have hsym := inner_l2Generator_eq_right P.l2_symm (P.core_inDomain hf) (P.core_inDomain hg)
  have hL : ⟪l2Generator P.l2Semigroup ((P.core_memLp hf).toLp f), (P.core_memLp hg).toLp g⟫_ℝ =
      ∫ x, P.generator f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [P.core_l2Generator_ae hf, (P.core_memLp hg).coeFn_toLp] with x hx1 hx2
    simp [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hR : ⟪(P.core_memLp hf).toLp f, l2Generator P.l2Semigroup ((P.core_memLp hg).toLp g)⟫_ℝ =
      ∫ x, f x * P.generator g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(P.core_memLp hf).coeFn_toLp, P.core_l2Generator_ae hg] with x hx1 hx2
    simp [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hL, ← hR, hsym]

/-- On `P.core`, `dirichletForm P.l2Semigroup f g = - ∫ x, f x * P.generator g x ∂μ`. -/
theorem DiffusionSemigroup.dirichletForm_eq_neg_integral_mul_generator
    (P : DiffusionSemigroup I M μ) {f g : M → ℝ} (hf : f ∈ P.core) (hg : g ∈ P.core) :
    dirichletForm P.l2Semigroup ((P.core_memLp hf).toLp f) ((P.core_memLp hg).toLp g) =
      - ∫ x, f x * P.generator g x ∂μ := by
  rw [(dirichletForm_eq_neg_inner_l2Generator (P.core_inDomain hf)
    ((P.core_memLp hg).toLp g)).2]
  congr 1
  rw [L2.inner_def]
  have hL : ∫ a, ⟪(l2Generator P.l2Semigroup ((P.core_memLp hf).toLp f) : M → ℝ) a,
      ((P.core_memLp hg).toLp g : M → ℝ) a⟫_ℝ ∂μ = ∫ x, P.generator f x * g x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [P.core_l2Generator_ae hf, (P.core_memLp hg).coeFn_toLp] with x hx1 hx2
    simp [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hL, ← P.integral_generator_mul_eq_left hf hg]

/-- For `h ∈ C_c^∞(M)`, `∫ x, P.generator h x ∂μ = 0`, using a smooth compactly supported cutoff
`χ ≡ 1` near `tsupport h` together with strong locality `P.stronglyLocal` (no finite-volume
assumption on `μ` is needed). -/
theorem DiffusionSemigroup.integral_generator_eq_zero_of_hasCompactSupport
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [BorelSpace M]
    (P : DiffusionSemigroup I M μ) {h : M → ℝ}
    (hh_smooth : ContMDiff I 𝓘(ℝ) ∞ h) (hh_cpct : HasCompactSupport h) :
    ∫ x, P.generator h x ∂μ = 0 := by
  obtain ⟨χ, hχ_smooth, hχ_cpct, _, V, hV_open, hKV, hχ_one⟩ :=
    exists_contMDiff_hasCompactSupport_eq_one_nhds I hh_cpct.isCompact
  have hχ_core : χ ∈ P.core := P.cc_mem_core hχ_smooth hχ_cpct
  have hh_core : h ∈ P.core := P.cc_mem_core hh_smooth hh_cpct
  have hdir_zero :
      dirichletForm P.l2Semigroup ((P.core_memLp hχ_core).toLp χ)
        ((P.core_memLp hh_core).toLp h) = 0 :=
    P.stronglyLocal (P.core_memLp hχ_core) (P.core_memLp hh_core)
      (P.core_inDomain hχ_core).inDirichletDomain (P.core_inDomain hh_core).inDirichletDomain
      ⟨1, V, hV_open, hKV, hχ_one⟩
  rw [P.dirichletForm_eq_neg_integral_mul_generator hχ_core hh_core, neg_eq_zero] at hdir_zero
  have hmul_eq : (fun x ↦ χ x * P.generator h x) = P.generator h := by
    ext x
    by_cases hx : x ∈ tsupport h
    · rw [hχ_one x (hKV hx), one_mul]
    · rw [P.generator_eq_zero_of_notMem_tsupport hh_smooth hx, mul_zero]
  rwa [hmul_eq] at hdir_zero

/-- For `f, g ∈ C_c^∞(M)`, `∫ x, P.generator (f * g) x ∂μ = 0`. -/
theorem DiffusionSemigroup.integral_generator_mul_eq_zero
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [BorelSpace M]
    (P : DiffusionSemigroup I M μ) {f g : M → ℝ}
    (hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f) (hg_smooth : ContMDiff I 𝓘(ℝ) ∞ g)
    (hf_cpct : HasCompactSupport f) :
    ∫ x, P.generator (f * g) x ∂μ = 0 :=
  P.integral_generator_eq_zero_of_hasCompactSupport (hf_smooth.mul hg_smooth)
    hf_cpct.mul_right

/-- **Dirichlet integration by parts for `Γ` on `C_c^∞(M)`** (`f, g ∈ C_c^∞(M)`):
`∫ x, C.gamma f g x ∂μ = - ∫ x, f x * P.generator g x ∂μ`. -/
theorem FirstOrderDiffusionCalculus.integral_gamma_eq_neg_integral_mul_generator
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [BorelSpace M]
    {f g : M → ℝ}
    (hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f) (hg_smooth : ContMDiff I 𝓘(ℝ) ∞ g)
    (hf_cpct : HasCompactSupport f) (hg_cpct : HasCompactSupport g) :
    ∫ x, C.gamma f g x ∂μ = - ∫ x, f x * P.generator g x ∂μ := by
  let _ : IsLocallyFiniteMeasure μ := P.smoothMeasure.isLocallyFiniteMeasure
  have hf_core : f ∈ P.core := P.cc_mem_core hf_smooth hf_cpct
  have hg_core : g ∈ P.core := P.cc_mem_core hg_smooth hg_cpct
  have hL_int : Integrable (fun x ↦ P.generator (f * g) x) μ := by
    have hcpct : HasCompactSupport (P.generator (f * g)) :=
      HasCompactSupport.of_support_subset_isCompact (hf_cpct.mul_right).isCompact fun x hx ↦ by
        by_contra hnot
        exact hx (P.generator_eq_zero_of_notMem_tsupport (hf_smooth.mul hg_smooth) hnot)
    have hcont : Continuous (P.generator (f * g)) :=
      (P.generator_smooth (hf_smooth.mul hg_smooth)).continuous
    exact hcont.integrable_of_hasCompactSupport hcpct
  have hfLg_int : Integrable (fun x ↦ f x * P.generator g x) μ :=
    (P.core_memLp hf_core).integrable_mul (P.core_memLp (P.core_generator hg_core))
  have hgLf_int : Integrable (fun x ↦ g x * P.generator f x) μ :=
    (P.core_memLp hg_core).integrable_mul (P.core_memLp (P.core_generator hf_core))
  have hgamma_eq : (fun x ↦ C.gamma f g x) =
      fun x ↦ (1 / 2 : ℝ) *
        (P.generator (f * g) x - f x * P.generator g x - g x * P.generator f x) :=
    funext fun x ↦ C.gamma_eq_generator_formula hf_core hg_core x
  have hsub1 : ∫ x, (P.generator (f * g) x - f x * P.generator g x - g x * P.generator f x) ∂μ =
      ∫ x, (P.generator (f * g) x - f x * P.generator g x) ∂μ -
        ∫ x, g x * P.generator f x ∂μ :=
    integral_sub (hL_int.sub hfLg_int) hgLf_int
  have hsub2 : ∫ x, (P.generator (f * g) x - f x * P.generator g x) ∂μ =
      ∫ x, P.generator (f * g) x ∂μ - ∫ x, f x * P.generator g x ∂μ :=
    integral_sub hL_int hfLg_int
  have hsymm : ∫ x, g x * P.generator f x ∂μ = ∫ x, f x * P.generator g x ∂μ := by
    have h1 := P.integral_generator_mul_eq_left hg_core hf_core
    have h2 : ∫ x, P.generator g x * f x ∂μ = ∫ x, f x * P.generator g x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    exact h1.trans h2
  rw [hgamma_eq, integral_const_mul, hsub1, hsub2,
    P.integral_generator_mul_eq_zero hf_smooth hg_smooth hf_cpct, zero_sub, hsymm]
  ring

/-- **Dirichlet form representation on `C_c^∞(M)`**:
`dirichletForm P.l2Semigroup f g = ∫ x, C.gamma f g x ∂μ`. -/
theorem FirstOrderDiffusionCalculus.dirichletForm_eq_integral_gamma
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [BorelSpace M]
    {f g : M → ℝ}
    (hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f) (hg_smooth : ContMDiff I 𝓘(ℝ) ∞ g)
    (hf_cpct : HasCompactSupport f) (hg_cpct : HasCompactSupport g) :
    dirichletForm P.l2Semigroup
        ((P.core_memLp (P.cc_mem_core hf_smooth hf_cpct)).toLp f)
        ((P.core_memLp (P.cc_mem_core hg_smooth hg_cpct)).toLp g) =
      ∫ x, C.gamma f g x ∂μ := by
  rw [P.dirichletForm_eq_neg_integral_mul_generator
    (P.cc_mem_core hf_smooth hf_cpct) (P.cc_mem_core hg_smooth hg_cpct),
    C.integral_gamma_eq_neg_integral_mul_generator hf_smooth hg_smooth hf_cpct hg_cpct]

/-- Positivity of `P.semigroup t` on bounded nonnegative functions in `P.core`. -/
private lemma semigroup_nonneg_of_mem_core
    [I.Boundaryless] [BorelSpace M] {P : DiffusionSemigroup I M μ}
    {t : ℝ} (ht : 0 ≤ t) {h : M → ℝ} (hh : h ∈ P.core) (h0 : ∀ x, 0 ≤ h x)
    {B : ℝ} (hB : 0 < B) (h_le : ∀ x, h x ≤ B) :
    ∀ x : M, 0 ≤ P.semigroup t h x := by
  let _ : Measure.IsOpenPosMeasure μ := P.smoothMeasure.isOpenPosMeasure
  have hmeas : Measurable (B⁻¹ • h) :=
    (P.core_smooth hh).continuous.measurable.const_smul B⁻¹
  have hbounds : ∀ x, 0 ≤ (B⁻¹ • h) x ∧ (B⁻¹ • h) x ≤ 1 := fun x ↦ by
    refine ⟨mul_nonneg (inv_nonneg.2 hB.le) (h0 x), ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_one₀ hB]
    exact h_le x
  have hm_nonneg : ∀ x, 0 ≤ P.semigroup t (B⁻¹ • h) x :=
    fun x ↦ (P.markov ht hmeas hbounds x).1
  have hae_pos : 0 ≤ᵐ[μ] P.semigroup t h := by
    have h1 := P.l2Semigroup_ae_eq ht (P.core_memLp hh)
    have h2 := P.l2Semigroup_ae_eq ht (P.core_memLp (P.core_smul B⁻¹ hh))
    have htoLp : (P.core_memLp (P.core_smul B⁻¹ hh)).toLp (B⁻¹ • h) =
        B⁻¹ • (P.core_memLp hh).toLp h := by
      ext1
      filter_upwards [(P.core_memLp (P.core_smul B⁻¹ hh)).coeFn_toLp,
        Lp.coeFn_smul B⁻¹ ((P.core_memLp hh).toLp h), (P.core_memLp hh).coeFn_toLp] with x a b c
      simp only [a, b, Pi.smul_apply, c]
    rw [htoLp, map_smul] at h2
    filter_upwards [h1, h2, Lp.coeFn_smul B⁻¹ (P.l2Semigroup t ((P.core_memLp hh).toLp h))]
      with x hx1 hx2 hx3
    have hEq : B⁻¹ * P.semigroup t h x = P.semigroup t (B⁻¹ • h) x := by
      rw [← hx1, ← hx2, hx3, Pi.smul_apply, smul_eq_mul]
    have hmul : 0 ≤ B⁻¹ * P.semigroup t h x := hEq.symm ▸ hm_nonneg x
    exact nonneg_of_mul_nonneg_right hmul (inv_pos.2 hB)
  have hcont : Continuous (P.semigroup t h) := (P.core_smooth (P.core_semigroup ht hh)).continuous
  intro x
  by_contra hneg
  push Not at hneg
  set U := {y : M | P.semigroup t h y < 0}
  have hU_open : IsOpen U := isOpen_lt hcont continuous_const
  have hU_ne : U.Nonempty := ⟨x, hneg⟩
  have hU_null : μ U = 0 := measure_mono_null (fun y (hy : P.semigroup t h y < 0) ↦ not_le.2 hy)
    hae_pos
  exact hU_open.measure_ne_zero μ hU_ne hU_null

/-- Additivity of `P.semigroup t` on `P.core` everywhere on `M`. -/
private lemma semigroup_add_core
    [I.Boundaryless] [BorelSpace M] {P : DiffusionSemigroup I M μ}
    {t : ℝ} (ht : 0 ≤ t) {f g : M → ℝ} (hf : f ∈ P.core) (hg : g ∈ P.core) :
    P.semigroup t (f + g) = P.semigroup t f + P.semigroup t g := by
  let _ : Measure.IsOpenPosMeasure μ := P.smoothMeasure.isOpenPosMeasure
  have hae : P.semigroup t (f + g) =ᵐ[μ] P.semigroup t f + P.semigroup t g := by
    have htoLp : (P.core_memLp (P.core_add hf hg)).toLp (f + g) =
        (P.core_memLp hf).toLp f + (P.core_memLp hg).toLp g := by
      ext1
      filter_upwards [(P.core_memLp (P.core_add hf hg)).coeFn_toLp,
        Lp.coeFn_add ((P.core_memLp hf).toLp f) ((P.core_memLp hg).toLp g),
        (P.core_memLp hf).coeFn_toLp, (P.core_memLp hg).coeFn_toLp] with x a b c d
      simp only [a, b, Pi.add_apply, c, d]
    have h1 := P.l2Semigroup_ae_eq ht (P.core_memLp (P.core_add hf hg))
    have h2 := P.l2Semigroup_ae_eq ht (P.core_memLp hf)
    have h3 := P.l2Semigroup_ae_eq ht (P.core_memLp hg)
    rw [htoLp, map_add] at h1
    filter_upwards [h1, h2, h3,
      Lp.coeFn_add (P.l2Semigroup t ((P.core_memLp hf).toLp f))
        (P.l2Semigroup t ((P.core_memLp hg).toLp g))] with x a b c d
    rw [← a, d, Pi.add_apply, b, c, Pi.add_apply]
  have hc1 : Continuous (P.semigroup t (f + g)) :=
    (P.core_smooth (P.core_semigroup ht (P.core_add hf hg))).continuous
  have hc2 : Continuous (P.semigroup t f + P.semigroup t g) :=
    (P.core_smooth (P.core_semigroup ht hf)).continuous.add
      (P.core_smooth (P.core_semigroup ht hg)).continuous
  exact (hc1.ae_eq_iff_eq μ hc2).1 hae

private lemma semigroup_smul_core
    [I.Boundaryless] [BorelSpace M] {P : DiffusionSemigroup I M μ}
    {t : ℝ} (ht : 0 ≤ t) (c : ℝ) {f : M → ℝ} (hf : f ∈ P.core) :
    P.semigroup t (c • f) = c • P.semigroup t f := by
  let _ : Measure.IsOpenPosMeasure μ := P.smoothMeasure.isOpenPosMeasure
  have hae : P.semigroup t (c • f) =ᵐ[μ] c • P.semigroup t f := by
    have htoLp : (P.core_memLp (P.core_smul c hf)).toLp (c • f) =
        c • (P.core_memLp hf).toLp f := by
      ext1
      filter_upwards [(P.core_memLp (P.core_smul c hf)).coeFn_toLp,
        Lp.coeFn_smul c ((P.core_memLp hf).toLp f), (P.core_memLp hf).coeFn_toLp] with x a b d
      simp only [a, b, Pi.smul_apply, d]
    have h1 := P.l2Semigroup_ae_eq ht (P.core_memLp (P.core_smul c hf))
    have h2 := P.l2Semigroup_ae_eq ht (P.core_memLp hf)
    rw [htoLp, map_smul] at h1
    filter_upwards [h1, h2, Lp.coeFn_smul c (P.l2Semigroup t ((P.core_memLp hf).toLp f))]
      with x a b d
    rw [← a, d, Pi.smul_apply, b, Pi.smul_apply]
  have hc1 : Continuous (P.semigroup t (c • f)) :=
    (P.core_smooth (P.core_semigroup ht (P.core_smul c hf))).continuous
  have hc2 : Continuous (c • P.semigroup t f) :=
    continuous_const.smul (P.core_smooth (P.core_semigroup ht hf)).continuous
  exact (hc1.ae_eq_iff_eq μ hc2).1 hae

/-- **Pointwise nonnegativity of the carré du champ**: for all `f ∈ C^∞(M)` and `x ∈ M`,
`0 ≤ C.gamma f f x`. -/
theorem FirstOrderDiffusionCalculus.gamma_self_nonneg
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [BorelSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    0 ≤ C.gamma f f x := by
  obtain ⟨g, hg_smooth, hg_cpct, _, hdg⟩ :=
    exists_contMDiff_hasCompactSupport_mvfderiv_eq I x (mvfderiv I f x)
  obtain ⟨χ, hχ_smooth, hχ_cpct, hχ_range, V, hV_open, hKV, hχ_one⟩ :=
    exists_contMDiff_hasCompactSupport_eq_one_nhds I hg_cpct.isCompact
  have hχg : χ * g = g := by
    ext y
    by_cases hy : y ∈ tsupport g
    · rw [Pi.mul_apply, hχ_one y (hKV hy), one_mul]
    · rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hχ_core : χ ∈ P.core := P.cc_mem_core hχ_smooth hχ_cpct
  have hg_core : g ∈ P.core := P.cc_mem_core hg_smooth hg_cpct
  have hχ2_core : χ * χ ∈ P.core := P.core_mul hχ_core hχ_core
  have hg2_core : g * g ∈ P.core := P.core_mul hg_core hg_core
  have hχ_bounds : ∀ y, 0 ≤ (χ * χ) y ∧ (χ * χ) y ≤ 1 := fun y ↦ by
    have hy := hχ_range (mem_range_self y)
    refine ⟨mul_nonneg hy.1 hy.1, ?_⟩
    rw [Pi.mul_apply]
    nlinarith [hy.1, hy.2]
  have hχ2_meas : Measurable (χ * χ) :=
    (hχ_smooth.continuous.mul hχ_smooth.continuous).measurable
  have hquot_nonneg : ∀ t > 0,
      0 ≤ (1 / (2 * t)) * (P.semigroup t (g * g) x - P.semigroup t g x * P.semigroup t g x) := by
    intro t ht
    have hPχ2_le : P.semigroup t (χ * χ) x ≤ 1 := (P.markov ht.le hχ2_meas hχ_bounds x).2
    let a := -(P.semigroup t g x)
    let h := (a • χ + g) * (a • χ + g)
    have hsmul_a : ContMDiff I 𝓘(ℝ) ∞ (a • χ) :=
      (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := a)).smul hχ_smooth
    have hh_smooth : ContMDiff I 𝓘(ℝ) ∞ h := (hsmul_a.add hg_smooth).mul (hsmul_a.add hg_smooth)
    have hh_cpct : HasCompactSupport h :=
      ((hχ_cpct.smul_left).add hg_cpct).mul_left
    have hh_core : h ∈ P.core := P.cc_mem_core hh_smooth hh_cpct
    obtain ⟨B, hB_le⟩ := hh_cpct.isCompact.bddAbove_image hh_smooth.continuous.continuousOn
    have hB_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hh_bounds : ∀ y, 0 ≤ h y ∧ h y ≤ max B 1 := by
      intro y
      refine ⟨mul_self_nonneg _, ?_⟩
      by_cases hy : y ∈ tsupport h
      · exact (hB_le (mem_image_of_mem h hy)).trans (le_max_left B 1)
      · rw [image_eq_zero_of_notMem_tsupport hy]
        exact hB_pos.le
    have hPh_nonneg : 0 ≤ P.semigroup t h x :=
      semigroup_nonneg_of_mem_core ht.le hh_core (fun y ↦ (hh_bounds y).1) hB_pos
        (fun y ↦ (hh_bounds y).2) x
    have hh_expand : h = (a * a) • (χ * χ) + ((2 * a) • g + g * g) := by
      ext y
      have hmul : χ y * g y = g y := congrFun hχg y
      simp only [h, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      calc (a * χ y + g y) * (a * χ y + g y)
          = a * a * (χ y * χ y) + 2 * a * (χ y * g y) + g y * g y := by ring
        _ = a * a * (χ y * χ y) + (2 * a * g y + g y * g y) := by rw [hmul]; ring
    rw [hh_expand, semigroup_add_core ht.le (P.core_smul (a * a) hχ2_core)
      (P.core_add (P.core_smul (2 * a) hg_core) hg2_core),
      semigroup_smul_core ht.le (a * a) hχ2_core,
      semigroup_add_core ht.le (P.core_smul (2 * a) hg_core) hg2_core,
      semigroup_smul_core ht.le (2 * a) hg_core] at hPh_nonneg
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hPh_nonneg
    have hdiff_nonneg : 0 ≤ P.semigroup t (g * g) x - P.semigroup t g x * P.semigroup t g x := by
      have ha_sq : a * a * P.semigroup t (χ * χ) x ≤ a * a :=
        mul_le_of_le_one_right (mul_self_nonneg a) hPχ2_le
      dsimp only [a] at hPh_nonneg ha_sq
      linarith
    exact mul_nonneg (by positivity) hdiff_nonneg
  have hg_nonneg : 0 ≤ C.gamma g g x :=
    ge_of_tendsto ((semigroupCarreDuChampTendsto_def P.semigroup g g (C.gamma g g)).1
      (C.tendsto_core hg_core hg_core) x)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ hquot_nonneg t ht)
  have hjet := C.gamma_jet_mvfderiv hg_smooth hf hg_smooth hf hdg hdg
  exact hjet ▸ hg_nonneg

/-- **Cauchy–Schwarz inequality for the carré du champ**:
`C.gamma f g x ^ 2 ≤ C.gamma f f x * C.gamma g g x`. -/
theorem FirstOrderDiffusionCalculus.sq_gamma_le_mul_gamma
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [BorelSpace M]
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : M) :
    C.gamma f g x ^ 2 ≤ C.gamma f f x * C.gamma g g x := by
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * C.gamma f f x + 2 * t * C.gamma f g x + C.gamma g g x := by
    intro t
    have hsmul : ContMDiff I 𝓘(ℝ) ∞ (t • f) :=
      (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := t)).smul hf
    have htfg : ContMDiff I 𝓘(ℝ) ∞ (t • f + g) := hsmul.add hg
    have hnn := C.gamma_self_nonneg htfg x
    have h1 : C.gamma (t • f) (t • f) x = t * (t * C.gamma f f x) := by
      rw [C.gamma_smul_left t hf hsmul, Pi.smul_apply, smul_eq_mul,
        C.gamma_smul_right t hf hf, Pi.smul_apply, smul_eq_mul]
    have h2 : C.gamma (t • f) g x = t * C.gamma f g x := by
      rw [C.gamma_smul_left t hf hg, Pi.smul_apply, smul_eq_mul]
    have h3 : C.gamma g (t • f) x = t * C.gamma f g x := by
      rw [C.gamma_smul_right t hg hf, Pi.smul_apply, smul_eq_mul, C.gamma_symm hg hf]
    rw [C.gamma_add_left hsmul hg htfg, Pi.add_apply,
      C.gamma_add_right hsmul hsmul hg,
      C.gamma_add_right hg hsmul hg, Pi.add_apply, Pi.add_apply, h1, h2, h3] at hnn
    linarith
  have hdisc := discrim_le_zero (a := C.gamma f f x) (b := 2 * C.gamma f g x) (c := C.gamma g g x)
    fun t ↦ by
      have h := hq t
      linarith
  rw [discrim] at hdisc
  linarith

end GeneratorAndIBP

/-! ### 3. Information-theoretic monotonicity & entropy dissipation (Subsections 2.4–2.5) -/

section InformationDissipation

/-- **Mutual information monotonicity along a Markov kernel (`\eqref{eq:MI-monotone}`).** If
`ρ : Measure (U × M)` is a joint probability law and `κ : Kernel M M` is a Markov kernel
(representing `x ↦ P_t(x, ·)`), pushing the second coordinate forward along `κ` (via
`(Kernel.id ∥ₖ κ) ∘ₘ ρ`) does not increase mutual information. -/
theorem mutualInfo_diffusion_monotone {U M : Type*} [MeasurableSpace U] [MeasurableSpace M]
    (ρ : Measure (U × M)) [IsProbabilityMeasure ρ]
    (κ : Kernel M M) [IsMarkovKernel κ] :
    InformationTheory.mutualInfo ((Kernel.id ∥ₖ κ) ∘ₘ ρ) ≤ InformationTheory.mutualInfo ρ := by
  have hfst : ((Kernel.id ∥ₖ κ) ∘ₘ ρ).fst = ρ.fst := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _),
      Measure.fst_apply hs]
    have hfun : (fun p : U × M ↦ ((Kernel.id : Kernel U U) ∥ₖ κ) p (Prod.fst ⁻¹' s)) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ∘ Prod.fst := by
      ext ⟨u, m⟩
      rw [Function.comp_apply, Kernel.parallelComp_apply]
      have hpre : Prod.fst ⁻¹' s = (s ×ˢ (Set.univ : Set M)) := by
        ext ⟨a, b⟩
        simp
      rw [hpre, Measure.prod_prod, Kernel.id_apply, Measure.dirac_apply' u hs]
      by_cases hu : u ∈ s <;> simp [hu, measure_univ]
    rw [hfun, lintegral_comp (measurable_const.indicator hs) measurable_fst,
      lintegral_indicator hs, setLIntegral_one, Measure.map_apply measurable_fst hs]
  have hsnd : ((Kernel.id ∥ₖ κ) ∘ₘ ρ).snd = κ ∘ₘ ρ.snd := by
    ext t ht
    rw [Measure.snd_apply ht, Measure.bind_apply (measurable_snd ht) (Kernel.aemeasurable _),
      Measure.bind_apply ht κ.aemeasurable]
    have hfun : (fun p : U × M ↦ ((Kernel.id : Kernel U U) ∥ₖ κ) p (Prod.snd ⁻¹' t)) =
        (fun m ↦ κ m t) ∘ Prod.snd := by
      ext ⟨u, m⟩
      rw [Function.comp_apply, Kernel.parallelComp_apply]
      have hpre : Prod.snd ⁻¹' t = ((Set.univ : Set U) ×ˢ t) := by
        ext ⟨a, b⟩
        simp
      rw [hpre, Measure.prod_prod, Kernel.id_apply]
      simp
    rw [hfun, lintegral_comp (Kernel.measurable_coe κ ht) measurable_snd]
    rfl
  have hprod : ((Kernel.id ∥ₖ κ) ∘ₘ ρ).fst.prod ((Kernel.id ∥ₖ κ) ∘ₘ ρ).snd =
      (Kernel.id ∥ₖ κ) ∘ₘ (ρ.fst.prod ρ.snd) := by
    rw [hfst, hsnd]
    ext A hA
    rw [Measure.prod_apply hA, Measure.bind_apply hA (Kernel.aemeasurable _),
      lintegral_prod _ (Kernel.measurable_coe _ hA).aemeasurable]
    refine lintegral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Measure.bind_apply (measurable_prodMk_left hA) κ.aemeasurable]
    have hcomp : ∀ m : M, ((Kernel.id : Kernel U U) ∥ₖ κ) (u, m) A = κ m (Prod.mk u ⁻¹' A) :=
      fun m ↦ by
        rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_apply hA]
        change ∫⁻ (x : U), (κ m) (Prod.mk x ⁻¹' A) ∂Measure.dirac u = (κ m) (Prod.mk u ⁻¹' A)
        exact lintegral_dirac' u (measurable_measure_prodMk_left hA)
    simp_rw [hcomp]
  rw [InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def, hprod]
  exact InformationTheory.klDiv_comp_right_le ρ (ρ.fst.prod ρ.snd) (Kernel.id ∥ₖ κ)

/-- Binary Shannon entropy `h(p) = -(p log p + (1 - p) log (1 - p))`. -/
def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Unfolding lemma for `binaryEntropy`. -/
theorem binaryEntropy_def :
    binaryEntropy = fun p : ℝ ↦ -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  rfl

/-- Pointwise evaluation of `binaryEntropy`. -/
@[simp]
theorem binaryEntropy_apply (p : ℝ) :
    binaryEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  rfl

/-- Smoothness of `binaryEntropy` on `(0, 1)`. -/
theorem contDiffOn_binaryEntropy {n : ℕ∞} : ContDiffOn ℝ n binaryEntropy (Ioo 0 1) := by
  have h1 : ContDiffOn ℝ n (fun p : ℝ ↦ p * Real.log p) (Ioo 0 1) :=
    contDiffOn_id.mul (contDiffOn_log.mono fun p hp ↦ hp.1.ne')
  have h2 : ContDiffOn ℝ n (fun p : ℝ ↦ (1 - p) * Real.log (1 - p)) (Ioo 0 1) :=
    (contDiffOn_const.sub contDiffOn_id).mul
      (contDiffOn_log.comp (contDiffOn_const.sub contDiffOn_id) fun p hp ↦ sub_ne_zero.2 hp.2.ne')
  exact (h1.add h2).neg

/-- Derivative of `binaryEntropy` on `p ∈ (0, 1)`: `h'(p) = log((1 - p) / p)`. -/
theorem hasDerivAt_binaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binaryEntropy (Real.log ((1 - p) / p)) p := by
  have hp_ne : p ≠ 0 := hp0.ne'
  have hq_pos : 0 < 1 - p := sub_pos.2 hp1
  have hq_ne : 1 - p ≠ 0 := hq_pos.ne'
  have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log p + p * p⁻¹) p :=
    (hasDerivAt_id p).mul (hasDerivAt_log hp_ne)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1))) p := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
    exact hsub.mul ((hasDerivAt_log hq_ne).comp p hsub)
  have hsum : HasDerivAt binaryEntropy
      (-(1 * Real.log p + p * p⁻¹ + ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1)))))
      p := (hd1.add hd2).neg
  have hval : -(1 * Real.log p + p * p⁻¹ +
      ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1)))) = Real.log ((1 - p) / p) := by
    rw [Real.log_div hq_ne hp_ne, mul_inv_cancel₀ hp_ne, ← mul_assoc, mul_inv_cancel₀ hq_ne]
    ring
  rwa [hval] at hsum

/-- Derivative of `φ(p) = log ((1 - p) / p)` on `p ∈ (0, 1)`: `φ'(p) = -(p * (1 - p))⁻¹`. -/
theorem hasDerivAt_log_one_sub_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q : ℝ ↦ Real.log ((1 - q) / q)) (-(1 / (p * (1 - p)))) p := by
  have hp_ne : p ≠ 0 := hp0.ne'
  have hq_pos : 0 < 1 - p := sub_pos.2 hp1
  have hq_ne : 1 - p ≠ 0 := hq_pos.ne'
  have hsub : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
  have hdiv : HasDerivAt (fun q : ℝ ↦ (1 - q) / q) (((-1) * p - (1 - p) * 1) / p ^ 2) p :=
    hsub.div (hasDerivAt_id p) hp_ne
  have hlog : HasDerivAt (fun q : ℝ ↦ Real.log ((1 - q) / q))
      ((((-1) * p - (1 - p) * 1) / p ^ 2) / ((1 - p) / p)) p :=
    hdiv.log (div_pos hq_pos hp0).ne'
  have hval : (((-1) * p - (1 - p) * 1) / p ^ 2) / ((1 - p) / p) = -(1 / (p * (1 - p))) := by
    field_simp [hp_ne, hq_ne]
    ring
  rwa [hval] at hlog

/-- Extending a smooth function defined on a closed interval `[a, b] ⊂ (0, 1)` to a globally smooth
function on `ℝ` via a smooth cutoff supported inside `(0, 1)`. -/
private lemma exists_contDiff_eqOn_Icc_Ioo
    {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 1) (_hab : a ≤ b)
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 1)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧ ∀ p ∈ U, F p = f p := by
  set a' := a / 2
  set b' := (b + 1) / 2
  set a'' := 3 * a / 4
  set b'' := (3 * b + 1) / 4
  have ha'0 : 0 < a' := by dsimp [a']; linarith
  have ha'a'' : a' < a'' := by dsimp [a', a'']; linarith
  have ha''a : a'' < a := by dsimp [a'']; linarith
  have hbb'' : b < b'' := by dsimp [b'']; linarith
  have hb''b' : b'' < b' := by dsimp [b', b'']; linarith
  have hb'1 : b' < 1 := by dsimp [b']; linarith
  obtain ⟨χ, hχ_smooth, _, hχ_supp, hχ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (E := ℝ) (n := (⊤ : ℕ∞))
      isOpen_Ioo isClosed_Icc (Icc_subset_Ioo ha'a'' hb''b')
  let F : ℝ → ℝ := fun p ↦ if p ∈ Ioo (0 : ℝ) 1 then χ p * f p else 0
  have hF_smooth : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp01 : p ∈ Ioo (0 : ℝ) 1
    · have hev : F =ᶠ[𝓝 p] fun q ↦ χ q * f q := by
        filter_upwards [isOpen_Ioo.mem_nhds hp01] with q hq
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hq hnot
      have hf_at : ContDiffAt ℝ ∞ f p :=
        hf.contDiffAt (isOpen_Ioo.mem_nhds hp01)
      have hχ_at : ContDiffAt ℝ ∞ χ p := hχ_smooth.contDiffAt
      exact (hχ_at.mul hf_at).congr_of_eventuallyEq hev
    · have hp_not_mem : p ∉ Icc a' b' := fun h ↦ hp01 ⟨ha'0.trans_le h.1, h.2.trans_lt hb'1⟩
      have hev : F =ᶠ[𝓝 p] (0 : ℝ → ℝ) := by
        filter_upwards [(isClosed_Icc (a := a') (b := b')).isOpen_compl.mem_nhds hp_not_mem]
          with q hq
        have hq_not : q ∉ Ioo a' b' := fun h ↦ hq ⟨h.1.le, h.2.le⟩
        rw [← hχ_supp, notMem_support] at hq_not
        simp only [F, Pi.zero_apply]
        split_ifs <;> simp [hq_not]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  refine ⟨F, hF_smooth, Ioo a'' b'', isOpen_Ioo, Icc_subset_Ioo ha''a hbb'', fun p hp ↦ ?_⟩
  have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨(ha'0.trans ha'a'').trans hp.1, hp.2.trans (hb''b'.trans hb'1)⟩
  have hp_one : χ p = 1 := (hχ_one p).1 ⟨hp.1.le, hp.2.le⟩
  change (if p ∈ Ioo (0 : ℝ) 1 then χ p * f p else 0) = f p
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hp01 hnot, hp_one, one_mul]

section DiffusionEntropyIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

/-- **Information dissipation identity for conditional entropy (`\eqref{eq:ID-identity}`):** for a
smooth time-dependent diffusion solution `u : ℝ → M → ℝ` (jointly continuous near `t₀` and
smooth in `x`) satisfying `0 < u s x < 1`, `∂_s u s x = P.generator (u t₀) x` at `t₀` with a
locally Lipschitz bound in `s`,
`(d/dt) ∫ x, binaryEntropy (u s x) ∂μ` equals
`+ ∫ x, C.gamma (u t₀) (u t₀) x / (u t₀ x * (1 - u t₀ x)) ∂μ`.
Note the positive sign on the right-hand side (`H(B | Y_t)` increases along diffusion), resolving
the sign typo in `main.tex` line 555. -/
theorem hasDerivAt_conditionalEntropy_diffusion
    [I.Boundaryless] [IsFiniteMeasure μ]
    {u : ℝ → M → ℝ} {t₀ : ℝ} {s₀ : Set ℝ} (hs₀ : s₀ ∈ 𝓝 t₀)
    (hu_cont_joint : Continuous (Function.uncurry u))
    (hu_smooth : ∀ s, ContMDiff I 𝓘(ℝ) ∞ (u s))
    (hu_range : ∀ s x, u s x ∈ Ioo (0 : ℝ) 1)
    (hu_deriv : ∀ x, HasDerivAt (fun s ↦ u s x) (P.generator (u t₀) x) t₀)
    {bound : M → ℝ} (h_lip : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs (bound x)) (u · x) s₀)
    (bound_int : Integrable bound μ) :
    HasDerivAt (fun s ↦ ∫ x, binaryEntropy (u s x) ∂μ)
      (∫ x, C.gamma (u t₀) (u t₀) x / (u t₀ x * (1 - u t₀ x)) ∂μ) t₀ := by
  have hu_cont : ∀ s, Continuous (fun x ↦ binaryEntropy (u s x)) := fun s ↦
    (contDiffOn_binaryEntropy (n := (⊤ : ℕ∞))).continuousOn.comp_continuous
      (hu_smooth s).continuous (hu_range s)
  have hu_int0 : Integrable (fun x ↦ binaryEntropy (u t₀ x)) μ :=
    (hu_cont t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 hs₀
  let K_s := Icc (t₀ - δ / 2) (t₀ + δ / 2)
  have hK_sub : K_s ⊆ s₀ := fun s hs ↦ hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hK_mem : K_s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hK_cpct : IsCompact (K_s ×ˢ (Set.univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hKM_ne : (K_s ×ˢ (Set.univ : Set M)).Nonempty ∨ IsEmpty M := by
    by_cases hM : Nonempty M
    · obtain ⟨x₀⟩ := hM
      exact Or.inl ⟨(t₀, x₀), ⟨⟨by linarith, by linarith⟩, mem_univ x₀⟩⟩
    · exact Or.inr (not_nonempty_iff.1 hM)
  rcases hKM_ne with hne | hempty
  · obtain ⟨⟨s_min, x_min⟩, hmin_mem, hmin_le⟩ :=
      hK_cpct.exists_isMinOn hne hu_cont_joint.continuousOn
    obtain ⟨⟨s_max, x_max⟩, hmax_mem, hmax_le⟩ :=
      hK_cpct.exists_isMaxOn hne hu_cont_joint.continuousOn
    set a := u s_min x_min
    set b := u s_max x_max
    have ha_pos : 0 < a := (hu_range s_min x_min).1
    have hb_lt : b < 1 := (hu_range s_max x_max).2
    have hab : a ≤ b := isMinOn_iff.1 hmin_le (s_max, x_max) hmax_mem
    have h_ab : ∀ s ∈ K_s, ∀ x : M, u s x ∈ Icc a b := fun s hs x ↦
      ⟨isMinOn_iff.1 hmin_le (s, x) ⟨hs, mem_univ x⟩,
       isMaxOn_iff.1 hmax_le (s, x) ⟨hs, mem_univ x⟩⟩
    let φ : ℝ → ℝ := fun p ↦ Real.log ((1 - p) / p)
    have hφ_cont : ContinuousOn φ (Icc a b) := by
      refine ContinuousOn.log ?_ fun p hp ↦ ?_
      · exact (continuousOn_const.sub continuousOn_id).div continuousOn_id
          fun p hp ↦ (ha_pos.trans_le hp.1).ne'
      · exact div_ne_zero (sub_pos.2 (hp.2.trans_lt hb_lt)).ne' (ha_pos.trans_le hp.1).ne'
    obtain ⟨L_φ, hL_φ_le⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
      (continuous_abs.continuousOn.comp hφ_cont (mapsTo_image _ _))
    set C_lip : ℝ := max L_φ 0
    have hC_lip_nonneg : 0 ≤ C_lip := le_max_right L_φ 0
    have h_ent_lip : ∀ᵐ x ∂μ,
        LipschitzOnWith (Real.nnabs (C_lip * |bound x|)) (fun s ↦ binaryEntropy (u s x)) K_s := by
      filter_upwards [h_lip] with x hx
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      have hdiff_seg : ∀ r ∈ Icc a b, HasDerivAt binaryEntropy (φ r) r := fun r hr ↦
        hasDerivAt_binaryEntropy (ha_pos.trans_le hr.1) (hr.2.trans_lt hb_lt)
      have hmvt : ‖binaryEntropy (u s x) - binaryEntropy (u t x)‖ ≤
          C_lip * ‖u s x - u t x‖ := by
        have hconv : Convex ℝ (Icc a b) := convex_Icc a b
        have hd_on : ∀ r ∈ Icc a b, HasDerivWithinAt binaryEntropy (φ r) (Icc a b) r :=
          fun r hr ↦ (hdiff_seg r hr).hasDerivWithinAt
        exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd_on
          (fun r hr ↦ by
            rw [Real.norm_eq_abs]
            exact (hL_φ_le (mem_image_of_mem (abs ∘ φ) hr)).trans (le_max_left L_φ 0))
          (h_ab t ht x) (h_ab s hs x)
      have hux : dist (u s x) (u t x) ≤ (Real.nnabs (bound x) : ℝ) * dist s t :=
        hx.dist_le_mul s (hK_sub hs) t (hK_sub ht)
      have hnn : ((Real.nnabs (C_lip * |bound x|) : ℝ≥0) : ℝ) = C_lip * |bound x| := by
        rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg hC_lip_nonneg (abs_nonneg _))]
      rw [Real.dist_eq, hnn, mul_assoc]
      change ‖binaryEntropy (u s x) - binaryEntropy (u t x)‖ ≤ C_lip * (|bound x| * dist s t)
      refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hC_lip_nonneg)
      simpa [Real.dist_eq, Real.coe_nnabs] using hux
    have hF_meas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (fun x ↦ binaryEntropy (u s x)) μ :=
      Eventually.of_forall fun s ↦ (hu_cont s).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (fun x ↦ φ (u t₀ x) * P.generator (u t₀) x) μ := by
      have hφ_cont_open : ContinuousOn φ (Ioo 0 1) :=
        ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div continuousOn_id
          fun p hp ↦ hp.1.ne') fun p hp ↦ div_ne_zero (sub_pos.2 hp.2).ne' hp.1.ne'
      have hφ_u : Continuous (fun x ↦ φ (u t₀ x)) :=
        hφ_cont_open.comp_continuous (hu_smooth t₀).continuous (hu_range t₀)
      exact (hφ_u.mul (P.generator_smooth (hu_smooth t₀)).continuous).aestronglyMeasurable
    have h_diff_pt : ∀ᵐ x ∂μ, HasDerivAt (fun s ↦ binaryEntropy (u s x))
        (φ (u t₀ x) * P.generator (u t₀) x) t₀ :=
      Eventually.of_forall fun x ↦ by
        have hcomp : HasDerivAt (binaryEntropy ∘ fun s ↦ u s x)
            (φ (u t₀ x) * P.generator (u t₀) x) t₀ :=
          (hasDerivAt_binaryEntropy (hu_range t₀ x).1 (hu_range t₀ x).2).comp t₀ (hu_deriv x)
        exact hcomp
    have h_param := hasDerivAt_integral_of_dominated_loc_of_lip hK_mem hF_meas hu_int0 hF'_meas
      h_ent_lip (bound_int.abs.const_mul C_lip) h_diff_pt
    have hφ_smooth : ContDiffOn ℝ ∞ φ (Ioo 0 1) := by
      have hsub : ContDiffOn ℝ ∞ (fun p : ℝ ↦ (1 - p) / p) (Ioo 0 1) :=
        (contDiffOn_const.sub contDiffOn_id).div contDiffOn_id fun p hp ↦ hp.1.ne'
      exact ContDiffOn.log hsub fun p hp ↦ div_ne_zero (sub_pos.2 hp.2).ne' hp.1.ne'
    obtain ⟨Φ, hΦ_smooth, U, hU_open, hIcc_sub_U, hΦ_eq⟩ :=
      exists_contDiff_eqOn_Icc_Ioo ha_pos hb_lt hab hφ_smooth
    have ht₀_K : t₀ ∈ K_s := ⟨by linarith, by linarith⟩
    have hΦ_comp : (fun x ↦ Φ (u t₀ x)) = fun x ↦ φ (u t₀ x) := funext fun x ↦
      hΦ_eq (u t₀ x) (hIcc_sub_U (h_ab t₀ ht₀_K x))
    have hΦ_deriv : ∀ x : M, deriv Φ (u t₀ x) = -(1 / (u t₀ x * (1 - u t₀ x))) := by
      intro x
      have hx_mem : u t₀ x ∈ U := hIcc_sub_U (h_ab t₀ ht₀_K x)
      have hev : Φ =ᶠ[𝓝 (u t₀ x)] φ :=
        Filter.eventually_of_mem (hU_open.mem_nhds hx_mem) hΦ_eq
      rw [hev.deriv_eq]
      exact (hasDerivAt_log_one_sub_div (hu_range t₀ x).1 (hu_range t₀ x).2).deriv
    have h_ibp : ∫ x, φ (u t₀ x) * P.generator (u t₀) x ∂μ =
        - ∫ x, C.gamma (Φ ∘ u t₀) (u t₀) x ∂μ := by
      have hsub_int : (fun x ↦ φ (u t₀ x) * P.generator (u t₀) x) =
          fun x ↦ (Φ ∘ u t₀) x * P.generator (u t₀) x := by
        ext x
        rw [Function.comp_apply, congrFun hΦ_comp x]
      have h := C.integral_gamma_eq_neg_integral_mul_generator
        (hΦ_smooth.comp_contMDiff (hu_smooth t₀)) (hu_smooth t₀)
        (HasCompactSupport.of_compactSpace _) (HasCompactSupport.of_compactSpace _)
      have hneg := congrArg Neg.neg h.symm
      rw [neg_neg] at hneg
      rw [hsub_int, hneg]
    have h_chain : (fun x ↦ C.gamma (Φ ∘ u t₀) (u t₀) x) =
        fun x ↦ -(1 / (u t₀ x * (1 - u t₀ x))) * C.gamma (u t₀) (u t₀) x := by
      have hcg := C.gamma_chain_left hΦ_smooth (hu_smooth t₀) (hu_smooth t₀)
      ext x
      have hx := congrFun hcg x
      exact hx.trans (by simp [Function.comp_apply, Pi.mul_apply, hΦ_deriv x])
    have h_eq : ∫ x, φ (u t₀ x) * P.generator (u t₀) x ∂μ =
        ∫ x, C.gamma (u t₀) (u t₀) x / (u t₀ x * (1 - u t₀ x)) ∂μ := by
      rw [h_ibp, h_chain]
      have hneg_eq : (fun x ↦ -(1 / (u t₀ x * (1 - u t₀ x))) * C.gamma (u t₀) (u t₀) x) =
          fun x ↦ -(C.gamma (u t₀) (u t₀) x / (u t₀ x * (1 - u t₀ x))) := by
        ext x
        ring
      rw [hneg_eq, integral_neg, neg_neg]
    rw [h_eq] at h_param
    exact h_param.2
  · have hzero : (fun s : ℝ ↦ ∫ x, binaryEntropy (u s x) ∂μ) = fun _ ↦ 0 := by
      ext s
      exact integral_of_isEmpty
    have hzero_rhs : ∫ x, C.gamma (u t₀) (u t₀) x / (u t₀ x * (1 - u t₀ x)) ∂μ = 0 :=
      integral_of_isEmpty
    rw [hzero, hzero_rhs]
    exact hasDerivAt_const t₀ (0 : ℝ)

/-- **Mutual information dissipation rate (`\eqref{eq:ID-identity}`):** for `H(B) - H(B | Y_t)`,
the derivative is `- ∫ Γ(u_t) / (u_t (1 - u_t)) dμ ≤ 0`. -/
theorem hasDerivAt_mutualInfo_diffusion
    [I.Boundaryless] [IsFiniteMeasure μ]
    (H_B : ℝ) {u : ℝ → M → ℝ} {t₀ : ℝ} {s₀ : Set ℝ} (hs₀ : s₀ ∈ 𝓝 t₀)
    (hu_cont_joint : Continuous (Function.uncurry u))
    (hu_smooth : ∀ s, ContMDiff I 𝓘(ℝ) ∞ (u s))
    (hu_range : ∀ s x, u s x ∈ Ioo (0 : ℝ) 1)
    (hu_deriv : ∀ x, HasDerivAt (fun s ↦ u s x) (P.generator (u t₀) x) t₀)
    {bound : M → ℝ} (h_lip : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs (bound x)) (u · x) s₀)
    (bound_int : Integrable bound μ) :
    HasDerivAt (fun s ↦ H_B - ∫ x, binaryEntropy (u s x) ∂μ)
      (- ∫ x, C.gamma (u t₀) (u t₀) x / (u t₀ x * (1 - u t₀ x)) ∂μ) t₀ ∧
    - ∫ x, C.gamma (u t₀) (u t₀) x / (u t₀ x * (1 - u t₀ x)) ∂μ ≤ 0 := by
  have hd := (hasDerivAt_const t₀ H_B).sub
    (hasDerivAt_conditionalEntropy_diffusion C hs₀ hu_cont_joint hu_smooth hu_range hu_deriv
      h_lip bound_int)
  rw [zero_sub] at hd
  refine ⟨hd, ?_⟩
  rw [neg_nonpos]
  refine integral_nonneg fun x ↦ ?_
  have hden : 0 < u t₀ x * (1 - u t₀ x) :=
    mul_pos (hu_range t₀ x).1 (sub_pos.2 (hu_range t₀ x).2)
  exact div_nonneg (C.gamma_self_nonneg (hu_smooth t₀) x) hden.le

end DiffusionEntropyIdentity

end InformationDissipation

/-! ### 4. Intrinsic diffusion pseudo-distance `d_Γ` (Section 3.1) -/

section IntrinsicDiffusionEdist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

/-- Upper bound on a single test function difference `ENNReal.ofReal (u x - u y)` by
`intrinsicDiffusionEdist C x y`. -/
theorem test_le_intrinsicDiffusionEdist {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (huc : HasCompactSupport u)
    (hγ : ∀ᵐ z ∂μ, C.gamma u u z ≤ 1) (x y : M) :
    ENNReal.ofReal (u x - u y) ≤ intrinsicDiffusionEdist C x y := by
  rw [intrinsicDiffusionEdist_def]
  exact le_iSup₂_of_le u hu (le_iSup₂_of_le huc hγ le_rfl)

/-- Upper bound for `intrinsicDiffusionEdist C x y` from a uniform upper bound on all test
functions `u ∈ C_c^∞(M)` with `Γ(u, u) ≤ 1` a.e. -/
theorem intrinsicDiffusionEdist_le {x y : M} {b : ℝ≥0∞}
    (hb : ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → HasCompactSupport u →
      (∀ᵐ z ∂μ, C.gamma u u z ≤ 1) → ENNReal.ofReal (u x - u y) ≤ b) :
    intrinsicDiffusionEdist C x y ≤ b := by
  rw [intrinsicDiffusionEdist_def]
  exact iSup₂_le fun u hu ↦ iSup₂_le fun huc hγ ↦ hb u hu huc hγ

/-- Reflexivity of `d_Γ`: `d_Γ(x, x) = 0`. -/
@[simp]
theorem intrinsicDiffusionEdist_self (x : M) : intrinsicDiffusionEdist C x x = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine intrinsicDiffusionEdist_le C fun u _ _ _ ↦ ?_
  simp

private lemma intrinsicDiffusionEdist_le_swap (x y : M) :
    intrinsicDiffusionEdist C x y ≤ intrinsicDiffusionEdist C y x := by
  refine intrinsicDiffusionEdist_le C fun u hu huc hγ ↦ ?_
  have hneg_smooth : ContMDiff I 𝓘(ℝ) ∞ (-u) := hu.neg
  have hneg_cpct : HasCompactSupport (-u) := huc.neg
  have hneg_gamma : ∀ᵐ z ∂μ, C.gamma (-u) (-u) z ≤ 1 := by
    filter_upwards [hγ] with z hz
    rwa [C.gamma_neg_left hu hneg_smooth, Pi.neg_apply, C.gamma_neg_right hu hu, Pi.neg_apply,
      neg_neg]
  have hle := test_le_intrinsicDiffusionEdist C hneg_smooth hneg_cpct hneg_gamma y x
  simpa [Pi.neg_apply, sub_eq_add_neg, add_comm] using hle

/-- Symmetry of `d_Γ`: `d_Γ(x, y) = d_Γ(y, x)`. -/
theorem intrinsicDiffusionEdist_comm (x y : M) :
    intrinsicDiffusionEdist C x y = intrinsicDiffusionEdist C y x :=
  le_antisymm (intrinsicDiffusionEdist_le_swap C x y) (intrinsicDiffusionEdist_le_swap C y x)

/-- Triangle inequality for `d_Γ`: `d_Γ(x, z) ≤ d_Γ(x, y) + d_Γ(y, z)`. -/
theorem intrinsicDiffusionEdist_triangle (x y z : M) :
    intrinsicDiffusionEdist C x z ≤
      intrinsicDiffusionEdist C x y + intrinsicDiffusionEdist C y z := by
  refine intrinsicDiffusionEdist_le C fun u hu huc hγ ↦ ?_
  have hsum : u x - u z = (u x - u y) + (u y - u z) := by ring
  calc ENNReal.ofReal (u x - u z)
      = ENNReal.ofReal ((u x - u y) + (u y - u z)) := by rw [hsum]
    _ ≤ ENNReal.ofReal (u x - u y) + ENNReal.ofReal (u y - u z) := ENNReal.ofReal_add_le
    _ ≤ intrinsicDiffusionEdist C x y + intrinsicDiffusionEdist C y z :=
        add_le_add (test_le_intrinsicDiffusionEdist C hu huc hγ x y)
          (test_le_intrinsicDiffusionEdist C hu huc hγ y z)

/-- The `PseudoEMetricSpace M` structure induced by `intrinsicDiffusionEdist C`. -/
@[instance_reducible]
def intrinsicPseudoEMetricSpace : PseudoEMetricSpace M where
  edist := intrinsicDiffusionEdist C
  edist_self := intrinsicDiffusionEdist_self C
  edist_comm := intrinsicDiffusionEdist_comm C
  edist_triangle := intrinsicDiffusionEdist_triangle C

/-- Unfolding lemma for `edist` under `intrinsicPseudoEMetricSpace C`. -/
@[simp]
theorem intrinsicPseudoEMetricSpace_edist (x y : M) :
    @EDist.edist M (intrinsicPseudoEMetricSpace C).toEDist x y = intrinsicDiffusionEdist C x y := by
  rfl

end IntrinsicDiffusionEdist

end Papers.arxiv_2601_17166

end
