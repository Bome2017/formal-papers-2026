module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.EquilibriumSampling
public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Nonequilibrium Perturbations, Conjugate Responses, and Green–Kubo Theory (§3.1–3.2)

This module formalizes Sections 3.1–3.2 (`\label{sec:transport_coefficients}`, L537–798) of
`arXiv:2605.10507`:
1. Nonequilibrium perturbations $\mathcal{L}_\eta = \mathcal{L}_0 + \eta \widetilde{\mathcal{L}}$
   (Table 1), linear response $\alpha = \lim_{\eta \to 0} \eta^{-1} \mathbb{E}_{\pi_\eta}[R]$,
   and empirical NEMD regression derivatives.
2. Rigorous derivation of all four conjugate responses $S = \widetilde{\mathcal{L}}^\star 1$
   (Table 2) by Lebesgue and Gaussian integration by parts against `canonicalPositionMeasure` and
   `canonicalPhaseMeasure`, plus $\int S\,\mathrm{d}\pi = 0$.
3. Steady-state perturbative expansion, Green–Kubo semigroup-resolvent representation on
   $L_0^2(\pi)$, and the iterated weak-expansion identity with alternating $(-1)^j$ signs.

## Source correspondence & errata

* §3.1 (`\label{subsec:nemd_dynamics}`, L543–634): `perturbedGenerator`, Table 1 perturbations,
  `linearResponse`, `nemdTimeAvg`, `nemdFitDerivative`.
* §3.2 (`\label{subsec:linear_response_theory}`, L652–798): Table 2 conjugates and IBP duality,
  `linearResponse_of_density_expansion`, `greenKubo_semigroup_eq_resolvent`,
  `weakExpansion_one_step`, `weakExpansion_iterated`.
* **Errata**: Equations (L789), (L794), and (L796) omit the alternating sign `(-1)^j` / `(-1)^k`
  and (L796) prints operator power `k + 1` in the remainder instead of `k`
  (`weakExpansion_one_step`, `weakExpansion_iterated`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal InnerProductSpace Topology Interval

namespace Papers.arxiv_2605_10507

section NonequilibriumPerturbations

/-- Linear nonequilibrium generator perturbation $\mathcal{L}_\eta = \mathcal{L}_0 + \eta
\widetilde{\mathcal{L}}$. -/
def perturbedGenerator {F : Type*} [Add F] [SMul ℝ F] (L₀ Ltilde : F) (η : ℝ) : F :=
  L₀ + η • Ltilde

lemma perturbedGenerator_def {F : Type*} [Add F] [SMul ℝ F] (L₀ Ltilde : F) (η : ℝ) :
    perturbedGenerator L₀ Ltilde η = L₀ + η • Ltilde := rfl

@[simp, grind =] lemma perturbedGenerator_apply {X : Type*}
    (L₀ Ltilde : (X → ℝ) → (X → ℝ)) (η : ℝ) (φ : X → ℝ) (x : X) :
    perturbedGenerator L₀ Ltilde η φ x = L₀ φ x + η * Ltilde φ x := rfl

/-- Overdamped non-conservative force perturbation $\widetilde{\mathcal{L}}\varphi = F \cdot
\nabla\varphi$ (Table 1). -/
noncomputable def overdampedForcePert {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, F q i * coordPartial i φ q

lemma overdampedForcePert_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (φ : (Fin d → ℝ) → ℝ) :
    overdampedForcePert F φ = fun q ↦ ∑ i : Fin d, F q i * coordPartial i φ q := rfl

@[simp, grind =] lemma overdampedForcePert_apply {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    overdampedForcePert F φ q = ∑ i : Fin d, F q i * coordPartial i φ q := rfl

lemma overdampedForcePert_neg {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    overdampedForcePert (-F) φ q = -overdampedForcePert F φ q := by
  simp [overdampedForcePert_apply, Finset.sum_neg_distrib]

theorem overdampedForcePert_eq_vecFieldAct {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    {φ : (Fin d → ℝ) → ℝ} {q : Fin d → ℝ} (hφ : DifferentiableAt ℝ φ q) :
    overdampedForcePert F φ q = vecFieldAct F φ q :=
  (vecFieldAct_eq_sum_coordPartial hφ).symm

/-- Underdamped non-conservative force perturbation $\widetilde{\mathcal{L}}\varphi = F \cdot
\nabla_p\varphi$ (Table 1). -/
noncomputable def underdampedForcePert {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, F q i * coordPartial i (fun p' ↦ φ (q, p')) p

@[simp, grind =] lemma underdampedForcePert_apply {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    underdampedForcePert F φ q p =
      ∑ i : Fin d, F q i * coordPartial i (fun p' ↦ φ (q, p')) p := rfl

lemma underdampedForcePert_neg {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    underdampedForcePert (-F) φ q p = -underdampedForcePert F φ q p := by
  simp [underdampedForcePert_apply, Finset.sum_neg_distrib]

/-- Overdamped temperature-profile perturbation $\widetilde{\mathcal{L}}\varphi = \delta T
\Delta\varphi$ (Table 1). -/
noncomputable def overdampedTempPert {d : ℕ} (δT : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) : ℝ :=
  δT q * ∑ i : Fin d, coordPartial i (coordPartial i φ) q

@[simp, grind =] lemma overdampedTempPert_apply {d : ℕ} (δT : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    overdampedTempPert δT φ q = δT q * ∑ i : Fin d, coordPartial i (coordPartial i φ) q := rfl

/-- Underdamped temperature-profile perturbation $\widetilde{\mathcal{L}}\varphi = \gamma \delta T
\Delta_p\varphi$ (Table 1). -/
noncomputable def underdampedTempPert {d : ℕ} (γ : ℝ) (δT : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  γ * δT q * ∑ i : Fin d, coordPartial i (coordPartial i (fun p' ↦ φ (q, p'))) p

@[simp, grind =] lemma underdampedTempPert_apply {d : ℕ} (γ : ℝ) (δT : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    underdampedTempPert γ δT φ q p =
      γ * δT q * ∑ i : Fin d, coordPartial i (coordPartial i (fun p' ↦ φ (q, p'))) p := rfl

/-- Replacing $\nabla V$ by $\nabla V + \eta F$ in the overdamped Langevin generator adds
$\eta\,\mathrm{overdampedForcePert}(-F)\,\varphi\,q$. -/
theorem overdamped_nonConservative_force_decomp {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ) (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    (-∑ i : Fin d, (coordPartial i V q + η * F q i) * coordPartial i φ q +
        β⁻¹ * ∑ i : Fin d, coordPartial i (coordPartial i φ) q) =
      (-∑ i : Fin d, coordPartial i V q * coordPartial i φ q +
          β⁻¹ * ∑ i : Fin d, coordPartial i (coordPartial i φ) q) +
        η * overdampedForcePert (-F) φ q := by
  simp only [overdampedForcePert_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hsplit : ∑ i : Fin d, (coordPartial i V q + η * F q i) * coordPartial i φ q =
      ∑ i : Fin d, coordPartial i V q * coordPartial i φ q +
        η * ∑ i : Fin d, F q i * coordPartial i φ q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]; ring

/-- Replacing $\nabla V$ by $\nabla V + \eta F$ in the underdamped Hamiltonian generator adds
$\eta\,\mathrm{underdampedForcePert}(-F)\,\varphi\,q\,p$. -/
theorem underdamped_nonConservative_force_decomp {d : ℕ} (M : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ) (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (q p : Fin d → ℝ) :
    (∑ i : Fin d, (p i / M i) * coordPartial i (fun q' ↦ φ (q', p)) q -
        ∑ i : Fin d, (coordPartial i V q + η * F q i) *
          coordPartial i (fun p' ↦ φ (q, p')) p) =
      (∑ i : Fin d, (p i / M i) * coordPartial i (fun q' ↦ φ (q', p)) q -
          ∑ i : Fin d, coordPartial i V q * coordPartial i (fun p' ↦ φ (q, p')) p) +
        η * underdampedForcePert (-F) φ q p := by
  simp only [underdampedForcePert_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hsplit : ∑ i : Fin d,
        (coordPartial i V q + η * F q i) * coordPartial i (fun p' ↦ φ (q, p')) p =
      ∑ i : Fin d, coordPartial i V q * coordPartial i (fun p' ↦ φ (q, p')) p +
        η * ∑ i : Fin d, F q i * coordPartial i (fun p' ↦ φ (q, p')) p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]; ring

/-- Overdamped temperature-profile expansion `(T₀ + η δT(q)) Δφ(q) = T₀ Δφ(q) +
η overdampedTempPert δT φ q`. -/
theorem overdamped_tempProfile_decomp {d : ℕ} (T₀ η : ℝ) (δT : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    (T₀ + η * δT q) * ∑ i : Fin d, coordPartial i (coordPartial i φ) q =
      T₀ * ∑ i : Fin d, coordPartial i (coordPartial i φ) q +
        η * overdampedTempPert δT φ q := by
  rw [overdampedTempPert_apply]; ring

/-- Underdamped temperature-profile expansion `γ (T₀ + η δT(q)) Δ_p φ = γ T₀ Δ_p φ +
η underdampedTempPert γ δT φ`. -/
theorem underdamped_tempProfile_decomp {d : ℕ} (γ T₀ η : ℝ) (δT : (Fin d → ℝ) → ℝ)
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    γ * (T₀ + η * δT q) *
        ∑ i : Fin d, coordPartial i (coordPartial i (fun p' ↦ φ (q, p'))) p =
      γ * T₀ * ∑ i : Fin d, coordPartial i (coordPartial i (fun p' ↦ φ (q, p'))) p +
        η * underdampedTempPert γ δT φ q p := by
  rw [underdampedTempPert_apply]; ring

/-- Linear response coefficient $\alpha = \lim_{\eta \to 0} \eta^{-1}
(\mathbb{E}_{\pi_\eta}[R] - \mathbb{E}_{\pi_0}[R])$. -/
noncomputable def linearResponse {X : Type*} [MeasurableSpace X]
    (πFam : ℝ → Measure X) (R : X → ℝ) : ℝ :=
  Filter.limUnder (𝓝[≠] (0 : ℝ)) fun η ↦
    (∫ x, R x ∂(πFam η) - ∫ x, R x ∂(πFam 0)) / η

lemma linearResponse_def {X : Type*} [MeasurableSpace X] (πFam : ℝ → Measure X) (R : X → ℝ) :
    linearResponse πFam R = Filter.limUnder (𝓝[≠] (0 : ℝ)) fun η ↦
      (∫ x, R x ∂(πFam η) - ∫ x, R x ∂(πFam 0)) / η := rfl

lemma linearResponse_eq_limUnder_div {X : Type*} [MeasurableSpace X]
    (πFam : ℝ → Measure X) {R : X → ℝ} (hzero : ∫ x, R x ∂(πFam 0) = 0) :
    linearResponse πFam R =
      Filter.limUnder (𝓝[≠] (0 : ℝ)) fun η ↦ (∫ x, R x ∂(πFam η)) / η := by
  simp only [linearResponse_def, hzero, sub_zero]

theorem linearResponse_eq_of_tendsto {X : Type*} [MeasurableSpace X] {πFam : ℝ → Measure X}
    {R : X → ℝ} {α : ℝ}
    (hlim : Tendsto (fun η ↦ (∫ x, R x ∂(πFam η) - ∫ x, R x ∂(πFam 0)) / η)
      (𝓝[≠] (0 : ℝ)) (𝓝 α)) :
    linearResponse πFam R = α := hlim.limUnder_eq

theorem linearResponse_eq_of_mean_zero_of_tendsto {X : Type*} [MeasurableSpace X]
    {πFam : ℝ → Measure X} {R : X → ℝ} {α : ℝ} (hzero : ∫ x, R x ∂(πFam 0) = 0)
    (hlim : Tendsto (fun η ↦ (∫ x, R x ∂(πFam η)) / η) (𝓝[≠] (0 : ℝ)) (𝓝 α)) :
    linearResponse πFam R = α := by
  rw [linearResponse_eq_limUnder_div πFam hzero]; exact hlim.limUnder_eq

theorem linearResponse_eq_of_hasDerivAt {X : Type*} [MeasurableSpace X] {πFam : ℝ → Measure X}
    {R : X → ℝ} {α : ℝ} (hd : HasDerivAt (fun η ↦ ∫ x, R x ∂(πFam η)) α 0) :
    linearResponse πFam R = α := by
  have heq : (fun η : ℝ ↦ η⁻¹ • (∫ x, R x ∂(πFam (0 + η)) - ∫ x, R x ∂(πFam 0))) =
      fun η ↦ (∫ x, R x ∂(πFam η) - ∫ x, R x ∂(πFam 0)) / η := by
    ext η; rw [zero_add, smul_eq_mul, div_eq_inv_mul]
  exact (heq ▸ hd.tendsto_slope_zero).limUnder_eq

/-- Empirical NEMD trajectory average $T^{-1} \int_0^T R(x_t^\eta)\,\mathrm{d}t$. -/
noncomputable def nemdTimeAvg {X : Type*} (R : X → ℝ) (traj : ℝ → X) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in Set.Ioc 0 T, R (traj t)

/-- NEMD regression derivative estimator $\widehat{\alpha}_{\boldsymbol{\eta}, T} =
\widehat{R}'_{\boldsymbol{\eta}, T}(0)$. -/
noncomputable def nemdFitDerivative (Rfit : ℝ → ℝ) : ℝ := deriv Rfit 0

theorem nemdFitDerivative_polynomial {K : ℕ} (hK : 1 ≤ K) (c : ℕ → ℝ) :
    nemdFitDerivative (fun η ↦ ∑ j ∈ Finset.range (K + 1), c j * η ^ j) = c 1 := by
  rw [nemdFitDerivative]
  have hsum : HasDerivAt (fun η : ℝ ↦ ∑ j ∈ Finset.range (K + 1), c j * η ^ j)
      (∑ j ∈ Finset.range (K + 1), c j * ((j : ℝ) * (0 : ℝ) ^ (j - 1))) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pow j (0 : ℝ)).const_mul (c j)).congr_deriv
      (by ring)
  rw [hsum.deriv]
  have hsingle : ∀ j ∈ Finset.range (K + 1),
      c j * ((j : ℝ) * (0 : ℝ) ^ (j - 1)) = if j = 1 then c 1 else 0 := fun j _ ↦ by
    rcases j with _ | _ | j
    · simp
    · simp
    · simp [zero_pow (Nat.succ_ne_zero j)]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq', ite_eq_left_iff]
  intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end NonequilibriumPerturbations

section ConjugateResponses

private lemma differentiable_coordPartial_of_contDiff_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {ψ : (ι → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) : Differentiable ℝ (coordPartial i ψ) := by
  have hcp : coordPartial i ψ = fun x ↦ fderiv ℝ ψ x (Pi.single i 1) :=
    funext fun _ ↦ (hψ.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
  rw [hcp]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiable.comp
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)

private lemma integral_mul_coordPartial_momentumGaussian {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) (i : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf_diff : Differentiable ℝ f)
    (hi1 : Integrable (coordPartial i f) (momentumGaussianMeasure β m))
    (hi2 : Integrable (fun p : Fin d → ℝ ↦ p i * f p) (momentumGaussianMeasure β m)) :
    ∫ p, p i * f p ∂(momentumGaussianMeasure β m) =
      (m i / β) * ∫ p, coordPartial i f p ∂(momentumGaussianMeasure β m) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let v : Fin (n + 1) → ℝ≥0 := fun j ↦ Real.toNNReal (m j / β)
    let μ : ∀ j : Fin (n + 1), Measure ℝ := fun j ↦ gaussianReal 0 (v j)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hmp : MeasurePreserving e
        ((gaussianReal 0 (v i)).prod
          (Measure.pi fun k : Fin n ↦ gaussianReal 0 (v (i.succAbove k))))
        (Measure.pi μ) := (measurePreserving_piFinSuccAbove μ i).symm
    have he_upd : ∀ (t : ℝ) (z : Fin n → ℝ) (s : ℝ),
        Function.update (e (t, z)) i s = e (s, z) := fun t z s ↦ by
      ext j; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.succAbove_ne]
    have he_i : ∀ (t : ℝ) (z : Fin n → ℝ), e (t, z) i = t := fun t z ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    change ∫ p, p i * f p ∂(Measure.pi μ) =
      (m i / β) * ∫ p, coordPartial i f p ∂(Measure.pi μ)
    rw [← hmp.integral_comp', ← hmp.integral_comp']
    have hp1 : Integrable (fun p ↦ coordPartial i f (e p)) _ :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi1
    have hp2 : Integrable (fun p ↦ e p i * f (e p)) _ :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi2
    have hcoe : (v i : ℝ) = m i / β := Real.coe_toNNReal _ (div_pos (hm i) hβ).le
    rw [integral_prod_symm _ hp2, integral_prod_symm _ hp1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hp1.prod_left_ae, hp2.prod_left_ae] with z hz1 hz2
    have hcp : ∀ t : ℝ, coordPartial i f (e (t, z)) = deriv (fun s ↦ f (e (s, z))) t :=
      fun t ↦ by simp only [coordPartial_eq_deriv_update, he_i]; congr 1; ext s; rw [he_upd]
    simp_rw [hcp, he_i] at hz1 hz2 ⊢
    have hdiff : Differentiable ℝ (fun s ↦ f (e (s, z))) := by
      have hupd : (fun s ↦ f (e (s, z))) = fun s ↦ f (Function.update (e (0, z)) i s) :=
        funext fun _ ↦ by rw [he_upd]
      rw [hupd]; exact hf_diff.comp (differentiable_update_coord (e (0, z)) i)
    rw [← hcoe]
    simpa only [sub_zero] using
      TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 (v i)
        (fun s ↦ f (e (s, z))) hdiff (by simpa only [sub_zero] using hz2) hz1

theorem integral_coordPartial_sq_momentumGaussian {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {M : Fin d → ℝ} (hM : ∀ i, 0 < M i) (i : Fin d) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_int : Integrable f (momentumGaussianMeasure β M))
    (hpf_int : Integrable (fun p ↦ p i ^ 2 * f p) (momentumGaussianMeasure β M))
    (hpdf_int : Integrable (fun p ↦ p i * coordPartial i f p) (momentumGaussianMeasure β M))
    (hd2f_int : Integrable (coordPartial i (coordPartial i f)) (momentumGaussianMeasure β M)) :
    ∫ p, coordPartial i (coordPartial i f) p ∂(momentumGaussianMeasure β M) =
      ∫ p, f p * (β ^ 2 * (p i / M i) ^ 2 - β * (M i)⁻¹) ∂(momentumGaussianMeasure β M) := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1_diff : Differentiable ℝ (coordPartial i f) :=
    differentiable_coordPartial_of_contDiff_two i hf
  have h1 : ∫ p, coordPartial i (coordPartial i f) p ∂(momentumGaussianMeasure β M) =
      (β / M i) * ∫ p, p i * coordPartial i f p ∂(momentumGaussianMeasure β M) := by
    rw [integral_mul_coordPartial_momentumGaussian hβ hM i hf1_diff hd2f_int hpdf_int]
    have hβne : β ≠ 0 := hβ.ne'; have hmi : M i ≠ 0 := (hM i).ne'; field_simp [hβne, hmi]
  have hpf_diff : Differentiable ℝ (fun p : Fin d → ℝ ↦ p i * f p) :=
    fun p ↦ ((differentiable_apply i) p).mul (hf_diff p)
  have hpf_cp : coordPartial i (fun p : Fin d → ℝ ↦ p i * f p) =
      fun p ↦ f p + p i * coordPartial i f p := funext fun p ↦ coordPartial_eval_mul i (hf_diff p)
  have h2 : ∫ p, p i ^ 2 * f p ∂(momentumGaussianMeasure β M) =
      (M i / β) * (∫ p, f p ∂(momentumGaussianMeasure β M) +
        ∫ p, p i * coordPartial i f p ∂(momentumGaussianMeasure β M)) := by
    have hp := integral_mul_coordPartial_momentumGaussian hβ hM i hpf_diff
      (by rw [hpf_cp]; exact hf_int.add hpdf_int)
      (hpf_int.congr (ae_of_all _ fun p ↦ by ring))
    rw [hpf_cp, integral_add hf_int hpdf_int] at hp
    simpa only [sq, mul_assoc] using hp
  have h3 : ∫ p, f p * (β ^ 2 * (p i / M i) ^ 2 - β * (M i)⁻¹)
        ∂(momentumGaussianMeasure β M) =
      (β / M i) ^ 2 * ∫ p, p i ^ 2 * f p ∂(momentumGaussianMeasure β M) -
        (β / M i) * ∫ p, f p ∂(momentumGaussianMeasure β M) := by
    have heq : (fun p : Fin d → ℝ ↦ f p * (β ^ 2 * (p i / M i) ^ 2 - β * (M i)⁻¹)) =
        fun p ↦ (β / M i) ^ 2 * (p i ^ 2 * f p) - (β / M i) * f p := funext fun p ↦ by ring
    rw [heq, integral_sub (hpf_int.const_mul _) (hf_int.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [h1, h3, h2]
  have hβne : β ≠ 0 := hβ.ne'; have hmi : M i ≠ 0 := (hM i).ne'; field_simp [hβne, hmi]; ring

/-- Conjugate response $S = \beta F \cdot \nabla V - \nabla \cdot F$ for overdamped force
perturbation (Table 2). -/
noncomputable def overdampedForceConj {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q : Fin d → ℝ) : ℝ :=
  β * (∑ i : Fin d, F q i * coordPartial i V q) -
    ∑ i : Fin d, coordPartial i (fun y ↦ F y i) q

@[simp, grind =] lemma overdampedForceConj_apply {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q : Fin d → ℝ) :
    overdampedForceConj β V F q =
      β * (∑ i : Fin d, F q i * coordPartial i V q) -
        ∑ i : Fin d, coordPartial i (fun y ↦ F y i) q := rfl

lemma overdampedForceConj_neg {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q : Fin d → ℝ) :
    overdampedForceConj β V (-F) q = -overdampedForceConj β V F q := by
  have hd : ∀ i : Fin d,
      coordPartial i (fun y ↦ -F y i) q = -coordPartial i (fun y ↦ F y i) q := fun i ↦ by
    have hfun : (fun y ↦ -F y i) = fun y ↦ (-1 : ℝ) * F y i := funext fun y ↦ by ring
    rw [hfun, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update,
      deriv_const_mul_field (-1 : ℝ)]; ring
  simp only [overdampedForceConj_apply, Pi.neg_apply, hd, neg_mul, Finset.sum_neg_distrib]; ring

/-- Conjugate response $S = \beta F \cdot M^{-1} p$ for underdamped force perturbation
(Table 2). -/
noncomputable def underdampedForceConj {d : ℕ} (β : ℝ) (M : Fin d → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q p : Fin d → ℝ) : ℝ :=
  β * ∑ i : Fin d, F q i * (p i / M i)

@[simp, grind =] lemma underdampedForceConj_apply {d : ℕ} (β : ℝ) (M : Fin d → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q p : Fin d → ℝ) :
    underdampedForceConj β M F q p = β * ∑ i : Fin d, F q i * (p i / M i) := rfl

lemma underdampedForceConj_neg {d : ℕ} (β : ℝ) (M : Fin d → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q p : Fin d → ℝ) :
    underdampedForceConj β M (-F) q p = -underdampedForceConj β M F q p := by
  simp [underdampedForceConj_apply, Finset.sum_neg_distrib]

/-- Conjugate response $S = \Delta \delta T - 2\beta \nabla V \cdot \nabla \delta T +
\delta T(\beta^2 |\nabla V|^2 - \beta \Delta V)$ for overdamped temperature profile (Table 2). -/
noncomputable def overdampedTempConj {d : ℕ} (β : ℝ) (V δT : (Fin d → ℝ) → ℝ)
    (q : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, coordPartial i (coordPartial i δT) q) -
    2 * β * (∑ i : Fin d, coordPartial i V q * coordPartial i δT q) +
    δT q * (β ^ 2 * (∑ i : Fin d, coordPartial i V q ^ 2) -
      β * (∑ i : Fin d, coordPartial i (coordPartial i V) q))

@[simp, grind =] lemma overdampedTempConj_apply {d : ℕ} (β : ℝ) (V δT : (Fin d → ℝ) → ℝ)
    (q : Fin d → ℝ) :
    overdampedTempConj β V δT q =
      (∑ i : Fin d, coordPartial i (coordPartial i δT) q) -
        2 * β * (∑ i : Fin d, coordPartial i V q * coordPartial i δT q) +
        δT q * (β ^ 2 * (∑ i : Fin d, coordPartial i V q ^ 2) -
          β * (∑ i : Fin d, coordPartial i (coordPartial i V) q)) := rfl

/-- Conjugate response $S = \beta \gamma \delta T(\beta |M^{-1} p|^2 - \mathrm{Tr}\,M^{-1})$ for
underdamped temperature profile (Table 2). -/
noncomputable def underdampedTempConj {d : ℕ} (β γ : ℝ) (M : Fin d → ℝ)
    (δT : (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  β * γ * δT q * (β * (∑ i : Fin d, (p i / M i) ^ 2) - ∑ i : Fin d, (M i)⁻¹)

@[simp, grind =] lemma underdampedTempConj_apply {d : ℕ} (β γ : ℝ) (M : Fin d → ℝ)
    (δT : (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    underdampedTempConj β γ M δT q p =
      β * γ * δT q * (β * (∑ i : Fin d, (p i / M i) ^ 2) - ∑ i : Fin d, (M i)⁻¹) := rfl

/-- **Overdamped non-conservative force integration by parts (Table 2)**. -/
theorem integral_overdampedForcePert_eq {d : ℕ} (β : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) (hV_int : Integrable (canonicalPositionDensity β V) volume)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : Differentiable ℝ F) {φ : (Fin d → ℝ) → ℝ}
    (hφ : Differentiable ℝ φ)
    (hφF : ∀ i : Fin d, Integrable (fun q ↦ φ q * F q i)
      (canonicalPositionMeasure β V volume))
    (hFdφ : ∀ i : Fin d, Integrable (fun q ↦ F q i * coordPartial i φ q)
      (canonicalPositionMeasure β V volume))
    (hφdF : ∀ i : Fin d, Integrable (fun q ↦ φ q * coordPartial i (fun y ↦ F y i) q)
      (canonicalPositionMeasure β V volume))
    (hφFdV : ∀ i : Fin d, Integrable (fun q ↦ φ q * (F q i * coordPartial i V q))
      (canonicalPositionMeasure β V volume)) :
    ∫ q, overdampedForcePert F φ q ∂(canonicalPositionMeasure β V volume) =
      ∫ q, φ q * overdampedForceConj β V F q ∂(canonicalPositionMeasure β V volume) := by
  have hterm : ∀ i : Fin d,
      ∫ q, F q i * coordPartial i φ q ∂(canonicalPositionMeasure β V volume) =
        ∫ q, φ q * (β * (F q i * coordPartial i V q) -
          coordPartial i (fun y ↦ F y i) q) ∂(canonicalPositionMeasure β V volume) := fun i ↦ by
    have hibp := integral_coordPartial_mul_canonicalPositionMeasure β i hV hφ
      (fun q ↦ differentiableAt_pi.mp (hF q) i) hV_int (hφF i)
      ((hFdφ i).congr (ae_of_all _ fun q ↦ by ring))
      (((hφFdV i).const_mul β).sub (hφdF i) |>.congr (ae_of_all _ fun q ↦ by
        simp only [Pi.sub_apply, posGibbsAdjoint_apply]; ring))
    have hL : ∫ q, F q i * coordPartial i φ q ∂(canonicalPositionMeasure β V volume) =
        ∫ q, coordPartial i φ q * F q i ∂(canonicalPositionMeasure β V volume) :=
      integral_congr_ae (ae_of_all _ fun q ↦ mul_comm _ _)
    have hR : ∫ q, φ q * posGibbsAdjoint β V i (fun y ↦ F y i) q
          ∂(canonicalPositionMeasure β V volume) =
        ∫ q, φ q * (β * (F q i * coordPartial i V q) -
          coordPartial i (fun y ↦ F y i) q) ∂(canonicalPositionMeasure β V volume) :=
      integral_congr_ae (ae_of_all _ fun q ↦ by simp only [posGibbsAdjoint_apply]; ring)
    rw [hL, hibp, hR]
  have hsumL : ∫ q, overdampedForcePert F φ q ∂(canonicalPositionMeasure β V volume) =
      ∑ i : Fin d, ∫ q, F q i * coordPartial i φ q ∂(canonicalPositionMeasure β V volume) := by
    simp_rw [overdampedForcePert_def]; exact integral_finsetSum Finset.univ fun i _ ↦ hFdφ i
  have hsumR : ∫ q, φ q * overdampedForceConj β V F q ∂(canonicalPositionMeasure β V volume) =
      ∑ i : Fin d, ∫ q, φ q * (β * (F q i * coordPartial i V q) -
        coordPartial i (fun y ↦ F y i) q) ∂(canonicalPositionMeasure β V volume) := by
    have hrew : (fun q ↦ φ q * overdampedForceConj β V F q) = fun q ↦
        ∑ i : Fin d, φ q * (β * (F q i * coordPartial i V q) -
          coordPartial i (fun y ↦ F y i) q) := funext fun q ↦ by
      rw [overdampedForceConj_apply, mul_sub, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    exact integral_finsetSum Finset.univ fun i _ ↦
      (((hφFdV i).const_mul β).sub (hφdF i)).congr (ae_of_all _ fun q ↦ by
        dsimp only [Pi.sub_apply]; ring)
  rw [hsumL, hsumR]; exact Finset.sum_congr rfl fun i _ ↦ hterm i

theorem integral_overdampedForceConj_eq_zero {d : ℕ} (β : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) (hV_int : Integrable (canonicalPositionDensity β V) volume)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : Differentiable ℝ F)
    (hF_int : ∀ i : Fin d, Integrable (fun q ↦ F q i) (canonicalPositionMeasure β V volume))
    (hdF_int : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i (fun y ↦ F y i) q)
      (canonicalPositionMeasure β V volume))
    (hFdV_int : ∀ i : Fin d, Integrable (fun q ↦ F q i * coordPartial i V q)
      (canonicalPositionMeasure β V volume)) :
    ∫ q, overdampedForceConj β V F q ∂(canonicalPositionMeasure β V volume) = 0 := by
  have h0 : Integrable (fun _ : Fin d → ℝ ↦ (0 : ℝ)) (canonicalPositionMeasure β V volume) :=
    integrable_zero _ ℝ _
  have h := integral_overdampedForcePert_eq β hV hV_int hF (differentiable_const (1 : ℝ))
    (fun i ↦ by simpa only [one_mul] using hF_int i)
    (fun i ↦ by simpa only [coordPartial_const, mul_zero] using h0)
    (fun i ↦ by simpa only [one_mul] using hdF_int i)
    (fun i ↦ by simpa only [one_mul] using hFdV_int i)
  simpa only [overdampedForcePert_apply, coordPartial_const, mul_zero, Finset.sum_const_zero,
    integral_zero, one_mul] using h.symm

theorem canonicalPhaseMeasure_eq_prod_canonicalPosition {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {M : Fin d → ℝ} (hM : ∀ i, 0 < M i) {V : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)}
    [SFinite refPos] (href : refPos ≠ 0)
    (hV_int : Integrable (canonicalPositionDensity β V) refPos) :
    IsProbabilityMeasure (canonicalPositionMeasure β V refPos) ∧
      canonicalPhaseMeasure β M V refPos =
        (canonicalPositionMeasure β V refPos).prod (momentumGaussianMeasure β M) :=
  ⟨isProbabilityMeasure_canonicalPositionMeasure β href hV_int,
    (prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hM href hV_int).symm⟩

/-- **Underdamped non-conservative force integration by parts (Table 2)**. -/
theorem integral_underdampedForcePert_eq {d : ℕ} {β : ℝ} (hβ : 0 < β) {M : Fin d → ℝ}
    (hM : ∀ i, 0 < M i) {V : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)}
    [SFinite refPos] (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ : ∀ q : Fin d → ℝ, Differentiable ℝ (fun p ↦ φ (q, p)))
    (hFdφ : ∀ i : Fin d, Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      F x.1 i * coordPartial i (fun p' ↦ φ (x.1, p')) x.2)
      (canonicalPhaseMeasure β M V refPos))
    (hφFp : ∀ i : Fin d, Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      φ x * (F x.1 i * (x.2 i / M i)))
      (canonicalPhaseMeasure β M V refPos)) :
    ∫ x, underdampedForcePert F φ x.1 x.2 ∂(canonicalPhaseMeasure β M V refPos) =
      ∫ x, φ x * underdampedForceConj β M F x.1 x.2
        ∂(canonicalPhaseMeasure β M V refPos) := by
  let ν := canonicalPositionMeasure β V refPos
  let G := momentumGaussianMeasure β M
  obtain ⟨hν_prob, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ hM href hV_int
  rw [hprod]
  have hterm : ∀ i : Fin d,
      ∫ x : (Fin d → ℝ) × (Fin d → ℝ), F x.1 i * coordPartial i (fun p' ↦ φ (x.1, p')) x.2
        ∂(ν.prod G) =
      ∫ x : (Fin d → ℝ) × (Fin d → ℝ), φ x * (β * (F x.1 i * (x.2 i / M i))) ∂(ν.prod G) := by
    intro i
    have h1 := hprod ▸ hFdφ i
    have h2' : Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
        φ x * (β * (F x.1 i * (x.2 i / M i)))) (ν.prod G) :=
      ((hprod ▸ hφFp i).const_mul β).congr (ae_of_all _ fun x ↦ by ring)
    rw [integral_prod _ h1, integral_prod _ h2']
    refine integral_congr_ae ?_
    filter_upwards [h1.prod_right_ae, h2'.prod_right_ae] with q hq1 hq2
    by_cases hFq : F q i = 0
    · simp [hFq]
    · have hi1 : Integrable (coordPartial i (fun p' ↦ φ (q, p'))) G := by
        simpa [hFq] using hq1.const_mul (F q i)⁻¹
      have hi2 : Integrable (fun p : Fin d → ℝ ↦ p i * φ (q, p)) G := by
        refine (hq2.const_mul ((F q i)⁻¹ * (M i / β))).congr (ae_of_all _ fun p ↦ ?_)
        dsimp only; have hmi : M i ≠ 0 := (hM i).ne'; have hβne : β ≠ 0 := hβ.ne'
        field_simp [hFq, hmi, hβne]
      have hstein := integral_mul_coordPartial_momentumGaussian hβ hM i (hφ q) hi1 hi2
      have hL : ∫ p, F q i * coordPartial i (fun p' ↦ φ (q, p')) p ∂G =
          F q i * ∫ p, coordPartial i (fun p' ↦ φ (q, p')) p ∂G := integral_const_mul _ _
      have hR : ∫ p, φ (q, p) * (β * (F q i * (p i / M i))) ∂G =
          (β * F q i / M i) * ∫ p, p i * φ (q, p) ∂G := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)
      rw [hL, hR]; dsimp only [G]; rw [hstein]
      have hmi : M i ≠ 0 := (hM i).ne'; have hβne : β ≠ 0 := hβ.ne'; field_simp [hmi, hβne]
  have hsumL : ∫ x : (Fin d → ℝ) × (Fin d → ℝ), underdampedForcePert F φ x.1 x.2 ∂(ν.prod G) =
      ∑ i : Fin d, ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        F x.1 i * coordPartial i (fun p' ↦ φ (x.1, p')) x.2 ∂(ν.prod G) := by
    simp_rw [underdampedForcePert_apply]
    exact integral_finsetSum Finset.univ fun i _ ↦ hprod ▸ hFdφ i
  have hsumR : ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        φ x * underdampedForceConj β M F x.1 x.2 ∂(ν.prod G) =
      ∑ i : Fin d, ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        φ x * (β * (F x.1 i * (x.2 i / M i))) ∂(ν.prod G) := by
    have hrew : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
          φ x * underdampedForceConj β M F x.1 x.2) =
        fun x ↦ ∑ i : Fin d, φ x * (β * (F x.1 i * (x.2 i / M i))) := funext fun x ↦ by
      rw [underdampedForceConj_apply, Finset.mul_sum, Finset.mul_sum]
    rw [hrew]
    exact integral_finsetSum Finset.univ fun i _ ↦
      ((hprod ▸ hφFp i).const_mul β).congr (ae_of_all _ fun x ↦ by ring)
  rw [hsumL, hsumR]; exact Finset.sum_congr rfl fun i _ ↦ hterm i

theorem integral_underdampedForceConj_eq_zero {d : ℕ} {β : ℝ} (hβ : 0 < β) {M : Fin d → ℝ}
    (hM : ∀ i, 0 < M i) {V : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)}
    [SFinite refPos] (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (hF_int : ∀ i : Fin d, Integrable (fun q ↦ F q i) (canonicalPositionMeasure β V refPos)) :
    ∫ x, underdampedForceConj β M F x.1 x.2 ∂(canonicalPhaseMeasure β M V refPos) = 0 := by
  let ν := canonicalPositionMeasure β V refPos
  let G := momentumGaussianMeasure β M
  obtain ⟨hν_prob, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ hM href hV_int
  have hp_int : ∀ i : Fin d, Integrable (fun p : Fin d → ℝ ↦ p i / M i) G := fun i ↦
    (((memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal (M i / β)) 1
      (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun j ↦ gaussianReal 0 (Real.toNNReal (M j / β))) i)).integrable
      le_rfl).div_const (M i)
  have h0 : Integrable (fun _ : (Fin d → ℝ) × (Fin d → ℝ) ↦ (0 : ℝ))
      (canonicalPhaseMeasure β M V refPos) := integrable_zero _ ℝ _
  have h := integral_underdampedForcePert_eq hβ hM href hV_int F (φ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ differentiable_const 1)
    (fun i ↦ by simpa only [coordPartial_const, mul_zero] using h0)
    (fun i ↦ by rw [hprod]; simpa only [one_mul] using (hF_int i).mul_prod (hp_int i))
  simpa only [underdampedForcePert_apply, coordPartial_const, mul_zero, Finset.sum_const_zero,
    integral_zero, one_mul] using h.symm

/-- **Overdamped temperature-profile integration by parts (Table 2)**. -/
theorem integral_overdampedTempPert_eq {d : ℕ} (β : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : ContDiff ℝ 2 V) (hV_int : Integrable (canonicalPositionDensity β V) volume)
    {δT : (Fin d → ℝ) → ℝ} (hδT : ContDiff ℝ 2 δT) {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (h1 : ∀ i : Fin d, Integrable (fun q ↦ δT q * coordPartial i φ q)
      (canonicalPositionMeasure β V volume))
    (h2 : ∀ i : Fin d, Integrable (fun q ↦ δT q * coordPartial i (coordPartial i φ) q)
      (canonicalPositionMeasure β V volume))
    (h3 : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i δT q * coordPartial i φ q)
      (canonicalPositionMeasure β V volume))
    (h4 : ∀ i : Fin d, Integrable (fun q ↦ δT q * coordPartial i V q * coordPartial i φ q)
      (canonicalPositionMeasure β V volume))
    (h5 : ∀ i : Fin d, Integrable (fun q ↦ φ q * coordPartial i δT q)
      (canonicalPositionMeasure β V volume))
    (h6 : ∀ i : Fin d, Integrable (fun q ↦ φ q * (δT q * coordPartial i V q))
      (canonicalPositionMeasure β V volume))
    (h7 : ∀ i : Fin d, Integrable (fun q ↦ φ q * coordPartial i (coordPartial i δT) q)
      (canonicalPositionMeasure β V volume))
    (h8 : ∀ i : Fin d, Integrable (fun q ↦ φ q * (coordPartial i V q * coordPartial i δT q))
      (canonicalPositionMeasure β V volume))
    (h9 : ∀ i : Fin d, Integrable (fun q ↦ φ q * (δT q * coordPartial i V q ^ 2))
      (canonicalPositionMeasure β V volume))
    (h10 : ∀ i : Fin d, Integrable (fun q ↦ φ q * (δT q * coordPartial i (coordPartial i V) q))
      (canonicalPositionMeasure β V volume)) :
    ∫ q, overdampedTempPert δT φ q ∂(canonicalPositionMeasure β V volume) =
      ∫ q, φ q * overdampedTempConj β V δT q ∂(canonicalPositionMeasure β V volume) := by
  have hV_d : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hδT_d : Differentiable ℝ δT := hδT.differentiable (by norm_num)
  have hφ_d : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hR_int : ∀ i : Fin d, Integrable (fun q ↦ φ q * (coordPartial i (coordPartial i δT) q -
      2 * β * (coordPartial i V q * coordPartial i δT q) +
      δT q * (β ^ 2 * coordPartial i V q ^ 2 - β * coordPartial i (coordPartial i V) q)))
      (canonicalPositionMeasure β V volume) := fun i ↦
    ((((h7 i).sub ((h8 i).const_mul (2 * β))).add ((h9 i).const_mul (β ^ 2))).sub
      ((h10 i).const_mul β)).congr (ae_of_all _ fun q ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hterm : ∀ i : Fin d,
      ∫ q, δT q * coordPartial i (coordPartial i φ) q ∂(canonicalPositionMeasure β V volume) =
        ∫ q, φ q * (coordPartial i (coordPartial i δT) q -
          2 * β * (coordPartial i V q * coordPartial i δT q) +
          δT q * (β ^ 2 * coordPartial i V q ^ 2 -
            β * coordPartial i (coordPartial i V) q)) ∂(canonicalPositionMeasure β V volume) := by
    intro i
    have hV1 := differentiable_coordPartial_of_contDiff_two i hV
    have hδT1 := differentiable_coordPartial_of_contDiff_two i hδT
    have hφ1 := differentiable_coordPartial_of_contDiff_two i hφ
    let g : (Fin d → ℝ) → ℝ := fun q ↦ coordPartial i δT q - β * δT q * coordPartial i V q
    have hg_d : Differentiable ℝ g := hδT1.sub ((hδT_d.const_mul β).mul hV1)
    have hg_deriv : ∀ q, coordPartial i g q =
        coordPartial i (coordPartial i δT) q -
          β * (coordPartial i δT q * coordPartial i V q +
            δT q * coordPartial i (coordPartial i V) q) := fun q ↦ by
      rw [coordPartial_eq_deriv_update]
      have hd1 : HasDerivAt (fun t ↦ coordPartial i δT (Function.update q i t))
          (coordPartial i (coordPartial i δT) q) (q i) := by
        rw [coordPartial_eq_deriv_update]
        exact ((hδT1.comp (differentiable_update_coord q i)) (q i)).hasDerivAt
      have hd2 : HasDerivAt (fun t ↦ δT (Function.update q i t)) (coordPartial i δT q) (q i) := by
        rw [coordPartial_eq_deriv_update]
        exact ((hδT_d.comp (differentiable_update_coord q i)) (q i)).hasDerivAt
      have hd3 : HasDerivAt (fun t ↦ coordPartial i V (Function.update q i t))
          (coordPartial i (coordPartial i V) q) (q i) := by
        rw [coordPartial_eq_deriv_update]
        exact ((hV1.comp (differentiable_update_coord q i)) (q i)).hasDerivAt
      exact (hd1.sub ((hd2.const_mul β).mul hd3)).congr_deriv
        (by simp only [Function.update_eq_self]; ring) |>.deriv
    have hibp1 := integral_coordPartial_mul_canonicalPositionMeasure β i hV_d hφ1 hδT_d hV_int
      ((h1 i).congr (ae_of_all _ fun q ↦ by ring))
      ((h2 i).congr (ae_of_all _ fun q ↦ by ring))
      ((((h4 i).const_mul β).sub (h3 i)).congr (ae_of_all _ fun q ↦ by
        simp only [Pi.sub_apply, posGibbsAdjoint_apply]; ring))
    have hAdB : Integrable (fun q ↦ φ q * posGibbsAdjoint β V i g q)
        (canonicalPositionMeasure β V volume) :=
      (hR_int i).neg.congr (ae_of_all _ fun q ↦ by
        simp only [Pi.neg_apply, posGibbsAdjoint_apply]; rw [hg_deriv q]; dsimp only [g]; ring)
    have hibp2 := integral_coordPartial_mul_canonicalPositionMeasure β i hV_d hφ_d hg_d hV_int
      (((h5 i).sub ((h6 i).const_mul β)).congr (ae_of_all _ fun q ↦ by
        dsimp only [g, Pi.sub_apply]; ring))
      (((h3 i).sub ((h4 i).const_mul β)).congr (ae_of_all _ fun q ↦ by
        dsimp only [g, Pi.sub_apply]; ring))
      hAdB
    calc ∫ q, δT q * coordPartial i (coordPartial i φ) q ∂(canonicalPositionMeasure β V volume)
        = ∫ q, coordPartial i (coordPartial i φ) q * δT q ∂(canonicalPositionMeasure β V volume) :=
          integral_congr_ae (ae_of_all _ fun q ↦ mul_comm _ _)
      _ = ∫ q, coordPartial i φ q * posGibbsAdjoint β V i δT q
          ∂(canonicalPositionMeasure β V volume) := hibp1
      _ = ∫ q, coordPartial i φ q * (-g q) ∂(canonicalPositionMeasure β V volume) :=
          integral_congr_ae (ae_of_all _ fun q ↦ by
            simp only [posGibbsAdjoint_apply, g]; ring)
      _ = -∫ q, coordPartial i φ q * g q ∂(canonicalPositionMeasure β V volume) := by
          simp_rw [mul_neg, integral_neg]
      _ = -∫ q, φ q * posGibbsAdjoint β V i g q ∂(canonicalPositionMeasure β V volume) := by
          rw [hibp2]
      _ = ∫ q, φ q * (coordPartial i (coordPartial i δT) q -
            2 * β * (coordPartial i V q * coordPartial i δT q) +
            δT q * (β ^ 2 * coordPartial i V q ^ 2 -
              β * coordPartial i (coordPartial i V) q))
            ∂(canonicalPositionMeasure β V volume) := by
          rw [← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun q ↦ by
            simp only [posGibbsAdjoint_apply]; rw [hg_deriv q]; dsimp only [g]; ring)
  have hsumL : ∫ q, overdampedTempPert δT φ q ∂(canonicalPositionMeasure β V volume) =
      ∑ i : Fin d,
        ∫ q, δT q * coordPartial i (coordPartial i φ) q ∂(canonicalPositionMeasure β V volume) := by
    have hrew : overdampedTempPert δT φ =
        fun q ↦ ∑ i : Fin d, δT q * coordPartial i (coordPartial i φ) q := funext fun q ↦ by
      rw [overdampedTempPert_apply, Finset.mul_sum]
    rw [hrew]; exact integral_finsetSum Finset.univ fun i _ ↦ h2 i
  have hsumR : ∫ q, φ q * overdampedTempConj β V δT q ∂(canonicalPositionMeasure β V volume) =
      ∑ i : Fin d, ∫ q, φ q * (coordPartial i (coordPartial i δT) q -
        2 * β * (coordPartial i V q * coordPartial i δT q) +
        δT q * (β ^ 2 * coordPartial i V q ^ 2 -
          β * coordPartial i (coordPartial i V) q)) ∂(canonicalPositionMeasure β V volume) := by
    have hrew : (fun q ↦ φ q * overdampedTempConj β V δT q) = fun q ↦
        ∑ i : Fin d, φ q * (coordPartial i (coordPartial i δT) q -
          2 * β * (coordPartial i V q * coordPartial i δT q) +
          δT q * (β ^ 2 * coordPartial i V q ^ 2 -
            β * coordPartial i (coordPartial i V) q)) := funext fun q ↦ by
      simp only [overdampedTempConj_apply, mul_add, mul_sub, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hrew]; exact integral_finsetSum Finset.univ fun i _ ↦ hR_int i
  rw [hsumL, hsumR]; exact Finset.sum_congr rfl fun i _ ↦ hterm i

theorem integral_overdampedTempConj_eq_zero {d : ℕ} (β : ℝ) {V : (Fin d → ℝ) → ℝ}
    (hV : ContDiff ℝ 2 V) (hV_int : Integrable (canonicalPositionDensity β V) volume)
    {δT : (Fin d → ℝ) → ℝ} (hδT : ContDiff ℝ 2 δT)
    (hdT : ∀ i : Fin d, Integrable (coordPartial i δT) (canonicalPositionMeasure β V volume))
    (hTdV : ∀ i : Fin d, Integrable (fun q ↦ δT q * coordPartial i V q)
      (canonicalPositionMeasure β V volume))
    (hddT : ∀ i : Fin d, Integrable (coordPartial i (coordPartial i δT))
      (canonicalPositionMeasure β V volume))
    (hdVdT : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i V q * coordPartial i δT q)
      (canonicalPositionMeasure β V volume))
    (hTdV2 : ∀ i : Fin d, Integrable (fun q ↦ δT q * coordPartial i V q ^ 2)
      (canonicalPositionMeasure β V volume))
    (hTddV : ∀ i : Fin d, Integrable (fun q ↦ δT q * coordPartial i (coordPartial i V) q)
      (canonicalPositionMeasure β V volume)) :
    ∫ q, overdampedTempConj β V δT q ∂(canonicalPositionMeasure β V volume) = 0 := by
  have h0 : Integrable (fun _ : Fin d → ℝ ↦ (0 : ℝ)) (canonicalPositionMeasure β V volume) :=
    integrable_zero _ ℝ _
  have hcp1 : ∀ i : Fin d, coordPartial i (fun _ : Fin d → ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := fun i ↦
    funext fun _ ↦ coordPartial_const i 1 _
  have h := integral_overdampedTempPert_eq β hV hV_int hδT (contDiff_const (c := (1 : ℝ)))
    (fun i ↦ by simpa only [hcp1, Pi.zero_apply, mul_zero] using h0)
    (fun i ↦ by simpa only [hcp1, coordPartial_const, mul_zero] using h0)
    (fun i ↦ by simpa only [hcp1, Pi.zero_apply, mul_zero] using h0)
    (fun i ↦ by simpa only [hcp1, Pi.zero_apply, mul_zero] using h0)
    (fun i ↦ by simpa only [one_mul] using hdT i)
    (fun i ↦ by simpa only [one_mul] using hTdV i)
    (fun i ↦ by simpa only [one_mul] using hddT i)
    (fun i ↦ by simpa only [one_mul] using hdVdT i)
    (fun i ↦ by simpa only [one_mul] using hTdV2 i)
    (fun i ↦ by simpa only [one_mul] using hTddV i)
  simpa only [overdampedTempPert_apply, hcp1, coordPartial_const, mul_zero,
    Finset.sum_const_zero, integral_zero, one_mul] using h.symm

/-- **Underdamped temperature-profile integration by parts (Table 2)**. -/
theorem integral_underdampedTempPert_eq {d : ℕ} {β : ℝ} (hβ : 0 < β) (γ : ℝ) {M : Fin d → ℝ}
    (hM : ∀ i, 0 < M i) {V : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)}
    [SFinite refPos] (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    (δT : (Fin d → ℝ) → ℝ) {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ : ∀ q : Fin d → ℝ, ContDiff ℝ 2 (fun p ↦ φ (q, p)))
    (hδTφ : Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ δT x.1 * φ x)
      (canonicalPhaseMeasure β M V refPos))
    (hδTp2φ : ∀ i : Fin d, Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      δT x.1 * (x.2 i) ^ 2 * φ x) (canonicalPhaseMeasure β M V refPos))
    (hδTpdφ : ∀ i : Fin d, Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      δT x.1 * x.2 i * coordPartial i (fun p' ↦ φ (x.1, p')) x.2)
      (canonicalPhaseMeasure β M V refPos))
    (hδTd2φ : ∀ i : Fin d, Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      δT x.1 * coordPartial i (coordPartial i (fun p' ↦ φ (x.1, p'))) x.2)
      (canonicalPhaseMeasure β M V refPos)) :
    ∫ x, underdampedTempPert γ δT φ x.1 x.2 ∂(canonicalPhaseMeasure β M V refPos) =
      ∫ x, φ x * underdampedTempConj β γ M δT x.1 x.2
        ∂(canonicalPhaseMeasure β M V refPos) := by
  let ν := canonicalPositionMeasure β V refPos
  let G := momentumGaussianMeasure β M
  obtain ⟨hν_prob, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ hM href hV_int
  rw [hprod]
  have hR_int : ∀ i : Fin d, Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      φ x * (β * γ * δT x.1 * (β * (x.2 i / M i) ^ 2 - (M i)⁻¹))) (ν.prod G) := fun i ↦ by
    refine (((hprod ▸ hδTp2φ i).const_mul (β ^ 2 * γ / (M i) ^ 2)).sub
      ((hprod ▸ hδTφ).const_mul (β * γ / M i))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]; have hmi : M i ≠ 0 := (hM i).ne'; field_simp [hmi]
  have hterm : ∀ i : Fin d,
      ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        γ * δT x.1 * coordPartial i (coordPartial i (fun p' ↦ φ (x.1, p'))) x.2 ∂(ν.prod G) =
      ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        φ x * (β * γ * δT x.1 * (β * (x.2 i / M i) ^ 2 - (M i)⁻¹)) ∂(ν.prod G) := fun i ↦ by
    have hL_int : Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
        γ * δT x.1 * coordPartial i (coordPartial i (fun p' ↦ φ (x.1, p'))) x.2) (ν.prod G) :=
      ((hprod ▸ hδTd2φ i).const_mul γ).congr (ae_of_all _ fun x ↦ by ring)
    have h0 := hprod ▸ hδTφ; have h1 := hprod ▸ hδTp2φ i
    have h2 := hprod ▸ hδTpdφ i; have h3 := hprod ▸ hδTd2φ i
    rw [integral_prod _ hL_int, integral_prod _ (hR_int i)]
    refine integral_congr_ae ?_
    filter_upwards [h0.prod_right_ae, h1.prod_right_ae, h2.prod_right_ae, h3.prod_right_ae]
      with q hq0 hq1 hq2 hq3
    by_cases hTq : δT q = 0
    · simp [hTq]
    · have hibp := integral_coordPartial_sq_momentumGaussian hβ hM i (hφ q)
        (by simpa [hTq] using hq0.const_mul (δT q)⁻¹)
        ((hq1.const_mul (δT q)⁻¹).congr (ae_of_all _ fun p ↦ by dsimp only; field_simp [hTq]))
        ((hq2.const_mul (δT q)⁻¹).congr (ae_of_all _ fun p ↦ by dsimp only; field_simp [hTq]))
        (by simpa [hTq] using hq3.const_mul (δT q)⁻¹)
      have hL : ∫ p, γ * δT q * coordPartial i (coordPartial i (fun p' ↦ φ (q, p'))) p ∂G =
          (γ * δT q) * ∫ p, coordPartial i (coordPartial i (fun p' ↦ φ (q, p'))) p ∂G :=
        integral_const_mul _ _
      have hR : ∫ p, φ (q, p) * (β * γ * δT q * (β * (p i / M i) ^ 2 - (M i)⁻¹)) ∂G =
          (γ * δT q) * ∫ p, φ (q, p) * (β ^ 2 * (p i / M i) ^ 2 - β * (M i)⁻¹) ∂G := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)
      rw [hL, hR]; dsimp only [G]; rw [hibp]
  have hsumL : ∫ x : (Fin d → ℝ) × (Fin d → ℝ), underdampedTempPert γ δT φ x.1 x.2 ∂(ν.prod G) =
      ∑ i : Fin d, ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        γ * δT x.1 * coordPartial i (coordPartial i (fun p' ↦ φ (x.1, p'))) x.2 ∂(ν.prod G) := by
    have hrew : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ underdampedTempPert γ δT φ x.1 x.2) =
        fun x ↦ ∑ i : Fin d,
          γ * δT x.1 * coordPartial i (coordPartial i (fun p' ↦ φ (x.1, p'))) x.2 :=
      funext fun x ↦ by rw [underdampedTempPert_apply, Finset.mul_sum]
    rw [hrew]; exact integral_finsetSum Finset.univ fun i _ ↦
      ((hprod ▸ hδTd2φ i).const_mul γ).congr (ae_of_all _ fun x ↦ by ring)
  have hsumR : ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        φ x * underdampedTempConj β γ M δT x.1 x.2 ∂(ν.prod G) =
      ∑ i : Fin d, ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        φ x * (β * γ * δT x.1 * (β * (x.2 i / M i) ^ 2 - (M i)⁻¹)) ∂(ν.prod G) := by
    have hrew : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
          φ x * underdampedTempConj β γ M δT x.1 x.2) =
        fun x ↦ ∑ i : Fin d, φ x * (β * γ * δT x.1 * (β * (x.2 i / M i) ^ 2 - (M i)⁻¹)) :=
      funext fun x ↦ by
        simp only [underdampedTempConj_apply, mul_sub, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
    rw [hrew]; exact integral_finsetSum Finset.univ fun i _ ↦ hR_int i
  rw [hsumL, hsumR]; exact Finset.sum_congr rfl fun i _ ↦ hterm i

theorem integral_underdampedTempConj_eq_zero {d : ℕ} {β : ℝ} (hβ : 0 < β) (γ : ℝ) {M : Fin d → ℝ}
    (hM : ∀ i, 0 < M i) {V : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)}
    [SFinite refPos] (href : refPos ≠ 0) (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    {δT : (Fin d → ℝ) → ℝ}
    (hδT_int : Integrable δT (canonicalPositionMeasure β V refPos)) :
    ∫ x, underdampedTempConj β γ M δT x.1 x.2 ∂(canonicalPhaseMeasure β M V refPos) = 0 := by
  let ν := canonicalPositionMeasure β V refPos
  let G := momentumGaussianMeasure β M
  obtain ⟨hν_prob, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ hM href hV_int
  have hp2_int : ∀ i : Fin d, Integrable (fun p : Fin d → ℝ ↦ (p i) ^ 2) G := fun i ↦
    ((memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal (M i / β)) 2
      (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun j ↦ gaussianReal 0 (Real.toNNReal (M j / β))) i)).integrable_sq
  have h0 : Integrable (fun _ : (Fin d → ℝ) × (Fin d → ℝ) ↦ (0 : ℝ))
      (canonicalPhaseMeasure β M V refPos) := integrable_zero _ ℝ _
  have hcp1 : ∀ i : Fin d, coordPartial i (fun _ : Fin d → ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := fun i ↦
    funext fun _ ↦ coordPartial_const i 1 _
  have h := integral_underdampedTempPert_eq hβ γ hM href hV_int δT (φ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ contDiff_const)
    (by rw [hprod]; simpa only [mul_one] using hδT_int.mul_prod (integrable_const (1 : ℝ)))
    (fun i ↦ by rw [hprod]; simpa only [mul_one] using hδT_int.mul_prod (hp2_int i))
    (fun i ↦ by simpa only [hcp1, Pi.zero_apply, mul_zero] using h0)
    (fun i ↦ by simpa only [hcp1, coordPartial_const, mul_zero] using h0)
  simpa only [underdampedTempPert_apply, hcp1, coordPartial_const, mul_zero,
    Finset.sum_const_zero, integral_zero, one_mul] using h.symm

end ConjugateResponses

section PerturbativeAndGreenKubo

/-- **Linear response from steady-state perturbative density expansion** (L663–690). -/
theorem linearResponse_of_density_expansion {X : Type*} [MeasurableSpace X]
    {π : Measure X} {πFam : ℝ → Measure X} (hπ0 : πFam 0 = π)
    {R R_sol S : X → ℝ} (L₀ : (X → ℝ) → (X → ℝ)) (ψ₁ : X → ℝ) (rem : ℝ → X → ℝ)
    (hcentered : ∫ x, R x ∂π = 0) (hR_int : Integrable R π)
    (hRψ_int : Integrable (fun x ↦ R x * ψ₁ x) π)
    (hexp : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      πFam η = π.withDensity (fun x ↦ ENNReal.ofReal (1 + η * ψ₁ x + η ^ 2 * rem η x)))
    (hdens_meas : ∀ᶠ η in 𝓝[≠] (0 : ℝ), Measurable (fun x ↦ 1 + η * ψ₁ x + η ^ 2 * rem η x))
    (hdens_nn : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂π, 0 ≤ 1 + η * ψ₁ x + η ^ 2 * rem η x)
    (hrem_bd : ∃ C : ℝ, ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      Integrable (fun x ↦ R x * rem η x) π ∧ |∫ x, R x * rem η x ∂π| ≤ C)
    (hpoisson : ∀ x, -L₀ R_sol x = R x)
    (hdual : ∫ x, L₀ R_sol x * ψ₁ x ∂π = -∫ x, S x * R_sol x ∂π) :
    Tendsto (fun η ↦ (∫ x, R x ∂(πFam η)) / η) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x, S x * R_sol x ∂π)) ∧
      linearResponse πFam R = ∫ x, S x * R_sol x ∂π := by
  obtain ⟨C, hC⟩ := hrem_bd
  have hquot : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      (∫ x, R x ∂(πFam η)) / η =
        ∫ x, R x * ψ₁ x ∂π + η * ∫ x, R x * rem η x ∂π := by
    filter_upwards [eventually_mem_nhdsWithin, hexp, hdens_meas, hdens_nn, hC]
      with η hη hpi hm hnn ⟨hrem_int, _⟩
    have hηne : η ≠ 0 := hη
    let w : X → ℝ := fun x ↦ 1 + η * ψ₁ x + η ^ 2 * rem η x
    have hw_lt : ∀ᵐ x ∂π, ENNReal.ofReal (w x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [hpi, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal hw_lt]
    have hae : (fun x ↦ (ENNReal.ofReal (w x)).toReal • R x) =ᵐ[π]
        fun x ↦ R x + η * (R x * ψ₁ x) + η ^ 2 * (R x * rem η x) := by
      filter_upwards [hnn] with x hx
      rw [ENNReal.toReal_ofReal hx, smul_eq_mul]; ring
    have hint1 : Integrable (fun x ↦ R x + η * (R x * ψ₁ x)) π := hR_int.add (hRψ_int.const_mul η)
    have hadd1 := integral_add (f := fun x ↦ R x + η * (R x * ψ₁ x))
      (g := fun x ↦ η ^ 2 * (R x * rem η x)) hint1 (hrem_int.const_mul (η ^ 2))
    have hadd2 := integral_add (f := R) (g := fun x ↦ η * (R x * ψ₁ x))
      hR_int (hRψ_int.const_mul η)
    rw [integral_congr_ae hae, hadd1, hadd2, hcentered, zero_add,
      integral_const_mul, integral_const_mul]
    rw [sq, mul_assoc η η, ← mul_add, mul_div_cancel_left₀ _ hηne]
  have hrem_zero : Tendsto (fun η : ℝ ↦ η * ∫ x, R x * rem η x ∂π) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ‖η * ∫ x, R x * rem η x ∂π‖ ≤ |η| * max C 0 := by
      filter_upwards [hC] with η ⟨_, hbd⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbd.trans (le_max_left C 0)) (abs_nonneg η)
    have hlim_bd : Tendsto (fun η : ℝ ↦ |η| * max C 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun η : ℝ ↦ |η|) (𝓝[≠] (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [abs_zero, zero_mul] using h0.mul_const (max C 0)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hlim_bd
  have htarget : ∫ x, R x * ψ₁ x ∂π = ∫ x, S x * R_sol x ∂π := by
    have hrew : (fun x ↦ R x * ψ₁ x) = fun x ↦ -(L₀ R_sol x * ψ₁ x) :=
      funext fun x ↦ by rw [← hpoisson x]; ring
    rw [hrew, integral_neg, hdual, neg_neg]
  have hlim : Tendsto (fun η ↦ (∫ x, R x ∂(πFam η)) / η) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x, S x * R_sol x ∂π)) := by
    refine Tendsto.congr' (EventuallyEq.symm hquot) ?_
    rw [← htarget]
    simpa only [add_zero] using tendsto_const_nhds.add hrem_zero
  exact ⟨hlim, linearResponse_eq_of_mean_zero_of_tendsto (by rw [hπ0, hcentered]) hlim⟩

/-- **Finite-order flux expansion** (L719). -/
theorem finite_order_density_expansion {X : Type*} [MeasurableSpace X]
    {π π_η : Measure X} {R : X → ℝ} (k : ℕ) (ψ : ℕ → X → ℝ) (rem : X → ℝ)
    {η : ℝ} (hη : η ≠ 0) (hcentered : ∫ x, R x ∂π = 0) (hR_int : Integrable R π)
    (hRψ_int : ∀ j ∈ Finset.Ico 1 (k + 1), Integrable (fun x ↦ R x * ψ j x) π)
    (hrem_int : Integrable (fun x ↦ R x * rem x) π)
    (hpi : π_η = π.withDensity (fun x ↦ ENNReal.ofReal
      (1 + ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * ψ j x + η ^ (k + 1) * rem x)))
    (hmeas : Measurable (fun x ↦
      1 + ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * ψ j x + η ^ (k + 1) * rem x))
    (hnn : ∀ᵐ x ∂π, 0 ≤ 1 + ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * ψ j x + η ^ (k + 1) * rem x) :
    (∫ x, R x ∂π_η) / η =
      ∑ j ∈ Finset.Ico 1 (k + 1), η ^ (j - 1) * (∫ x, R x * ψ j x ∂π) +
        η ^ k * (∫ x, R x * rem x ∂π) := by
  let w : X → ℝ := fun x ↦ 1 + ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * ψ j x + η ^ (k + 1) * rem x
  have hw_lt : ∀ᵐ x ∂π, ENNReal.ofReal (w x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [hpi, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal hw_lt]
  have hae : (fun x ↦ (ENNReal.ofReal (w x)).toReal • R x) =ᵐ[π]
      fun x ↦ R x + ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * (R x * ψ j x) +
        η ^ (k + 1) * (R x * rem x) := by
    filter_upwards [hnn] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
    have hsum : (∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * ψ j x) * R x =
        ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * (R x * ψ j x) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    change (1 + ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * ψ j x + η ^ (k + 1) * rem x) * R x = _
    rw [add_mul, add_mul, hsum]; ring
  have hsum_int : Integrable (fun x ↦ ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * (R x * ψ j x)) π :=
    integrable_finsetSum (Finset.Ico 1 (k + 1)) fun j hj ↦ (hRψ_int j hj).const_mul (η ^ j)
  have hadd1 := integral_add (f := fun x ↦ R x + ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * (R x * ψ j x))
    (g := fun x ↦ η ^ (k + 1) * (R x * rem x)) (hR_int.add hsum_int) (hrem_int.const_mul _)
  have hadd2 := integral_add (f := R)
    (g := fun x ↦ ∑ j ∈ Finset.Ico 1 (k + 1), η ^ j * (R x * ψ j x)) hR_int hsum_int
  rw [integral_congr_ae hae, hadd1, hadd2, hcentered, zero_add,
    integral_finsetSum (Finset.Ico 1 (k + 1)) fun j hj ↦ (hRψ_int j hj).const_mul (η ^ j),
    integral_const_mul, add_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [integral_const_mul]
    have hpow : η ^ j = η * η ^ (j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow, mul_assoc, mul_div_cancel_left₀ _ hη]
  · rw [pow_succ', mul_assoc, mul_div_cancel_left₀ _ hη]

/-- **Green–Kubo semigroup-resolvent representation on $L_0^2(\pi)$** (L696 & L369). -/
theorem greenKubo_semigroup_eq_resolvent {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsFiniteMeasure π]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    (s_lp : Lp ℝ 2 π) (r : zeroMeanL2 π) :
    let h0 : -κ < (0 : ℝ) := neg_lt_zero.mpr hκ
    let r_sol : zeroMeanL2 π := T₀.resolvent hb 0 h0 r
    (T₀.generator ⟨r_sol, T₀.generator_domain ▸ T₀.resolvent_mem_domain hb 0 h0 r⟩ = -r) ∧
      IntegrableOn (fun t : ℝ ↦
        ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ),
          ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ =
        ⟪s_lp, (r_sol : Lp ℝ 2 π)⟫_ℝ ∧
      ⟪s_lp, (r_sol : Lp ℝ 2 π)⟫_ℝ =
        ∫ x, (s_lp : X → ℝ) x * ((r_sol : Lp ℝ 2 π) : X → ℝ) x ∂π := by
  intro h0 r_sol
  have hinv := T₀.resolventRightInv hb 0 h0 r
  simp only [zero_smul, zero_sub] at hinv
  have hgen : T₀.generator ⟨r_sol, T₀.generator_domain ▸ T₀.resolvent_mem_domain hb 0 h0 r⟩ = -r :=
    neg_inj.mp (by simpa [r_sol] using hinv)
  let φ : zeroMeanL2 π →L[ℝ] ℝ := (innerSL ℝ s_lp).comp (zeroMeanL2 π).subtypeL
  have hint_vec : IntegrableOn (fun t : ℝ ↦ T₀.realOperator t r) (Set.Ioi 0) :=
    (T₀.integrableOn_resolvent_integrand hb 0 h0 r).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi
  have hint_sc : IntegrableOn (fun t : ℝ ↦
      ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) (Set.Ioi 0) :=
    φ.integrable_comp hint_vec.integrable
  have hcomm : ∫ t in Set.Ioi (0 : ℝ), φ (T₀.realOperator t r) =
      φ (∫ t in Set.Ioi (0 : ℝ), T₀.realOperator t r) := φ.integral_comp_comm hint_vec.integrable
  have hrsol_eq : r_sol = ∫ t in Set.Ioi (0 : ℝ), T₀.realOperator t r := by
    dsimp only [r_sol]; rw [T₀.resolvent_apply hb 0 h0 r]
    simp only [zero_mul, neg_zero, Real.exp_zero, one_smul]
  have hinner_int : ∫ x, (s_lp : X → ℝ) x * ((r_sol : Lp ℝ 2 π) : X → ℝ) x ∂π =
      ⟪s_lp, (r_sol : Lp ℝ 2 π)⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  refine ⟨hgen, hint_sc, ?_, hinner_int.symm⟩
  calc ∫ t in Set.Ioi (0 : ℝ),
        ⟪s_lp, ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ
      = ∫ t in Set.Ioi (0 : ℝ), φ (T₀.realOperator t r) := rfl
    _ = φ (∫ t in Set.Ioi (0 : ℝ), T₀.realOperator t r) := hcomm
    _ = ⟪s_lp, (r_sol : Lp ℝ 2 π)⟫_ℝ := by rw [← hrsol_eq]; rfl

/-- **Green–Kubo representation on `Lp ℝ 2 π` under exponential decay along $r$** (L696). -/
theorem greenKubo_semigroup_of_exp_decay {X : Type*} [MeasurableSpace X] (π : Measure X)
    (T_sg : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 π))
    {κ C : ℝ} (hκ : 0 < κ) (s_lp r_lp : Lp ℝ 2 π)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ‖T_sg.realOperator t r_lp‖ ≤ C * Real.exp (-κ * t) * ‖r_lp‖) :
    IntegrableOn (fun t : ℝ ↦ T_sg.realOperator t r_lp) (Set.Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ ⟪s_lp, T_sg.realOperator t r_lp⟫_ℝ) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), ⟪s_lp, T_sg.realOperator t r_lp⟫_ℝ =
        ⟪s_lp, ∫ t in Set.Ioi (0 : ℝ), T_sg.realOperator t r_lp⟫_ℝ ∧
      ⟪s_lp, ∫ t in Set.Ioi (0 : ℝ), T_sg.realOperator t r_lp⟫_ℝ =
        ∫ x, (s_lp : X → ℝ) x *
          ((∫ t in Set.Ioi (0 : ℝ), T_sg.realOperator t r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ T_sg.realOperator t r_lp)
      (volume.restrict (Set.Ioi 0)) :=
    ((T_sg.realOperator_continuousOn_Ici r_lp).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  have hint_vec : IntegrableOn (fun t : ℝ ↦ T_sg.realOperator t r_lp) (Set.Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hκ).integrable.const_mul (C * ‖r_lp‖))
      hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
    calc ‖T_sg.realOperator t r_lp‖ ≤ C * Real.exp (-κ * t) * ‖r_lp‖ := hdecay t ht.le
      _ = C * ‖r_lp‖ * Real.exp (-κ * t) := by ring
  let φ : Lp ℝ 2 π →L[ℝ] ℝ := innerSL ℝ s_lp
  have hint_sc : IntegrableOn (fun t : ℝ ↦ ⟪s_lp, T_sg.realOperator t r_lp⟫_ℝ) (Set.Ioi 0) :=
    φ.integrable_comp hint_vec.integrable
  have hcomm : ∫ t in Set.Ioi (0 : ℝ), ⟪s_lp, T_sg.realOperator t r_lp⟫_ℝ =
      ⟪s_lp, ∫ t in Set.Ioi (0 : ℝ), T_sg.realOperator t r_lp⟫_ℝ :=
    φ.integral_comp_comm hint_vec.integrable
  have hinner_int : ∫ x, (s_lp : X → ℝ) x *
        ((∫ t in Set.Ioi (0 : ℝ), T_sg.realOperator t r_lp : Lp ℝ 2 π) : X → ℝ) x ∂π =
      ⟪s_lp, ∫ t in Set.Ioi (0 : ℝ), T_sg.realOperator t r_lp⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  exact ⟨hint_vec, hint_sc, hcomm, hinner_int.symm⟩

lemma centeringProj_eq_self {X : Type*} [MeasurableSpace X] (π : Measure X)
    {f : X → ℝ} (hf : ∫ y, f y ∂π = 0) : centeringProj π f = f := by
  ext x; simp [centeringProj_apply, hf]

/-- **Single-step weak expansion identity (corrected sign vs. L789)**. -/
theorem weakExpansion_one_step {X : Type*} [MeasurableSpace X]
    {π π_η : Measure X} [IsProbabilityMeasure π_η]
    (L₀ Ltilde L₀Inv : (X → ℝ) → (X → ℝ)) (η : ℝ) (f : X → ℝ) (hf_int : Integrable f π_η)
    (hL₀_int : Integrable (L₀ (L₀Inv (centeringProj π f))) π_η)
    (hLt_int : Integrable (Ltilde (L₀Inv (centeringProj π f))) π_η)
    (hpoisson : L₀ (L₀Inv (centeringProj π f)) = centeringProj π f)
    (hstat : ∫ x, (L₀ (L₀Inv (centeringProj π f)) x +
      η * Ltilde (L₀Inv (centeringProj π f)) x) ∂π_η = 0) :
    ∫ x, f x ∂π_η =
      ∫ x, f x ∂π - η * ∫ x, Ltilde (L₀Inv (centeringProj π f)) x ∂π_η := by
  rw [integral_add hL₀_int (hLt_int.const_mul η), hpoisson, integral_const_mul] at hstat
  have hpi : ∫ x, centeringProj π f x ∂π_η = ∫ x, f x ∂π_η - ∫ y, f y ∂π := by
    simp_rw [centeringProj_apply]
    rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hpi] at hstat; linarith

/-- **Iterated weak-expansion identity (corrected alternating signs & remainder exponent vs.
L794–796)**. -/
theorem weakExpansion_iterated {X : Type*} [MeasurableSpace X]
    {π π_η : Measure X} [IsProbabilityMeasure π_η]
    (L₀ Ltilde L₀Inv : (X → ℝ) → (X → ℝ)) (η : ℝ) (R : X → ℝ) :
    ∀ k : ℕ, 1 ≤ k →
      let T : (X → ℝ) → (X → ℝ) := fun g ↦ Ltilde (L₀Inv (centeringProj π g))
      (∀ j < k, Integrable (T^[j] R) π_η) →
      (∀ j < k, Integrable (L₀ (L₀Inv (centeringProj π (T^[j] R)))) π_η) →
      (∀ j < k, Integrable (T^[j + 1] R) π_η) →
      (∀ j < k, L₀ (L₀Inv (centeringProj π (T^[j] R))) = centeringProj π (T^[j] R)) →
      (∀ j < k, ∫ x, (L₀ (L₀Inv (centeringProj π (T^[j] R))) x +
        η * T^[j + 1] R x) ∂π_η = 0) →
      ∫ x, R x ∂π_η =
        ∫ x, R x ∂π +
          ∑ j ∈ Finset.Ico 1 k, (-η) ^ j * ∫ x, T^[j] R x ∂π +
          (-η) ^ k * ∫ x, T^[k] R x ∂π_η := by
  intro k hk T hInt hL₀Int hTInt hpois hstat
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with hm0 | hm_pos
    · have hm : m = 0 := by omega
      subst hm
      have h1 := weakExpansion_one_step L₀ Ltilde L₀Inv η R (hInt 0 (by omega))
        (hL₀Int 0 (by omega)) (hTInt 0 (by omega)) (hpois 0 (by omega)) (hstat 0 (by omega))
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [h1, pow_one, Function.iterate_one]; dsimp only [T]; ring
    · have hm1 : 1 ≤ m := by omega
      have ihm := ih hm1 (fun j hj ↦ hInt j (by omega)) (fun j hj ↦ hL₀Int j (by omega))
        (fun j hj ↦ hTInt j (by omega)) (fun j hj ↦ hpois j (by omega))
        (fun j hj ↦ hstat j (by omega))
      have hstep := weakExpansion_one_step L₀ Ltilde L₀Inv η (T^[m] R) (hInt m (by omega))
        (hL₀Int m (by omega))
        (by simpa only [Function.iterate_succ_apply'] using hTInt m (by omega))
        (hpois m (by omega))
        (by simpa only [Function.iterate_succ_apply'] using hstat m (by omega))
      have hico : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have hstep' : ∫ x, T^[m] R x ∂π_η =
          ∫ x, T^[m] R x ∂π - η * ∫ x, T^[m + 1] R x ∂π_η := by
        simpa only [Function.iterate_succ_apply'] using hstep
      rw [ihm, hstep', pow_succ']; ring

/-- First-order flux quotient from `weakExpansion_one_step` recovering $+\int S(-\mathcal{L}_0^{-1}
R)\,\mathrm{d}\pi$ (matching L689). -/
theorem weakExpansion_first_order_div {X : Type*} [MeasurableSpace X]
    {π π_η : Measure X} [IsProbabilityMeasure π_η]
    (L₀ Ltilde L₀Inv : (X → ℝ) → (X → ℝ)) {η : ℝ} (hη : η ≠ 0) (R S : X → ℝ)
    (hcentered : ∫ x, R x ∂π = 0) (hR_int : Integrable R π_η)
    (hL₀_int : Integrable (L₀ (L₀Inv R)) π_η) (hLt_int : Integrable (Ltilde (L₀Inv R)) π_η)
    (hpoisson : L₀ (L₀Inv R) = R)
    (hstat : ∫ x, (L₀ (L₀Inv R) x + η * Ltilde (L₀Inv R) x) ∂π_η = 0)
    (hconj : ∫ x, Ltilde (L₀Inv R) x ∂π = ∫ x, S x * L₀Inv R x ∂π) :
    (∫ x, R x ∂π_η) / η =
      ∫ x, S x * (-L₀Inv R x) ∂π +
        (∫ x, Ltilde (L₀Inv R) x ∂π - ∫ x, Ltilde (L₀Inv R) x ∂π_η) := by
  have h1 := weakExpansion_one_step L₀ Ltilde L₀Inv η R hR_int
    (by rwa [centeringProj_eq_self π hcentered]) (by rwa [centeringProj_eq_self π hcentered])
    (by rwa [centeringProj_eq_self π hcentered]) (by rwa [centeringProj_eq_self π hcentered])
  rw [centeringProj_eq_self π hcentered, hcentered, zero_sub] at h1
  have hS : ∫ x, S x * (-L₀Inv R x) ∂π = -∫ x, Ltilde (L₀Inv R) x ∂π := by
    have hneg : (fun x ↦ S x * (-L₀Inv R x)) = fun x ↦ -(S x * L₀Inv R x) := funext fun x ↦ by ring
    rw [hneg, integral_neg, hconj]
  rw [h1, hS]; field_simp [hη]; ring

end PerturbativeAndGreenKubo


end Papers.arxiv_2605_10507
