module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Kernel.Irreducible
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2602_22047.ModelAndBellman
public import TauCeti.Combinatorics.Enumerative.SuccessorArray
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.FiniteEntrance
import TauCeti.Probability.MarkovChain.Occupation
import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Probability.Process.Occupation

/-!
# Population and Empirical Log-Likelihoods and Uniform Law of Large Numbers

Formalization of Section 3.1 of Johannes Milz, Alexander Shapiro, and Enlu
Zhou, *Stochastic Optimal Control with Side Information and Bayesian Learning*
(`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.popLogLik`: population log-likelihood $\lambda(\theta) =
  \mathbb{E}_{P^*}[\log f(\xi \mid \eta, \theta)] = \sum_{\eta \in \mathcal{H}}
  \nu_\eta(\eta) \int_\Xi \log f(\xi \mid \eta, \theta)\,q(\xi \mid \eta)\,\mathrm{d}\xi$
  (`\label{eq:psi}`, using `\eqref{eq:Pstar}`).
* `Papers.arxiv_2602_22047.empLogLik`: empirical log-likelihood $\lambda_N(\theta) =
  \frac{1}{N} \sum_{i=0}^{N-1} \log f(\xi_i \mid \eta_i, \theta)$.
* `Papers.arxiv_2602_22047.thetaStarSet`: population log-likelihood maximizer set $\Theta^* =
  \mathrm{argmax}_{\theta \in \Theta}\, \lambda(\theta)$.
* `Papers.arxiv_2602_22047.IsAperiodicTransition`, `Papers.arxiv_2602_22047.ULLNAssumptions`,
  `Papers.arxiv_2602_22047.ConsistencyAssumptions`,
  `Papers.arxiv_2602_22047.ConsistencyAssumptions.toULLN`: prior-free ULLN hypotheses
  (`\label{assump:consistency}` parts (i,iii,iv,v,vi)) and full Bayesian consistency hypotheses.
* `Papers.arxiv_2602_22047.toRowStochastic`,
  `Papers.arxiv_2602_22047.coe_toRowStochastic_apply`,
  `Papers.arxiv_2602_22047.contextKernel`, `Papers.arxiv_2602_22047.stationaryDist`,
  `Papers.arxiv_2602_22047.isStationaryDist_stationaryDist`,
  `Papers.arxiv_2602_22047.stationaryDist_nonneg`,
  `Papers.arxiv_2602_22047.stationaryDist_pos`: context Markov kernel, unique invariant
  probability distribution $\nu_\eta$, and positivity on finite irreducible chains.
* `Papers.arxiv_2602_22047.trueProcessLaw`: path-space probability law $\mathbb{P}^*$ of the
  Markov-modulated data-generating process $\{(\xi_t, \eta_t)\}_{t \ge 0}$.
* `Papers.arxiv_2602_22047.ae_tendsto_sampleAvg_context_process`: ergodic strong law of large
  numbers for $P^*$-integrable observables along $\{(\xi_t, \eta_t)\}_{t \ge 0}$.
* `Papers.arxiv_2602_22047.continuousOn_popLogLik`,
  `Papers.arxiv_2602_22047.continuousOn_popLogLik_of_consistency`: continuity of
  $\lambda(\theta)$ on $\Theta$.
* `Papers.arxiv_2602_22047.ae_tendsto_iSup_abs_empLogLik_sub_popLogLik`,
  `Papers.arxiv_2602_22047.ae_tendsto_iSup_abs_empLogLik_sub_popLogLik_of_consistency`:
  prior-free uniform law of large numbers
  $\lim_{N \to \infty} \sup_{\theta \in \Theta} |\lambda_N(\theta) - \lambda(\theta)| = 0$
  $\mathbb{P}^*$-almost surely.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* `\label{eq:psi}` (line 757): `popLogLik`.
* `\label{eq:theta-star-set}` (line 765): `thetaStarSet`.
* `\label{eq:phi_N}` (line 772): `empLogLik`.
* `\label{assump:consistency}` (line 778): `ULLNAssumptions`, `ConsistencyAssumptions`.
* `\label{lem:ULLN}` (line 796): `ae_tendsto_iSup_abs_empLogLik_sub_popLogLik`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2602_22047

/-! ### 1. Population and Empirical Log-Likelihoods and Consistency Assumptions -/

section LogLikelihoodDefs

variable {dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
/-- The population log-likelihood
$\lambda(\theta) = \mathbb{E}_{P^*}[\log f(\xi \mid \eta, \theta)] =
\sum_{\eta \in \mathcal{H}} \nu_\eta(\eta) \int_\Xi
\log f(\xi \mid \eta, \theta)\,q(\xi \mid \eta)\,\mathrm{d}\xi$ (using `\eqref{eq:Pstar}`). -/
def popLogLik (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (nu : H → ℝ) (θ : EuclideanSpace ℝ (Fin dTheta)) : ℝ :=
  ∑ h : H, nu h * ∫ ξ in Xi, Real.log (f h θ ξ) * q h ξ

omit [DecidableEq H] in
/-- Definitional unfolding of `popLogLik`. -/
lemma popLogLik_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (nu : H → ℝ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    popLogLik Xi q f nu θ = ∑ h : H, nu h * ∫ ξ in Xi, Real.log (f h θ ξ) * q h ξ := rfl

omit [Fintype H] [DecidableEq H] in
/-- The empirical log-likelihood
$\lambda_N(\theta) = \frac{1}{N} \sum_{i=0}^{N-1} \log f(\xi_i \mid \eta_i, \theta)$
for observations $\{(\xi_i, \eta_i)\}_{i < N}$. -/
def empLogLik (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin dTheta)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, Real.log (f (eta i) θ (xi i))

omit [Fintype H] [DecidableEq H] in
/-- Definitional unfolding of `empLogLik`. -/
lemma empLogLik_def (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin dTheta)) :
    empLogLik f xi eta N θ =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, Real.log (f (eta i) θ (xi i)) := rfl

omit [Fintype H] [DecidableEq H] in
/-- The set $\Theta^* = \mathrm{argmax}_{\theta \in \Theta}\, \lambda(\theta)$ of population
log-likelihood maximizers. -/
def thetaStarSet (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (psi : EuclideanSpace ℝ (Fin dTheta) → ℝ) : Set (EuclideanSpace ℝ (Fin dTheta)) :=
  {θ ∈ Theta | ∀ θ' ∈ Theta, psi θ' ≤ psi θ}

omit [Fintype H] [DecidableEq H] in
/-- Definitional unfolding of `thetaStarSet`. -/
lemma thetaStarSet_def (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (psi : EuclideanSpace ℝ (Fin dTheta) → ℝ) :
    thetaStarSet Theta psi = {θ ∈ Theta | ∀ θ' ∈ Theta, psi θ' ≤ psi θ} := rfl

/-- Aperiodicity predicate for a finite-state context transition matrix $\varpi$: for every
context $h \in \mathcal{H}$, $(\varpi^k)_{h, h} > 0$ for all sufficiently large $k$. -/
def IsAperiodicTransition (varpi : Matrix H H ℝ) : Prop :=
  ∀ h : H, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (varpi ^ k) h h

/-- Definitional unfolding of `IsAperiodicTransition`. -/
lemma isAperiodicTransition_def (varpi : Matrix H H ℝ) :
    IsAperiodicTransition varpi =
      (∀ h : H, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (varpi ^ k) h h) := rfl

/-- Pointwise characterization of `IsAperiodicTransition`. -/
@[simp, grind =]
lemma isAperiodicTransition_iff (varpi : Matrix H H ℝ) :
    IsAperiodicTransition varpi ↔ ∀ h : H, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (varpi ^ k) h h :=
  Iff.rfl

/-- Prior-free regularity assumptions (`\label{assump:consistency}` parts (i,iii,iv,v,vi)) for
the uniform law of large numbers. -/
structure ULLNAssumptions
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) : Prop where
  /-- `(i)` $\Theta \subset \mathbb{R}^{d_\theta}$ is convex. -/
  convex_theta : Convex ℝ Theta
  /-- `(i)` $\Theta \subset \mathbb{R}^{d_\theta}$ is compact. -/
  isCompact_theta : IsCompact Theta
  /-- `(i)` $\Theta$ has nonempty interior. -/
  nonempty_interior_theta : (interior Theta).Nonempty
  /-- `(iii)` $f(\xi \mid \eta, \theta) > 0$ for all $(\xi, \eta, \theta) \in \Xi \times
  \mathcal{H} \times \Theta$. -/
  density_pos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, 0 < f h θ ξ
  /-- `(iv)` $\theta \mapsto f(\xi \mid \eta, \theta)$ is continuous on $\Theta$. -/
  density_cont : ∀ h, ∀ ξ ∈ Xi, ContinuousOn (fun θ ↦ f h θ ξ) Theta
  /-- `(v)` The finite-state context Markov chain $\varpi$ is irreducible. -/
  irreducible_varpi : varpi.IsIrreducible
  /-- `(v)` The finite-state context Markov chain $\varpi$ is aperiodic. -/
  aperiodic_varpi : IsAperiodicTransition varpi
  /-- `(vi)` $\log f(\xi \mid \eta, \theta)$ is dominated by a $P^*$-integrable function
  $M(\eta, \xi)$. -/
  dominating_bound : ∃ M : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
    (∀ h, IntegrableOn (fun ξ ↦ M h ξ * q h ξ) Xi) ∧
    ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, |Real.log (f h θ ξ)| ≤ M h ξ

/-- Regularity assumptions for Bayesian posterior consistency
under Markov context samples. -/
structure ConsistencyAssumptions
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) : Prop where
  /-- `(i)` $\Theta \subset \mathbb{R}^{d_\theta}$ is convex. -/
  convex_theta : Convex ℝ Theta
  /-- `(i)` $\Theta \subset \mathbb{R}^{d_\theta}$ is compact. -/
  isCompact_theta : IsCompact Theta
  /-- `(i)` $\Theta$ has nonempty interior. -/
  nonempty_interior_theta : (interior Theta).Nonempty
  /-- `(ii)` $p(\theta)$ is bounded above and bounded away from $0$ on $\Theta$. -/
  prior_bounds : ∃ c₁ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ c₁ ∧ ∀ θ ∈ Theta, c₂ ≤ p θ ∧ p θ ≤ c₁
  /-- `(iii)` $f(\xi \mid \eta, \theta) > 0$ for all $(\xi, \eta, \theta) \in \Xi \times
  \mathcal{H} \times \Theta$. -/
  density_pos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, 0 < f h θ ξ
  /-- `(iv)` $\theta \mapsto f(\xi \mid \eta, \theta)$ is continuous on $\Theta$. -/
  density_cont : ∀ h, ∀ ξ ∈ Xi, ContinuousOn (fun θ ↦ f h θ ξ) Theta
  /-- `(v)` The finite-state context Markov chain $\varpi$ is irreducible. -/
  irreducible_varpi : varpi.IsIrreducible
  /-- `(v)` The finite-state context Markov chain $\varpi$ is aperiodic. -/
  aperiodic_varpi : IsAperiodicTransition varpi
  /-- `(vi)` $\log f(\xi \mid \eta, \theta)$ is dominated by a $P^*$-integrable function
  $M(\eta, \xi)$. -/
  dominating_bound : ∃ M : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
    (∀ h, IntegrableOn (fun ξ ↦ M h ξ * q h ξ) Xi) ∧
    ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, |Real.log (f h θ ξ)| ≤ M h ξ

/-- Extract the prior-free `ULLNAssumptions` (`\label{assump:consistency}` parts (i,iii,iv,v,vi))
from `ConsistencyAssumptions`. -/
theorem ConsistencyAssumptions.toULLN
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {varpi : Matrix H H ℝ} {p : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hass : ConsistencyAssumptions Xi Theta q f varpi p) :
    ULLNAssumptions Xi Theta q f varpi :=
  ⟨hass.convex_theta, hass.isCompact_theta, hass.nonempty_interior_theta, hass.density_pos,
    hass.density_cont, hass.irreducible_varpi, hass.aperiodic_varpi, hass.dominating_bound⟩

end LogLikelihoodDefs

/-! ### 2. True Process Law $\mathbb{P}^*$ and Markov-Modulated Strong Law of Large Numbers -/

section ProcessConstruction

variable {dXi : ℕ} {H : Type*}

/-- Membership in `Matrix.rowStochastic ℝ≥0 H` for the `ℝ≥0`-cast of a Markov transition matrix
`varpi`. -/
lemma mem_rowStochastic_toRowStochastic [Fintype H] [DecidableEq H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) :
    (Matrix.of fun i j ↦ Real.toNNReal (varpi i j)) ∈ Matrix.rowStochastic ℝ≥0 H := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by positivity, fun i ↦ ?_⟩
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum, NNReal.coe_one, Matrix.of_apply]
  have hsum : ∑ j : H, (Real.toNNReal (varpi i j) : ℝ) = ∑ j : H, varpi i j :=
    Finset.sum_congr rfl fun j _ ↦ Real.coe_toNNReal _ (hw.1 i j)
  rw [hsum, hw.2 i]

/-- Convert a real Markov transition matrix satisfying `IsMarkovTransition` into a
`Matrix.rowStochastic ℝ≥0 H`. -/
def toRowStochastic [Fintype H] [DecidableEq H] {varpi : Matrix H H ℝ}
    (hw : IsMarkovTransition varpi) : Matrix.rowStochastic ℝ≥0 H :=
  ⟨Matrix.of fun i j ↦ Real.toNNReal (varpi i j), mem_rowStochastic_toRowStochastic hw⟩

/-- Definitional unfolding of `toRowStochastic`. -/
lemma toRowStochastic_def [Fintype H] [DecidableEq H] {varpi : Matrix H H ℝ}
    (hw : IsMarkovTransition varpi) :
    toRowStochastic hw =
      ⟨Matrix.of fun i j ↦ Real.toNNReal (varpi i j), mem_rowStochastic_toRowStochastic hw⟩ :=
  rfl

/-- Coercion of an entry of `toRowStochastic hw` back to `ℝ` recovers `varpi i j`. -/
@[simp]
lemma coe_toRowStochastic_apply [Fintype H] [DecidableEq H] {varpi : Matrix H H ℝ}
    (hw : IsMarkovTransition varpi) (i j : H) :
    ((toRowStochastic hw).val i j : ℝ) = varpi i j := by
  simp only [toRowStochastic_def, Matrix.of_apply]
  exact Real.coe_toNNReal _ (hw.1 i j)

/-- Coercion of an entry of `(toRowStochastic hw) ^ n` back to `ℝ` recovers `(varpi ^ n) i j`. -/
lemma coe_toRowStochastic_pow_apply [Fintype H] [DecidableEq H] {varpi : Matrix H H ℝ}
    (hw : IsMarkovTransition varpi) (n : ℕ) (i j : H) :
    ((((toRowStochastic hw) ^ n).val i j : ℝ≥0) : ℝ) = (varpi ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero, OneMemClass.coe_one, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [NNReal.coe_mul, ih i k, coe_toRowStochastic_apply]

/-- Context Markov kernel on `H` induced by a row-stochastic matrix `varpi`. -/
def contextKernel [Fintype H] [DecidableEq H] {varpi : Matrix H H ℝ}
    (hw : IsMarkovTransition varpi) : @Kernel H H ⊤ ⊤ :=
  let _ : MeasurableSpace H := ⊤
  Matrix.rowStochastic.toKernel (toRowStochastic hw)

/-- Definitional unfolding of `contextKernel`. -/
lemma contextKernel_def [Fintype H] [DecidableEq H] {varpi : Matrix H H ℝ}
    (hw : IsMarkovTransition varpi) :
    contextKernel hw =
      let _ : MeasurableSpace H := ⊤
      Matrix.rowStochastic.toKernel (toRowStochastic hw) := rfl

/-- An irreducible Markov transition matrix `varpi` induces a counting-measure-irreducible
Markov kernel `contextKernel hw`. -/
lemma isIrreducible_contextKernel [Fintype H] [DecidableEq H] {varpi : Matrix H H ℝ}
    (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible) :
    let _ : MeasurableSpace H := ⊤
    Kernel.IsIrreducible Measure.count (contextKernel hw) := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  rw [Kernel.reaches_def]
  obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hw.1).mp hIrr x y
  refine ⟨k, ?_⟩
  rw [contextKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos, ← NNReal.coe_pos,
    coe_toRowStochastic_pow_apply hw k x y]
  exact hk

/-- Equivalence between `IsAperiodicTransition varpi` and kernel aperiodicity of
`contextKernel hw`. -/
lemma isAperiodicTransition_iff_isAperiodic_contextKernel [Fintype H] [DecidableEq H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) :
    IsAperiodicTransition varpi ↔
      let _ : MeasurableSpace H := ⊤
      (contextKernel hw).IsAperiodic := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have hpos_iff (x : H) (k : ℕ) :
      0 < ((contextKernel hw) ^ k) x {x} ↔ 0 < (varpi ^ k) x x := by
    rw [contextKernel_def, ← Matrix.rowStochastic.toKernel_pow,
      Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos, ← NNReal.coe_pos,
      coe_toRowStochastic_pow_apply hw k x x]
  constructor
  · intro hAp
    rw [Kernel.isAperiodic_iff]
    intro x
    obtain ⟨N, hN⟩ := hAp x
    set k := max N 1
    have hk1_mem : k ∈ (contextKernel hw).returnLengths x := by
      rw [Kernel.mem_returnLengths, hpos_iff]
      exact ⟨le_max_right N 1, hN k (le_max_left N 1)⟩
    have hk2_mem : k + 1 ∈ (contextKernel hw).returnLengths x := by
      rw [Kernel.mem_returnLengths, hpos_iff]
      exact ⟨Nat.succ_pos k, hN (k + 1) (le_trans (le_max_left N 1) (Nat.le_succ k))⟩
    have hd1 : (contextKernel hw).period x ∣ k :=
      Kernel.period_dvd_of_mem_returnLengths hk1_mem
    have hd2 : (contextKernel hw).period x ∣ k + 1 :=
      Kernel.period_dvd_of_mem_returnLengths hk2_mem
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hd1).mp hd2)
  · intro hAp x
    rw [Kernel.isAperiodic_iff] at hAp
    have hev := Kernel.eventually_pos_pow_apply_singleton_self_of_period_eq_one (hAp x)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, fun k hk ↦ (hpos_iff x k).mp (hN k hk)⟩

/-- `contextKernel hw` is a Markov kernel with respect to the discrete `⊤` σ-algebra. -/
lemma isMarkovKernel_contextKernel [Fintype H] [DecidableEq H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) :
    let _ : MeasurableSpace H := ⊤
    IsMarkovKernel (contextKernel hw) := by
  let _ : MeasurableSpace H := ⊤
  rw [contextKernel_def]; infer_instance

/-- Unique invariant probability measure on $\mathcal{H}$ for an irreducible Markov transition
matrix $\varpi$, constructed via `ProbabilityTheory.Kernel.existsUnique_invariant_probability`. -/
def stationaryDistMeasure [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible) :
    let _ : MeasurableSpace H := ⊤
    Measure H :=
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := isMarkovKernel_contextKernel hw
  have _ : Kernel.IsIrreducible Measure.count (contextKernel hw) :=
    isIrreducible_contextKernel hw hIrr
  (Kernel.existsUnique_invariant_probability (contextKernel hw)).choose

/-- Definitional unfolding of `stationaryDistMeasure`. -/
lemma stationaryDistMeasure_def [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible) :
    let _ : MeasurableSpace H := ⊤
    stationaryDistMeasure hw hIrr =
      let _ : MeasurableSpace H := ⊤
      have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
      have _ : IsMarkovKernel (contextKernel hw) := isMarkovKernel_contextKernel hw
      have _ : Kernel.IsIrreducible Measure.count (contextKernel hw) :=
        isIrreducible_contextKernel hw hIrr
      (Kernel.existsUnique_invariant_probability (contextKernel hw)).choose := rfl

private lemma stationaryDistMeasure_props [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible) :
    let _ : MeasurableSpace H := ⊤
    IsProbabilityMeasure (stationaryDistMeasure hw hIrr) ∧
      (contextKernel hw).Invariant (stationaryDistMeasure hw hIrr) := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := isMarkovKernel_contextKernel hw
  have _ : Kernel.IsIrreducible Measure.count (contextKernel hw) :=
    isIrreducible_contextKernel hw hIrr
  exact (Kernel.existsUnique_invariant_probability (contextKernel hw)).choose_spec.1

lemma isProbabilityMeasure_stationaryDistMeasure [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible) :
    let _ : MeasurableSpace H := ⊤
    IsProbabilityMeasure (stationaryDistMeasure hw hIrr) :=
  (stationaryDistMeasure_props hw hIrr).1

lemma invariant_stationaryDistMeasure [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible) :
    let _ : MeasurableSpace H := ⊤
    (contextKernel hw).Invariant (stationaryDistMeasure hw hIrr) :=
  (stationaryDistMeasure_props hw hIrr).2

/-- Unique stationary probability distribution $\nu_\eta : \mathcal{H} \to \mathbb{R}$ of an
irreducible finite-state Markov transition matrix $\varpi$. -/
def stationaryDist [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible)
    (h : H) : ℝ :=
  let _ : MeasurableSpace H := ⊤
  (stationaryDistMeasure hw hIrr).real {h}

/-- Definitional unfolding of `stationaryDist`. -/
lemma stationaryDist_def [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible)
    (h : H) :
    stationaryDist hw hIrr h =
      let _ : MeasurableSpace H := ⊤
      (stationaryDistMeasure hw hIrr).real {h} := rfl

/-- Kac's return-time identity for `stationaryDist`: $\nu_\eta(h) = m_h^{-1}$. -/
lemma stationaryDist_eq_inv_meanReturnTime [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible)
    (h : H) :
    stationaryDist hw hIrr h =
      let _ : MeasurableSpace H := ⊤
      (@Kernel.meanReturnTime H ⊤ (contextKernel hw)
        (isMarkovKernel_contextKernel hw) h)⁻¹.toReal := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := isMarkovKernel_contextKernel hw
  have _ := isIrreducible_contextKernel hw hIrr
  have ⟨_, hinv⟩ := stationaryDistMeasure_props hw hIrr
  rw [stationaryDist_def, Measure.real_def, hinv.apply_singleton_eq_inv_meanReturnTime h]

/-- Nonnegativity of `stationaryDist`. -/
lemma stationaryDist_nonneg [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible)
    (h : H) :
    0 ≤ stationaryDist hw hIrr h := by
  rw [stationaryDist_def]
  exact measureReal_nonneg

/-- Strict positivity of `stationaryDist` at every state of an irreducible finite chain. -/
lemma stationaryDist_pos [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible)
    (h : H) :
    0 < stationaryDist hw hIrr h := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := isMarkovKernel_contextKernel hw
  have _ := isIrreducible_contextKernel hw hIrr
  have ⟨_, hinv⟩ := stationaryDistMeasure_props hw hIrr
  rw [stationaryDist_def, Measure.real_def]
  exact ENNReal.toReal_pos (hinv.apply_singleton_pos h).ne'
    (measure_ne_top (stationaryDistMeasure hw hIrr) {h})

/-- The total mass of `stationaryDist` equals `1`. -/
lemma stationaryDist_sum_eq_one [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible) :
    ∑ h : H, stationaryDist hw hIrr h = 1 := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (stationaryDistMeasure hw hIrr) :=
    isProbabilityMeasure_stationaryDistMeasure hw hIrr
  simp_rw [stationaryDist_def]
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- `stationaryDist hw hIrr` satisfies `IsStationaryDist varpi`. -/
lemma isStationaryDist_stationaryDist [Fintype H] [DecidableEq H] [Nonempty H]
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible) :
    IsStationaryDist varpi (stationaryDist hw hIrr) := by
  refine ⟨stationaryDist_nonneg hw hIrr, stationaryDist_sum_eq_one hw hIrr, fun h' ↦ ?_⟩
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := isMarkovKernel_contextKernel hw
  have _ : IsProbabilityMeasure (stationaryDistMeasure hw hIrr) :=
    isProbabilityMeasure_stationaryDistMeasure hw hIrr
  have hinv := (Kernel.invariant_iff_singleton.mp (invariant_stationaryDistMeasure hw hIrr)) h'
  have hfin : ∀ h : H, stationaryDistMeasure hw hIrr {h} * (contextKernel hw) h {h'} ≠ ⊤ := by
    intro h
    exact ENNReal.mul_ne_top (measure_ne_top (stationaryDistMeasure hw hIrr) {h})
      (by
        rw [contextKernel_def, Matrix.rowStochastic.toKernel_apply_singleton]
        exact ENNReal.coe_ne_top)
  have htoReal := congrArg ENNReal.toReal hinv
  rw [tsum_fintype, ENNReal.toReal_sum (fun h _ ↦ hfin h)] at htoReal
  simp_rw [stationaryDist_def, Measure.real_def]
  rw [← htoReal]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [ENNReal.toReal_mul, contextKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.coe_toReal, coe_toRowStochastic_apply]

/-- Conditional randomness probability measure $Q_h(\mathrm{d}\xi) = q(\xi \mid h)\,\mathrm{d}\xi$
on $\mathbb{R}^{d_\xi}$ supported on $\Xi$. -/
def condRandMeasure (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (h : H) :
    Measure (EuclideanSpace ℝ (Fin dXi)) :=
  (volume.restrict Xi).withDensity (fun ξ ↦ ENNReal.ofReal (q h ξ))

/-- Definitional unfolding of `condRandMeasure`. -/
lemma condRandMeasure_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ) (h : H) :
    condRandMeasure Xi q h =
      (volume.restrict Xi).withDensity (fun ξ ↦ ENNReal.ofReal (q h ξ)) := rfl

lemma isProbabilityMeasure_condRandMeasure {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hq : IsCondDensity Xi q) (h : H) :
    IsProbabilityMeasure (condRandMeasure Xi q h) := by
  refine ⟨?_⟩
  rw [condRandMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hq_int : IntegrableOn (q h) Xi := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hq.2.2 h] at h0
    norm_num at h0
  have h1 := ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ fun ξ ↦ hq.2.1 h ξ)
  rw [hq.2.2 h, ENNReal.ofReal_one] at h1
  exact h1.symm

/-- Path-space realization map pairing a context sequence $\eta : \mathbb{N} \to \mathcal{H}$ with
an i.i.d. array $\xi_{\mathrm{grid}} : \mathcal{H} \times \mathbb{N} \to \mathbb{R}^{d_\xi}$
by reading the $c_t$-th draw from $Q_{\eta_t}$, where $c_t = \mathrm{visitCount}(\eta, \eta_t, t)$.
-/
def realizePath (p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin dXi))) :
    ℕ → EuclideanSpace ℝ (Fin dXi) × H :=
  fun t ↦ (p.2 (p.1 t, visitCount p.1 (p.1 t) t), p.1 t)

lemma measurable_realizePath [Finite H] :
    let _ : MeasurableSpace H := ⊤
    Measurable (realizePath (dXi := dXi) (H := H)) := by
  classical
  let _ : MeasurableSpace H := ⊤
  refine measurable_pi_iff.mpr fun t ↦ Measurable.prodMk ?_ ?_
  · have hcnt_aux : ∀ k : ℕ, Measurable fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin dXi)) ↦
        visitCount p.1 (p.1 t) k := by
      intro k
      induction k with
      | zero =>
        simp_rw [visitCount_zero]
        exact measurable_const
      | succ k ih =>
        simp_rw [visitCount_succ]
        have hpair : MeasurableSet {p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin dXi)) |
            p.1 k = p.1 t} := by
          have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
          exact measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
            ((measurable_pi_apply t).comp measurable_fst)
        exact Measurable.ite hpair (ih.add measurable_const) ih
    have hidx : Measurable fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin dXi)) ↦
        (p.1 t, visitCount p.1 (p.1 t) t) :=
      ((measurable_pi_apply t).comp measurable_fst).prodMk (hcnt_aux t)
    refine fun s hs ↦ ?_
    have heq : (fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin dXi)) ↦
        p.2 (p.1 t, visitCount p.1 (p.1 t) t)) ⁻¹' s =
        ⋃ j : H × ℕ,
          {p | (p.1 t, visitCount p.1 (p.1 t) t) = j} ∩ {p | p.2 j ∈ s} := by
      ext p; simp
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦
      (hidx (measurableSet_singleton j)).inter (((measurable_pi_apply j).comp measurable_snd) hs)
  · exact (measurable_pi_apply t).comp measurable_fst

/-- The path-space probability law $\mathbb{P}^*$ of $\{(\xi_t, \eta_t)\}_{t \ge 0}$ started at
deterministic initial context $\eta_0 = \eta_{\mathrm{init}}$. -/
def trueProcessLaw [Fintype H] [DecidableEq H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta_init : H) :
    let _ : MeasurableSpace H := ⊤
    Measure (ℕ → EuclideanSpace ℝ (Fin dXi) × H) :=
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by
    unfold contextKernel; infer_instance
  let P_H : Measure (ℕ → H) := markovChainLaw (Measure.dirac eta_init) (contextKernel hw)
  let P_grid : Measure (H × ℕ → EuclideanSpace ℝ (Fin dXi)) :=
    Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1)
  (P_H.prod P_grid).map realizePath

/-- Definitional unfolding of `trueProcessLaw`. -/
lemma trueProcessLaw_def [Fintype H] [DecidableEq H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta_init : H) :
    let _ : MeasurableSpace H := ⊤
    trueProcessLaw Xi q hw eta_init =
      let _ : MeasurableSpace H := ⊤
      have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
      have _ : IsMarkovKernel (contextKernel hw) := by
        unfold contextKernel; infer_instance
      let P_H : Measure (ℕ → H) := markovChainLaw (Measure.dirac eta_init) (contextKernel hw)
      let P_grid : Measure (H × ℕ → EuclideanSpace ℝ (Fin dXi)) :=
        Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1)
      (P_H.prod P_grid).map realizePath := rfl

private lemma sum_indicator_visitCount_eq [DecidableEq H] (η : ℕ → H) (h : H) (g : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (if η i = h then g (visitCount η h i) else 0)) =
      ∑ k ∈ Finset.range (visitCount η h N), g k := by
  induction N with
  | zero => simp [visitCount_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, visitCount_succ]
    by_cases hN : η N = h
    · simp only [hN, ↓reduceIte]
      rw [Finset.sum_range_succ, add_comm]
    · simp [hN]

private lemma integral_condRandMeasure {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    (hXi : MeasurableSet Xi) {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hq : IsCondDensity Xi q) (h : H) {φ : EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hφ_int : IntegrableOn (fun ξ ↦ φ ξ * q h ξ) Xi) :
    Integrable φ (condRandMeasure Xi q h) ∧
      ∫ ξ, φ ξ ∂(condRandMeasure Xi q h) = ∫ ξ in Xi, φ ξ * q h ξ := by
  have hint_prod : Integrable (fun ξ ↦ (ENNReal.ofReal (q h ξ)).toReal • φ ξ)
      (volume.restrict Xi) := by
    refine hφ_int.congr_fun (fun ξ _ ↦ ?_) hXi
    rw [ENNReal.toReal_ofReal (hq.2.1 h ξ), smul_eq_mul, mul_comm]
  have hint_wd : Integrable φ ((volume.restrict Xi).withDensity (fun ξ ↦ ENNReal.ofReal (q h ξ))) :=
    (integrable_withDensity_iff_integrable_smul' (hq.1 h).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr hint_prod
  refine ⟨hint_wd, ?_⟩
  rw [condRandMeasure, integral_withDensity_eq_integral_toReal_smul (hq.1 h).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) φ]
  refine setIntegral_congr_fun hXi fun ξ _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hq.2.1 h ξ), smul_eq_mul, mul_comm]

private lemma indepFun_eval_infinitePi {ι α : Type*} [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) :
    IndepFun (fun x : ι → α ↦ x i) (fun x : ι → α ↦ x j) (Measure.infinitePi μ) := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hinter : ((fun x : ι → α ↦ x i) ⁻¹' A) ∩ ((fun x : ι → α ↦ x j) ⁻¹' B) =
      Set.pi ({i, j} : Finset ι) (fun k ↦ if k = i then A else if k = j then B else Set.univ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.coe_pair, Set.mem_pi,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxi, hxj⟩ k (rfl | rfl)
      · simpa using hxi
      · simp [hij.symm, hxj]
    · intro hk
      exact ⟨by simpa using hk i (Or.inl rfl),
        by have := hk j (Or.inr rfl); simpa [hij.symm] using this⟩
  rw [hinter, Measure.infinitePi_pi]
  · rw [Finset.prod_pair hij]
    simp only [↓reduceIte, hij.symm]
    rw [← Measure.infinitePi_map_eval μ i, Measure.map_apply (measurable_pi_apply i) hA,
      ← Measure.infinitePi_map_eval μ j, Measure.map_apply (measurable_pi_apply j) hB]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa using hA
    · simpa [hij.symm] using hB

private lemma ae_tendsto_infinitePi_eval_avg {ι α : Type*} [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (idx : ℕ → ι) (hidx : Function.Injective idx)
    (μ₀ : Measure α) (hμ_eq : ∀ k, μ (idx k) = μ₀)
    (g : α → ℝ) (hg_meas : Measurable g) (hg_int : Integrable g μ₀) :
    ∀ᵐ x ∂(Measure.infinitePi μ),
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, g (x (idx k)))
        atTop (𝓝 (∫ a, g a ∂μ₀)) := by
  let X : ℕ → (ι → α) → ℝ := fun k x ↦ g (x (idx k))
  have h_indep : Pairwise fun k₁ k₂ ↦ X k₁ ⟂ᵢ[Measure.infinitePi μ] X k₂ :=
    fun _ _ hne ↦ (indepFun_eval_infinitePi μ (hidx.ne hne)).comp hg_meas hg_meas
  have h_law : ∀ k : ℕ, HasLaw (X k) (μ₀.map g) (Measure.infinitePi μ) := by
    intro k
    refine ⟨(hg_meas.comp (measurable_pi_apply (idx k))).aemeasurable, ?_⟩
    change Measure.map (g ∘ fun x : ι → α ↦ x (idx k)) (Measure.infinitePi μ) = Measure.map g μ₀
    rw [← Measure.map_map hg_meas (measurable_pi_apply (idx k)),
      Measure.infinitePi_map_eval, hμ_eq k]
  have h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) (Measure.infinitePi μ) (Measure.infinitePi μ) :=
    fun k ↦ (h_law k).identDistrib (h_law 0)
  have hev0 : HasLaw (fun x : ι → α ↦ x (idx 0)) μ₀ (Measure.infinitePi μ) :=
    ⟨(measurable_pi_apply (idx 0)).aemeasurable,
      (Measure.infinitePi_map_eval μ (idx 0)).trans (hμ_eq 0)⟩
  have hint_X0 : Integrable (X 0) (Measure.infinitePi μ) := by
    rw [← hev0.map_eq] at hg_int
    exact (integrable_map_measure hg_meas.aestronglyMeasurable
      (measurable_pi_apply (idx 0)).aemeasurable).mp hg_int
  have hint_val : ∫ x, X 0 x ∂(Measure.infinitePi μ) = ∫ a, g a ∂μ₀ := by
    rw [← hev0.map_eq, integral_map (measurable_pi_apply (idx 0)).aemeasurable
      hg_meas.aestronglyMeasurable]
  have hslln := ProbabilityTheory.strong_law_ae X hint_X0 h_indep h_ident
  rw [hint_val] at hslln
  simpa only [X, smul_eq_mul] using hslln

private lemma ae_tendsto_infinitePi_coord_avg [Countable H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (φ : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hφ_meas : ∀ h, Measurable (φ h))
    (hφ_int : ∀ h, IntegrableOn (fun ξ ↦ φ h ξ * q h ξ) Xi) :
    ∀ᵐ ξ_grid ∂(Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1)),
      ∀ h : H,
        Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, φ h (ξ_grid (h, k)))
          atTop (𝓝 (∫ ξ in Xi, φ h ξ * q h ξ)) := by
  have _ : ∀ idx : H × ℕ, IsProbabilityMeasure (condRandMeasure Xi q idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq idx.1
  rw [ae_all_iff]
  intro h
  have _ : IsProbabilityMeasure (condRandMeasure Xi q h) :=
    isProbabilityMeasure_condRandMeasure hq h
  obtain ⟨hint0, heq_int⟩ := integral_condRandMeasure hXi hq h (hφ_int h)
  rw [← heq_int]
  exact ae_tendsto_infinitePi_eval_avg (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1)
    (fun k ↦ (h, k)) (fun _ _ hk ↦ (Prod.mk.inj hk).2)
    (condRandMeasure Xi q h) (fun _ ↦ rfl) (φ h) (hφ_meas h) hint0

/-- **Ergodic Strong Law of Large Numbers for $\{(\xi_t, \eta_t)\}_{t \ge 0}$**: when the finite
context Markov chain $\varpi$ is irreducible with stationary distribution $\nu$, for any observable
$\phi : \mathcal{H} \times \mathbb{R}^{d_\xi} \to \mathbb{R}$ measurable in $\xi$ and
$q(\cdot \mid h)$-integrable on $\Xi$ for every $h \in \mathcal{H}$,
$\frac{1}{N} \sum_{i=0}^{N-1} \phi(\eta_i, \xi_i) \to \sum_{h \in \mathcal{H}} \nu(h)
\int_\Xi \phi(h, \xi)\,q(\xi \mid h)\,\mathrm{d}\xi$ $\mathbb{P}^*$-almost surely. -/
theorem ae_tendsto_sampleAvg_context_process [Fintype H] [DecidableEq H] [Nonempty H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (hIrr : varpi.IsIrreducible)
    (eta_init : H) (φ : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hφ_meas : ∀ h, Measurable (φ h))
    (hφ_int : ∀ h, IntegrableOn (fun ξ ↦ φ h ξ * q h ξ) Xi) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, φ (ω i).2 (ω i).1)
        atTop (𝓝 (∑ h : H, stationaryDist hw hIrr h *
          ∫ ξ in Xi, φ h ξ * q h ξ)) := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := isMarkovKernel_contextKernel hw
  have _ : ∀ idx : H × ℕ, IsProbabilityMeasure (condRandMeasure Xi q idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq idx.1
  generalize hP_H : markovChainLaw (Measure.dirac eta_init) (contextKernel hw) = P_H
  generalize hP_grid : Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1) = P_grid
  have _ : IsProbabilityMeasure P_H := by rw [← hP_H]; infer_instance
  have _ : IsProbabilityMeasure P_grid := by rw [← hP_grid]; infer_instance
  have hlaw_eq : trueProcessLaw Xi q hw eta_init = (P_H.prod P_grid).map realizePath := by
    rw [← hP_H, ← hP_grid]; rfl
  rw [hlaw_eq]
  have _ : Kernel.IsIrreducible Measure.count (contextKernel hw) :=
    isIrreducible_contextKernel hw hIrr
  have hae_H : ∀ᵐ η ∂P_H, ∀ h : H,
      Tendsto (fun N : ℕ ↦ (visitCount η h N : ℝ) / (N : ℝ)) atTop
        (𝓝 (stationaryDist hw hIrr h)) := by
    rw [ae_all_iff]
    intro h
    have hRec : (contextKernel hw).IsRecurrent eta_init :=
      Kernel.isRecurrent_of_finite (κ := contextKernel hw) eta_init
    have hHit := hRec.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac eta_init) h
    have hOcc := Measure.ae_tendsto_visitCount_div_markovChainLaw
      (Measure.dirac eta_init) (contextKernel hw) h
    rw [hP_H] at hHit hOcc
    filter_upwards [hHit, hOcc] with η hη_hit hη_occ
    rw [ite_eq_left_iff.mpr fun hneg ↦ absurd hη_hit hneg] at hη_occ
    rw [stationaryDist_eq_inv_meanReturnTime hw hIrr h]
    exact (tendsto_visitCount_shift_iterate_div_iff η h 1 _).mp hη_occ
  have hae_grid : ∀ᵐ ξ_grid ∂P_grid, ∀ h : H,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, φ h (ξ_grid (h, k)))
        atTop (𝓝 (∫ ξ in Xi, φ h ξ * q h ξ)) :=
    hP_grid ▸ ae_tendsto_infinitePi_coord_avg hXi hq φ hφ_meas hφ_int
  have hae_prod : ∀ᵐ p ∂(P_H.prod P_grid),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
          φ (realizePath p i).2 (realizePath p i).1)
        atTop (𝓝 (∑ h : H, stationaryDist hw hIrr h * ∫ ξ in Xi, φ h ξ * q h ξ)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_H,
      Measure.quasiMeasurePreserving_snd.ae hae_grid] with p hη hξ
    have hdecomp (N : ℕ) :
        (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, φ (realizePath p i).2 (realizePath p i).1 =
          ∑ h : H, ((visitCount p.1 h N : ℝ) / (N : ℝ)) *
            ((visitCount p.1 h N : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (visitCount p.1 h N), φ h (p.2 (h, k))) := by
      have hsplit : (∑ i ∈ Finset.range N, φ (realizePath p i).2 (realizePath p i).1) =
          ∑ h : H, ∑ k ∈ Finset.range (visitCount p.1 h N), φ h (p.2 (h, k)) := by
        simp_rw [← sum_indicator_visitCount_eq p.1 _ (fun k ↦ φ _ (p.2 (_, k))) N]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [realizePath]
      rw [hsplit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hc : visitCount p.1 h N = 0
      · simp [hc]
      · have hc_ne : (visitCount p.1 h N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
        field_simp [hc_ne]
    simp_rw [hdecomp]
    refine tendsto_finsetSum Finset.univ fun h _ ↦ ?_
    have h_occ := hη h
    have h_avg := hξ h
    have hstat_pos : 0 < stationaryDist hw hIrr h := stationaryDist_pos hw hIrr h
    have hc_tendsto : Tendsto (fun N : ℕ ↦ visitCount p.1 h N) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      have hpos_ev : ∀ᶠ N : ℕ in atTop,
          stationaryDist hw hIrr h / 2 < (visitCount p.1 h N : ℝ) / (N : ℝ) :=
        h_occ.eventually (lt_mem_nhds (half_lt_self hstat_pos))
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hpos_ev
      refine ⟨max N₀ (Nat.ceil (2 * (M : ℝ) / stationaryDist hw hIrr h) + 1), fun N hN ↦ ?_⟩
      have hN_ge0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
      have hN_gt : 2 * (M : ℝ) / stationaryDist hw hIrr h < (N : ℝ) := by
        have h1 : (Nat.ceil (2 * (M : ℝ) / stationaryDist hw hIrr h) + 1 : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) hN
        linarith [Nat.le_ceil (2 * (M : ℝ) / stationaryDist hw hIrr h)]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 0 ≤ 2 * (M : ℝ) / stationaryDist hw hIrr h := by positivity
        linarith
      have h1 := (div_lt_div_iff₀ zero_lt_two hN_pos).mp (hN₀ N hN_ge0)
      have h2 : 2 * (M : ℝ) < stationaryDist hw hIrr h * (N : ℝ) :=
        (div_lt_iff₀ hstat_pos).mp hN_gt |>.trans_eq (mul_comm _ _)
      have h3 : (M : ℝ) < (visitCount p.1 h N : ℝ) := by linarith
      exact (Nat.lt_of_ceil_lt (by exact_mod_cast h3)).le
    exact h_occ.mul (h_avg.comp hc_tendsto)
  have hφ_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dXi) × H ↦ φ p.2 p.1) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin dXi) × H ↦ φ p.2 p.1) =
        fun p ↦ ∑ h : H, if p.2 = h then φ h p.1 else 0 := by
      ext p; simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun h _ ↦
      Measurable.ite ((measurableSet_singleton h).preimage measurable_snd)
        ((hφ_meas h).comp measurable_fst) measurable_const
  have hmeas_lim : MeasurableSet {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H |
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, φ (ω i).2 (ω i).1)
        atTop (𝓝 (∑ h : H, stationaryDist hw hIrr h * ∫ ξ in Xi, φ h ξ * q h ξ))} :=
    measurableSet_tendsto
      (𝓝 (∑ h : H, stationaryDist hw hIrr h * ∫ ξ in Xi, φ h ξ * q h ξ))
      (fun N ↦ measurable_const.mul
        (Finset.measurable_sum (Finset.range N) fun i _ ↦
          hφ_joint.comp (measurable_pi_apply i)))
  rw [ae_map_iff measurable_realizePath.aemeasurable hmeas_lim]
  exact hae_prod

end ProcessConstruction

/-! ### 3. Uniform Law of Large Numbers -/

section UniformLLNSection

variable {dXi dTheta : ℕ} {H : Type*}

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (S : Set α)
    (hg : ∀ i ∈ s, ContinuousOn (g i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Continuity of the population log-likelihood $\lambda(\theta)$ on $\Theta$ under
`ULLNAssumptions`. -/
theorem continuousOn_popLogLik [Fintype H] [DecidableEq H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ}
    (hass : ULLNAssumptions Xi Theta q f varpi)
    (nu : H → ℝ) :
    ContinuousOn (popLogLik Xi q f nu) Theta := by
  obtain ⟨M, hM_int, hM_dom⟩ := hass.dominating_bound
  refine continuousOn_sum_finset Finset.univ _ Theta fun h _ ↦ continuousOn_const.mul ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u θ hu_lim ↦ ?_
  change Tendsto (fun n : ℕ ↦ ∫ ξ in Xi, Real.log (f h (u n).1 ξ) * q h ξ) atTop
    (𝓝 (∫ ξ in Xi, Real.log (f h θ.1 ξ) * q h ξ))
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ M h ξ * q h ξ)
    (fun n ↦ (((hf.1 h (u n).1).log.mul (hq.1 h)).aestronglyMeasurable).restrict)
    (hM_int h)
    (fun n ↦ ?_)
    (?_)
  · filter_upwards [ae_restrict_mem hXi] with ξ hξ
    change |Real.log (f h (u n).1 ξ) * q h ξ| ≤ M h ξ * q h ξ
    rw [abs_mul, abs_of_nonneg (hq.2.1 h ξ)]
    exact mul_le_mul_of_nonneg_right (hM_dom h ξ hξ (u n).1 (u n).2) (hq.2.1 h ξ)
  · filter_upwards [ae_restrict_mem hXi] with ξ hξ
    change Tendsto (fun n : ℕ ↦ Real.log (f h (u n).1 ξ) * q h ξ) atTop
      (𝓝 (Real.log (f h θ.1 ξ) * q h ξ))
    have hcont_log : ContinuousOn (fun θ' ↦ Real.log (f h θ' ξ) * q h ξ) Theta :=
      ((hass.density_cont h ξ hξ).log fun θ' hθ' ↦ (hass.density_pos h ξ hξ θ' hθ').ne').mul
        continuousOn_const
    exact ((continuousOn_iff_continuous_domRestrict.mp hcont_log).continuousAt.tendsto).comp hu_lim

/-- Continuity of the population log-likelihood $\lambda(\theta)$ on $\Theta$ under
`ConsistencyAssumptions`. -/
theorem continuousOn_popLogLik_of_consistency [Fintype H] [DecidableEq H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} {p : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    (nu : H → ℝ) :
    ContinuousOn (popLogLik Xi q f nu) Theta :=
  continuousOn_popLogLik hXi hq hf hass.toULLN nu

private noncomputable def denseBallSubset
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (θ₀ : EuclideanSpace ℝ (Fin dTheta)) (r : ℝ) :
    Set (Theta ∩ Metric.closedBall θ₀ r : Set (EuclideanSpace ℝ (Fin dTheta))) :=
  (TopologicalSpace.exists_countable_dense
    (Theta ∩ Metric.closedBall θ₀ r : Set (EuclideanSpace ℝ (Fin dTheta)))).choose

private lemma countable_denseBallSubset
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (θ₀ : EuclideanSpace ℝ (Fin dTheta)) (r : ℝ) :
    Countable (denseBallSubset Theta θ₀ r) :=
  (TopologicalSpace.exists_countable_dense
    (Theta ∩ Metric.closedBall θ₀ r : Set (EuclideanSpace ℝ (Fin dTheta)))).choose_spec.1

private lemma denseRange_denseBallSubset
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (θ₀ : EuclideanSpace ℝ (Fin dTheta)) (r : ℝ) :
    Dense (denseBallSubset Theta θ₀ r) :=
  (TopologicalSpace.exists_countable_dense
    (Theta ∩ Metric.closedBall θ₀ r : Set (EuclideanSpace ℝ (Fin dTheta)))).choose_spec.2

private noncomputable def localLogOsc
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin dTheta)) (r : ℝ)
    (h : H) (ξ : EuclideanSpace ℝ (Fin dXi)) : ℝ := by
  classical
  have _ : Countable (denseBallSubset Theta θ₀ r) := countable_denseBallSubset Theta θ₀ r
  exact ⨆ d : denseBallSubset Theta θ₀ r,
    if ξ ∈ Xi then |Real.log (f h d.1.1 ξ) - Real.log (f h θ₀ ξ)| else 0

private lemma measurable_localLogOsc
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (θ₀ : EuclideanSpace ℝ (Fin dTheta)) (r : ℝ) (h : H) :
    Measurable (localLogOsc Xi Theta f θ₀ r h) := by
  classical
  unfold localLogOsc
  have _ : Countable (denseBallSubset Theta θ₀ r) := countable_denseBallSubset Theta θ₀ r
  refine Measurable.iSup fun d ↦ ?_
  refine Measurable.ite hXi ?_ measurable_const
  exact ((hf.1 h d.1.1).log.sub (hf.1 h θ₀).log).norm

private lemma localLogOsc_bddAbove
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {M : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hM_dom : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, |Real.log (f h θ ξ)| ≤ M h ξ)
    {θ₀ : EuclideanSpace ℝ (Fin dTheta)} (hθ₀ : θ₀ ∈ Theta) (r : ℝ) (h : H)
    (ξ : EuclideanSpace ℝ (Fin dXi)) :
    BddAbove (Set.range fun d : denseBallSubset Theta θ₀ r ↦
      by classical exact if ξ ∈ Xi then |Real.log (f h d.1.1 ξ) - Real.log (f h θ₀ ξ)| else 0) := by
  classical
  refine ⟨max 0 (2 * M h ξ), ?_⟩
  rintro _ ⟨d, rfl⟩
  split_ifs with hξ
  · have h1 := hM_dom h ξ hξ d.1.1 d.1.2.1
    have h2 := hM_dom h ξ hξ θ₀ hθ₀
    exact le_trans ((abs_sub _ _).trans (by linarith)) (le_max_right _ _)
  · exact le_max_left _ _

private lemma nonempty_denseBallSubset
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {θ₀ : EuclideanSpace ℝ (Fin dTheta)} (hθ₀ : θ₀ ∈ Theta) {r : ℝ} (hr : 0 ≤ r) :
    Nonempty (denseBallSubset Theta θ₀ r) := by
  have hcl := denseRange_denseBallSubset Theta θ₀ r
  let k₀ : (Theta ∩ Metric.closedBall θ₀ r : Set (EuclideanSpace ℝ (Fin dTheta))) :=
    ⟨θ₀, hθ₀, Metric.mem_closedBall_self hr⟩
  have hmem : k₀ ∈ closure (denseBallSubset Theta θ₀ r) := by
    rw [hcl.closure_eq]; exact Set.mem_univ k₀
  obtain ⟨d, hd⟩ := Metric.mem_closure_iff.mp hmem 1 zero_lt_one
  exact ⟨⟨d, hd.1⟩⟩

private lemma localLogOsc_nonneg
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {M : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hM_dom : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, |Real.log (f h θ ξ)| ≤ M h ξ)
    {θ₀ : EuclideanSpace ℝ (Fin dTheta)} (hθ₀ : θ₀ ∈ Theta) {r : ℝ} (hr : 0 ≤ r) (h : H)
    (ξ : EuclideanSpace ℝ (Fin dXi)) :
    0 ≤ localLogOsc Xi Theta f θ₀ r h ξ := by
  classical
  unfold localLogOsc
  obtain ⟨d₀⟩ := nonempty_denseBallSubset hθ₀ hr
  refine le_trans ?_ (le_ciSup (localLogOsc_bddAbove hM_dom hθ₀ r h ξ) d₀)
  split_ifs <;> positivity

private lemma localLogOsc_le_two_mul
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {M : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hM_dom : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, |Real.log (f h θ ξ)| ≤ M h ξ)
    {θ₀ : EuclideanSpace ℝ (Fin dTheta)} (hθ₀ : θ₀ ∈ Theta) {r : ℝ} (hr : 0 ≤ r) (h : H)
    {ξ : EuclideanSpace ℝ (Fin dXi)} (hξ : ξ ∈ Xi) :
    localLogOsc Xi Theta f θ₀ r h ξ ≤ 2 * M h ξ := by
  classical
  unfold localLogOsc
  have _ : Nonempty (denseBallSubset Theta θ₀ r) := nonempty_denseBallSubset hθ₀ hr
  refine ciSup_le fun d ↦ ?_
  simp only [hξ, ↓reduceIte]
  have h1 := hM_dom h ξ hξ d.1.1 d.1.2.1
  have h2 := hM_dom h ξ hξ θ₀ hθ₀
  exact (abs_sub _ _).trans (by linarith)

private lemma abs_log_sub_le_localLogOsc
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {M : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hM_dom : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, |Real.log (f h θ ξ)| ≤ M h ξ)
    (hf_pos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, 0 < f h θ ξ)
    (hf_cont : ∀ h, ∀ ξ ∈ Xi, ContinuousOn (fun θ ↦ f h θ ξ) Theta)
    {θ₀ : EuclideanSpace ℝ (Fin dTheta)} (hθ₀ : θ₀ ∈ Theta) {r : ℝ} (h : H)
    {ξ : EuclideanSpace ℝ (Fin dXi)} (hξ : ξ ∈ Xi)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta ∩ Metric.closedBall θ₀ r) :
    |Real.log (f h θ ξ) - Real.log (f h θ₀ ξ)| ≤ localLogOsc Xi Theta f θ₀ r h ξ := by
  classical
  unfold localLogOsc
  have hcl := denseRange_denseBallSubset Theta θ₀ r
  have hcont_K : Continuous (fun k : (Theta ∩ Metric.closedBall θ₀ r :
      Set (EuclideanSpace ℝ (Fin dTheta))) ↦
      |Real.log (f h k.1 ξ) - Real.log (f h θ₀ ξ)|) := by
    have hc1 : ContinuousOn (fun θ' ↦ |Real.log (f h θ' ξ) - Real.log (f h θ₀ ξ)|) Theta :=
      (((hf_cont h ξ hξ).log fun θ' hθ' ↦ (hf_pos h ξ hξ θ' hθ').ne').sub
        continuousOn_const).abs
    exact (hc1.mono Set.inter_subset_left).domRestrict
  have hmem_cl : |Real.log (f h θ ξ) - Real.log (f h θ₀ ξ)| ∈
      closure (Set.range fun d : denseBallSubset Theta θ₀ r ↦
        if ξ ∈ Xi then |Real.log (f h d.1.1 ξ) - Real.log (f h θ₀ ξ)| else 0) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (hcont_K.continuousAt (x := ⟨θ, hθ⟩)) ε hε
    have hmem : (⟨θ, hθ⟩ : (Theta ∩ Metric.closedBall θ₀ r :
        Set (EuclideanSpace ℝ (Fin dTheta)))) ∈ closure (denseBallSubset Theta θ₀ r) := by
      rw [hcl.closure_eq]; exact Set.mem_univ _
    obtain ⟨d, hd_mem, hd_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ_pos
    refine ⟨if ξ ∈ Xi then |Real.log (f h d.1 ξ) - Real.log (f h θ₀ ξ)| else 0,
      ⟨⟨d, hd_mem⟩, rfl⟩, ?_⟩
    simp only [hξ, ↓reduceIte]
    have hd_dist' : dist d ⟨θ, hθ⟩ < δ := by simpa only [dist_comm] using hd_dist
    change dist |Real.log (f h (⟨θ, hθ⟩ : (Theta ∩ Metric.closedBall θ₀ r :
      Set (EuclideanSpace ℝ (Fin dTheta)))).1 ξ) - Real.log (f h θ₀ ξ)|
      |Real.log (f h d.1 ξ) - Real.log (f h θ₀ ξ)| < ε
    rw [dist_comm]
    exact hδ hd_dist'
  refine isClosed_Iic.closure_subset_iff.mpr ?_ hmem_cl
  rintro _ ⟨d, rfl⟩
  exact le_ciSup (localLogOsc_bddAbove hM_dom hθ₀ r h ξ) d

private lemma tendsto_localLogOsc_zero
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {M : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hM_dom : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, |Real.log (f h θ ξ)| ≤ M h ξ)
    (hf_pos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Theta, 0 < f h θ ξ)
    (hf_cont : ∀ h, ∀ ξ ∈ Xi, ContinuousOn (fun θ ↦ f h θ ξ) Theta)
    {θ₀ : EuclideanSpace ℝ (Fin dTheta)} (hθ₀ : θ₀ ∈ Theta) (h : H)
    {ξ : EuclideanSpace ℝ (Fin dXi)} (hξ : ξ ∈ Xi) :
    Tendsto (fun k : ℕ ↦ localLogOsc Xi Theta f θ₀ (1 / ((k : ℝ) + 1)) h ξ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_log : ContinuousWithinAt (fun θ ↦ Real.log (f h θ ξ)) Theta θ₀ :=
    ((hf_cont h ξ hξ).log fun θ' hθ' ↦ (hf_pos h ξ hξ θ' hθ').ne').continuousWithinAt hθ₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont_log (ε / 2) (half_pos hε)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have hr_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hr_lt : 1 / ((k : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hk_gt : 1 / δ < (k : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hk)
    have h1 : 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk_gt
    linarith
  have hle : localLogOsc Xi Theta f θ₀ (1 / ((k : ℝ) + 1)) h ξ ≤ ε / 2 := by
    classical
    unfold localLogOsc
    have _ : Nonempty (denseBallSubset Theta θ₀ (1 / ((k : ℝ) + 1))) :=
      nonempty_denseBallSubset hθ₀ hr_pos.le
    refine ciSup_le fun d ↦ ?_
    simp only [hξ, ↓reduceIte]
    have hd_dist : dist d.1.1 θ₀ < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp d.1.2.2) hr_lt
    simpa only [Real.dist_eq] using (hδ d.1.2.1 hd_dist).le
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (localLogOsc_nonneg hM_dom hθ₀ hr_pos.le h ξ)]
  linarith

/-- **Uniform Law of Large Numbers**: under `ULLNAssumptions`
(`\label{assump:consistency}` parts (i,iii,iv,v,vi)), the empirical log-likelihood
$\lambda_N(\theta)$ converges to the population log-likelihood $\lambda(\theta)$ uniformly over
$\Theta$, $\mathbb{P}^*$-almost surely:
$\lim_{N \to \infty} \sup_{\theta \in \Theta} |\lambda_N(\theta) - \lambda(\theta)| = 0$. -/
theorem ae_tendsto_iSup_abs_empLogLik_sub_popLogLik [Fintype H] [DecidableEq H] [Nonempty H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (hass : ULLNAssumptions Xi Theta q f varpi)
    (eta_init : H) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      Tendsto (fun N : ℕ ↦
        sSup ((fun θ ↦ |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
          popLogLik Xi q f (stationaryDist hw hass.irreducible_varpi) θ|) ''
          Theta)) atTop (𝓝 0) := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := isMarkovKernel_contextKernel hw
  have _ : ∀ idx : H × ℕ, IsProbabilityMeasure (condRandMeasure Xi q idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq idx.1
  generalize hP_H : markovChainLaw (Measure.dirac eta_init) (contextKernel hw) = P_H
  generalize hP_grid : Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1) = P_grid
  have _ : IsProbabilityMeasure P_H := by rw [← hP_H]; infer_instance
  have _ : IsProbabilityMeasure P_grid := by rw [← hP_grid]; infer_instance
  have hlaw_eq : trueProcessLaw Xi q hw eta_init = (P_H.prod P_grid).map realizePath := by
    rw [← hP_H, ← hP_grid]; rfl
  set nu := stationaryDist hw hass.irreducible_varpi
  obtain ⟨M, hM_int, hM_dom⟩ := hass.dominating_bound
  have hTheta_ne : Theta.Nonempty := hass.nonempty_interior_theta.mono interior_subset
  have hpsi_cont : ContinuousOn (popLogLik Xi q f nu) Theta :=
    continuousOn_popLogLik hXi hq hf hass nu
  have hae_xi_mem : ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init), ∀ i : ℕ, (ω i).1 ∈ Xi := by
    rw [ae_all_iff]
    intro i
    have hmeas_i : MeasurableSet {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H | (ω i).1 ∈ Xi} :=
      hXi.preimage (measurable_fst.comp (measurable_pi_apply i))
    rw [hlaw_eq, ae_map_iff measurable_realizePath.aemeasurable hmeas_i]
    have hae_grid_mem : ∀ᵐ ξ_grid ∂P_grid, ∀ idx : H × ℕ, ξ_grid idx ∈ Xi := by
      rw [ae_all_iff]
      rintro ⟨h, k⟩
      have hev : HasLaw (fun ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin dXi) ↦ ξ_grid (h, k))
          (condRandMeasure Xi q h) P_grid := by
        refine ⟨(measurable_pi_apply (h, k)).aemeasurable, ?_⟩
        rw [← hP_grid]
        exact Measure.infinitePi_map_eval _ (h, k)
      have hae_map : ∀ᵐ ξ ∂(condRandMeasure Xi q h), ξ ∈ Xi := by
        rw [condRandMeasure, ae_withDensity_iff (hq.1 h).ennreal_ofReal]
        filter_upwards [ae_restrict_mem hXi] with ξ hξ _
        exact hξ
      exact (ae_map_iff (measurable_pi_apply (h, k)).aemeasurable hXi).mp
        (hev.map_eq.symm ▸ hae_map)
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P_H) (ν := P_grid)).ae hae_grid_mem]
      with p hp
    exact hp (p.1 i, visitCount p.1 (p.1 i) i)
  have h_eps : ∀ m : ℕ, ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      ∀ᶠ N : ℕ in atTop,
        sSup ((fun θ ↦ |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
          popLogLik Xi q f nu θ|) '' Theta) < 1 / ((m : ℝ) + 1) := by
    intro m
    set eps : ℝ := 1 / ((m : ℝ) + 1)
    have heps_pos : 0 < eps := by positivity
    have hrad : ∀ θ₀ ∈ Theta, ∃ r : ℝ, 0 < r ∧
        ∑ h : H, nu h * ∫ ξ in Xi, localLogOsc Xi Theta f θ₀ r h ξ * q h ξ < eps / 4 := by
      intro θ₀ hθ₀
      have hlim_sum : Tendsto (fun k : ℕ ↦
          ∑ h : H, nu h * ∫ ξ in Xi, localLogOsc Xi Theta f θ₀ (1 / ((k : ℝ) + 1)) h ξ * q h ξ)
          atTop (𝓝 0) := by
        have hlim := tendsto_finsetSum Finset.univ fun h (_ : h ∈ Finset.univ) ↦
          (tendsto_const_nhds (x := nu h)).mul <|
            tendsto_integral_of_dominated_convergence (fun ξ ↦ 2 * (M h ξ * q h ξ))
              (fun k ↦ ((measurable_localLogOsc hXi Theta hf θ₀
                (1 / ((k : ℝ) + 1)) h).mul (hq.1 h)).aestronglyMeasurable.restrict)
              ((hM_int h).const_mul 2)
              (fun k ↦ by
                filter_upwards [ae_restrict_mem hXi] with ξ hξ
                have hrk : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
                rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul,
                  abs_of_nonneg (localLogOsc_nonneg hM_dom hθ₀ hrk h ξ),
                  abs_of_nonneg (hq.2.1 h ξ)]
                have hmul := mul_le_mul_of_nonneg_right
                  (localLogOsc_le_two_mul hM_dom hθ₀ hrk h hξ) (hq.2.1 h ξ)
                linarith)
              (by
                filter_upwards [ae_restrict_mem hXi] with ξ hξ
                simpa only [Pi.mul_apply, zero_mul] using
                  (tendsto_localLogOsc_zero hM_dom hass.density_pos hass.density_cont
                    hθ₀ h hξ).mul (tendsto_const_nhds (x := q h ξ)))
        have h0 : (∑ h : H, nu h * ∫ _ in Xi, (0 : ℝ)) = 0 := by simp
        simpa only [Pi.mul_apply, h0] using hlim
      obtain ⟨k, hk⟩ := (hlim_sum.eventually (gt_mem_nhds (by positivity : 0 < eps / 4))).exists
      exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
    classical
    choose r_sub hr_pos hr_int using hrad
    set r : EuclideanSpace ℝ (Fin dTheta) → ℝ :=
      fun θ ↦ if hθ : θ ∈ Theta then r_sub θ hθ else 1
    have hr_eq : ∀ {θ₀} (hθ₀ : θ₀ ∈ Theta), r θ₀ = r_sub θ₀ hθ₀ := by
      intro θ₀ hθ₀; simp [r, hθ₀]
    obtain ⟨s, hs_sub, hs_cov⟩ := hass.isCompact_theta.elim_nhds_subcover
      (fun θ₀ ↦ Metric.ball θ₀ (r θ₀))
      (fun θ₀ hθ₀ ↦ Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (hr_eq hθ₀ ▸ hr_pos θ₀ hθ₀)))
    have hae_center : ∀ θ₀ ∈ s,
        ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
          Tendsto (fun N : ℕ ↦
            empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀)
            atTop (𝓝 (popLogLik Xi q f nu θ₀)) := by
      intro θ₀ hθ₀
      have hθ₀_mem : θ₀ ∈ Theta := hs_sub θ₀ hθ₀
      refine ae_tendsto_sampleAvg_context_process hXi hq hw hass.irreducible_varpi eta_init
        (fun h ξ ↦ Real.log (f h θ₀ ξ))
        (fun h ↦ (hf.1 h θ₀).log)
        (fun h ↦ ?_)
      refine (hM_int h).mono' (((hf.1 h θ₀).log.mul (hq.1 h)).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem hXi] with ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.2.1 h ξ)]
      exact mul_le_mul_of_nonneg_right (hM_dom h ξ hξ θ₀ hθ₀_mem) (hq.2.1 h ξ)
    have hae_osc : ∀ θ₀ ∈ s,
        ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
          Tendsto (fun N : ℕ ↦
            (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
              localLogOsc Xi Theta f θ₀ (r θ₀) (ω i).2 (ω i).1)
            atTop (𝓝 (∑ h : H, nu h *
              ∫ ξ in Xi, localLogOsc Xi Theta f θ₀ (r θ₀) h ξ * q h ξ)) := by
      intro θ₀ hθ₀
      have hθ₀_mem : θ₀ ∈ Theta := hs_sub θ₀ hθ₀
      refine ae_tendsto_sampleAvg_context_process hXi hq hw hass.irreducible_varpi eta_init
        (localLogOsc Xi Theta f θ₀ (r θ₀))
        (fun h ↦ measurable_localLogOsc hXi Theta hf θ₀ (r θ₀) h)
        (fun h ↦ ?_)
      refine (((hM_int h).const_mul 2).mono'
        (((measurable_localLogOsc hXi Theta hf θ₀ (r θ₀) h).mul
          (hq.1 h)).aestronglyMeasurable.restrict) ?_)
      filter_upwards [ae_restrict_mem hXi] with ξ hξ
      have hr_nn : 0 ≤ r θ₀ := by rw [hr_eq hθ₀_mem]; exact (hr_pos θ₀ hθ₀_mem).le
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (localLogOsc_nonneg hM_dom hθ₀_mem hr_nn h ξ),
        abs_of_nonneg (hq.2.1 h ξ)]
      have hmul := mul_le_mul_of_nonneg_right
        (localLogOsc_le_two_mul hM_dom hθ₀_mem hr_nn h hξ) (hq.2.1 h ξ)
      linarith
    filter_upwards [eventually_all_finset s |>.mpr hae_center,
      eventually_all_finset s |>.mpr hae_osc, hae_xi_mem] with ω h_c h_o h_xi
    have hev_all : ∀ᶠ N : ℕ in atTop, ∀ θ₀ ∈ s,
        |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀ - popLogLik Xi q f nu θ₀| < eps / 4 ∧
        (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
          localLogOsc Xi Theta f θ₀ (r θ₀) (ω i).2 (ω i).1 < eps / 4 := by
      rw [eventually_all_finset]
      intro θ₀ hθ₀
      have hθ₀_mem : θ₀ ∈ Theta := hs_sub θ₀ hθ₀
      have h1 := (h_c θ₀ hθ₀).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < eps / 4))
      have hint_lt : ∑ h : H, nu h * ∫ ξ in Xi, localLogOsc Xi Theta f θ₀ (r θ₀) h ξ * q h ξ <
          eps / 4 := by
        rw [hr_eq hθ₀_mem]; exact hr_int θ₀ hθ₀_mem
      have h2 := (h_o θ₀ hθ₀).eventually (gt_mem_nhds hint_lt)
      filter_upwards [h1, h2] with N h1N h2N
      exact ⟨by simpa only [Real.dist_eq] using h1N, h2N⟩
    filter_upwards [hev_all, eventually_ge_atTop 1] with N hN _
    refine lt_of_le_of_lt (csSup_le (hTheta_ne.image _) ?_)
      (by linarith : 3 * (eps / 4) < eps)
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨θ₀, hθ₀_s, hθ_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hθ)
    have hθ₀_mem : θ₀ ∈ Theta := hs_sub θ₀ hθ₀_s
    obtain ⟨hcN, hoN⟩ := hN θ₀ hθ₀_s
    have hθ_K : θ ∈ Theta ∩ Metric.closedBall θ₀ (r θ₀) :=
      ⟨hθ, Metric.ball_subset_closedBall hθ_ball⟩
    have hinv_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    have h_emp_diff :
        |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
          empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀| ≤
          (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
            localLogOsc Xi Theta f θ₀ (r θ₀) (ω i).2 (ω i).1 := by
      simp only [empLogLik_def, ← mul_sub, abs_mul,
        abs_of_nonneg hinv_nn, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hinv_nn
      exact Finset.sum_le_sum fun i _ ↦
        abs_log_sub_le_localLogOsc hM_dom hass.density_pos hass.density_cont
          hθ₀_mem (ω i).2 (h_xi i) hθ_K
    have h_pop_diff :
        |popLogLik Xi q f nu θ - popLogLik Xi q f nu θ₀| ≤
          ∑ h : H, nu h * ∫ ξ in Xi, localLogOsc Xi Theta f θ₀ (r θ₀) h ξ * q h ξ := by
      simp only [popLogLik_def, ← Finset.sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
      have hnu_nn := stationaryDist_nonneg hw hass.irreducible_varpi h
      rw [← mul_sub, abs_mul, abs_of_nonneg hnu_nn]
      refine mul_le_mul_of_nonneg_left ?_ hnu_nn
      rw [← integral_sub, ← Real.norm_eq_abs]
      · refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ ?_ hXi ?_)
        · refine ((hM_int h).const_mul 2).mono'
            (((hf.1 h θ).log.mul (hq.1 h)).sub
              ((hf.1 h θ₀).log.mul (hq.1 h))).norm.aestronglyMeasurable.restrict ?_
          filter_upwards [ae_restrict_mem hXi] with ξ hξ
          simp only [Real.norm_eq_abs, abs_abs, ← sub_mul, abs_mul, abs_of_nonneg (hq.2.1 h ξ)]
          have h1 := hM_dom h ξ hξ θ hθ
          have h2 := hM_dom h ξ hξ θ₀ hθ₀_mem
          have hsub_le : |Real.log (f h θ ξ) - Real.log (f h θ₀ ξ)| ≤ 2 * M h ξ := by
            linarith [abs_sub (Real.log (f h θ ξ)) (Real.log (f h θ₀ ξ))]
          linarith [mul_le_mul_of_nonneg_right hsub_le (hq.2.1 h ξ)]
        · refine ((hM_int h).const_mul 2).mono'
            ((measurable_localLogOsc hXi Theta hf θ₀ (r θ₀) h).mul
              (hq.1 h)).aestronglyMeasurable.restrict ?_
          filter_upwards [ae_restrict_mem hXi] with ξ hξ
          have hr_nn : 0 ≤ r θ₀ := by rw [hr_eq hθ₀_mem]; exact (hr_pos θ₀ hθ₀_mem).le
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (localLogOsc_nonneg hM_dom hθ₀_mem hr_nn h ξ),
            abs_of_nonneg (hq.2.1 h ξ)]
          have hmul := mul_le_mul_of_nonneg_right
            (localLogOsc_le_two_mul hM_dom hθ₀_mem hr_nn h hξ) (hq.2.1 h ξ)
          linarith
        · intro ξ hξ
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hq.2.1 h ξ)]
          exact mul_le_mul_of_nonneg_right
            (abs_log_sub_le_localLogOsc hM_dom hass.density_pos hass.density_cont
              hθ₀_mem h hξ hθ_K) (hq.2.1 h ξ)
      · refine (hM_int h).mono' ((hf.1 h θ).log.mul (hq.1 h)).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem hXi] with ξ hξ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.2.1 h ξ)]
        exact mul_le_mul_of_nonneg_right (hM_dom h ξ hξ θ hθ) (hq.2.1 h ξ)
      · refine (hM_int h).mono' ((hf.1 h θ₀).log.mul (hq.1 h)).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem hXi] with ξ hξ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.2.1 h ξ)]
        exact mul_le_mul_of_nonneg_right (hM_dom h ξ hξ θ₀ hθ₀_mem) (hq.2.1 h ξ)
    have htri : |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ - popLogLik Xi q f nu θ| ≤
        |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
          empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀| +
        |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀ - popLogLik Xi q f nu θ₀| +
        |popLogLik Xi q f nu θ - popLogLik Xi q f nu θ₀| := by
      have h1 := abs_add_le
        (empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
          empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀)
        ((empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀ - popLogLik Xi q f nu θ₀) +
          (popLogLik Xi q f nu θ₀ - popLogLik Xi q f nu θ))
      have h2 := abs_add_le
        (empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀ - popLogLik Xi q f nu θ₀)
        (popLogLik Xi q f nu θ₀ - popLogLik Xi q f nu θ)
      rw [abs_sub_comm (popLogLik Xi q f nu θ₀) (popLogLik Xi q f nu θ)] at h2
      have h_eq_diff : (empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
          empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀) +
        ((empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀ - popLogLik Xi q f nu θ₀) +
          (popLogLik Xi q f nu θ₀ - popLogLik Xi q f nu θ)) =
        empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ - popLogLik Xi q f nu θ := by ring
      rw [← h_eq_diff]
      have h3 := add_le_add_left h2
        |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
          empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ₀|
      linarith
    have hint_lt : ∑ h : H, nu h * ∫ ξ in Xi, localLogOsc Xi Theta f θ₀ (r θ₀) h ξ * q h ξ <
        eps / 4 := by
      rw [hr_eq hθ₀_mem]; exact hr_int θ₀ hθ₀_mem
    linarith
  filter_upwards [ae_all_iff.mpr h_eps, hae_xi_mem] with ω hω h_xi
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_lt : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    linarith
  filter_upwards [hω m] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact lt_trans hN hm_lt
  · obtain ⟨θ₀, hθ₀⟩ := hTheta_ne
    have hbdd : BddAbove ((fun θ ↦
        |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
          popLogLik Xi q f nu θ|) '' Theta) := by
      have hcont_diff : ContinuousOn (fun θ ↦
          |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ - popLogLik Xi q f nu θ|) Theta := by
        refine (ContinuousOn.sub ?_ hpsi_cont).abs
        refine continuousOn_const.mul
          (continuousOn_sum_finset (Finset.range N) _ Theta fun i _ ↦ ?_)
        exact (hass.density_cont (ω i).2 (ω i).1 (h_xi i)).log fun θ hθ ↦
          (hass.density_pos (ω i).2 (ω i).1 (h_xi i) θ hθ).ne'
      exact hass.isCompact_theta.bddAbove_image hcont_diff
    exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩)

/-- **Uniform Law of Large Numbers**: corollary under full
`ConsistencyAssumptions`. -/
theorem ae_tendsto_iSup_abs_empLogLik_sub_popLogLik_of_consistency
    [Fintype H] [DecidableEq H] [Nonempty H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hass : ConsistencyAssumptions Xi Theta q f varpi p)
    (eta_init : H) :
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta_init),
      Tendsto (fun N : ℕ ↦
        sSup ((fun θ ↦ |empLogLik f (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ -
          popLogLik Xi q f (stationaryDist hw hass.irreducible_varpi) θ|) ''
          Theta)) atTop (𝓝 0) :=
  ae_tendsto_iSup_abs_empLogLik_sub_popLogLik hXi hq hf hw hass.toULLN eta_init

end UniformLLNSection

end Papers.arxiv_2602_22047
