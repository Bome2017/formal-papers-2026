module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00545.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Discrete Branching Inference, Euler–Maruyama Simulation, and Evaluation Metrics

Formalizes the learned one-hot binary branching/apoptosis inference mechanism, the spatial
Euler–Maruyama and multiplicative continuous-weight discretization steps comparing continuous and
branching inference, and the distribution-versus-mass measure decoupling metrics ($\mathcal{W}_1$
and Relative Mass Error) of `arXiv:2605.00545v1` (Sections 5–6, Appendices B.4, C.2, and F
Algorithms 3–4) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00545.learnedBranchingRate`,
  `Papers.arxiv_2605_00545.learnedOffspringDist`,
  `Papers.arxiv_2605_00545.learnedBranchingMechanism`,
  `Papers.arxiv_2605_00545.bbmNetRate_learnedBranchingMechanism`,
  `Papers.arxiv_2605_00545.satisfiesBBMEvolutionAt_learnedBranchingMechanism_iff`: one-hot
  binary-division/apoptosis branching mechanism induced by a learned scalar growth rate $g$,
  normalization on $\mathbb{N}$, exact recovery of net Malthusian rate $g$, and BBM PDE
  equivalence.
- `Papers.arxiv_2605_00545.eulerMaruyamaStep`,
  `Papers.arxiv_2605_00545.eulerMaruyamaStep_probFlowDrift`,
  `Papers.arxiv_2605_00545.continuousWeightStep`,
  `Papers.arxiv_2605_00545.log_continuousWeightStep_sub`,
  `Papers.arxiv_2605_00545.log_continuousWeightStep_sub_eq_learnedBranching`: shared
  Euler–Maruyama spatial step (recovering drift $\bm{u}_t$ from $\bm{u}_t^{\circ}$ and score
  $\bm{s}_t$) and continuous weight update $\omega \mapsto \omega e^{g\,\Delta t}$ whose
  log-increment matches the discrete branching mean increment $g\,\Delta t$.
- `Papers.arxiv_2605_00545.expectedPostStepCellCount`,
  `Papers.arxiv_2605_00545.expectedPostStepCellCount_eq`,
  `Papers.arxiv_2605_00545.singleStepBranchingMeasure`,
  `Papers.arxiv_2605_00545.isProbabilityMeasure_singleStepBranchingMeasure`,
  `Papers.arxiv_2605_00545.integral_singleStepBranchingMeasure`: single-step discrete branching
  distribution on $\mathbb{N}$, probability-measure validity for $|g|\,\Delta t \le 1$, and exact
  first moment $1 + g\,\Delta t$.
- `Papers.arxiv_2605_00545.normalizedMeasure`,
  `Papers.arxiv_2605_00545.relativeMassError`,
  `Papers.arxiv_2605_00545.relativeMassError_normalized_weights_eq`,
  `Papers.arxiv_2605_00545.measure_eq_iff_normalizedMeasure_and_mass`,
  `Papers.arxiv_2605_00545.wassersteinEDist_one_normalized_and_rme_eq_zero_iff`: total-mass
  normalization, empirical cell-weight RME scale invariance, and exact decoupling of finite nonzero
  Polish measures into normalized $\mathcal{W}_1$ distance (`TauCeti.wassersteinEDist 1`) and RME.

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Section 5 Eq. `\label{continuous inference.}` (lines 581–595), Appendix B.4
  `\label{supp:branching inference}` & Eq. `\label{eq:learned branching mechanism}`
  (lines 1150–1185), and Appendix F Algorithms `\label{alg:continuous inference}` &
  `\label{alg:branching inference}` (lines 1992–2039): `learnedBranchingRate`,
  `learnedOffspringDist`, `learnedBranchingMechanism`, `tsum_learnedOffspringDist`,
  `branchingRate_learnedBranchingMechanism`, `offspringDist_learnedBranchingMechanism`,
  `learnedBranchingRate_mul_sub`, `bbmNetRate_learnedBranchingMechanism`,
  `satisfiesBBMEvolutionAt_learnedBranchingMechanism_iff`,
  `learnedBranching_mean_step_increment`, `eulerMaruyamaStep`,
  `eulerMaruyamaStep_probFlowDrift`, `eulerMaruyamaStep_zero_diffusion`,
  `continuousWeightStep`, `continuousWeightStep_pos`, `log_continuousWeightStep_sub`,
  `log_continuousWeightStep_sub_eq_learnedBranching`, `expectedPostStepCellCount`,
  `expectedPostStepCellCount_eq`, `expectedPostStepCellCount_le_exp`,
  `expectedPostStepCellCount_le_continuousWeightStep_one`, `singleStepBranchingMeasure`,
  `isProbabilityMeasure_singleStepBranchingMeasure`, `integral_singleStepBranchingMeasure`.
- Section 6 (lines 647–649) and Appendix C.2 `\label{supp:evaluation metrics}`, Eqs. `\label{eq:W1}`
  & `\label{eq:RME}` (lines 1197–1223): `normalizedMeasure`, `relativeMassError`,
  `empiricalWeightedMeasure`, `relativeMassError_normalized_weights_eq`,
  `relativeMassError_empiricalWeightedMeasure_eq`, `measure_eq_iff_normalizedMeasure_and_mass`,
  `wassersteinEDist_one_normalized_and_rme_eq_zero_iff`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00545

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Learned one-hot branching mechanism and discrete-continuous inference consistency -/

section BranchingInference

/-- Instantaneous branching event rate $\lambda(g) = |g|$ induced by a learned scalar growth rate
`g : ℝ`. -/
def learnedBranchingRate (g : ℝ) : ℝ :=
  |g|

/-- Definitional unfolding of `learnedBranchingRate`. -/
theorem learnedBranchingRate_def (g : ℝ) : learnedBranchingRate g = |g| := by
  rfl

/-- One-hot binary-division / apoptosis offspring distribution induced by a learned scalar growth
rate `g : ℝ`: pure binary division ($p_2 = 1$) when `0 ≤ g`, pure cell death ($p_0 = 1$) when
`g < 0`, and zero probability for all $k \notin \{0, 2\}$. -/
def learnedOffspringDist (g : ℝ) (k : ℕ) : ℝ :=
  if k = 2 then (if 0 ≤ g then 1 else 0)
  else if k = 0 then (if g < 0 then 1 else 0)
  else 0

/-- Definitional unfolding of `learnedOffspringDist`. -/
theorem learnedOffspringDist_def (g : ℝ) (k : ℕ) :
    learnedOffspringDist g k =
      if k = 2 then (if 0 ≤ g then 1 else 0)
      else if k = 0 then (if g < 0 then 1 else 0)
      else 0 := by
  rfl

/-- Unnormalized branching mechanism $q_k(g) = \lambda(g) p_k(g) = |g| p_k(g)$ associated with a
learned growth rate `g : ℝ`. -/
def learnedBranchingMechanism (g : ℝ) (k : ℕ) : ℝ :=
  learnedBranchingRate g * learnedOffspringDist g k

/-- Definitional unfolding of `learnedBranchingMechanism`. -/
theorem learnedBranchingMechanism_def (g : ℝ) (k : ℕ) :
    learnedBranchingMechanism g k = learnedBranchingRate g * learnedOffspringDist g k := by
  rfl

/-- Apoptosis probability $p_0(g)$ under `learnedOffspringDist`. -/
@[simp]
theorem learnedOffspringDist_zero (g : ℝ) :
    learnedOffspringDist g 0 = if g < 0 then 1 else 0 := by
  simp [learnedOffspringDist_def]

/-- Binary-division probability $p_2(g)$ under `learnedOffspringDist`. -/
@[simp]
theorem learnedOffspringDist_two (g : ℝ) :
    learnedOffspringDist g 2 = if 0 ≤ g then 1 else 0 := by
  simp [learnedOffspringDist_def]

private lemma learnedOffspringDist_eq_zero_of_ne (g : ℝ) {k : ℕ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) :
    learnedOffspringDist g k = 0 := by
  simp [learnedOffspringDist_def, hk0, hk2]

/-- Every entry of `learnedOffspringDist g` is nonnegative for all `g : ℝ` and `k : ℕ`. -/
theorem learnedOffspringDist_nonneg (g : ℝ) (k : ℕ) : 0 ≤ learnedOffspringDist g k := by
  rw [learnedOffspringDist_def]; split_ifs <;> norm_num

/-- Every entry of `learnedBranchingMechanism g` is nonnegative for all `g : ℝ` and `k : ℕ`. -/
theorem learnedBranchingMechanism_nonneg (g : ℝ) (k : ℕ) :
    0 ≤ learnedBranchingMechanism g k :=
  mul_nonneg (abs_nonneg g) (learnedOffspringDist_nonneg g k)

/-- `learnedOffspringDist g` has finite support `{0, 2}`, hence is summable on `ℕ`. -/
theorem summable_learnedOffspringDist (g : ℝ) : Summable (learnedOffspringDist g) := by
  refine summable_of_ne_finset_zero (s := ({0, 2} : Finset ℕ)) fun k hk ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact learnedOffspringDist_eq_zero_of_ne g hk.1 hk.2

/-- `learnedBranchingMechanism g` is summable on `ℕ`. -/
theorem summable_learnedBranchingMechanism (g : ℝ) : Summable (learnedBranchingMechanism g) :=
  (summable_learnedOffspringDist g).mul_left (learnedBranchingRate g)

/-- For every `g : ℝ` (including `g = 0`), `learnedOffspringDist g` is a normalized probability
mass function on `ℕ`: $\sum_{k=0}^{\infty} p_k(g) = 1$. -/
@[simp]
theorem tsum_learnedOffspringDist (g : ℝ) : (∑' k : ℕ, learnedOffspringDist g k) = 1 := by
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2), learnedOffspringDist_zero,
      learnedOffspringDist_two]
    rcases le_or_gt 0 g with hg | hg <;> simp [hg, not_lt_of_ge, not_le_of_gt]
  · intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact learnedOffspringDist_eq_zero_of_ne g hk.1 hk.2

/-- Total BBM branching rate of `learnedBranchingMechanism g` equals `|g|`. -/
@[simp]
theorem branchingRate_learnedBranchingMechanism (g : ℝ) :
    branchingRate (learnedBranchingMechanism g) = |g| := by
  rw [branchingRate_def]
  simp_rw [learnedBranchingMechanism_def]
  rw [(summable_learnedOffspringDist g).tsum_mul_left, tsum_learnedOffspringDist, mul_one,
    learnedBranchingRate_def]

/-- For nonzero growth rate `g ≠ 0`, normalizing `learnedBranchingMechanism g` via `offspringDist`
recovers `learnedOffspringDist g`. -/
theorem offspringDist_learnedBranchingMechanism {g : ℝ} (hg : g ≠ 0) (k : ℕ) :
    offspringDist (learnedBranchingMechanism g) k = learnedOffspringDist g k := by
  rw [offspringDist_def, branchingRate_learnedBranchingMechanism, learnedBranchingMechanism_def,
    learnedBranchingRate_def, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hg)]

/-- Exact recovery of the signed growth rate `g` from the one-hot branching rate and offspring
probabilities: $\lambda(g)(p_2(g) - p_0(g)) = g$. -/
theorem learnedBranchingRate_mul_sub (g : ℝ) :
    learnedBranchingRate g * (learnedOffspringDist g 2 - learnedOffspringDist g 0) = g := by
  rw [learnedBranchingRate_def, learnedOffspringDist_two, learnedOffspringDist_zero]
  rcases le_or_gt 0 g with hg | hg
  · simp [hg, not_lt_of_ge hg, abs_of_nonneg hg]
  · simp [hg, not_le_of_gt hg, abs_of_neg hg]

/-- The BBM net Malthusian growth rate `bbmNetRate` of `learnedBranchingMechanism g` equals `g` for
every `g : ℝ`. -/
@[simp]
theorem bbmNetRate_learnedBranchingMechanism (g : ℝ) :
    bbmNetRate (learnedBranchingMechanism g) = g := by
  rw [bbmNetRate_eq_tsum, tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2), learnedBranchingMechanism_def,
      learnedBranchingMechanism_def]
    push_cast
    linarith [learnedBranchingRate_mul_sub g]
  · intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [learnedBranchingMechanism_def, learnedOffspringDist_eq_zero_of_ne g hk.1 hk.2]

/-- `SatisfiesBBMEvolutionAt` with `learnedBranchingMechanism r` coincides with the zero-drift
Fokker–Planck equation with constant source `r`. -/
theorem satisfiesBBMEvolutionAt_learnedBranchingMechanism_iff {d : ℕ} {ν r : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    SatisfiesBBMEvolutionAt ν (learnedBranchingMechanism r) ρ t x ↔
      SatisfiesFokkerPlanckSourceAt ν ρ 0 (fun _ _ ↦ r) t x := by
  have hzero : (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ t y • (0 : EuclideanSpace ℝ (Fin d))) = 0 :=
    funext fun _ ↦ by simp
  constructor
  · intro h
    rw [satisfiesBBMEvolutionAt_iff, bbmNetRate_learnedBranchingMechanism] at h
    refine ⟨h.1, h.2.1, differentiableAt_const 0, ?_⟩
    simp only [Pi.zero_apply]; rw [hzero, vecDivergence_zero, add_zero]; exact h.2.2
  · intro h
    rw [satisfiesBBMEvolutionAt_iff, bbmNetRate_learnedBranchingMechanism]
    refine ⟨h.diff_time, h.contDiff_space, ?_⟩
    have hpde := h.pde_eq
    simp only [Pi.zero_apply] at hpde; rw [hzero, vecDivergence_zero, add_zero] at hpde; exact hpde

/-- Discrete-step mean increment identity: over step size `Δt`, the expected net offspring change
$\lambda(g)\,\Delta t\,(p_2(g) - p_0(g))$ equals the continuous log-mass increment $g\,\Delta t$. -/
theorem learnedBranching_mean_step_increment (g Δt : ℝ) :
    learnedBranchingRate g * Δt * (learnedOffspringDist g 2 - learnedOffspringDist g 0) =
      g * Δt := by
  rw [mul_right_comm, learnedBranchingRate_mul_sub]

/-- Single-step Euler–Maruyama spatial update
$\bm{x} + \Delta t\,\left(\bm{v}_t(\bm{x}) + \frac{\nu^2}{2}\bm{s}_t(\bm{x})\right) + \nu\bm{\xi}$
shared by continuous inference and discrete branching inference for diffusion parameter `ν`,
velocity field `v`, score field `s`, step size `Δt`, and Gaussian noise increment `ξ`. -/
def eulerMaruyamaStep {d : ℕ} (ν : ℝ)
    (v s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (Δt : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + Δt • (v t x + (ν ^ 2 / 2) • s t x) + ν • ξ

/-- Definitional unfolding of `eulerMaruyamaStep`. -/
theorem eulerMaruyamaStep_def {d : ℕ} (ν : ℝ)
    (v s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep ν v s t x Δt ξ = x + Δt • (v t x + (ν ^ 2 / 2) • s t x) + ν • ξ :=
  rfl

/-- Evaluating `eulerMaruyamaStep` on the exact probability-flow drift `probFlowDrift ν ρ u` and
score `scoreFunc ρ` recovers the Euler–Maruyama step `x + Δt • u t x + ν • ξ` of the marginal
drift `u`. -/
@[simp]
theorem eulerMaruyamaStep_probFlowDrift {d : ℕ} (ν : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep ν (probFlowDrift ν ρ u) (scoreFunc ρ) t x Δt ξ =
      x + Δt • u t x + ν • ξ := by
  rw [eulerMaruyamaStep_def, probFlowDrift_add_score]

/-- In the deterministic limit `ν = 0`, `eulerMaruyamaStep` reduces to the forward Euler step
`x + Δt • v t x`. -/
@[simp]
theorem eulerMaruyamaStep_zero_diffusion {d : ℕ}
    (v s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep 0 v s t x Δt ξ = x + Δt • v t x := by
  simp [eulerMaruyamaStep_def]

/-- Single-step multiplicative particle weight update $\omega \cdot \exp(g\,\Delta t)$ used in
continuous inference for current weight `ω`, instantaneous growth rate `g`, and step size `Δt`. -/
def continuousWeightStep (ω g Δt : ℝ) : ℝ :=
  ω * Real.exp (g * Δt)

/-- Definitional unfolding of `continuousWeightStep`. -/
theorem continuousWeightStep_def (ω g Δt : ℝ) :
    continuousWeightStep ω g Δt = ω * Real.exp (g * Δt) :=
  rfl

/-- Starting from unit particle weight `ω = 1`, `continuousWeightStep` evaluates to
`Real.exp (g * Δt)`. -/
@[simp]
theorem continuousWeightStep_one (g Δt : ℝ) :
    continuousWeightStep 1 g Δt = Real.exp (g * Δt) := by
  simp [continuousWeightStep_def]

/-- Positivity preservation of `continuousWeightStep`: if `0 < ω`, then
`0 < continuousWeightStep ω g Δt` for all `g, Δt : ℝ`. -/
theorem continuousWeightStep_pos {ω : ℝ} (hω : 0 < ω) (g Δt : ℝ) :
    0 < continuousWeightStep ω g Δt :=
  mul_pos hω (Real.exp_pos (g * Δt))

/-- Exact log-weight increment of `continuousWeightStep`: for `0 < ω`,
$\ln(\omega e^{g\,\Delta t}) - \ln \omega = g\,\Delta t$. -/
theorem log_continuousWeightStep_sub {ω : ℝ} (hω : 0 < ω) (g Δt : ℝ) :
    Real.log (continuousWeightStep ω g Δt) - Real.log ω = g * Δt := by
  rw [continuousWeightStep_def, Real.log_mul hω.ne' (Real.exp_pos (g * Δt)).ne',
    Real.log_exp, add_sub_cancel_left]

/-- Exact agreement between the continuous-inference log-weight step increment and the discrete
branching mean offspring increment $\lambda(g)\,\Delta t\,(p_2(g) - p_0(g))$. -/
theorem log_continuousWeightStep_sub_eq_learnedBranching {ω : ℝ} (hω : 0 < ω) (g Δt : ℝ) :
    Real.log (continuousWeightStep ω g Δt) - Real.log ω =
      learnedBranchingRate g * Δt * (learnedOffspringDist g 2 - learnedOffspringDist g 0) := by
  rw [log_continuousWeightStep_sub hω, learnedBranching_mean_step_increment]

/-- Expected post-step living cell count from a single cell over one discrete branching-inference
time step `Δt`: with branching probability `|g| * Δt` the cell yields `2` daughters if `0 ≤ g` or
`0` daughters if `g < 0`, and with probability `1 - |g| * Δt` the single cell persists. -/
def expectedPostStepCellCount (g Δt : ℝ) : ℝ :=
  (|g| * Δt) * (if 0 ≤ g then 2 else 0) + (1 - |g| * Δt) * 1

/-- Definitional unfolding of `expectedPostStepCellCount`. -/
theorem expectedPostStepCellCount_def (g Δt : ℝ) :
    expectedPostStepCellCount g Δt =
      (|g| * Δt) * (if 0 ≤ g then 2 else 0) + (1 - |g| * Δt) * 1 := by
  rfl

/-- Under `0 ≤ Δt` and `|g| * Δt ≤ 1`, the single-step branching probability `|g| * Δt` is a valid
Bernoulli probability in `[0, 1]`. -/
theorem learnedBranchingStepProb_mem_Icc {g Δt : ℝ} (hΔt : 0 ≤ Δt) (hstep : |g| * Δt ≤ 1) :
    |g| * Δt ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (abs_nonneg g) hΔt, hstep⟩

/-- **Discrete-continuous single-step expectation identity**: for every `g, Δt : ℝ` (in particular
for valid Bernoulli step sizes `0 ≤ Δt` with `|g| * Δt ≤ 1`), the expected post-step cell count
equals `1 + g * Δt`. -/
theorem expectedPostStepCellCount_eq (g Δt : ℝ) :
    expectedPostStepCellCount g Δt = 1 + g * Δt := by
  rw [expectedPostStepCellCount_def]
  rcases le_or_gt 0 g with hg | hg
  · simp only [hg, ↓reduceIte, abs_of_nonneg hg]; ring
  · simp only [not_le_of_gt hg, ↓reduceIte, abs_of_neg hg]; ring

/-- First-order convexity bound comparing discrete branching expectation `1 + g * Δt` against the
continuous-inference weight multiplier `Real.exp (g * Δt)`. -/
theorem expectedPostStepCellCount_le_exp (g Δt : ℝ) :
    expectedPostStepCellCount g Δt ≤ Real.exp (g * Δt) := by
  rw [expectedPostStepCellCount_eq, add_comm]
  exact Real.add_one_le_exp (g * Δt)

/-- From initial unit weight `ω = 1`, the expected post-step cell count of discrete branching
inference is bounded above by `continuousWeightStep 1 g Δt`. -/
theorem expectedPostStepCellCount_le_continuousWeightStep_one (g Δt : ℝ) :
    expectedPostStepCellCount g Δt ≤ continuousWeightStep 1 g Δt := by
  rw [continuousWeightStep_one]
  exact expectedPostStepCellCount_le_exp g Δt

/-- Single-step discrete branching distribution on `ℕ` over step size `Δt` for growth rate `g`:
with weight `|g| * Δt` a cell transitions to `2` daughters (`0 ≤ g`) or `0` daughters (`g < 0`),
and with weight `1 - |g| * Δt` the single cell persists (`1` daughter). -/
def singleStepBranchingMeasure (g Δt : ℝ) : Measure ℕ :=
  ENNReal.ofReal (|g| * Δt) • (if 0 ≤ g then Measure.dirac 2 else Measure.dirac 0) +
    ENNReal.ofReal (1 - |g| * Δt) • Measure.dirac 1

/-- Definitional unfolding of `singleStepBranchingMeasure`. -/
theorem singleStepBranchingMeasure_def (g Δt : ℝ) :
    singleStepBranchingMeasure g Δt =
      ENNReal.ofReal (|g| * Δt) • (if 0 ≤ g then Measure.dirac 2 else Measure.dirac 0) +
        ENNReal.ofReal (1 - |g| * Δt) • Measure.dirac 1 :=
  rfl

/-- Under `0 ≤ Δt` and `|g| * Δt ≤ 1`, `singleStepBranchingMeasure g Δt` is a probability measure
on `ℕ`. -/
theorem isProbabilityMeasure_singleStepBranchingMeasure {g Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hstep : |g| * Δt ≤ 1) :
    IsProbabilityMeasure (singleStepBranchingMeasure g Δt) := by
  refine ⟨?_⟩
  have hp := learnedBranchingStepProb_mem_Icc hΔt hstep
  have hsum : ENNReal.ofReal (|g| * Δt) + ENNReal.ofReal (1 - |g| * Δt) = 1 := by
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]
  rw [singleStepBranchingMeasure_def]
  rcases le_or_gt 0 g with hg | hg
  · simp only [hg, ↓reduceIte, FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, hsum]
  · simp only [not_le_of_gt hg, ↓reduceIte, FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, hsum]

/-- Under `0 ≤ Δt` and `|g| * Δt ≤ 1`, the expected offspring count under
`singleStepBranchingMeasure g Δt` equals `expectedPostStepCellCount g Δt` (`1 + g * Δt`). -/
theorem integral_singleStepBranchingMeasure {g Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hstep : |g| * Δt ≤ 1) :
    (∫ k : ℕ, (k : ℝ) ∂(singleStepBranchingMeasure g Δt)) = expectedPostStepCellCount g Δt := by
  have hp := learnedBranchingStepProb_mem_Icc hΔt hstep
  rw [singleStepBranchingMeasure_def, expectedPostStepCellCount_def]
  rcases le_or_gt 0 g with hg | hg
  · simp only [hg, ↓reduceIte]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hp.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), Nat.cast_ofNat, Nat.cast_one]
  · simp only [not_le_of_gt hg, ↓reduceIte]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hp.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), Nat.cast_zero, Nat.cast_one]

end BranchingInference

/-! ### 2. Measure decoupling, Wasserstein-1 separation, and Relative Mass Error (RME) -/

section EvaluationMetrics

variable {X : Type*} [MeasurableSpace X]

/-- Probability normalization $\tilde{p} = (p(\mathcal{X}))^{-1} p$ of a measure `p : Measure X`. -/
def normalizedMeasure (p : Measure X) : Measure X :=
  (p univ)⁻¹ • p

/-- Definitional unfolding of `normalizedMeasure`. -/
theorem normalizedMeasure_def (p : Measure X) : normalizedMeasure p = (p univ)⁻¹ • p := by
  rfl

/-- For any finite nonzero measure `p`, `normalizedMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_normalizedMeasure (p : Measure X) [IsFiniteMeasure p] (hp : p ≠ 0) :
    IsProbabilityMeasure (normalizedMeasure p) := by
  let _ : NeZero p := ⟨hp⟩
  rw [normalizedMeasure_def]
  infer_instance

/-- Reconstructing a finite nonzero measure `p` from its total mass and `normalizedMeasure p`:
$p = p(\mathcal{X})\,\tilde{p}$. -/
theorem smul_normalizedMeasure_eq (p : Measure X) [IsFiniteMeasure p] (hp : p ≠ 0) :
    p univ • normalizedMeasure p = p := by
  rw [normalizedMeasure_def, smul_smul,
    ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr hp) (measure_ne_top p univ), one_smul]

/-- Relative Mass Error $\mathrm{RME}(p, q) = |m_p - m_q| / m_q$ between total real masses
`p.real univ` and `q.real univ`. -/
def relativeMassError (p q : Measure X) : ℝ :=
  |p.real univ - q.real univ| / q.real univ

/-- Definitional unfolding of `relativeMassError`. -/
theorem relativeMassError_def (p q : Measure X) :
    relativeMassError p q = |p.real univ - q.real univ| / q.real univ := by
  rfl

/-- `relativeMassError p q` is always nonnegative. -/
theorem relativeMassError_nonneg (p q : Measure X) : 0 ≤ relativeMassError p q :=
  div_nonneg (abs_nonneg _) measureReal_nonneg

/-- For a finite nonzero reference measure `q`, `relativeMassError p q = 0` holds if and only if
`p.real univ = q.real univ`. -/
theorem relativeMassError_eq_zero_iff (p q : Measure X) [IsFiniteMeasure q] (hq : q ≠ 0) :
    relativeMassError p q = 0 ↔ p.real univ = q.real univ := by
  have hq_pos : 0 < q.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hq) (measure_ne_top q univ)
  rw [relativeMassError_def, div_eq_zero_iff, or_iff_left hq_pos.ne', abs_eq_zero, sub_eq_zero]

/-- Empirical weighted particle measure $\sum_{i=0}^{m-1} w_i \delta_{x_i}$ on `X`. -/
def empiricalWeightedMeasure {m : ℕ} (pts : Fin m → X) (weights : Fin m → ℝ) : Measure X :=
  ∑ i : Fin m, ENNReal.ofReal (weights i) • Measure.dirac (pts i)

/-- Definitional unfolding of `empiricalWeightedMeasure`. -/
theorem empiricalWeightedMeasure_def {m : ℕ} (pts : Fin m → X) (weights : Fin m → ℝ) :
    empiricalWeightedMeasure pts weights =
      ∑ i : Fin m, ENNReal.ofReal (weights i) • Measure.dirac (pts i) := by
  rfl

/-- Total real mass of `empiricalWeightedMeasure pts weights` equals `∑ i, weights i` when all
weights are nonnegative. -/
theorem empiricalWeightedMeasure_real_univ {m : ℕ} (pts : Fin m → X) {weights : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ weights i) :
    (empiricalWeightedMeasure pts weights).real univ = ∑ i : Fin m, weights i := by
  rw [Measure.real, empiricalWeightedMeasure_def]
  have hsum : ∀ s : Finset (Fin m),
      (∑ i ∈ s, ENNReal.ofReal (weights i) • Measure.dirac (pts i)) univ =
        ∑ i ∈ s, ENNReal.ofReal (weights i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum Finset.univ, ENNReal.toReal_sum (fun i _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hw i)

/-- **Empirical cell-weight RME rescaling identity**: normalizing predicted cell weights `w` and
target cell count `nₖ` by a positive initial cell count `n₀ > 0` leaves the Relative Mass Error
ratio invariant:
$\frac{|(\sum_i w_i / n_0) - (n_k / n_0)|}{n_k / n_0} =
\frac{|(\sum_i w_i) / n_0 - n_k / n_0|}{n_k / n_0} =
\frac{|(\sum_i w_i) - n_k|}{n_k}$. -/
theorem relativeMassError_normalized_weights_eq {m n₀ nₖ : ℕ} (hn₀ : 0 < n₀)
    (w : Fin m → ℝ) :
    |(∑ i : Fin m, w i / (n₀ : ℝ)) - (nₖ : ℝ) / (n₀ : ℝ)| / ((nₖ : ℝ) / (n₀ : ℝ)) =
      |(∑ i : Fin m, w i) - (nₖ : ℝ)| / (nₖ : ℝ) ∧
    |((∑ i : Fin m, w i) / (n₀ : ℝ)) - (nₖ : ℝ) / (n₀ : ℝ)| / ((nₖ : ℝ) / (n₀ : ℝ)) =
      |(∑ i : Fin m, w i) - (nₖ : ℝ)| / (nₖ : ℝ) := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  have hsum_div : (∑ i : Fin m, w i / (n₀ : ℝ)) = (∑ i : Fin m, w i) / (n₀ : ℝ) :=
    (Finset.sum_div Finset.univ w (n₀ : ℝ)).symm
  have hmain :
      |((∑ i : Fin m, w i) / (n₀ : ℝ)) - (nₖ : ℝ) / (n₀ : ℝ)| / ((nₖ : ℝ) / (n₀ : ℝ)) =
        |(∑ i : Fin m, w i) - (nₖ : ℝ)| / (nₖ : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hn₀_pos, div_div_div_cancel_right₀ hn₀_pos.ne']
  exact ⟨hsum_div ▸ hmain, hmain⟩

/-- Measure-level empirical RME equivalence: `relativeMassError` between `1 / n₀`-normalized
predicted and reference empirical cell measures equals both the normalized weight formula and the
unnormalized cell-count ratio. -/
theorem relativeMassError_empiricalWeightedMeasure_eq {m n₀ nₖ : ℕ} (hn₀ : 0 < n₀)
    (xPred : Fin m → X) (xTrue : Fin nₖ → X) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    relativeMassError
        (empiricalWeightedMeasure xPred (fun i ↦ w i / (n₀ : ℝ)))
        (empiricalWeightedMeasure xTrue (fun _ ↦ (1 : ℝ) / (n₀ : ℝ))) =
      |(∑ i : Fin m, w i / (n₀ : ℝ)) - (nₖ : ℝ) / (n₀ : ℝ)| / ((nₖ : ℝ) / (n₀ : ℝ)) ∧
    relativeMassError
        (empiricalWeightedMeasure xPred (fun i ↦ w i / (n₀ : ℝ)))
        (empiricalWeightedMeasure xTrue (fun _ ↦ (1 : ℝ) / (n₀ : ℝ))) =
      |(∑ i : Fin m, w i) - (nₖ : ℝ)| / (nₖ : ℝ) := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  have hpred_mass :=
    empiricalWeightedMeasure_real_univ xPred fun i ↦ div_nonneg (hw i) hn₀_pos.le
  have htrue_mass :
      (empiricalWeightedMeasure xTrue (fun _ ↦ (1 : ℝ) / (n₀ : ℝ))).real univ =
        (nₖ : ℝ) / (n₀ : ℝ) := by
    rw [empiricalWeightedMeasure_real_univ xTrue (fun _ ↦ by positivity), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  have hfirst :
      relativeMassError
          (empiricalWeightedMeasure xPred (fun i ↦ w i / (n₀ : ℝ)))
          (empiricalWeightedMeasure xTrue (fun _ ↦ (1 : ℝ) / (n₀ : ℝ))) =
        |(∑ i : Fin m, w i / (n₀ : ℝ)) - (nₖ : ℝ) / (n₀ : ℝ)| / ((nₖ : ℝ) / (n₀ : ℝ)) := by
    rw [relativeMassError_def, hpred_mass, htrue_mass]
  exact ⟨hfirst, hfirst.trans (relativeMassError_normalized_weights_eq hn₀ w).1⟩

/-- **Finite nonzero measure decoupling**: two finite nonzero measures `p, q` on `X` are equal if
and only if they share both the same normalized probability measure `normalizedMeasure` and the
same total real mass `Measure.real univ`. -/
theorem measure_eq_iff_normalizedMeasure_and_mass (p q : Measure X)
    [IsFiniteMeasure p] [IsFiniteMeasure q] (hp : p ≠ 0) (hq : q ≠ 0) :
    p = q ↔ normalizedMeasure p = normalizedMeasure q ∧ p.real univ = q.real univ := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨hnorm, hmass⟩
  have huniv : p univ = q univ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top p univ),
      ← ENNReal.ofReal_toReal (measure_ne_top q univ)]
    exact congrArg ENNReal.ofReal hmass
  calc
    p = p univ • normalizedMeasure p := (smul_normalizedMeasure_eq p hp).symm
    _ = q univ • normalizedMeasure q := by rw [huniv, hnorm]
    _ = q := smul_normalizedMeasure_eq q hq

/-- **Wasserstein-1 and RME joint separation of finite nonzero Polish measures**: on a Polish space
with a compatible extended pseudometric, two finite nonzero Borel measures `p, q` are equal if and
only if both `TauCeti.wassersteinEDist 1 (normalizedMeasure p) (normalizedMeasure q) = 0` and
`relativeMassError p q = 0`. -/
theorem wassersteinEDist_one_normalized_and_rme_eq_zero_iff
    {Y : Type*} [PseudoEMetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (p q : Measure Y) [IsFiniteMeasure p] [IsFiniteMeasure q] (hp : p ≠ 0) (hq : q ≠ 0) :
    TauCeti.wassersteinEDist 1 (normalizedMeasure p) (normalizedMeasure q) = 0 ∧
        relativeMassError p q = 0 ↔
      p = q := by
  let _ : IsProbabilityMeasure (normalizedMeasure p) :=
    isProbabilityMeasure_normalizedMeasure p hp
  rw [TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top
      (normalizedMeasure p) (normalizedMeasure q),
    relativeMassError_eq_zero_iff p q hq,
    ← measure_eq_iff_normalizedMeasure_and_mass p q hp hq]

end EvaluationMetrics

end Papers.arxiv_2605_00545
