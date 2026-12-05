module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello, Luca
   Schenato, Giuseppe Notarstefano, Ruggero Carli, "Timescale Separation Through the Lens of
   Operator Theory", arXiv:2608.02443, https://arxiv.org/abs/2608.02443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02443.StochasticFeedbackOpt

import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Stochastic Bernoulli Linear-Plant Quadratic-Cost Benchmarks

This module formalizes the three-dimensional stochastic Bernoulli linear-plant quadratic-cost
simulation benchmarks of Carnevale, Bastianello, Schenato, Notarstefano, and Carli
(`arXiv:2608.02443`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_02443.stochLinearPlant`: stochastic linear discrete-time plant
  $f(z, u, \xi) = z + \xi (u - z)$ on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2608_02443.bernoulliLaw`,
  `Papers.arxiv_2608_02443.BernoulliSampleSpace`,
  `Papers.arxiv_2608_02443.bernoulliSampleMeasure`,
  `Papers.arxiv_2608_02443.bernoulliSeq`,
  `Papers.arxiv_2608_02443.isIIDSample_bernoulliSeq`: scalar $\{0, 1\}$-valued Bernoulli law
  $(1 - p)\delta_0 + p\delta_1$ and its canonical i.i.d. infinite-product probability space.
* `Papers.arxiv_2608_02443.stochLinearPlant_pd_fin3_benchmark_convergence`,
  `Papers.arxiv_2608_02443.stochLinearPlant_pd_fin3_bernoulli_witness`: three-dimensional
  positive-definite strongly convex Bernoulli linear-plant benchmark (expected linear convergence
  and almost sure convergence to the unique minimizer).
* `Papers.arxiv_2608_02443.stochLinearPlant_psd_fin3_benchmark_convergence`,
  `Papers.arxiv_2608_02443.stochLinearPlant_psd_fin3_bernoulli_witness`: three-dimensional
  rank-deficient positive semidefinite convex quadratic-growth Bernoulli linear-plant benchmark
  (failing strong convexity and `StochReducedContractive`, yet achieving expected linear and
  almost sure convergence).

## Source correspondence

In `1st_sbm_arxiv_sp_operator.tex`, Section
:

* Section VI-C stochastic Bernoulli linear-plant simulations, `\eqref{eq:stochastic_linear_plant}`,
  `\eqref{eq:quadratic_cost_feedback_opt}`, Fig. `\ref{fig:feedback_optimization_stochastic}`, and
  Fig. `\ref{fig:feedback_optimization_without_contraction_stochastic}` (lines 2282–2317):
  `stochLinearPlant`, `bernoulliLaw`, `isIIDSample_bernoulliSeq`,
  `stochLinearPlant_pd_fin3_benchmark_convergence`, `stochLinearPlant_pd_fin3_bernoulli_witness`,
  `stochLinearPlant_psd_fin3_benchmark_convergence`, `stochLinearPlant_psd_fin3_bernoulli_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_02443

/-! ### Stochastic Bernoulli Linear-Plant Quadratic-Cost Benchmarks -/

section BernoulliLinearPlantBenchmarks

/-- Stochastic linear discrete-time plant $f(z, u, \xi) = z + \xi (u - z)$ on
`EuclideanSpace ℝ (Fin n)` driven by a scalar random gain $\xi \in \mathbb{R}$, admitting the
identity steady-state map $z_{\mathrm{ss}}(u) = u$ for every realization $\xi$. -/
def stochLinearPlant {n : ℕ} (z u : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  z + ξ • (u - z)

/-- Defining formula for `stochLinearPlant`. -/
theorem stochLinearPlant_def {n : ℕ} (z u : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    stochLinearPlant z u ξ = z + ξ • (u - z) := by rfl

/-- Coordinatewise evaluation of `stochLinearPlant`. -/
@[simp, grind =]
theorem stochLinearPlant_ofLp_apply {n : ℕ} (z u : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (i : Fin n) :
    (stochLinearPlant z u ξ).ofLp i = z.ofLp i + ξ * (u.ofLp i - z.ofLp i) := by rfl

/-- Steady-state invariance $f(u, u, \xi) = u$ of `stochLinearPlant` for all $u$ and $\xi$. -/
@[simp, grind =]
theorem stochLinearPlant_self {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    stochLinearPlant u u ξ = u := by simp [stochLinearPlant]

/-- Error identity $f(z, u, \xi) - u = (1 - \xi) (z - u)$ relative to the steady state $u$. -/
theorem stochLinearPlant_sub_right {n : ℕ} (z u : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    stochLinearPlant z u ξ - u = (1 - ξ) • (z - u) := by
  rw [stochLinearPlant_def]; module

/-- Exact distance scaling $d(f(z, u, \xi), u) = |1 - \xi| \, d(z, u)$ for `stochLinearPlant`. -/
theorem dist_stochLinearPlant_right_abs {n : ℕ} (z u : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    dist (stochLinearPlant z u ξ) u = |1 - ξ| * dist z u := by
  rw [dist_eq_norm, dist_eq_norm, stochLinearPlant_sub_right, norm_smul, Real.norm_eq_abs]

/-- Joint Borel measurability of `stochLinearPlant`. -/
theorem measurable_stochLinearPlant {n : ℕ} :
    Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      stochLinearPlant q.1 q.2.1 q.2.2) := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      stochLinearPlant q.1 q.2.1 q.2.2) :=
    continuous_fst.add
      ((continuous_snd.comp continuous_snd).smul
        ((continuous_fst.comp continuous_snd).sub continuous_fst))
  exact hcont.measurable

/-- Scalar $\{0, 1\}$-valued Bernoulli law $(1 - p) \delta_0 + p \delta_1$ on $\mathbb{R}$. -/
def bernoulliLaw (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ)

/-- Defining formula for `bernoulliLaw`. -/
theorem bernoulliLaw_def (p : ℝ) :
    bernoulliLaw p =
      ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ) :=
  rfl

/-- For every $p \in [0, 1]$, `bernoulliLaw p` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_bernoulliLaw {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliLaw p) := by
  refine ⟨?_⟩
  simp only [bernoulliLaw_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ (0 : ℝ)), Measure.dirac_apply_of_mem (mem_univ (1 : ℝ)),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Every function $g : \mathbb{R} \to \mathbb{R}$ is integrable under `bernoulliLaw p` with
integral $(1 - p) g(0) + p g(1)$ for $p \in [0, 1]$. -/
theorem integrable_and_integral_bernoulliLaw {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (g : ℝ → ℝ) :
    Integrable g (bernoulliLaw p) ∧
      (∫ ξ, g ξ ∂bernoulliLaw p) = (1 - p) * g 0 + p * g 1 := by
  have hint0 : Integrable g (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  have hint1 : Integrable g (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  refine ⟨hint0.add_measure hint1, ?_⟩
  rw [bernoulliLaw_def, integral_add_measure hint0 hint1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal hp.1,
    smul_eq_mul, smul_eq_mul]

/-- Mean $\mathbb{E}_\nu[\xi] = p$ of `bernoulliLaw p` for $p \in [0, 1]$. -/
@[simp, grind =]
theorem integral_id_bernoulliLaw {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (∫ ξ, ξ ∂bernoulliLaw p) = p := by
  rw [(integrable_and_integral_bernoulliLaw hp (fun ξ ↦ ξ)).2]
  simp

/-- Exact expected contraction $\mathbb{E}_\nu[d(f(z, u, \xi), u)] = (1 - p) d(z, u)$ of
`stochLinearPlant` under `bernoulliLaw p` for $p \in [0, 1]$. -/
theorem integrable_and_integral_dist_stochLinearPlant_bernoulliLaw {n : ℕ} {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (z u : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ ↦ dist (stochLinearPlant z u ξ) u) (bernoulliLaw p) ∧
      (∫ ξ, dist (stochLinearPlant z u ξ) u ∂bernoulliLaw p) = (1 - p) * dist z u := by
  obtain ⟨hint, hval⟩ :=
    integrable_and_integral_bernoulliLaw hp (fun ξ ↦ dist (stochLinearPlant z u ξ) u)
  refine ⟨hint, hval.trans ?_⟩
  simp [stochLinearPlant]

/-- Canonical infinite-product sample space $\Omega = \mathbb{N} \to \{0, 1\}$ for i.i.d.
Bernoulli trials. -/
abbrev BernoulliSampleSpace : Type := ℕ → ↥({0, 1} : Set ℝ)

/-- Support-restricted $\{0, 1\}$-valued Bernoulli measure $(1 - p)\delta_0 + p\delta_1$ on
`↥({0, 1} : Set ℝ)`. -/
def bernoulliSupportLaw (p : ℝ) : Measure ↥({0, 1} : Set ℝ) :=
  ENNReal.ofReal (1 - p) • Measure.dirac ⟨0, Or.inl rfl⟩ +
    ENNReal.ofReal p • Measure.dirac ⟨1, Or.inr rfl⟩

/-- Infinite-product probability measure on `BernoulliSampleSpace` with Bernoulli parameter $p$. -/
def bernoulliSampleMeasure (p : ℝ) : Measure BernoulliSampleSpace :=
  Measure.infinitePi (Function.const ℕ (bernoulliSupportLaw p))

/-- Coordinate Bernoulli random sequence $r_t(\omega) \in \{0, 1\} \subseteq \mathbb{R}$ on
`BernoulliSampleSpace`. -/
def bernoulliSeq (t : ℕ) (ω : BernoulliSampleSpace) : ℝ := (ω t).1

/-- Coordinate evaluation of `bernoulliSeq`. -/
@[simp, grind =]
theorem bernoulliSeq_apply (t : ℕ) (ω : BernoulliSampleSpace) :
    bernoulliSeq t ω = (ω t).1 := rfl

/-- Every coordinate of `bernoulliSeq` takes values in `{0, 1}`. -/
theorem bernoulliSeq_mem (t : ℕ) (ω : BernoulliSampleSpace) :
    bernoulliSeq t ω ∈ ({0, 1} : Set ℝ) := (ω t).2

/-- For every $p \in [0, 1]$, `bernoulliSeq` is an i.i.d. sequence with marginal law
`bernoulliLaw p` under `bernoulliSampleMeasure p`, with $\mathbb{E}[r_t] = p$. -/
theorem isIIDSample_bernoulliSeq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsIIDSample bernoulliSeq (bernoulliLaw p) (bernoulliSampleMeasure p) ∧
      ∀ t : ℕ, (∫ ω, bernoulliSeq t ω ∂bernoulliSampleMeasure p) = p := by
  have _ : IsProbabilityMeasure (bernoulliSupportLaw p) := by
    refine ⟨?_⟩
    simp only [bernoulliSupportLaw, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]
  have hmap : Measure.map (Subtype.val : ↥({0, 1} : Set ℝ) → ℝ) (bernoulliSupportLaw p) =
      bernoulliLaw p := by
    dsimp [bernoulliSupportLaw, bernoulliLaw]
    rw [Measure.map_add _ _ measurable_subtype_coe,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_dirac' measurable_subtype_coe, Measure.map_dirac' measurable_subtype_coe]
  have hbase : IsIIDSample (fun (t : ℕ) (ω : BernoulliSampleSpace) ↦ ω t)
      (bernoulliSupportLaw p) (bernoulliSampleMeasure p) := by
    simpa only [bernoulliSampleMeasure] using
      isIIDSample_eval_infinitePi (bernoulliSupportLaw p)
  have hiid : IsIIDSample bernoulliSeq (bernoulliLaw p) (bernoulliSampleMeasure p) := by
    have hc := hbase.comp_measurable measurable_subtype_coe
    have heq_fn : (fun (t : ℕ) (ω : BernoulliSampleSpace) ↦ (Subtype.val ∘ fun x ↦ x t) ω) =
        bernoulliSeq := rfl
    rw [hmap] at hc
    simpa [heq_fn] using hc
  refine ⟨hiid, fun t ↦ ?_⟩
  have hid := integral_map (μ := bernoulliSampleMeasure p)
    (hiid.measurable t).aemeasurable
    (measurable_id : Measurable (fun ξ : ℝ ↦ ξ)).aestronglyMeasurable
  dsimp only [id_eq] at hid
  rw [hiid.map_eq t, integral_id_bernoulliLaw hp] at hid
  exact hid.symm

private lemma scTimescaleBound_bernoulli_mem_Ioo {s L p : ℝ}
    (hs : 0 < s) (hsL : s ≤ L) (hp : p ∈ Ioo (0 : ℝ) 1) :
    scTimescaleBound (2 / (s + L)) s L (1 - p) 1 L ∈ Ioo (0 : ℝ) 1 := by
  have hL : 0 < L := hs.trans_le hsL
  have hsum : 0 < s + L := add_pos hs hL
  let γ : ℝ := 2 / (s + L)
  have hγ_mem : γ ∈ Ioc 0 (2 / (s + L)) := ⟨div_pos zero_lt_two hsum, le_rfl⟩
  refine ⟨scTimescaleBound_pos hs hL hγ_mem (sub_lt_self 1 hp.1) zero_lt_one hL, ?_⟩
  rw [scTimescaleBound_def]
  let cS := scContractionMargin γ s L
  have hcS_pos : 0 < cS := scContractionMargin_pos hs hL hγ_mem
  have hγL_ge : 1 ≤ γ * L := by
    dsimp [γ]; rw [div_mul_eq_mul_div, one_le_div hsum]; linarith
  have hden_ge : cS + 1 ≤ γ * 1 ^ 2 * L * (cS + γ * L) := by
    nlinarith [mul_le_mul hγL_ge (by linarith : cS + 1 ≤ cS + γ * L) (by positivity) (by linarith)]
  rw [div_lt_one (by linarith)]
  have hnum_lt : cS * (1 - (1 - p)) < cS := by
    simpa only [sub_sub_cancel] using mul_lt_of_lt_one_right hcS_pos hp.2
  linarith

private lemma qgTimescaleBound_bernoulli_mem_Ioo {s L p : ℝ}
    (hs : 0 < s) (hsL : s ≤ L) (hp : p ∈ Ioo (0 : ℝ) 1) :
    qgTimescaleBound (1 / L) s L (1 - p) 1 L ∈ Ioo (0 : ℝ) 1 := by
  have hL : 0 < L := hs.trans_le hsL
  let γ : ℝ := 1 / L
  have hγ_mem : γ ∈ Ioo 0 (2 / L) := ⟨one_div_pos.mpr hL, div_lt_div_of_pos_right one_lt_two hL⟩
  refine ⟨qgTimescaleBound_pos hs hL hγ_mem (sub_lt_self 1 hp.1) zero_lt_one hL, ?_⟩
  rw [qgTimescaleBound_def]
  let cS := qgContractionMargin γ s L
  have hcS_pos : 0 < cS := (qgContractionMargin_mem_Ioc hs hL hγ_mem).1
  have hden_eq : γ * 1 ^ 2 * L * (cS + γ * L) = cS + 1 := by
    have hγL : γ * L = 1 := one_div_mul_cancel hL.ne'
    calc γ * 1 ^ 2 * L * (cS + γ * L) = (γ * L) * (cS + γ * L) := by ring
      _ = cS + 1 := by rw [hγL, one_mul]
  rw [hden_eq, div_lt_one (by linarith)]
  have hnum_lt : cS * (1 - (1 - p)) < cS := by
    simpa only [sub_sub_cancel] using mul_lt_of_lt_one_right hcS_pos hp.2
  linarith

/-- **Three-dimensional strongly convex Bernoulli linear-plant benchmark**: for any positive
definite diagonal matrix $Q = \mathrm{diag}(\mu_1, \mu_2, \mu_3)$ with eigenvalues in $[1, 5]$
($1 \le \mu_1 \le \mu_2 \le \mu_3 \le 5$), any $b \in \mathbb{R}^3$, any Bernoulli parameter
$p \in (0, 1)$ driving an i.i.d. $\{0, 1\}$-valued sequence `IsIIDSample r (bernoulliLaw p) P`,
step size $\gamma = 2/(\mu_1 + \mu_3)$, and tuned parameter $\delta = \frac{999}{1000}\bar{\delta}$
with $c_F = 1 - p$, the closed-loop stochastic system achieves both expected linear convergence and
almost sure convergence to the unique minimizer $u_\star$ of `quadraticCost Q b`. -/
theorem stochLinearPlant_pd_fin3_benchmark_convergence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℕ → Ω → ℝ} {μ₁ μ₂ μ₃ p : ℝ}
    (hr : IsIIDSample r (bernoulliLaw p) P) (hrD : ∀ t ω, r t ω ∈ ({0, 1} : Set ℝ))
    (hμ₁ : 1 ≤ μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂₃ : μ₂ ≤ μ₃) (hμ₃ : μ₃ ≤ 5)
    (hp : p ∈ Ioo (0 : ℝ) 1) (b : EuclideanSpace ℝ (Fin 3)) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![μ₁, μ₂, μ₃]
    let γ : ℝ := 2 / (μ₁ + μ₃)
    let barδ : ℝ := scTimescaleBound γ μ₁ μ₃ (1 - p) 1 μ₃
    let δ : ℝ := (999 / 1000 : ℝ) * barδ
    γ ∈ Icc (1 / 5 : ℝ) 1 ∧ barδ ∈ Ioo (0 : ℝ) 1 ∧ δ ∈ Ioo 0 (min barδ 1) ∧
      ∃ uStar : EuclideanSpace ℝ (Fin 3),
        IsMinOn (quadraticCost Q b) univ uStar ∧
        (∀ u : EuclideanSpace ℝ (Fin 3), IsMinOn (quadraticCost Q b) univ u → u = uStar) ∧
        (∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
          ∀ (u₀ z₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ),
            let traj := stochFeedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
              stochLinearPlant r u₀ z₀
            Integrable (fun ω ↦ dist (traj t ω).1 uStar) P ∧
              Integrable (fun ω ↦ dist (traj t ω).2 (traj t ω).1) P ∧
              ‖WithLp.toLp 2
                ![∫ ω, dist (traj t ω).1 uStar ∂P,
                  ∫ ω, dist (traj t ω).2 (traj t ω).1 ∂P]‖ ≤
              C * ρ ^ t * ‖WithLp.toLp 2 ![dist u₀ uStar, dist z₀ u₀]‖) ∧
        (∀ u₀ z₀ : EuclideanSpace ℝ (Fin 3),
          let traj := stochFeedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
            stochLinearPlant r u₀ z₀
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ (traj t ω).1) atTop (𝓝 uStar)) ∧
            (∀ᵐ ω ∂P, Tendsto (fun t ↦ (traj t ω).2) atTop (𝓝 uStar)) ∧
            (∀ᵐ ω ∂P, Tendsto (fun t ↦ dist (traj t ω).2 (traj t ω).1) atTop (𝓝 0))) := by
  intro Q γ barδ δ
  have hs : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hμ₁₃ : μ₁ ≤ μ₃ := hμ₁₂.trans hμ₂₃
  have hL : 0 < μ₃ := hs.trans_le hμ₁₃
  have hγ_Icc : γ ∈ Icc (1 / 5 : ℝ) 1 :=
    ⟨(le_div_iff₀ (add_pos hs hL)).mpr (by linarith),
      (div_le_one (add_pos hs hL)).mpr (by linarith)⟩
  have hcF : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hbar : barδ ∈ Ioo (0 : ℝ) 1 := scTimescaleBound_bernoulli_mem_Ioo hs hμ₁₃ hp
  have hδ : δ ∈ Ioo 0 (min barδ 1) := by
    rw [min_eq_left hbar.2.le]
    have hbar0 : 0 < barδ := hbar.1
    exact ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
  have hD_meas : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))
  obtain ⟨hℓ_diff, hsc, hℓ_lip, ⟨uStar, ⟨huStar, _⟩, _⟩⟩ :=
    positiveDefinite_fin3_quadraticCost_properties hs hμ₁₂ hμ₂₃ b
  have hγ_mem : γ ∈ Ioc 0 (2 / (μ₁ + μ₃)) := ⟨div_pos zero_lt_two (add_pos hs hL), le_rfl⟩
  have hfast_marg : ∀ z u : EuclideanSpace ℝ (Fin 3),
      Integrable (fun ξ ↦ dist (stochLinearPlant z u ξ) (id u)) (bernoulliLaw p) ∧
        (∫ ξ, dist (stochLinearPlant z u ξ) (id u) ∂bernoulliLaw p) ≤
          (1 - p) * dist z (id u) := fun z u ↦ by
    obtain ⟨hi, heq⟩ :=
      integrable_and_integral_dist_stochLinearPlant_bernoulliLaw ⟨hp.1.le, hp.2.le⟩ z u
    exact ⟨hi, heq.le⟩
  have hfast := (stochFastContraction_marginal_iff_sample hr measurable_stochLinearPlant).mp
    hfast_marg
  have hfixed : ∀ (u : EuclideanSpace ℝ (Fin 3)),
      ∀ ⦃ξ : ℝ⦄, ξ ∈ ({0, 1} : Set ℝ) → stochLinearPlant (id u) u ξ = id u :=
    fun u ξ _ ↦ stochLinearPlant_self u ξ
  have hid_lip : ∀ u u' : EuclideanSpace ℝ (Fin 3), ‖id u - id u'‖ ≤ 1 * ‖u - u'‖ :=
    fun u u' ↦ by simp
  have hrate := stochFeedbackOpt_stronglyConvex_convergence_of_isMinOn hr hrD hD_meas hs hL hcF hL
    zero_lt_one hℓ_diff differentiable_id hsc hℓ_lip measurable_stochLinearPlant hfixed hfast
    hℓ_lip hid_lip hγ_mem hδ huStar
  refine ⟨hγ_Icc, hbar, hδ, uStar, huStar,
    fun u hu ↦ eq_of_isMinOn_of_strongConvexOn hs hsc hu huStar, hrate, fun u₀ z₀ ↦ ?_⟩
  obtain ⟨hu_ae, hz_rel_ae, hz_ae, _⟩ :=
    stochFeedbackOpt_stronglyConvex_almost_sure_convergence hr hrD hD_meas hs hL hcF hL
      zero_lt_one hℓ_diff differentiable_id hsc hℓ_lip measurable_stochLinearPlant hfixed hfast
      hℓ_lip hid_lip hγ_mem hδ huStar u₀ z₀
  exact ⟨hu_ae, hz_ae, hz_rel_ae⟩

/-- Concrete infinite-product Bernoulli realization of
`stochLinearPlant_pd_fin3_benchmark_convergence` on
`(BernoulliSampleSpace, bernoulliSampleMeasure p, bernoulliSeq)`. -/
theorem stochLinearPlant_pd_fin3_bernoulli_witness {μ₁ μ₂ μ₃ p : ℝ}
    (hμ₁ : 1 ≤ μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂₃ : μ₂ ≤ μ₃) (hμ₃ : μ₃ ≤ 5)
    (hp : p ∈ Ioo (0 : ℝ) 1) (b : EuclideanSpace ℝ (Fin 3)) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![μ₁, μ₂, μ₃]
    let γ : ℝ := 2 / (μ₁ + μ₃)
    let barδ : ℝ := scTimescaleBound γ μ₁ μ₃ (1 - p) 1 μ₃
    let δ : ℝ := (999 / 1000 : ℝ) * barδ
    let P := bernoulliSampleMeasure p
    IsIIDSample bernoulliSeq (bernoulliLaw p) P ∧
      (∀ t : ℕ, (∫ ω, bernoulliSeq t ω ∂P) = p) ∧
      ∃ uStar : EuclideanSpace ℝ (Fin 3),
        IsMinOn (quadraticCost Q b) univ uStar ∧
        (∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
          ∀ (u₀ z₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ),
            let traj := stochFeedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
              stochLinearPlant bernoulliSeq u₀ z₀
            ‖WithLp.toLp 2
              ![∫ ω, dist (traj t ω).1 uStar ∂P,
                ∫ ω, dist (traj t ω).2 (traj t ω).1 ∂P]‖ ≤
            C * ρ ^ t * ‖WithLp.toLp 2 ![dist u₀ uStar, dist z₀ u₀]‖) ∧
        (∀ u₀ z₀ : EuclideanSpace ℝ (Fin 3),
          let traj := stochFeedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
            stochLinearPlant bernoulliSeq u₀ z₀
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ (traj t ω).1) atTop (𝓝 uStar)) ∧
            (∀ᵐ ω ∂P, Tendsto (fun t ↦ (traj t ω).2) atTop (𝓝 uStar))) := by
  intro Q γ barδ δ P
  obtain ⟨hiid, hmean⟩ := isIIDSample_bernoulliSeq ⟨hp.1.le, hp.2.le⟩
  obtain ⟨_, _, _, uStar, huStar, _, ⟨C, hC, ρ, hρ, hrate⟩, has⟩ :=
    stochLinearPlant_pd_fin3_benchmark_convergence hiid bernoulliSeq_mem hμ₁ hμ₁₂ hμ₂₃ hμ₃ hp b
  exact ⟨hiid, hmean, uStar, huStar,
    ⟨C, hC, ρ, hρ, fun u₀ z₀ t ↦ (hrate u₀ z₀ t).2.2⟩,
    fun u₀ z₀ ↦ ⟨(has u₀ z₀).1, (has u₀ z₀).2.1⟩⟩

/-- **Three-dimensional convex non-strongly-convex rank-deficient Bernoulli linear-plant
benchmark**: for any positive semidefinite diagonal matrix $Q = \mathrm{diag}(0, \mu_1, \mu_2)$
with nonzero eigenvalues in $[1, 5]$ ($1 \le \mu_1 \le \mu_2 \le 5$), any $b \in \mathbb{R}^3$
orthogonal to $\ker Q$ ($b_0 = 0$), any Bernoulli parameter $p \in (0, 1)$ driving an i.i.d.
$\{0, 1\}$-valued sequence `IsIIDSample r (bernoulliLaw p) P`, step size $\gamma = 1/\mu_2$, and
tuned parameter $\delta = \frac{999}{1000}\bar{\delta}$ with $c_F = 1 - p$, `quadraticCost Q b`
fails strong convexity and admits distinct minimizers (refuting `StochReducedContractive`), yet
achieves expected linear convergence and almost sure convergence of $d(u_t, U_\star)$,
$\|\nabla \ell(u_t)\|$, and $d(z_t, u_t)$ to $0$. -/
theorem stochLinearPlant_psd_fin3_benchmark_convergence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℕ → Ω → ℝ} {μ₁ μ₂ p : ℝ}
    (hr : IsIIDSample r (bernoulliLaw p) P) (hrD : ∀ t ω, r t ω ∈ ({0, 1} : Set ℝ))
    (hμ₁ : 1 ≤ μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂ : μ₂ ≤ 5)
    (hp : p ∈ Ioo (0 : ℝ) 1) {b : EuclideanSpace ℝ (Fin 3)} (hb0 : b.ofLp 0 = 0) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, μ₁, μ₂]
    let γ : ℝ := 1 / μ₂
    let barδ : ℝ := qgTimescaleBound γ μ₁ μ₂ (1 - p) 1 μ₂
    let δ : ℝ := (999 / 1000 : ℝ) * barδ
    γ ∈ Icc (1 / 5 : ℝ) 1 ∧ barδ ∈ Ioo (0 : ℝ) 1 ∧ δ ∈ Ioo 0 (min barδ 1) ∧
      (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn univ μ (quadraticCost Q b)) ∧
      (∃ u₁ u₂ : EuclideanSpace ℝ (Fin 3),
        u₁ ∈ minimizerSet (quadraticCost Q b) ∧
          u₂ ∈ minimizerSet (quadraticCost Q b) ∧ u₁ ≠ u₂) ∧
      (∀ (uStar : EuclideanSpace ℝ (Fin 3)) (cS : ℝ),
        ¬ StochReducedContractive univ ({0, 1} : Set ℝ)
          (fun u _ ↦ feedbackReducedOp γ id (quadraticCost Q b) u) (bernoulliLaw p) uStar cS) ∧
      (∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
        ∀ (u₀ z₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ),
          let traj := stochFeedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
            stochLinearPlant r u₀ z₀
          Integrable (fun ω ↦ Metric.infDist (traj t ω).1 (minimizerSet (quadraticCost Q b))) P ∧
            Integrable (fun ω ↦ dist (traj t ω).2 (traj t ω).1) P ∧
            ‖WithLp.toLp 2
              ![∫ ω, Metric.infDist (traj t ω).1 (minimizerSet (quadraticCost Q b)) ∂P,
                ∫ ω, dist (traj t ω).2 (traj t ω).1 ∂P]‖ ≤
            C * ρ ^ t *
              ‖WithLp.toLp 2
                ![Metric.infDist u₀ (minimizerSet (quadraticCost Q b)), dist z₀ u₀]‖) ∧
      (∀ u₀ z₀ : EuclideanSpace ℝ (Fin 3),
        let traj := stochFeedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
          stochLinearPlant r u₀ z₀
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ Metric.infDist (traj t ω).1
            (minimizerSet (quadraticCost Q b))) atTop (𝓝 0)) ∧
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖gradient (quadraticCost Q b) (traj t ω).1‖)
            atTop (𝓝 0)) ∧
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ dist (traj t ω).2 (traj t ω).1) atTop (𝓝 0))) := by
  intro Q γ barδ δ
  have hs : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hL : 0 < μ₂ := hs.trans_le hμ₁₂
  have hγ_Icc : γ ∈ Icc (1 / 5 : ℝ) 1 :=
    ⟨(le_div_iff₀ hL).mpr (by linarith), (div_le_one hL).mpr (by linarith)⟩
  have hcF : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hbar : barδ ∈ Ioo (0 : ℝ) 1 := qgTimescaleBound_bernoulli_mem_Ioo hs hμ₁₂ hp
  have hδ : δ ∈ Ioo 0 (min barδ 1) := by
    rw [min_eq_left hbar.2.le]
    have hbar0 : 0 < barδ := hbar.1
    exact ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
  have hD_meas : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))
  have hD_ne : ({0, 1} : Set ℝ).Nonempty := ⟨0, Or.inl rfl⟩
  obtain ⟨hℓ_diff, hconv, hnot_sc, hℓ_lip, hU, hdistinct, hqg⟩ :=
    rankDeficient_fin3_quadraticCost_properties hs hμ₁₂ hb0
  have hγ_mem : γ ∈ Ioo 0 (2 / μ₂) :=
    ⟨one_div_pos.mpr hL, div_lt_div_of_pos_right one_lt_two hL⟩
  have hFixSet : stochReducedFixedSet (univ : Set (EuclideanSpace ℝ (Fin 3))) ({0, 1} : Set ℝ)
      (fun u _ ↦ feedbackReducedOp γ id (quadraticCost Q b) u) =
      minimizerSet (quadraticCost Q b) :=
    stochFeedbackOpt_reducedFixedSet_eq_minimizerSet hD_ne hγ_mem.1.ne' hℓ_diff differentiable_id
      hconv
  have hnot_contr : ∀ (uStar : EuclideanSpace ℝ (Fin 3)) (cS : ℝ),
      ¬ StochReducedContractive univ ({0, 1} : Set ℝ)
        (fun u _ ↦ feedbackReducedOp γ id (quadraticCost Q b) u) (bernoulliLaw p) uStar cS := by
    obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ := hdistinct
    rw [← hFixSet] at hu₁ hu₂
    exact not_stochReducedContractive_of_nontrivial_stochReducedFixedSet (bernoulliLaw p) hu₁ hu₂
      hne
  have hfast_marg : ∀ z u : EuclideanSpace ℝ (Fin 3),
      Integrable (fun ξ ↦ dist (stochLinearPlant z u ξ) (id u)) (bernoulliLaw p) ∧
        (∫ ξ, dist (stochLinearPlant z u ξ) (id u) ∂bernoulliLaw p) ≤
          (1 - p) * dist z (id u) := fun z u ↦ by
    obtain ⟨hi, heq⟩ :=
      integrable_and_integral_dist_stochLinearPlant_bernoulliLaw ⟨hp.1.le, hp.2.le⟩ z u
    exact ⟨hi, heq.le⟩
  have hfast := (stochFastContraction_marginal_iff_sample hr measurable_stochLinearPlant).mp
    hfast_marg
  have hfixed : ∀ (u : EuclideanSpace ℝ (Fin 3)),
      ∀ ⦃ξ : ℝ⦄, ξ ∈ ({0, 1} : Set ℝ) → stochLinearPlant (id u) u ξ = id u :=
    fun u ξ _ ↦ stochLinearPlant_self u ξ
  have hid_lip : ∀ u u' : EuclideanSpace ℝ (Fin 3), ‖id u - id u'‖ ≤ 1 * ‖u - u'‖ :=
    fun u u' ↦ by simp
  refine ⟨hγ_Icc, hbar, hδ, hnot_sc, hdistinct, hnot_contr,
    stochFeedbackOpt_convex_quadraticGrowth_convergence hr hrD hD_meas hs hL hcF hL zero_lt_one
      hℓ_diff differentiable_id hconv hU hqg hℓ_lip measurable_stochLinearPlant hfixed hfast
      hℓ_lip hid_lip hγ_mem hδ,
    fun u₀ z₀ ↦ ?_⟩
  obtain ⟨hu_ae, hgrad_ae, hz_ae, _⟩ :=
    stochFeedbackOpt_convex_quadraticGrowth_almost_sure_convergence hr hrD hD_meas hs hL hcF hL
      zero_lt_one hℓ_diff differentiable_id hconv hU hqg hℓ_lip measurable_stochLinearPlant hfixed
      hfast hℓ_lip hid_lip hγ_mem hδ u₀ z₀
  exact ⟨hu_ae, hgrad_ae, hz_ae⟩

/-- Concrete infinite-product Bernoulli realization of
`stochLinearPlant_psd_fin3_benchmark_convergence` on
`(BernoulliSampleSpace, bernoulliSampleMeasure p, bernoulliSeq)`. -/
theorem stochLinearPlant_psd_fin3_bernoulli_witness {μ₁ μ₂ p : ℝ}
    (hμ₁ : 1 ≤ μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂ : μ₂ ≤ 5)
    (hp : p ∈ Ioo (0 : ℝ) 1) {b : EuclideanSpace ℝ (Fin 3)} (hb0 : b.ofLp 0 = 0) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, μ₁, μ₂]
    let γ : ℝ := 1 / μ₂
    let barδ : ℝ := qgTimescaleBound γ μ₁ μ₂ (1 - p) 1 μ₂
    let δ : ℝ := (999 / 1000 : ℝ) * barδ
    let P := bernoulliSampleMeasure p
    IsIIDSample bernoulliSeq (bernoulliLaw p) P ∧
      (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn univ μ (quadraticCost Q b)) ∧
      (∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
        ∀ (u₀ z₀ : EuclideanSpace ℝ (Fin 3)) (t : ℕ),
          let traj := stochFeedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
            stochLinearPlant bernoulliSeq u₀ z₀
          ‖WithLp.toLp 2
            ![∫ ω, Metric.infDist (traj t ω).1 (minimizerSet (quadraticCost Q b)) ∂P,
              ∫ ω, dist (traj t ω).2 (traj t ω).1 ∂P]‖ ≤
          C * ρ ^ t *
            ‖WithLp.toLp 2
              ![Metric.infDist u₀ (minimizerSet (quadraticCost Q b)), dist z₀ u₀]‖) ∧
      (∀ u₀ z₀ : EuclideanSpace ℝ (Fin 3),
        let traj := stochFeedbackClosedLoopTrajectory δ γ id (quadraticCost Q b)
          stochLinearPlant bernoulliSeq u₀ z₀
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ Metric.infDist (traj t ω).1
            (minimizerSet (quadraticCost Q b))) atTop (𝓝 0)) ∧
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖gradient (quadraticCost Q b) (traj t ω).1‖)
            atTop (𝓝 0))) := by
  intro Q γ barδ δ P
  obtain ⟨hiid, _⟩ := isIIDSample_bernoulliSeq ⟨hp.1.le, hp.2.le⟩
  obtain ⟨_, _, _, hnot_sc, _, _, ⟨C, hC, ρ, hρ, hrate⟩, has⟩ :=
    stochLinearPlant_psd_fin3_benchmark_convergence hiid bernoulliSeq_mem hμ₁ hμ₁₂ hμ₂ hp hb0
  exact ⟨hiid, hnot_sc, ⟨C, hC, ρ, hρ, fun u₀ z₀ t ↦ (hrate u₀ z₀ t).2.2⟩,
    fun u₀ z₀ ↦ ⟨(has u₀ z₀).1, (has u₀ z₀).2.1⟩⟩

end BernoulliLinearPlantBenchmarks

end Papers.arxiv_2608_02443
