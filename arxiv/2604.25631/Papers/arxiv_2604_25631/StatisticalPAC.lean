module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeraj Rajindran Nair, Christopher Ferrie,
   "Local tensor-train surrogates for quantum learning models", arXiv:2604.25631,
   https://arxiv.org/abs/2604.25631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2604_25631.TensorNetworkPdim
public import Papers.arxiv_2604_25631.UniformConvergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.MetricSpace.Polish

/-!
# Statistical Learning Theory and PAC Guarantees for Local Tensor-Train Surrogates

This module formalizes the statistical regression model, risk decomposition, ERM excess-risk
guarantees, consolidated PAC bounds, sample complexity, and $r$-dependent local TT surrogate
theorems of Sections 6 and 7 of Nair & Ferrie (`arXiv:2604.25631`):

- `LocalRegressionModel` (**Definition `ass:regression`**): patch-supported input law $P_X$,
  target $g$, unbiased bounded noise $\varepsilon$ ($\mathbb{E}[\varepsilon \mid X] = 0$,
  $|\varepsilon| \le \sigma$ a.s.), bounded signal $|g| \le G_{\max}$, and $Y = g(X) + \varepsilon$
  with $|Y| \le Y_{\max} := G_{\max} + \sigma$ a.s.
- `popRisk`, `cleanRisk`, `empRisk` (**Definition `def:risk`**).
- `popRisk_eq_cleanRisk_add` and `excess_popRisk_eq_excess_cleanRisk` (**Lemma `lem:cleanrisk`**):
  $L(h) = R(h) + \mathbb{E}[\varepsilon^2]$ and identical excess risk for $L$ and $R$.
- `sqLossBound`, `localSqLossBound`, and `sqLoss_le_sqLossBound`
  (**Definition `bounded_loss_class`**): uniform loss bound
  $M(\Lambda) = (\Lambda K^N + Y_{\max})^2$ and $r$-dependent bound
  $M(r) = (\Lambda^\star(r) K^N + Y_{\max})^2$.
- `erm_excess_risk_bound_popRisk` and `erm_excess_risk_bound_cleanRisk`
  (**Theorem `thm:pdim_erm`**): ERM excess-risk bounds via pseudo-dimension.
- `cleanRisk_le_sq_of_uniform_bound` (**Lemma `lem:unif_to_risk`**).
- `detErrorBound` and `consolidated_pac_bound_ltts` (**Theorem `thm:end_to_end_pdim`**):
  consolidated approximation + compression + statistical generalization bound.
- `sample_complexity_excess_risk` (**Corollary `cor:sample_pdim`**): explicit sample complexity
  guarantee with universal constant $10$.
- `localDetErrorBound`, `local_ltts_risk_bound`, and `local_ltts_sample_complexity`
  (**Theorem `thm:local_ltts`**, parts (i) and (ii)): main $r$-dependent LTTS guarantee.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_25631

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Set

/-! ### Local Regression Model and Risk Definitions (`ass:regression`, `def:risk`) -/

/-- **Definition `ass:regression` (Local regression model)**:
A tuple $(P_X, g, \varepsilon, G_{\max}, \sigma)$ on a probability space $(\Omega, \mu)$ with
inputs $X$ supported almost surely on $\mathcal{B}(x_0, r)$, unbiased conditional noise
$\mathbb{E}[\varepsilon \mid X] = 0$, bounded signal $|g(x)| \le G_{\max}$ on $\mathcal{B}(x_0, r)$,
and bounded noise $|\varepsilon| \le \sigma$ a.s. -/
structure LocalRegressionModel {N : ℕ} (Ω : Type*) [MeasurableSpace Ω]
    (x₀ : Fin N → ℝ) (r : ℝ) where
  /-- Probability measure on the sample space `Ω`. -/
  μ : Measure Ω
  /-- Proof that `μ` is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Random input vector $X : \Omega \to \mathbb{R}^N$. -/
  X : Ω → Fin N → ℝ
  /-- Target function $g : \mathbb{R}^N \to \mathbb{R}$. -/
  g : (Fin N → ℝ) → ℝ
  /-- Additive measurement noise $\varepsilon : \Omega \to \mathbb{R}$. -/
  ε : Ω → ℝ
  /-- Uniform bound $G_{\max}$ on $|g|$ over the patch $\mathcal{B}(x_0, r)$. -/
  gMax : ℝ
  /-- Almost-sure bound $\sigma$ on $|\varepsilon|$. -/
  σ : ℝ
  /-- Nonnegativity of $G_{\max}$. -/
  gMax_nonneg : 0 ≤ gMax
  /-- Nonnegativity of $\sigma$. -/
  σ_nonneg : 0 ≤ σ
  /-- Measurability of $X$. -/
  measurable_X : Measurable X
  /-- Measurability of $g$. -/
  measurable_g : Measurable g
  /-- Measurability of $\varepsilon$. -/
  measurable_ε : Measurable ε
  /-- $X$ is supported on $\mathcal{B}(x_0, r)$ almost surely. -/
  X_mem_patch_ae : ∀ᵐ ω ∂μ, X ω ∈ patch x₀ r
  /-- Unbiased conditional noise $\mathbb{E}[\varepsilon \mid X] = 0$ a.s. -/
  condExp_ε_eq_zero : μ[ε | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0
  /-- Uniform signal bound $|g(x)| \le G_{\max}$ on $\mathcal{B}(x_0, r)$. -/
  abs_g_le : ∀ x ∈ patch x₀ r, |g x| ≤ gMax
  /-- Almost-sure noise bound $|\varepsilon| \le \sigma$. -/
  abs_ε_le_ae : ∀ᵐ ω ∂μ, |ε ω| ≤ σ

namespace LocalRegressionModel

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {x₀ : Fin N → ℝ} {r : ℝ}

/-- Observed noisy label $Y = g(X) + \varepsilon$ (Definition `ass:regression`). -/
def Y (M : LocalRegressionModel Ω x₀ r) (ω : Ω) : ℝ :=
  M.g (M.X ω) + M.ε ω

/-- Almost-sure label bound $Y_{\max} := G_{\max} + \sigma$ (Definition `ass:regression`). -/
def yMax (M : LocalRegressionModel Ω x₀ r) : ℝ :=
  M.gMax + M.σ

lemma yMax_eq (M : LocalRegressionModel Ω x₀ r) : M.yMax = M.gMax + M.σ := by
  unfold yMax; rfl

lemma yMax_nonneg (M : LocalRegressionModel Ω x₀ r) : 0 ≤ M.yMax :=
  add_nonneg M.gMax_nonneg M.σ_nonneg

lemma measurable_Y (M : LocalRegressionModel Ω x₀ r) : Measurable M.Y :=
  (M.measurable_g.comp M.measurable_X).add M.measurable_ε

/-- Almost-sure bound $|Y| \le Y_{\max}$ (Definition `ass:regression`). -/
lemma abs_Y_le_ae (M : LocalRegressionModel Ω x₀ r) : ∀ᵐ ω ∂M.μ, |M.Y ω| ≤ M.yMax := by
  filter_upwards [M.X_mem_patch_ae, M.abs_ε_le_ae] with ω hX hε
  calc |M.Y ω| = |M.g (M.X ω) + M.ε ω| := rfl
    _ ≤ |M.g (M.X ω)| + |M.ε ω| := abs_add_le _ _
    _ ≤ M.gMax + M.σ := add_le_add (M.abs_g_le (M.X ω) hX) hε

/-- Joint input-label random variable $(X, Y) : \Omega \to \mathbb{R}^N \times \mathbb{R}$. -/
def jointRV (M : LocalRegressionModel Ω x₀ r) (ω : Ω) : (Fin N → ℝ) × ℝ :=
  (M.X ω, M.Y ω)

lemma measurable_jointRV (M : LocalRegressionModel Ω x₀ r) : Measurable M.jointRV :=
  M.measurable_X.prodMk M.measurable_Y

/-- Joint law $P$ of $(X, Y)$ on $\mathbb{R}^N \times \mathbb{R}$. -/
noncomputable def jointLaw (M : LocalRegressionModel Ω x₀ r) : Measure ((Fin N → ℝ) × ℝ) :=
  M.μ.map M.jointRV

lemma isProbabilityMeasure_jointLaw (M : LocalRegressionModel Ω x₀ r) :
    IsProbabilityMeasure M.jointLaw := by
  have := M.isProb
  exact ⟨by rw [jointLaw, Measure.map_apply M.measurable_jointRV MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Population squared risk $L(h) := \mathbb{E}[(h(X) - Y)^2]$ (Definition `def:risk`). -/
noncomputable def popRisk (M : LocalRegressionModel Ω x₀ r) (h : (Fin N → ℝ) → ℝ) : ℝ :=
  ∫ ω, (h (M.X ω) - M.Y ω) ^ 2 ∂M.μ

/-- Clean (noise-free) risk $R(h) := \mathbb{E}[(h(X) - g(X))^2]$ (Definition `def:risk`). -/
noncomputable def cleanRisk (M : LocalRegressionModel Ω x₀ r) (h : (Fin N → ℝ) → ℝ) : ℝ :=
  ∫ ω, (h (M.X ω) - M.g (M.X ω)) ^ 2 ∂M.μ

lemma popRisk_nonneg (M : LocalRegressionModel Ω x₀ r) (h : (Fin N → ℝ) → ℝ) :
    0 ≤ M.popRisk h :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma cleanRisk_nonneg (M : LocalRegressionModel Ω x₀ r) (h : (Fin N → ℝ) → ℝ) :
    0 ≤ M.cleanRisk h :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma popRisk_eq_integral_jointLaw (M : LocalRegressionModel Ω x₀ r) {h : (Fin N → ℝ) → ℝ}
    (hh : Measurable h) :
    M.popRisk h = ∫ p : (Fin N → ℝ) × ℝ, (h p.1 - p.2) ^ 2 ∂M.jointLaw := by
  have hmeas : Measurable (fun p : (Fin N → ℝ) × ℝ ↦ (h p.1 - p.2) ^ 2) :=
    ((hh.comp measurable_fst).sub measurable_snd).pow_const 2
  rw [jointLaw, integral_map M.measurable_jointRV.aemeasurable hmeas.aestronglyMeasurable]
  rfl

/-- **Lemma `lem:cleanrisk` (Risk decomposition)**:
Under $\mathbb{E}[\varepsilon \mid X] = 0$, for every measurable predictor $h$ with finite
clean second moment $\mathbb{E}[(h(X) - g(X))^2] < \infty$,
$L(h) = R(h) + \mathbb{E}[\varepsilon^2]$. -/
theorem popRisk_eq_cleanRisk_add (M : LocalRegressionModel Ω x₀ r) {h : (Fin N → ℝ) → ℝ}
    (hh : Measurable h)
    (hint : Integrable (fun ω ↦ (h (M.X ω) - M.g (M.X ω)) ^ 2) M.μ) :
    M.popRisk h = M.cleanRisk h + ∫ ω, (M.ε ω) ^ 2 ∂M.μ := by
  have := M.isProb
  have hmX : MeasurableSpace.comap M.X inferInstance ≤ ‹MeasurableSpace Ω› :=
    M.measurable_X.comap_le
  have : SigmaFinite (M.μ.trim hmX) := inferInstance
  have hε_int : Integrable M.ε M.μ :=
    Integrable.of_bound M.measurable_ε.aestronglyMeasurable M.σ
      (by filter_upwards [M.abs_ε_le_ae] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hε2_int : Integrable (fun ω ↦ (M.ε ω) ^ 2) M.μ :=
    Integrable.of_bound (M.measurable_ε.pow_const 2).aestronglyMeasurable (M.σ ^ 2)
      (by
        filter_upwards [M.abs_ε_le_ae] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_abs (M.ε ω), abs_nonneg (M.ε ω), M.σ_nonneg])
  have hdiff_meas :
      Measurable[MeasurableSpace.comap M.X inferInstance] (fun ω ↦ h (M.X ω) - M.g (M.X ω)) :=
    (hh.sub M.measurable_g).comp (comap_measurable M.X)
  have hcross_int : Integrable (fun ω ↦ (h (M.X ω) - M.g (M.X ω)) * M.ε ω) M.μ := by
    have hdom_int : Integrable (fun ω ↦ M.σ * ((h (M.X ω) - M.g (M.X ω)) ^ 2 + 1)) M.μ :=
      (hint.add (integrable_const 1)).const_mul M.σ
    refine hdom_int.mono'
      (((hh.comp M.measurable_X).sub (M.measurable_g.comp M.measurable_X)).mul
        M.measurable_ε).aestronglyMeasurable ?_
    filter_upwards [M.abs_ε_le_ae] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    have hle1 : |h (M.X ω) - M.g (M.X ω)| ≤ (h (M.X ω) - M.g (M.X ω)) ^ 2 + 1 := by
      nlinarith [sq_abs (h (M.X ω) - M.g (M.X ω)), sq_nonneg (|h (M.X ω) - M.g (M.X ω)| - 1)]
    calc |h (M.X ω) - M.g (M.X ω)| * |M.ε ω|
        ≤ ((h (M.X ω) - M.g (M.X ω)) ^ 2 + 1) * M.σ :=
          mul_le_mul hle1 hω (abs_nonneg _) (by positivity)
      _ = M.σ * ((h (M.X ω) - M.g (M.X ω)) ^ 2 + 1) := mul_comm _ _
  have hcross_zero : ∫ ω, (h (M.X ω) - M.g (M.X ω)) * M.ε ω ∂M.μ = 0 := by
    rw [← integral_condExp hmX]
    have hpull := condExp_mul_of_stronglyMeasurable_left hdiff_meas.stronglyMeasurable
      hcross_int hε_int
    have hae : M.μ[(fun ω ↦ (h (M.X ω) - M.g (M.X ω)) * M.ε ω) |
        MeasurableSpace.comap M.X inferInstance] =ᵐ[M.μ] 0 := by
      filter_upwards [hpull, M.condExp_ε_eq_zero] with ω h1 h2
      change (M.μ[(fun ω ↦ h (M.X ω) - M.g (M.X ω)) * M.ε |
        MeasurableSpace.comap M.X inferInstance]) ω = 0
      rw [h1]
      change (h (M.X ω) - M.g (M.X ω)) *
        (M.μ[M.ε | MeasurableSpace.comap M.X inferInstance]) ω = 0
      rw [h2]
      simp
    rw [integral_congr_ae hae]
    simp
  have hexpand : (fun ω ↦ (h (M.X ω) - M.Y ω) ^ 2) =
      fun ω ↦ ((h (M.X ω) - M.g (M.X ω)) ^ 2 + (M.ε ω) ^ 2) -
        2 * ((h (M.X ω) - M.g (M.X ω)) * M.ε ω) := by
    funext ω; unfold Y; ring
  have hadd : Integrable (fun ω ↦ (h (M.X ω) - M.g (M.X ω)) ^ 2 + (M.ε ω) ^ 2) M.μ :=
    hint.add hε2_int
  unfold popRisk cleanRisk
  rw [hexpand, integral_sub hadd (hcross_int.const_mul 2),
    integral_add hint hε2_int, integral_const_mul, hcross_zero, mul_zero, sub_zero]

/-- **Lemma `lem:cleanrisk` (Excess risk transfers from $L$ to $R$)**:
For any nonempty hypothesis class $\mathcal{H}$ of measurable predictors with finite clean
second moments, $L(h) - \inf_{h' \in \mathcal{H}} L(h') =
  R(h) - \inf_{h' \in \mathcal{H}} R(h')$. -/
theorem excess_popRisk_eq_excess_cleanRisk (M : LocalRegressionModel Ω x₀ r)
    {ℋ : Set ((Fin N → ℝ) → ℝ)} (hne : ℋ.Nonempty)
    (hmeas : ∀ h' ∈ ℋ, Measurable h')
    (hint : ∀ h' ∈ ℋ, Integrable (fun ω ↦ (h' (M.X ω) - M.g (M.X ω)) ^ 2) M.μ)
    {h : (Fin N → ℝ) → ℝ} (hh : Measurable h)
    (hh_int : Integrable (fun ω ↦ (h (M.X ω) - M.g (M.X ω)) ^ 2) M.μ) :
    M.popRisk h - sInf (M.popRisk '' ℋ) = M.cleanRisk h - sInf (M.cleanRisk '' ℋ) := by
  let c : ℝ := ∫ ω, (M.ε ω) ^ 2 ∂M.μ
  have hshift : M.popRisk '' ℋ = (fun t ↦ t + c) '' (M.cleanRisk '' ℋ) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨h', hh', rfl⟩
      exact ⟨M.cleanRisk h', ⟨h', hh', rfl⟩,
        (M.popRisk_eq_cleanRisk_add (hmeas h' hh') (hint h' hh')).symm⟩
    · rintro ⟨t, ⟨h', hh', rfl⟩, rfl⟩
      exact ⟨h', hh', M.popRisk_eq_cleanRisk_add (hmeas h' hh') (hint h' hh')⟩
  have hbddR : BddBelow (M.cleanRisk '' ℋ) :=
    ⟨0, by rintro _ ⟨h', _, rfl⟩; exact M.cleanRisk_nonneg h'⟩
  have hinf : sInf (M.popRisk '' ℋ) = sInf (M.cleanRisk '' ℋ) + c := by
    rw [hshift]
    refine le_antisymm ?_ ?_
    · have h1 : sInf ((fun t ↦ t + c) '' (M.cleanRisk '' ℋ)) - c ≤ sInf (M.cleanRisk '' ℋ) := by
        refine le_csInf (hne.image _) ?_
        rintro t ht
        have hbddL : BddBelow ((fun u ↦ u + c) '' (M.cleanRisk '' ℋ)) :=
          ⟨c, by rintro _ ⟨u, ⟨h', _, rfl⟩, rfl⟩; linarith [M.cleanRisk_nonneg h']⟩
        have hle := csInf_le hbddL ⟨t, ht, rfl⟩
        linarith
      linarith
    · refine le_csInf ((hne.image _).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [csInf_le hbddR ht]
  rw [M.popRisk_eq_cleanRisk_add hh hh_int, hinf]
  ring

/-- **Lemma `lem:unif_to_risk` (Uniform pointwise error implies risk bound)**:
If a measurable predictor $h$ satisfies $|h(x) - g(x)| \le E$ for all $x \in \mathcal{B}(x_0, r)$,
then $R(h) = \mathbb{E}[(h(X) - g(X))^2] \le E^2$. -/
theorem cleanRisk_le_sq_of_uniform_bound (M : LocalRegressionModel Ω x₀ r)
    {h : (Fin N → ℝ) → ℝ} (hh : Measurable h) {E : ℝ} (hE : 0 ≤ E)
    (hunif : ∀ x ∈ patch x₀ r, |h x - M.g x| ≤ E) :
    M.cleanRisk h ≤ E ^ 2 := by
  have := M.isProb
  have hae : ∀ᵐ ω ∂M.μ, (h (M.X ω) - M.g (M.X ω)) ^ 2 ≤ E ^ 2 := by
    filter_upwards [M.X_mem_patch_ae] with ω hX
    have habs := hunif (M.X ω) hX
    nlinarith [sq_abs (h (M.X ω) - M.g (M.X ω)), abs_nonneg (h (M.X ω) - M.g (M.X ω))]
  have hsq_meas : Measurable (fun ω ↦ (h (M.X ω) - M.g (M.X ω)) ^ 2) :=
    ((hh.comp M.measurable_X).sub (M.measurable_g.comp M.measurable_X)).pow_const 2
  have hint : Integrable (fun ω ↦ (h (M.X ω) - M.g (M.X ω)) ^ 2) M.μ :=
    Integrable.of_bound hsq_meas.aestronglyMeasurable (E ^ 2)
      (by
        filter_upwards [hae] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hω)
  calc M.cleanRisk h
      ≤ ∫ _ω, E ^ 2 ∂M.μ := integral_mono_ae hint (integrable_const (E ^ 2)) hae
    _ = E ^ 2 := by simp

end LocalRegressionModel

/-- Empirical squared risk $\hat{L}_n(h) = \frac{1}{n} \sum_{i=1}^n (h(X_i) - Y_i)^2$ on a
labeled sample `S : Fin n → (Fin N → ℝ) × ℝ` (Definition `def:risk`). -/
noncomputable def empRisk {N n : ℕ} (S : Fin n → (Fin N → ℝ) × ℝ)
    (h : (Fin N → ℝ) → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (h (S i).1 - (S i).2) ^ 2

lemma empRisk_eq {N n : ℕ} (S : Fin n → (Fin N → ℝ) × ℝ) (h : (Fin N → ℝ) → ℝ) :
    empRisk S h = (n : ℝ)⁻¹ * ∑ i : Fin n, (h (S i).1 - (S i).2) ^ 2 := by
  unfold empRisk; rfl

/-! ### Bounded Loss Class (`bounded_loss_class`) and Separability -/

/-- Uniform squared-loss upper bound $M(\Lambda) := (\Lambda K^N + Y_{\max})^2$
(Definition `bounded_loss_class`). -/
noncomputable def sqLossBound (N : ℕ) (Λ yMax : ℝ) : ℝ :=
  (Λ * featureNormConst ^ N + yMax) ^ 2

/-- Local $r$-dependent squared-loss upper bound $M(r) := (\Lambda^\star(r) K^N + Y_{\max})^2$
(Definition `bounded_loss_class`). -/
noncomputable def localSqLossBound {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ)
    (p : ℕ) (yMax : ℝ) : ℝ :=
  sqLossBound N (lambdaStar g x₀ r p) yMax

lemma sqLossBound_nonneg (N : ℕ) (Λ yMax : ℝ) : 0 ≤ sqLossBound N Λ yMax :=
  sq_nonneg _

/-- Uniform squared-loss bound on the patch support (Definition `bounded_loss_class`):
for $h \in \mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)$, $x \in \mathcal{B}(x_0, r)$, and
$|y| \le Y_{\max}$, $0 \le (h(x) - y)^2 \le M(\Lambda)$. -/
theorem sqLoss_le_sqLossBound {N p χ : ℕ} {x₀ x : Fin N → ℝ} {r Λ yMax y : ℝ}
    (hr : 0 < r) (hΛ : 0 ≤ Λ) (hyMax : 0 ≤ yMax) (hx : x ∈ patch x₀ r) (hy : |y| ≤ yMax)
    {h : (Fin N → ℝ) → ℝ} (hh : h ∈ ttHypClass x₀ r p Λ χ) :
    0 ≤ (h x - y) ^ 2 ∧ (h x - y) ^ 2 ≤ sqLossBound N Λ yMax := by
  refine ⟨sq_nonneg _, ?_⟩
  obtain ⟨A, hA, rfl⟩ := mem_ttHypClass.mp hh
  have hpred := abs_ttPredictor_le_of_mem hr hx hA
  have hsum : |ttPredictor x₀ r A x - y| ≤ Λ * featureNormConst ^ N + yMax := by
    calc |ttPredictor x₀ r A x - y|
        ≤ |ttPredictor x₀ r A x| + |y| := abs_sub _ _
      _ ≤ Λ * featureNormConst ^ N + yMax := add_le_add hpred hy
  have hnn : 0 ≤ Λ * featureNormConst ^ N + yMax :=
    add_nonneg (mul_nonneg hΛ (pow_nonneg featureNormConst_pos.le N)) hyMax
  unfold sqLossBound
  nlinarith [sq_abs (ttPredictor x₀ r A x - y), abs_nonneg (ttPredictor x₀ r A x - y)]

private lemma measurable_of_mem_ttHypClass {N p χ : ℕ} {x₀ : Fin N → ℝ} {r Λ : ℝ}
    {h : (Fin N → ℝ) → ℝ} (hh : h ∈ ttHypClass x₀ r p Λ χ) : Measurable h := by
  obtain ⟨A, _, rfl⟩ := mem_ttHypClass.mp hh
  exact (continuous_ttPredictor x₀ r A).measurable

private lemma integrable_clean_of_mem_ttHypClass {N p χ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Fin N → ℝ} {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 ≤ Λ)
    (M : LocalRegressionModel Ω x₀ r) {h : (Fin N → ℝ) → ℝ}
    (hh : h ∈ ttHypClass x₀ r p Λ χ) :
    Integrable (fun ω ↦ (h (M.X ω) - M.g (M.X ω)) ^ 2) M.μ := by
  have := M.isProb
  obtain ⟨A, hA, rfl⟩ := mem_ttHypClass.mp hh
  let B : ℝ := Λ * featureNormConst ^ N + M.gMax
  have hB_nn : 0 ≤ B :=
    add_nonneg (mul_nonneg hΛ (pow_nonneg featureNormConst_pos.le N)) M.gMax_nonneg
  refine Integrable.of_bound
    ((((continuous_ttPredictor x₀ r A).measurable.comp M.measurable_X).sub
      (M.measurable_g.comp M.measurable_X)).pow_const 2).aestronglyMeasurable
    (B ^ 2) ?_
  filter_upwards [M.X_mem_patch_ae] with ω hX
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : |ttPredictor x₀ r A (M.X ω) - M.g (M.X ω)| ≤ B := by
    calc |ttPredictor x₀ r A (M.X ω) - M.g (M.X ω)|
        ≤ |ttPredictor x₀ r A (M.X ω)| + |M.g (M.X ω)| := abs_sub _ _
      _ ≤ Λ * featureNormConst ^ N + M.gMax :=
          add_le_add (abs_ttPredictor_le_of_mem hr hX hA) (M.abs_g_le (M.X ω) hX)
  nlinarith [sq_abs (ttPredictor x₀ r A (M.X ω) - M.g (M.X ω)),
    abs_nonneg (ttPredictor x₀ r A (M.X ω) - M.g (M.X ω))]

/-- Support subtype `{(x, y) : x ∈ B(x₀, r) ∧ |y| ≤ yMax}` for bounded squared losses. -/
private abbrev PatchSample {N : ℕ} (x₀ : Fin N → ℝ) (r yMax : ℝ) : Type :=
  {p : (Fin N → ℝ) × ℝ // p.1 ∈ patch x₀ r ∧ |p.2| ≤ yMax}

private lemma measurableSet_patchSample {N : ℕ} (x₀ : Fin N → ℝ) (r yMax : ℝ) :
    MeasurableSet {p : (Fin N → ℝ) × ℝ | p.1 ∈ patch x₀ r ∧ |p.2| ≤ yMax} := by
  have h1 : IsClosed {p : (Fin N → ℝ) × ℝ | p.1 ∈ patch x₀ r} :=
    (isClosed_patch x₀ r).preimage continuous_fst
  have h2 : IsClosed {p : (Fin N → ℝ) × ℝ | |p.2| ≤ yMax} :=
    isClosed_le (continuous_abs.comp continuous_snd) continuous_const
  exact (h1.inter h2).measurableSet

/-- Restriction of a real function class along any map `f : α → β` cannot increase `epseudoDim`. -/
private lemma epseudoDim_precomp_le {α β : Type*} (f : α → β) (𝒢 : Set (β → ℝ)) :
    epseudoDim ((fun ℓ : β → ℝ ↦ ℓ ∘ f) '' 𝒢) ≤ epseudoDim 𝒢 := by
  classical
  rw [epseudoDim_eq_evcDim, epseudoDim_eq_evcDim,
    Cslib.MachineLearning.PACLearning.evcDim_le_iff]
  intro W hW
  let φ : α × ℝ → β × ℝ := fun q ↦ (f q.1, q.2)
  have hinj : Set.InjOn φ (W : Set (α × ℝ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    obtain ⟨c, hc_mem, hce⟩ := hW {q₁} (Set.singleton_subset_iff.mpr hq₁)
    obtain ⟨_, ⟨ℓ, _, rfl⟩, hc⟩ := mem_thresholdConceptClass.mp hc_mem
    have h1 : c q₁ = true := (hce.symm ▸ Set.mem_singleton q₁).1
    have hlt1 : q₁.2 < ℓ (f q₁.1) := (hc q₁).mp h1
    obtain ⟨hf_eq, ht_eq⟩ := Prod.mk.inj heq
    have h2 : c q₂ = true :=
      (hc q₂).mpr (by dsimp only [Function.comp_apply]; rw [← ht_eq, ← hf_eq]; exact hlt1)
    have hmem : q₂ ∈ ({q₁} : Set (α × ℝ)) := hce ▸ ⟨h2, hq₂⟩
    exact hne (Set.mem_singleton_iff.mp hmem).symm
  let W' : Finset (β × ℝ) := W.image φ
  have hcard : W'.card = W.card := Finset.card_image_of_injOn hinj
  have hshat : Cslib.MachineLearning.PACLearning.SetShatters (thresholdConceptClass 𝒢) ↑W' := by
    intro U hUW'
    let V : Set (α × ℝ) := (W : Set _) ∩ φ ⁻¹' U
    obtain ⟨c, hc_mem, hce⟩ := hW V Set.inter_subset_left
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hc⟩ := mem_thresholdConceptClass.mp hc_mem
    refine ⟨fun p ↦ decide (p.2 < ℓ p.1),
      mem_thresholdConceptClass.mpr ⟨ℓ, hℓ, fun _ ↦ by simp⟩, ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Finset.mem_coe]
    constructor
    · rintro ⟨hp_lt, hpW'⟩
      obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp hpW'
      have hcq : c q = true := (hc q).mpr hp_lt
      have hqV : q ∈ V := by rw [← hce]; exact ⟨hcq, Finset.mem_coe.mpr hqW⟩
      exact hqV.2
    · intro hpU
      have hpW' : p ∈ W' := Finset.mem_coe.mp (hUW' hpU)
      obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp hpW'
      have hqI : q ∈ c ⁻¹' {true} ∩ (W : Set _) := by
        rw [hce]; exact ⟨Finset.mem_coe.mpr hqW, hpU⟩
      exact ⟨(hc q).mp hqI.1, Finset.mem_image_of_mem φ hqW⟩
  rw [← hcard]
  exact hshat.card_le_evcDim

/-- Countable pointwise density of the TT squared-loss class on `PatchSample`. -/
private lemma countablyPointwiseDense_sqLoss_ttHypClass {N p χ : ℕ} (hN : 0 < N)
    (x₀ : Fin N → ℝ) (r : ℝ) {Λ yMax : ℝ} (hΛ : 0 ≤ Λ) :
    CountablyPointwiseDense
      ((fun ℓ : (Fin N → ℝ) × ℝ → ℝ ↦ ℓ ∘ (Subtype.val : PatchSample x₀ r yMax → _)) ''
        sqLossClass (ttHypClass x₀ r p Λ χ)) := by
  rw [countablyPointwiseDense_iff]
  let 𝒜 := ttTensorClass N p Λ χ
  have h𝒜_ne : 𝒜.Nonempty := ⟨0, zero_mem_ttTensorClass hN hΛ⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (↥𝒜)
  let emb : ↥𝒜 → PatchSample x₀ r yMax → ℝ :=
    fun A q ↦ (ttPredictor x₀ r A.1 q.1.1 - q.1.2) ^ 2
  have hemb_mem : ∀ A : ↥𝒜, emb A ∈
      ((fun ℓ : (Fin N → ℝ) × ℝ → ℝ ↦ ℓ ∘ (Subtype.val : PatchSample x₀ r yMax → _)) ''
        sqLossClass (ttHypClass x₀ r p Λ χ)) := fun A ↦
    ⟨fun q ↦ (ttPredictor x₀ r A.1 q.1 - q.2) ^ 2,
      mem_sqLossClass.mpr ⟨ttPredictor x₀ r A.1, mem_ttHypClass.mpr ⟨A.1, A.2, rfl⟩, rfl⟩, rfl⟩
  have hD_ne : D.Nonempty := by
    obtain ⟨A₀, hA₀⟩ := h𝒜_ne
    have hcl : (⟨A₀, hA₀⟩ : ↥𝒜) ∈ closure D := hD_dense ⟨A₀, hA₀⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, closure_empty] at hcl
    exact hcl
  refine ⟨emb '' D, ?_, hD_cnt.image emb, hD_ne.image emb, ?_⟩
  · rintro _ ⟨A, _, rfl⟩; exact hemb_mem A
  · rintro _ ⟨ℓ, hℓ_mem, rfl⟩
    obtain ⟨h, hh_mem, rfl⟩ := mem_sqLossClass.mp hℓ_mem
    obtain ⟨A, hA, rfl⟩ := mem_ttHypClass.mp hh_mem
    obtain ⟨u, huD, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨A, hA⟩)
    refine ⟨fun k ↦ emb (u k), fun k ↦ Set.mem_image_of_mem emb (huD k), fun q ↦ ?_⟩
    have hcont_q : Continuous (fun B : ↥𝒜 ↦ emb B q) := by
      have hcont_lin : Continuous (fun B : BoxTensor N p ↦
          (ttPredictor x₀ r B q.1.1 - q.1.2) ^ 2) := by
        have hlin : (fun B : BoxTensor N p ↦ ttPredictor x₀ r B q.1.1) =
            fun B ↦ ∑ α : BoxIndex N p, B α * featureMap p (normalizedCoord x₀ r q.1.1) α :=
          funext fun B ↦ (ttPredictor_eq_frobInner x₀ r B q.1.1).trans (frobInner_eq_sum B _)
        have h1 : Continuous (fun B : BoxTensor N p ↦ ttPredictor x₀ r B q.1.1) := by
          rw [hlin]; fun_prop
        fun_prop
      exact hcont_lin.comp continuous_subtype_val
    exact (hcont_q.continuousAt.tendsto.comp hu_lim)

/-! ### Uniform Convergence Transfer, Theorem `thm:pdim_erm`, `thm:end_to_end_pdim`,
  `cor:sample_pdim` -/

/-- Uniform deviation bound over `M.jointLaw` for the TT squared-loss class. -/
theorem uniform_deviation_ttHypClass {N p χ d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Fin N → ℝ} {r Λ δ : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hΛ : 0 ≤ Λ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : LocalRegressionModel Ω x₀ r)
    (hPdim : epseudoDim (sqLossClass (ttHypClass x₀ r p Λ χ)) ≤ d) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
      {S : Fin n → (Fin N → ℝ) × ℝ |
        ∀ h ∈ ttHypClass x₀ r p Λ χ,
          |M.popRisk h - empRisk S h| ≤
            sqLossBound N Λ M.yMax *
              Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
            sqLossBound N Λ M.yMax * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have := M.isProb
  have := M.isProbabilityMeasure_jointLaw
  let Zs := PatchSample x₀ r M.yMax
  let P_s : Measure Zs := M.jointLaw.comap Subtype.val
  have hS_meas : MeasurableSet {p : (Fin N → ℝ) × ℝ | p.1 ∈ patch x₀ r ∧ |p.2| ≤ M.yMax} :=
    measurableSet_patchSample x₀ r M.yMax
  have hS_ae : ∀ᵐ p ∂M.jointLaw, p.1 ∈ patch x₀ r ∧ |p.2| ≤ M.yMax := by
    rw [LocalRegressionModel.jointLaw, ae_map_iff M.measurable_jointRV.aemeasurable hS_meas]
    filter_upwards [M.X_mem_patch_ae, M.abs_Y_le_ae] with ω hX hY
    exact ⟨hX, hY⟩
  have hS_univ : M.jointLaw {p : (Fin N → ℝ) × ℝ | p.1 ∈ patch x₀ r ∧ |p.2| ≤ M.yMax} = 1 := by
    have hcompl0 : M.jointLaw {p : (Fin N → ℝ) × ℝ | p.1 ∈ patch x₀ r ∧ |p.2| ≤ M.yMax}ᶜ = 0 :=
      ae_iff.mp hS_ae
    have := measure_add_measure_compl hS_meas (μ := M.jointLaw)
    rw [hcompl0, add_zero, measure_univ] at this
    exact this
  have hPs_prob : IsProbabilityMeasure P_s := by
    refine ⟨?_⟩
    have himg_meas : ∀ s : Set Zs, MeasurableSet s → MeasurableSet ((Subtype.val : Zs → _) '' s) :=
      fun s hs ↦ (MeasurableEmbedding.subtype_coe hS_meas).measurableSet_image.mpr hs
    calc P_s Set.univ
        = M.jointLaw ((Subtype.val : Zs → _) '' Set.univ) :=
          Measure.comap_apply (Subtype.val : Zs → _) Subtype.val_injective himg_meas M.jointLaw
            MeasurableSet.univ
      _ = M.jointLaw {p : (Fin N → ℝ) × ℝ | p.1 ∈ patch x₀ r ∧ |p.2| ≤ M.yMax} := by
          congr 1; ext p; simp
      _ = 1 := hS_univ
  have hmp_val : MeasurePreserving (Subtype.val : Zs → (Fin N → ℝ) × ℝ) P_s M.jointLaw := by
    refine ⟨measurable_subtype_coe, ?_⟩
    ext t ht
    have himg_meas : ∀ s : Set Zs, MeasurableSet s → MeasurableSet ((Subtype.val : Zs → _) '' s) :=
      fun s hs ↦ (MeasurableEmbedding.subtype_coe hS_meas).measurableSet_image.mpr hs
    rw [Measure.map_apply measurable_subtype_coe ht]
    calc P_s ((Subtype.val : Zs → _) ⁻¹' t)
        = M.jointLaw ((Subtype.val : Zs → _) '' ((Subtype.val : Zs → _) ⁻¹' t)) :=
          Measure.comap_apply (Subtype.val : Zs → _) Subtype.val_injective himg_meas M.jointLaw
            (ht.preimage measurable_subtype_coe)
      _ = M.jointLaw (t ∩ {p : (Fin N → ℝ) × ℝ | p.1 ∈ patch x₀ r ∧ |p.2| ≤ M.yMax}) := by
          congr 1; ext p; simp
      _ = M.jointLaw t := by
          have hdiff0 : M.jointLaw
              (t \ {p : (Fin N → ℝ) × ℝ | p.1 ∈ patch x₀ r ∧ |p.2| ≤ M.yMax}) = 0 :=
            measure_mono_null (fun _ hp ↦ hp.2) (ae_iff.mp hS_ae)
          have hsum := measure_inter_add_sdiff t hS_meas (μ := M.jointLaw)
          rw [hdiff0, add_zero] at hsum
          exact hsum
  let 𝒢_s : Set (Zs → ℝ) :=
    (fun ℓ : (Fin N → ℝ) × ℝ → ℝ ↦ ℓ ∘ (Subtype.val : Zs → _)) ''
      sqLossClass (ttHypClass x₀ r p Λ χ)
  have huc := uniform_deviation_of_pdim P_s (sqLossBound_nonneg N Λ M.yMax) hd hdn hδ0 hδ1
    (𝒢 := 𝒢_s)
    (by
      rintro _ ⟨ℓ, hℓ_mem, rfl⟩
      obtain ⟨h, hh, rfl⟩ := mem_sqLossClass.mp hℓ_mem
      exact (((measurable_of_mem_ttHypClass hh).comp measurable_fst).sub
        measurable_snd).pow_const 2 |>.comp measurable_subtype_coe)
    (by
      rintro _ ⟨ℓ, hℓ_mem, rfl⟩ q
      obtain ⟨h, hh, rfl⟩ := mem_sqLossClass.mp hℓ_mem
      exact sqLoss_le_sqLossBound hr hΛ M.yMax_nonneg q.2.1 q.2.2 hh)
    (countablyPointwiseDense_sqLoss_ttHypClass hN x₀ r hΛ)
    ((epseudoDim_precomp_le Subtype.val _).trans hPdim)
  let lift : (Fin n → Zs) → (Fin n → (Fin N → ℝ) × ℝ) := fun s i ↦ (s i).1
  have hmp_pi : MeasurePreserving lift (Measure.pi fun _ : Fin n ↦ P_s)
      (Measure.pi fun _ : Fin n ↦ M.jointLaw) :=
    measurePreserving_pi _ _ fun _ ↦ hmp_val
  let Δ : ℝ :=
    sqLossBound N Λ M.yMax *
      Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
    sqLossBound N Λ M.yMax * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))
  have hpre_sub :
      {s : Fin n → Zs | ∀ ℓ ∈ 𝒢_s, |(∫ z, ℓ z ∂P_s) - ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (s i))| ≤ Δ} ⊆
        lift ⁻¹' {S : Fin n → (Fin N → ℝ) × ℝ |
          ∀ h ∈ ttHypClass x₀ r p Λ χ, |M.popRisk h - empRisk S h| ≤ Δ} := by
    intro s hs h hh
    have hmem : (fun q : Zs ↦ (h q.1.1 - q.1.2) ^ 2) ∈ 𝒢_s :=
      ⟨fun q ↦ (h q.1 - q.2) ^ 2, mem_sqLossClass.mpr ⟨h, hh, rfl⟩, rfl⟩
    have h1 := hs _ hmem
    have hint_eq : (∫ z : Zs, (h z.1.1 - z.1.2) ^ 2 ∂P_s) = M.popRisk h := by
      rw [M.popRisk_eq_integral_jointLaw (measurable_of_mem_ttHypClass hh), ← hmp_val.map_eq]
      exact (integral_map hmp_val.measurable.aemeasurable
        ((((measurable_of_mem_ttHypClass hh).comp measurable_fst).sub
          measurable_snd).pow_const 2).aestronglyMeasurable).symm
    rw [hint_eq] at h1
    exact h1
  have hpush :
      (Measure.pi fun _ : Fin n ↦ P_s).real
        (lift ⁻¹' {S : Fin n → (Fin N → ℝ) × ℝ |
          ∀ h ∈ ttHypClass x₀ r p Λ χ, |M.popRisk h - empRisk S h| ≤ Δ}) ≤
      (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
        {S : Fin n → (Fin N → ℝ) × ℝ |
          ∀ h ∈ ttHypClass x₀ r p Λ χ, |M.popRisk h - empRisk S h| ≤ Δ} := by
    rw [Measure.real, Measure.real]
    have hle : (Measure.pi fun _ : Fin n ↦ P_s)
        (lift ⁻¹' {S | ∀ h ∈ ttHypClass x₀ r p Λ χ, |M.popRisk h - empRisk S h| ≤ Δ}) ≤
      (Measure.pi fun _ : Fin n ↦ M.jointLaw)
        {S | ∀ h ∈ ttHypClass x₀ r p Λ χ, |M.popRisk h - empRisk S h| ≤ Δ} := by
      rw [← hmp_pi.map_eq]
      exact Measure.le_map_apply hmp_pi.measurable.aemeasurable _
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  exact huc.trans ((measureReal_mono hpre_sub).trans hpush)

/-- **Theorem `thm:pdim_erm` (ERM excess-risk bound, population risk $L$)**:
For any ERM $\hat{h}$ over $\mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)$ and $1 \le d \le n$ with
$\mathrm{Pdim}(\mathcal{G}) \le d$, with probability at least $1 - \delta$ over $n$ i.i.d. samples,
$$
L(\hat{h}) \le \inf_{h \in \mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)} L(h)
+ 2 M \sqrt{\frac{2 d \ln(e n / d)}{n}} + 2 M \sqrt{\frac{\ln(1/\delta)}{2 n}},
$$
where $M = (\Lambda K^N + Y_{\max})^2$. -/
theorem erm_excess_risk_bound_popRisk {N p χ d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Fin N → ℝ} {r Λ δ : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hΛ : 0 ≤ Λ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : LocalRegressionModel Ω x₀ r)
    (hPdim : epseudoDim (sqLossClass (ttHypClass x₀ r p Λ χ)) ≤ d)
    (hHat : (Fin n → (Fin N → ℝ) × ℝ) → (Fin N → ℝ) → ℝ)
    (hHat_mem : ∀ S, hHat S ∈ ttHypClass x₀ r p Λ χ)
    (hHat_erm : ∀ S, ∀ h ∈ ttHypClass x₀ r p Λ χ, empRisk S (hHat S) ≤ empRisk S h) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
      {S : Fin n → (Fin N → ℝ) × ℝ |
        M.popRisk (hHat S) ≤ sInf (M.popRisk '' ttHypClass x₀ r p Λ χ) +
          2 * sqLossBound N Λ M.yMax *
            Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
          2 * sqLossBound N Λ M.yMax * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have := M.isProbabilityMeasure_jointLaw
  have huc := uniform_deviation_ttHypClass hN hr hΛ hd hdn hδ0 hδ1 M hPdim
  refine huc.trans (measureReal_mono fun S hS ↦ ?_)
  let Δ : ℝ :=
    sqLossBound N Λ M.yMax *
      Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
    sqLossBound N Λ M.yMax * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))
  have hne : (ttHypClass x₀ r p Λ χ).Nonempty :=
    ⟨ttPredictor x₀ r 0, mem_ttHypClass.mpr ⟨0, zero_mem_ttTensorClass hN hΛ, rfl⟩⟩
  have hbound : ∀ h ∈ ttHypClass x₀ r p Λ χ, M.popRisk (hHat S) - 2 * Δ ≤ M.popRisk h := by
    intro h hh
    have h1 := (abs_le.mp (hS (hHat S) (hHat_mem S))).2
    have h2 := (abs_le.mp (hS h hh)).1
    have h3 := hHat_erm S h hh
    linarith
  have hinf : M.popRisk (hHat S) - 2 * Δ ≤ sInf (M.popRisk '' ttHypClass x₀ r p Λ χ) := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    exact hbound h hh
  change M.popRisk (hHat S) ≤ _
  dsimp only [Δ] at hinf
  linarith

/-- **Theorem `thm:pdim_erm` (ERM excess-risk bound, clean risk $R$)**:
Same bound as `erm_excess_risk_bound_popRisk` with $L$ replaced by $R$ via Lemma `lem:cleanrisk`. -/
theorem erm_excess_risk_bound_cleanRisk {N p χ d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Fin N → ℝ} {r Λ δ : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hΛ : 0 ≤ Λ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : LocalRegressionModel Ω x₀ r)
    (hPdim : epseudoDim (sqLossClass (ttHypClass x₀ r p Λ χ)) ≤ d)
    (hHat : (Fin n → (Fin N → ℝ) × ℝ) → (Fin N → ℝ) → ℝ)
    (hHat_mem : ∀ S, hHat S ∈ ttHypClass x₀ r p Λ χ)
    (hHat_erm : ∀ S, ∀ h ∈ ttHypClass x₀ r p Λ χ, empRisk S (hHat S) ≤ empRisk S h) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
      {S : Fin n → (Fin N → ℝ) × ℝ |
        M.cleanRisk (hHat S) ≤ sInf (M.cleanRisk '' ttHypClass x₀ r p Λ χ) +
          2 * sqLossBound N Λ M.yMax *
            Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
          2 * sqLossBound N Λ M.yMax * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have := M.isProbabilityMeasure_jointLaw
  have hne : (ttHypClass x₀ r p Λ χ).Nonempty :=
    ⟨ttPredictor x₀ r 0, mem_ttHypClass.mpr ⟨0, zero_mem_ttTensorClass hN hΛ, rfl⟩⟩
  have hL := erm_excess_risk_bound_popRisk hN hr hΛ hd hdn hδ0 hδ1 M hPdim hHat hHat_mem hHat_erm
  refine hL.trans (measureReal_mono fun S hS ↦ ?_)
  have htr := M.excess_popRisk_eq_excess_cleanRisk hne
    (fun _ hh ↦ measurable_of_mem_ttHypClass hh)
    (fun _ hh ↦ integrable_clean_of_mem_ttHypClass hr hΛ M hh)
    (measurable_of_mem_ttHypClass (hHat_mem S))
    (integrable_clean_of_mem_ttHypClass hr hΛ M (hHat_mem S))
  change M.cleanRisk (hHat S) ≤ _
  change M.popRisk (hHat S) ≤ _ at hS
  linarith

/-- Deterministic error certificate $E_{\mathrm{det}} := \frac{C_{p+1}^{(x)} r^{p+1} N^{p+1}}
{(p+1)!} + K^N \varepsilon_{\mathrm{TT}}(\Lambda, \chi)$ (Theorem `thm:end_to_end_pdim`). -/
noncomputable def detErrorBound {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ)
    (p : ℕ) (Λ : ℝ) (χ : ℕ) : ℝ :=
  derivBound g x₀ r p * r ^ (p + 1) * (N : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ) +
    featureNormConst ^ N * epsTT g x₀ r p Λ χ

/-- **Theorem `thm:end_to_end_pdim` (Consolidated PAC bound for local TT surrogates)**:
Under Definitions `ass:smooth` and `ass:regression`, for fixed $(\Lambda, \chi)$ with $N \ge 1$,
$r > 0$, $\Lambda \ge 0$, $\chi \ge 1$, and $1 \le d \le n$ with
$\mathrm{Pdim}(\mathcal{G}) \le d$, an ERM $\hat{h}$ over $\mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)$
satisfies with probability at least $1 - \delta$:
$$
R(\hat{h}) \le E_{\mathrm{det}}^2 +
2 M \sqrt{\frac{2 d \ln(e n / d)}{n}} + 2 M \sqrt{\frac{\ln(1/\delta)}{2 n}},
$$
and the squared-loss pseudo-dimension satisfies
$\mathrm{Pdim}(\mathcal{G}) \le 4(2\,\mathrm{Pdim}(\mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)) + 1)
\log_2(6) \le 4(4 N (p+1) \chi^2 \ln(12 N) + 1) \log_2(6)$. -/
theorem consolidated_pac_bound_ltts {N p χ d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Fin N → ℝ} {r Λ δ : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hΛ : 0 ≤ Λ) (hχ : 1 ≤ χ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : LocalRegressionModel Ω x₀ r)
    (hg : ContDiffOn ℝ (p + 1) M.g (patch x₀ r))
    (hPdim : epseudoDim (sqLossClass (ttHypClass x₀ r p Λ χ)) ≤ d)
    (hHat : (Fin n → (Fin N → ℝ) × ℝ) → (Fin N → ℝ) → ℝ)
    (hHat_mem : ∀ S, hHat S ∈ ttHypClass x₀ r p Λ χ)
    (hHat_erm : ∀ S, ∀ h ∈ ttHypClass x₀ r p Λ χ, empRisk S (hHat S) ≤ empRisk S h) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
      {S : Fin n → (Fin N → ℝ) × ℝ |
        M.cleanRisk (hHat S) ≤ (detErrorBound M.g x₀ r p Λ χ) ^ 2 +
          2 * sqLossBound N Λ M.yMax *
            Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
          2 * sqLossBound N Λ M.yMax * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))} ∧
    (pseudoDim (sqLossClass (ttHypClass x₀ r p Λ χ)) : ℝ) ≤
      4 * (2 * (pseudoDim (ttHypClass x₀ r p Λ χ) : ℝ) + 1) * Real.logb 2 6 ∧
    (pseudoDim (sqLossClass (ttHypClass x₀ r p Λ χ)) : ℝ) ≤
      4 * (2 * (2 * (N : ℝ) * ((p + 1 : ℕ) : ℝ) * (χ : ℝ) ^ 2 * Real.log (12 * (N : ℝ))) + 1) *
        Real.logb 2 6 := by
  have := M.isProbabilityMeasure_jointLaw
  obtain ⟨_, hp1, hp2⟩ := pdim_sqLoss_ttHypClass_le x₀ r p Λ hχ
  refine ⟨?_, hp1, hp2⟩
  -- Bound `inf_{h ∈ H} R(h) ≤ E_det^2` via best TT approximation + Theorem `thm:deterministic`
  obtain ⟨A_best, hA_mem, hA_eq⟩ := exists_best_tt_approx (p := p) (χ := χ) hN (g := M.g)
    (x₀ := x₀) (r := r) hΛ
  have hEdet_nn : 0 ≤ detErrorBound M.g x₀ r p Λ χ := by
    unfold detErrorBound
    have h1 := derivBound_nonneg M.g x₀ r p
    have h2 := epsTT_nonneg (p := p) (χ := χ) M.g x₀ r Λ
    have hK := featureNormConst_pos.le
    positivity
  have hunif : ∀ x ∈ patch x₀ r, |ttPredictor x₀ r A_best x - M.g x| ≤
    detErrorBound M.g x₀ r p Λ χ := by
    intro x hx
    rw [abs_sub_comm]
    have hd_err := deterministic_taylor_tt_error_bound hr hg hx A_best
    rw [hA_eq, mul_comm (epsTT M.g x₀ r p Λ χ) _] at hd_err
    exact hd_err
  have hR_best : M.cleanRisk (ttPredictor x₀ r A_best) ≤ (detErrorBound M.g x₀ r p Λ χ) ^ 2 :=
    M.cleanRisk_le_sq_of_uniform_bound (continuous_ttPredictor x₀ r A_best).measurable
      hEdet_nn hunif
  have hinf_le : sInf (M.cleanRisk '' ttHypClass x₀ r p Λ χ) ≤
    (detErrorBound M.g x₀ r p Λ χ) ^ 2 := by
    have hbdd : BddBelow (M.cleanRisk '' ttHypClass x₀ r p Λ χ) :=
      ⟨0, by rintro _ ⟨h', _, rfl⟩; exact M.cleanRisk_nonneg h'⟩
    exact (csInf_le hbdd ⟨ttPredictor x₀ r A_best,
      mem_ttHypClass.mpr ⟨A_best, hA_mem, rfl⟩, rfl⟩).trans hR_best
  have hR := erm_excess_risk_bound_cleanRisk hN hr hΛ hd hdn hδ0 hδ1 M hPdim hHat hHat_mem hHat_erm
  refine hR.trans (measureReal_mono fun S hS ↦ ?_)
  change M.cleanRisk (hHat S) ≤ _ at hS ⊢
  linarith

/-- Pure algebraic sufficient condition turning the statistical terms of `thm:pdim_erm` into a
target excess-risk tolerance $\eta > 0$ with universal constant $10$. -/
private lemma stat_terms_le_eta {M_loss η δ : ℝ} {d n : ℕ}
    (hM : 0 ≤ M_loss) (hη : 0 < η) (hd : 1 ≤ d) (hdn : d ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hn : 10 * (M_loss ^ 2 / η ^ 2) *
      ((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) + Real.log (2 / δ)) ≤ (n : ℝ)) :
    2 * M_loss * Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
      2 * M_loss * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ))) ≤ η := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : ℝ := (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ))
  let B : ℝ := Real.log (1 / δ)
  have hA_nn : 0 ≤ A := by
    have hge1 : (1 : ℝ) ≤ Real.exp 1 * (n : ℝ) / (d : ℝ) := by
      rw [one_le_div hd_pos]
      have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
      have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    exact mul_nonneg hd_pos.le (Real.log_nonneg hge1)
  have hB_nn : 0 ≤ B := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hB_le : B ≤ Real.log (2 / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
  let t1 : ℝ := Real.sqrt (2 * A / (n : ℝ))
  let t2 : ℝ := Real.sqrt (B / (2 * (n : ℝ)))
  have ht1_sq : t1 ^ 2 = 2 * A / (n : ℝ) := Real.sq_sqrt (by positivity)
  have ht2_sq : t2 ^ 2 = B / (2 * (n : ℝ)) := Real.sq_sqrt (by positivity)
  -- Cauchy–Schwarz: `(2 t1 + 2 t2)^2 ≤ 5 * (2 t1^2 + 8 t2^2)` — wait: `(√4 · (t1) + √1 · (2 t2))^2
  -- ≤ 5 (t1^2 + 4 t2^2)`
  -- Better: `2 t1 + 2 t2 = 2√2 √(A/n) + √2 √(B/n)`, so `(2 t1 + 2 t2)^2 ≤ (8 + 2) (A + B) / n = 10
  -- (A + B) / n`!
  have hcs : (2 * t1 + 2 * t2) ^ 2 ≤ 10 * (A + B) / (n : ℝ) := by
    have hdiff : 0 ≤ (t1 - 4 * t2) ^ 2 := sq_nonneg _
    have hexp : 10 * (A + B) / (n : ℝ) = 5 * t1 ^ 2 + 20 * t2 ^ 2 := by
      rw [ht1_sq, ht2_sq]; field_simp [hn_pos.ne']; ring
    rw [hexp]
    nlinarith
  have hsq_le : (2 * M_loss * t1 + 2 * M_loss * t2) ^ 2 ≤ η ^ 2 := by
    calc (2 * M_loss * t1 + 2 * M_loss * t2) ^ 2
        = M_loss ^ 2 * (2 * t1 + 2 * t2) ^ 2 := by ring
      _ ≤ M_loss ^ 2 * (10 * (A + B) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg M_loss)
      _ ≤ M_loss ^ 2 * (10 * (A + Real.log (2 / δ)) / (n : ℝ)) := by
          gcongr
      _ = (10 * (M_loss ^ 2 / η ^ 2) * (A + Real.log (2 / δ))) * (η ^ 2 / (n : ℝ)) := by
          field_simp [hη.ne', hn_pos.ne']
      _ ≤ (n : ℝ) * (η ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = η ^ 2 := by field_simp [hn_pos.ne']
  have hlhs_nn : 0 ≤ 2 * M_loss * t1 + 2 * M_loss * t2 := by positivity
  have hle := (sq_le_sq₀ hlhs_nn hη.le).mp hsq_le
  simpa only [t1, t2, A, B, mul_assoc] using hle

/-- **Corollary `cor:sample_pdim` (Sample size for excess-risk tolerance $\eta$)**:
Fix $\eta > 0$ and $\delta \in (0, 1)$. If
$$
n \ge 10 \frac{(\Lambda K^N + Y_{\max})^4}{\eta^2}
\left(d \ln\!\left(\frac{e n}{d}\right) + \ln\!\left(\frac{2}{\delta}\right)\right),
$$
then with probability at least $1 - \delta$ the ERM satisfies
$R(\hat{h}) \le \inf_{h \in \mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)} R(h) + \eta$. -/
theorem sample_complexity_excess_risk {N p χ d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Fin N → ℝ} {r Λ η δ : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hΛ : 0 ≤ Λ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : LocalRegressionModel Ω x₀ r)
    (hPdim : epseudoDim (sqLossClass (ttHypClass x₀ r p Λ χ)) ≤ d)
    (hHat : (Fin n → (Fin N → ℝ) × ℝ) → (Fin N → ℝ) → ℝ)
    (hHat_mem : ∀ S, hHat S ∈ ttHypClass x₀ r p Λ χ)
    (hHat_erm : ∀ S, ∀ h ∈ ttHypClass x₀ r p Λ χ, empRisk S (hHat S) ≤ empRisk S h)
    (hn : 10 * ((Λ * featureNormConst ^ N + M.yMax) ^ 4 / η ^ 2) *
      ((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) + Real.log (2 / δ)) ≤ (n : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
      {S : Fin n → (Fin N → ℝ) × ℝ |
        M.cleanRisk (hHat S) ≤ sInf (M.cleanRisk '' ttHypClass x₀ r p Λ χ) + η} := by
  have := M.isProbabilityMeasure_jointLaw
  have hR := erm_excess_risk_bound_cleanRisk hN hr hΛ hd hdn hδ0 hδ1 M hPdim hHat hHat_mem hHat_erm
  have hn' : 10 * ((sqLossBound N Λ M.yMax) ^ 2 / η ^ 2) *
      ((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) + Real.log (2 / δ)) ≤ (n : ℝ) := by
    have h4 : (sqLossBound N Λ M.yMax) ^ 2 = (Λ * featureNormConst ^ N + M.yMax) ^ 4 := by
      unfold sqLossBound; ring
    rwa [h4]
  have hstat := stat_terms_le_eta (sqLossBound_nonneg N Λ M.yMax) hη hd hdn hδ0 hδ1 hn'
  refine hR.trans (measureReal_mono fun S hS ↦ ?_)
  change M.cleanRisk (hHat S) ≤ _ at hS ⊢
  linarith

/-! ### Main Statistical Guarantee: Theorem `thm:local_ltts` -/

/-- Local $r$-dependent deterministic error certificate $E_{\mathrm{det}}(r)$
(Theorem `thm:local_ltts`). -/
noncomputable def localDetErrorBound {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ)
    (p χ : ℕ) : ℝ :=
  detErrorBound g x₀ r p (lambdaStar g x₀ r p) χ

/-- **Theorem `thm:local_ltts`, part (i) (LTTS risk bound with explicit $r$ dependence)**:
Specializing to the canonical local hypothesis class $\mathcal{H}_{\mathrm{TT}}(\Lambda^\star(r),
\chi)$
with $M(r) = (\Lambda^\star(r) K^N + Y_{\max})^2$ and
$\varepsilon_{\mathrm{TT}}(r, \chi) = \varepsilon_{\mathrm{TT}}(\Lambda^\star(r), \chi)$,
with probability at least $1 - \delta$ over $n$ i.i.d. samples,
$$
R(\hat{h}) \le E_{\mathrm{det}}(r)^2 +
2 M(r) \sqrt{\frac{2 d \ln(e n / d)}{n}} + 2 M(r) \sqrt{\frac{\ln(1/\delta)}{2 n}}.
$$ -/
theorem local_ltts_risk_bound {N p χ d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Fin N → ℝ} {r δ : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hχ : 1 ≤ χ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : LocalRegressionModel Ω x₀ r)
    (hg : ContDiffOn ℝ (p + 1) M.g (patch x₀ r))
    (hPdim : epseudoDim (sqLossClass (localTTHypClass M.g x₀ r p χ)) ≤ d)
    (hHat : (Fin n → (Fin N → ℝ) × ℝ) → (Fin N → ℝ) → ℝ)
    (hHat_mem : ∀ S, hHat S ∈ localTTHypClass M.g x₀ r p χ)
    (hHat_erm : ∀ S, ∀ h ∈ localTTHypClass M.g x₀ r p χ, empRisk S (hHat S) ≤ empRisk S h) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
      {S : Fin n → (Fin N → ℝ) × ℝ |
        M.cleanRisk (hHat S) ≤ (localDetErrorBound M.g x₀ r p χ) ^ 2 +
          2 * localSqLossBound M.g x₀ r p M.yMax *
            Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
          2 * localSqLossBound M.g x₀ r p M.yMax * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))} ∧
    (pseudoDim (sqLossClass (localTTHypClass M.g x₀ r p χ)) : ℝ) ≤
      4 * (2 * (2 * (N : ℝ) * ((p + 1 : ℕ) : ℝ) * (χ : ℝ) ^ 2 * Real.log (12 * (N : ℝ))) + 1) *
        Real.logb 2 6 := by
  rw [localTTHypClass_eq] at hPdim hHat_mem hHat_erm ⊢
  obtain ⟨hpac, _, hpd⟩ := consolidated_pac_bound_ltts hN hr (lambdaStar_nonneg M.g x₀ r p) hχ
    hd hdn hδ0 hδ1 M hg hPdim hHat hHat_mem hHat_erm
  exact ⟨hpac, hpd⟩

/-- **Theorem `thm:local_ltts`, part (ii) (LTTS sample complexity with explicit $r$ dependence)**:
For any excess-risk tolerance $\eta > 0$ and confidence parameter $\delta \in (0, 1)$, if
$$
n \ge 10 \frac{M(r)^2}{\eta^2}
\left(d \ln\!\left(\frac{e n}{d}\right) + \ln\!\left(\frac{2}{\delta}\right)\right),
$$
then with probability at least $1 - \delta$, $R(\hat{h}) \le E_{\mathrm{det}}(r)^2 + \eta$. -/
theorem local_ltts_sample_complexity {N p χ d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Fin N → ℝ} {r η δ : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hχ : 1 ≤ χ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : LocalRegressionModel Ω x₀ r)
    (hg : ContDiffOn ℝ (p + 1) M.g (patch x₀ r))
    (hPdim : epseudoDim (sqLossClass (localTTHypClass M.g x₀ r p χ)) ≤ d)
    (hHat : (Fin n → (Fin N → ℝ) × ℝ) → (Fin N → ℝ) → ℝ)
    (hHat_mem : ∀ S, hHat S ∈ localTTHypClass M.g x₀ r p χ)
    (hHat_erm : ∀ S, ∀ h ∈ localTTHypClass M.g x₀ r p χ, empRisk S (hHat S) ≤ empRisk S h)
    (hn : 10 * ((localSqLossBound M.g x₀ r p M.yMax) ^ 2 / η ^ 2) *
      ((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) + Real.log (2 / δ)) ≤ (n : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
      {S : Fin n → (Fin N → ℝ) × ℝ |
        M.cleanRisk (hHat S) ≤ (localDetErrorBound M.g x₀ r p χ) ^ 2 + η} := by
  have := M.isProbabilityMeasure_jointLaw
  obtain ⟨hpac, _⟩ :=
    local_ltts_risk_bound hN hr hχ hd hdn hδ0 hδ1 M hg hPdim hHat hHat_mem hHat_erm
  have hstat := stat_terms_le_eta (sqLossBound_nonneg N (lambdaStar M.g x₀ r p) M.yMax)
    hη hd hdn hδ0 hδ1 hn
  refine hpac.trans (measureReal_mono fun S hS ↦ ?_)
  change M.cleanRisk (hHat S) ≤ _ at hS ⊢
  unfold localSqLossBound at hS
  linarith

end Papers.arxiv_2604_25631
