module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35574.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Marginal Wasserstein Distances and Quadratic Optimal Transport Plans

This module defines the real-valued marginal $r$-Wasserstein distance $W_r(\rho, \mu)$ ($r \in
[1, \infty]$), establishes Kantorovich--Rubinstein Lipschitz comparison and optimal coupling
Markov tail bounds, and formalizes quadratic optimal transport plans $\Gamma(\rho, \mu)$ together
with the Brenier--McCann optimal plan $\gamma_{\rho \to \mu}$ and optimal transport map
$T_{\rho \to \mu}$ under $A(M, \theta)$, proved in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.marginalW`: real $r$-Wasserstein distance on $\mathbb{R}^d$, with
  metric axioms, exponent monotonicity, attainment couplings, Markov tail bounds, and
  Kantorovich--Rubinstein Lipschitz estimates.
- `Papers.arxiv_2609_35574.IsQuadraticOptimalPlan`: membership $\gamma \in \Gamma(\rho, \mu)$
  for quadratic cost $\frac{1}{2}\|x - y\|^2$, equivalent to minimizing $\int \|x - y\|^2\,d\gamma$
  and attaining $W_2^2(\rho, \mu)$.
- `Papers.arxiv_2609_35574.optimalPlan`, `Papers.arxiv_2609_35574.optimalMap`: Brenier--McCann
  unique quadratic optimal plan and inducing measurable transport map under $A(M, \theta)$.

## Source correspondence

- `body.tex` (`arXiv:2609.35574`):
  - `\label{intro: quadratic OT problem}`, `\label{ass: alfors}`: `marginalW`,
    `IsQuadraticOptimalPlan`, `optimalPlan`, `optimalMap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_35574

/-! ### 1. Marginal $r$-Wasserstein Distance ($r \in [1, \infty]$) -/

/-- Real $r$-Wasserstein distance $W_r(\rho, \mu)$ ($r \in [1, \infty]$) on $\mathbb{R}^d$. -/
def marginalW {d : ℕ} (r : ℝ≥0∞) (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.wassersteinEDist r ρ μ).toReal

/-- Definitional unfolding of `marginalW`. -/
theorem marginalW_def {d : ℕ} (r : ℝ≥0∞) (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) :
    marginalW r ρ μ = (TauCeti.wassersteinEDist r ρ μ).toReal := by rfl

/-- Nonnegativity of `marginalW`. -/
theorem marginalW_nonneg {d : ℕ} (r : ℝ≥0∞) (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ marginalW r ρ μ := by
  exact ENNReal.toReal_nonneg

/-- Vanishing of `marginalW` on the diagonal. -/
@[simp]
theorem marginalW_self {d : ℕ} (r : ℝ≥0∞) (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    marginalW r ρ ρ = 0 := by
  simp [marginalW]

/-- Symmetry of `marginalW`. -/
theorem marginalW_comm {d : ℕ} (r : ℝ≥0∞) (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) :
    marginalW r ρ μ = marginalW r μ ρ := by
  rw [marginalW, marginalW, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Finiteness of the extended $r$-Wasserstein distance for all $r \in [0, \infty]$ between
probability measures supported on bounded sets. -/
theorem wassersteinEDist_ne_top_of_isSupportedProbOn {d : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y)
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ) (r : ℝ≥0∞) :
    TauCeti.wassersteinEDist r ρ μ ≠ ⊤ := by
  have _ := hρ.isProbabilityMeasure
  have _ := hμ.isProbabilityMeasure
  have hprod := hρ.prod_of_isCoupling (TauCeti.isCoupling_prod ρ μ) hμ
  have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2)
      r (ρ.prod μ) := by
    refine MemLp.of_eNorm_bound measurable_edist.aestronglyMeasurable
      (C := ENNReal.ofReal (setRadius X + setRadius Y)) ENNReal.ofReal_ne_top ?_
    filter_upwards [hprod.ae_mem] with z ⟨hzX, hzY⟩
    rw [eNorm_eq_self, edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le z.1 z.2).trans
      (add_le_add (norm_le_setRadius hX hzX) (norm_le_setRadius hY hzY)))
  exact ne_top_of_le_ne_top hmem.eLpNorm_ne_top
    (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod ρ μ) r)

/-- Exact recovery `ENNReal.ofReal (marginalW r ρ μ) = TauCeti.wassersteinEDist r ρ μ` whenever
the extended distance is finite. -/
theorem ofReal_marginalW {d : ℕ} {r : ℝ≥0∞} {ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : TauCeti.wassersteinEDist r ρ μ ≠ ⊤) :
    ENNReal.ofReal (marginalW r ρ μ) = TauCeti.wassersteinEDist r ρ μ := by
  exact ENNReal.ofReal_toReal hfin

/-- Separation `marginalW r ρ μ = 0 ↔ ρ = μ` for $r \ne 0$ when `wassersteinEDist r ρ μ ≠ ⊤`. -/
theorem marginalW_eq_zero_iff {d : ℕ} {r : ℝ≥0∞} (hr : r ≠ 0)
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hfin : TauCeti.wassersteinEDist r ρ μ ≠ ⊤) :
    marginalW r ρ μ = 0 ↔ ρ = μ := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ marginalW_self r ρ⟩
  have he : TauCeti.wassersteinEDist r ρ μ = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin
  exact TauCeti.eq_of_wassersteinEDist_eq_zero hr ρ μ he

/-- Triangle inequality for `marginalW` ($r \ge 1$). -/
theorem marginalW_triangle {d : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {ρ ν μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (h₁ : TauCeti.wassersteinEDist r ρ ν ≠ ⊤) (h₂ : TauCeti.wassersteinEDist r ν μ ≠ ⊤) :
    marginalW r ρ μ ≤ marginalW r ρ ν + marginalW r ν μ := by
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist hr ρ ν μ
  rw [marginalW, marginalW, marginalW, ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) htri

/-- Monotonicity of `marginalW` in the exponent $r_1 \le r_2$. -/
theorem marginalW_mono_exponent {d : ℕ} {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂)
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    (hfin : TauCeti.wassersteinEDist r₂ ρ μ ≠ ⊤) :
    marginalW r₁ ρ μ ≤ marginalW r₂ ρ μ :=
  ENNReal.toReal_mono hfin (TauCeti.wassersteinEDist_mono_exponent hr ρ μ)

/-- Upper bound `marginalW r ρ μ ≤ Metric.diam X` when both measures belong to `P(X)` on bounded
`X`. -/
theorem marginalW_le_diam {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) {ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn X μ) (r : ℝ≥0∞) :
    marginalW r ρ μ ≤ Metric.diam X := by
  have _ := hρ.isProbabilityMeasure
  have _ := hμ.isProbabilityMeasure
  have hprod := hρ.prod_of_isCoupling (TauCeti.isCoupling_prod ρ μ) hμ
  have hle : TauCeti.wassersteinEDist r ρ μ ≤ ENNReal.ofReal (Metric.diam X) := by
    refine (TauCeti.wassersteinEDist_mono_exponent le_top ρ μ).trans ?_
    refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod ρ μ) ⊤).trans ?_
    rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hprod.ae_mem] with z ⟨hz₁, hz₂⟩
    rw [eNorm_eq_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem hX hz₁ hz₂)
  rw [marginalW, ← ENNReal.toReal_ofReal Metric.diam_nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Attainment of `marginalW r ρ μ` for $1 \le r < \infty$ together with the real integral identity
and Markov tail bound. -/
theorem exists_optimal_coupling_marginalW {d : ℕ} {r : ℝ≥0∞} (hr₁ : 1 ≤ r) (hr_top : r ≠ ⊤)
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hfin : TauCeti.wassersteinEDist r ρ μ ≠ ⊤) :
    ∃ α : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      TauCeti.IsCoupling α ρ μ ∧
      Integrable (fun z ↦ ‖z.1 - z.2‖ ^ r.toReal) α ∧
      ∫ z, ‖z.1 - z.2‖ ^ r.toReal ∂α = marginalW r ρ μ ^ r.toReal ∧
      ∀ {η : ℝ}, 0 < η →
        (α {z | η < ‖z.1 - z.2‖}).toReal ≤ marginalW r ρ μ ^ r.toReal / η ^ r.toReal := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr₁).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr_top
  obtain ⟨α, hα, hval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist hr₀ hr_top ρ μ
    ⟨ρ.prod μ, TauCeti.isCoupling_prod ρ μ⟩
  have _ := hα.isProbabilityMeasure
  have hlint : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ r.toReal) ∂α =
      ENNReal.ofReal (marginalW r ρ μ ^ r.toReal) := by
    calc ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ r.toReal) ∂α
      _ = ∫⁻ z, edist z.1 z.2 ^ r.toReal ∂α := by
          refine lintegral_congr fun z ↦ ?_
          rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
      _ = eLpNorm (fun z ↦ edist z.1 z.2) r α ^ r.toReal :=
          (TauCeti.eLpNorm_rpow_eq_lintegral hr₀ hr_top measurable_edist.aemeasurable).symm
      _ = TauCeti.wassersteinEDist r ρ μ ^ r.toReal := by rw [hval]
      _ = ENNReal.ofReal (marginalW r ρ μ ^ r.toReal) := by
          rw [← ofReal_marginalW hfin,
            ENNReal.ofReal_rpow_of_nonneg (marginalW_nonneg r ρ μ) hr_pos.le]
  have hf_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ r.toReal) :=
    ((measurable_fst.sub measurable_snd).norm).pow_const r.toReal
  have hint : Integrable (fun z ↦ ‖z.1 - z.2‖ ^ r.toReal) α := by
    rw [Integrable]
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    convert hlint.trans_lt ENNReal.ofReal_lt_top using 1
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  have hint_eq : ∫ z, ‖z.1 - z.2‖ ^ r.toReal ∂α = marginalW r ρ μ ^ r.toReal := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
    rw [hlint] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (marginalW_nonneg r ρ μ) _)).mp h1
  refine ⟨α, hα, hint, hint_eq, fun {η} hη ↦ ?_⟩
  have hηr : 0 < η ^ r.toReal := Real.rpow_pos_of_pos hη r.toReal
  rw [le_div_iff₀ hηr, mul_comm]
  have hsub : {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | η < ‖z.1 - z.2‖} ⊆
      {z | η ^ r.toReal ≤ ‖z.1 - z.2‖ ^ r.toReal} := fun z hz ↦
    Real.rpow_le_rpow hη.le (le_of_lt hz) hr_pos.le
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := α) hf_meas.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal (η ^ r.toReal))
  rw [hlint] at hmarkov
  have hset_eq : {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ENNReal.ofReal (η ^ r.toReal) ≤ ENNReal.ofReal (‖x.1 - x.2‖ ^ r.toReal)} =
      {z | η ^ r.toReal ≤ ‖z.1 - z.2‖ ^ r.toReal} := by
    ext z
    simp [ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [hset_eq] at hmarkov
  have hle_enn : ENNReal.ofReal (η ^ r.toReal) * α {z | η < ‖z.1 - z.2‖} ≤
      ENNReal.ofReal (marginalW r ρ μ ^ r.toReal) := by
    refine le_trans ?_ hmarkov
    exact mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (η ^ r.toReal))
  rw [← ENNReal.toReal_ofReal hηr.le,
    ← ENNReal.toReal_mul,
    ← ENNReal.toReal_ofReal (Real.rpow_nonneg (marginalW_nonneg r ρ μ) _)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn

/-- Attainment of `marginalW ⊤ ρ μ` by an almost-everywhere displacement-bounded coupling. -/
theorem exists_optimal_coupling_marginalW_top {d : ℕ}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hfin : TauCeti.wassersteinEDist ⊤ ρ μ ≠ ⊤) :
    ∃ α : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      TauCeti.IsCoupling α ρ μ ∧
      (∀ᵐ z ∂α, ‖z.1 - z.2‖ ≤ marginalW ⊤ ρ μ) ∧
      α {z | marginalW ⊤ ρ μ < ‖z.1 - z.2‖} = 0 := by
  obtain ⟨α, hα, hae⟩ := (TauCeti.wassersteinEDist_top_le_iff ρ μ
    ⟨ρ.prod μ, TauCeti.isCoupling_prod ρ μ⟩).mp (le_refl _)
  have hae_norm : ∀ᵐ z ∂α, ‖z.1 - z.2‖ ≤ marginalW ⊤ ρ μ := by
    filter_upwards [hae] with z hz
    rw [← ofReal_marginalW hfin, edist_dist, dist_eq_norm,
      ENNReal.ofReal_le_ofReal_iff (marginalW_nonneg ⊤ ρ μ)] at hz
    exact hz
  have hnull : α {z | marginalW ⊤ ρ μ < ‖z.1 - z.2‖} = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [hae_norm] with z hz
    exact not_lt.mpr hz
  exact ⟨α, hα, hae_norm, hnull⟩

/-- Global Kantorovich--Rubinstein Lipschitz inequality: for any $L$-Lipschitz function
$f : \mathbb{R}^d \to \mathbb{R}$ and probability measures $\rho, \mu$ with finite first moments,
$\left|\int f\,d\rho - \int f\,d\mu\right| \le L \, W_1(\rho, \mu)$. -/
theorem abs_integral_sub_integral_le_mul_marginalW_one {d : ℕ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith L f)
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hρ : TauCeti.HasFiniteMoment 1 ρ) (hμ : TauCeti.HasFiniteMoment 1 μ) :
    |∫ x, f x ∂ρ - ∫ x, f x ∂μ| ≤ (L : ℝ) * marginalW 1 ρ μ := by
  have hfin : TauCeti.wassersteinEDist 1 ρ μ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hρ).mp hμ
  rcases eq_zero_or_pos L with rfl | hL_pos
  · have hconst : ∀ x, f x = f 0 := fun x ↦ by
      have hd := hf.dist_le_mul x 0
      simpa using hd
    simp [hconst]
  · let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (L : ℝ)⁻¹ * f x
    have hg : LipschitzWith 1 g := by
      have hLpos : (0 : ℝ) < L := NNReal.coe_pos.mpr hL_pos
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [g, NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hLpos)]
      rw [inv_mul_le_iff₀ hLpos]
      exact hf.dist_le_mul x y
    have hρg : Integrable g ρ := hρ.integrable_of_lipschitzWith hg
    have hμg : Integrable g μ := hμ.integrable_of_lipschitzWith hg
    have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg hρg hμg
    have h2 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg.neg hρg.neg hμg.neg
    rw [← ofReal_marginalW hfin, ENNReal.ofReal_le_ofReal_iff (marginalW_nonneg 1 ρ μ)] at h1 h2
    have h2' : -(∫ x, g x ∂ρ - ∫ x, g x ∂μ) ≤ marginalW 1 ρ μ := by
      have hneg1 : ∫ x, (-g) x ∂ρ = -∫ x, g x ∂ρ := integral_neg g
      have hneg2 : ∫ x, (-g) x ∂μ = -∫ x, g x ∂μ := integral_neg g
      rw [hneg1, hneg2] at h2
      linarith
    have habs : |∫ x, g x ∂ρ - ∫ x, g x ∂μ| ≤ marginalW 1 ρ μ :=
      abs_le.mpr ⟨by linarith, h1⟩
    have hscale : ∫ x, f x ∂ρ - ∫ x, f x ∂μ = (L : ℝ) * (∫ x, g x ∂ρ - ∫ x, g x ∂μ) := by
      have hLne : (L : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL_pos).ne'
      have h1 : ∫ x, g x ∂ρ = (L : ℝ)⁻¹ * ∫ x, f x ∂ρ := integral_const_mul (L : ℝ)⁻¹ f
      have h2 : ∫ x, g x ∂μ = (L : ℝ)⁻¹ * ∫ x, f x ∂μ := integral_const_mul (L : ℝ)⁻¹ f
      rw [h1, h2, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
    rw [hscale, abs_mul, abs_of_pos (NNReal.coe_pos.mpr hL_pos)]
    exact mul_le_mul_of_nonneg_left habs L.coe_nonneg

/-- Subset Kantorovich--Rubinstein Lipschitz inequality via McShane extension: if $f$ is
$L$-Lipschitz on a bounded set $X$ supporting both $\rho$ and $\mu$, then
$\left|\int f\,d\rho - \int f\,d\mu\right| \le L \, W_1(\rho, \mu)$. -/
theorem abs_integral_sub_integral_le_mul_marginalW_one_of_lipschitzOnWith {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Bornology.IsBounded X) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzOnWith L f X)
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn X μ) :
    |∫ x, f x ∂ρ - ∫ x, f x ∂μ| ≤ (L : ℝ) * marginalW 1 ρ μ := by
  have _ := hρ.isProbabilityMeasure
  have _ := hμ.isProbabilityMeasure
  obtain ⟨G, hG_lip, hGX⟩ := hf.extend_real
  have hρ_eq : ∫ x, f x ∂ρ = ∫ x, G x ∂ρ :=
    integral_congr_ae (hρ.ae_mem.mono fun x hx ↦ hGX hx)
  have hμ_eq : ∫ x, f x ∂μ = ∫ x, G x ∂μ :=
    integral_congr_ae (hμ.ae_mem.mono fun x hx ↦ hGX hx)
  rw [hρ_eq, hμ_eq]
  exact abs_integral_sub_integral_le_mul_marginalW_one hG_lip
    (hρ.hasFiniteMoment hX 1) (hμ.hasFiniteMoment hX 1)

/-! ### 2. Quadratic Optimal Plans and Brenier--McCann Optimal Maps -/

/-- Predicate $\gamma \in \Gamma(\rho, \mu)$ asserting that $\gamma$ is an optimal transport plan
for the quadratic cost between $\rho$ and $\mu$. -/
def IsQuadraticOptimalPlan {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) γ ρ μ

/-- Definitional unfolding of `IsQuadraticOptimalPlan`. -/
theorem isQuadraticOptimalPlan_def {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsQuadraticOptimalPlan γ ρ μ =
      TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) γ ρ μ := by rfl

/-- Logical characterization of `IsQuadraticOptimalPlan`. -/
@[grind =]
theorem isQuadraticOptimalPlan_iff {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsQuadraticOptimalPlan γ ρ μ ↔
      TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) γ ρ μ := by rfl

/-- Underlying marginal-coupling projection of `IsQuadraticOptimalPlan`. -/
theorem IsQuadraticOptimalPlan.isCoupling {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsQuadraticOptimalPlan γ ρ μ) :
    TauCeti.IsCoupling γ ρ μ := by
  exact h.toIsCoupling

/-- Existence of a quadratic optimal transport plan $\gamma \in \Gamma(\rho, \mu)$ between any two
probability measures on $\mathbb{R}^d$. -/
theorem exists_isQuadraticOptimalPlan {d : ℕ}
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] :
    ∃ γ, IsQuadraticOptimalPlan γ ρ μ := by
  exact TauCeti.exists_isOptimalCoupling ρ μ
    TauCeti.continuous_ofReal_norm_sub_sq_div_two.lowerSemicontinuous

/-- Finiteness of optimal quadratic transport cost when both marginals have finite second moment. -/
theorem transportCost_quadratic_ne_top {d : ℕ}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hμ : TauCeti.HasFiniteMoment 2 μ) :
    TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) ρ μ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_
    (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod ρ μ) _)
  rw [(TauCeti.isCoupling_prod ρ μ).lintegral_norm_sub_sq_div_two hρ.memLp_id hμ.memLp_id]
  exact ENNReal.ofReal_ne_top

/-- Equivalence between `IsQuadraticOptimalPlan γ ρ μ`, minimizing $\int \|x - y\|^2\,d\gamma$,
and attaining $W_2^2(\rho, \mu)$ for probability measures with finite second moments. -/
theorem isQuadraticOptimalPlan_iff_integral_eq_marginalW_sq {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hμ : TauCeti.HasFiniteMoment 2 μ) :
    IsQuadraticOptimalPlan γ ρ μ ↔
      TauCeti.IsCoupling γ ρ μ ∧ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ = marginalW 2 ρ μ ^ 2 := by
  have hW_fin : TauCeti.wassersteinEDist 2 ρ μ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hρ).mp hμ
  have hW_sq : TauCeti.wassersteinEDist 2 ρ μ ^ (2 : ℝ) =
      ENNReal.ofReal (marginalW 2 ρ μ ^ 2) := by
    rw [← ofReal_marginalW hW_fin, ENNReal.ofReal_pow (marginalW_nonneg 2 ρ μ),
      ENNReal.rpow_two (ENNReal.ofReal (marginalW 2 ρ μ))]
  have hcost : TauCeti.wassersteinEDist 2 ρ μ ^ (2 : ℝ) =
      2 * TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) ρ μ := by
    have h2 := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top ρ μ
    rw [ENNReal.toReal_ofNat,
      funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
      TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top] at h2
    exact h2
  constructor
  · intro hopt
    have hγ := hopt.isCoupling
    have _ := hγ.isProbabilityMeasure
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖z.1 - z.2‖ ^ 2) γ :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
        (hγ.fst_eq.symm ▸ hρ) (hγ.snd_eq.symm ▸ hμ)
    refine ⟨hγ, ?_⟩
    have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ = ENNReal.ofReal (marginalW 2 ρ μ ^ 2) := by
      rw [funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
        lintegral_const_mul _ TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable,
        hopt.lintegral_eq, ← hcost, hW_sq]
    have hlint2 := TauCeti.lintegral_edist_sq_eq_ofReal_integral hint
    have hrpow : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        edist z.1 z.2 ^ (2 : ℝ)) = (fun z ↦ edist z.1 z.2 ^ 2) :=
      funext fun z ↦ ENNReal.rpow_two _
    rw [hrpow, hlint2] at hlint
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (sq_nonneg _)).mp hlint
  · rintro ⟨hγ, hint_eq⟩
    have _ := hγ.isProbabilityMeasure
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖z.1 - z.2‖ ^ 2) γ :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
        (hγ.fst_eq.symm ▸ hρ) (hγ.snd_eq.symm ▸ hμ)
    refine ⟨hγ, ?_⟩
    have hlint : 2 * ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂γ =
        2 * TauCeti.transportCost (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) ρ μ := by
      rw [← lintegral_const_mul _ TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable,
        ← funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two, ← hcost, hW_sq,
        ← hint_eq, ← TauCeti.lintegral_edist_sq_eq_ofReal_integral hint]
      exact lintegral_congr fun _ ↦ ENNReal.rpow_two _
    exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp hlint

/-- Characterization of `IsQuadraticOptimalPlan` via minimizing $\int \|x - y\|^2\,d\gamma$ over all
couplings. -/
theorem isQuadraticOptimalPlan_iff_forall_integral_le {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hμ : TauCeti.HasFiniteMoment 2 μ) :
    IsQuadraticOptimalPlan γ ρ μ ↔
      TauCeti.IsCoupling γ ρ μ ∧
        ∀ σ, TauCeti.IsCoupling σ ρ μ → ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ := by
  obtain ⟨γ₀, hγ₀⟩ := exists_isQuadraticOptimalPlan ρ μ
  have hγ₀_eq := ((isQuadraticOptimalPlan_iff_integral_eq_marginalW_sq hρ hμ).mp hγ₀).2
  rw [isQuadraticOptimalPlan_iff_integral_eq_marginalW_sq hρ hμ]
  have hge : ∀ σ, TauCeti.IsCoupling σ ρ μ → marginalW 2 ρ μ ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ := by
    intro σ hσ
    have _ := hσ.isProbabilityMeasure
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖z.1 - z.2‖ ^ 2) σ :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
        (hσ.fst_eq.symm ▸ hρ) (hσ.snd_eq.symm ▸ hμ)
    have hW_fin : TauCeti.wassersteinEDist 2 ρ μ ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hρ).mp hμ
    have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top hσ
    rw [ENNReal.toReal_ofNat, funext (fun z ↦ ENNReal.rpow_two _),
      TauCeti.lintegral_edist_sq_eq_ofReal_integral hint, ← ofReal_marginalW hW_fin,
      ENNReal.ofReal_rpow_of_nonneg (marginalW_nonneg 2 ρ μ) zero_le_two, Real.rpow_two,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)] at hle
    exact hle
  refine ⟨fun ⟨hγ, heq⟩ ↦ ⟨hγ, fun σ hσ ↦ heq ▸ hge σ hσ⟩, fun ⟨hγ, hmin⟩ ↦ ⟨hγ, ?_⟩⟩
  exact le_antisymm (hγ₀_eq ▸ hmin γ₀ hγ₀.isCoupling) (hge γ hγ)

/-- Chosen quadratic optimal plan $\gamma_{\rho \to \mu} \in \Gamma(\rho, \mu)$. When $\rho$
satisfies $A(M, \theta)$ in dimension $d \ge 1$ and $\mu$ has finite second moment, this is the
unique optimal plan between $\rho$ and $\mu$. -/
def optimalPlan {d : ℕ} (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : ∃ γ, IsQuadraticOptimalPlan γ ρ μ then h.choose else 0

/-- Chosen Brenier--McCann optimal transport map $T_{\rho \to \mu} : \mathbb{R}^d \to \mathbb{R}^d$
inducing `optimalPlan ρ μ` when $\rho$ vanishes on Lipschitz graphs. -/
def optimalMap {d : ℕ} (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable T ∧ ProbabilityTheory.HasLaw T μ ρ ∧
      IsQuadraticOptimalPlan (TauCeti.graphPlan T ρ) ρ μ
    then h.choose else 0

/-- `optimalPlan ρ μ` is an optimal quadratic plan whenever $\rho$ and $\mu$ are probability
measures. -/
theorem isQuadraticOptimalPlan_optimalPlan {d : ℕ}
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] :
    IsQuadraticOptimalPlan (optimalPlan ρ μ) ρ μ := by
  classical
  have hex := exists_isQuadraticOptimalPlan ρ μ
  rw [optimalPlan, dite_eq_left hex]
  exact hex.choose_spec

/-- Uniqueness of `optimalPlan ρ μ` when $\rho$ satisfies $A(M, \theta)$ ($d \ge 1$) and $\mu$ is a
probability measure with finite second moment. -/
theorem isQuadraticOptimalPlan_iff_eq_optimalPlan {d : ℕ} {M θ : ℝ}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} (hρ : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d)
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsQuadraticOptimalPlan γ ρ μ ↔ γ = optimalPlan ρ μ := by
  have _ := hρ.isProbabilityMeasure
  have hopt := isQuadraticOptimalPlan_optimalPlan ρ μ
  have hfin := transportCost_quadratic_ne_top hρ.hasFiniteMoment hμ
  exact ⟨fun hγ ↦ hγ.unique_of_vanishesOnLipschitzGraphs (hρ.vanishesOnLipschitzGraphs hd)
      hopt hfin,
    fun heq ↦ heq ▸ hopt⟩

/-- Brenier--McCann specification of `optimalMap ρ μ` and `optimalPlan ρ μ` under $A(M, \theta)$. -/
theorem optimalMap_spec {d : ℕ} {M θ : ℝ}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} (hρ : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d)
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    Measurable (optimalMap ρ μ) ∧
      ProbabilityTheory.HasLaw (optimalMap ρ μ) μ ρ ∧
      optimalPlan ρ μ = TauCeti.graphPlan (optimalMap ρ μ) ρ ∧
      IsQuadraticOptimalPlan (TauCeti.graphPlan (optimalMap ρ μ) ρ) ρ μ := by
  classical
  have _ := hρ.isProbabilityMeasure
  have hfin := transportCost_quadratic_ne_top hρ.hasFiniteMoment hμ
  obtain ⟨_, T, -, -, -, -, hT_meas, -, hT_opt, huniq, -⟩ :=
    MeasureTheory.exists_isKantorovichOptimalTransportMap_of_vanishesOnLipschitzGraphs
      (hρ.vanishesOnLipschitzGraphs hd) hfin
  have hplan : IsQuadraticOptimalPlan (TauCeti.graphPlan T ρ) ρ μ :=
    (huniq (TauCeti.graphPlan T ρ)).mpr rfl
  have hex : ∃ S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable S ∧ ProbabilityTheory.HasLaw S μ ρ ∧
      IsQuadraticOptimalPlan (TauCeti.graphPlan S ρ) ρ μ :=
    ⟨T, hT_meas, hT_opt.toHasLaw, hplan⟩
  have hdef : optimalMap ρ μ = hex.choose := by rw [optimalMap, dite_eq_left hex]
  obtain ⟨hS_meas, hS_law, hS_opt⟩ := hex.choose_spec
  rw [hdef]
  refine ⟨hS_meas, hS_law, ?_, hS_opt⟩
  exact ((isQuadraticOptimalPlan_iff_eq_optimalPlan hρ hd hμ).mp hS_opt).symm

/-- Measurability of `optimalMap ρ μ` under $A(M, \theta)$. -/
theorem measurable_optimalMap {d : ℕ} {M θ : ℝ}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} (hρ : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d)
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    Measurable (optimalMap ρ μ) :=
  (optimalMap_spec hρ hd hμ).1

/-- Pushforward law `HasLaw (optimalMap ρ μ) μ ρ` under $A(M, \theta)$. -/
theorem hasLaw_optimalMap {d : ℕ} {M θ : ℝ}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} (hρ : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d)
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ProbabilityTheory.HasLaw (optimalMap ρ μ) μ ρ :=
  (optimalMap_spec hρ hd hμ).2.1

/-- Graph-plan representation `optimalPlan ρ μ = TauCeti.graphPlan (optimalMap ρ μ) ρ` under
$A(M, \theta)$. -/
theorem optimalPlan_eq_graphPlan_optimalMap {d : ℕ} {M θ : ℝ}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} (hρ : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d)
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    optimalPlan ρ μ = TauCeti.graphPlan (optimalMap ρ μ) ρ :=
  (optimalMap_spec hρ hd hμ).2.2.1

end Papers.arxiv_2609_35574
