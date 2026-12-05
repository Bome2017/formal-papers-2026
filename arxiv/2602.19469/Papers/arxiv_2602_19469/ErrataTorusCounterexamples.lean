module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19469.KilledGreenFunction
public import Papers.arxiv_2602_19469.TorusGaussianField
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Counterexamples for Literal Torus Green-Density and Pointwise Field Claims

Formalizes standard-Lean-axiom refutations of the impossible pointwise density, summable
spectral expansion, and $L^2(\mathbb{T}^d \times \Omega)$ field claims in Section 3
(`\label{PropB}`, lines 521–554) and Subsection 4.3 (`\label{GFTorus}`, lines 1362–1401)
of Robert Griffiths and Shuhei Mano, *A Class of Gaussian Fields on $\mathbb{Z}_q^d$*,
`arXiv:2602.19469v2` (`GaussianCircle21SPARevision.tex`).

## Main declarations

- `erratum17_torusKilledGreen_not_absCont`: for every $d \ge 1$, $\alpha \in [0, 1)$,
  $a \in \mathbb{T}^d$, and step probability measure $\mu$, `torusKilledGreenMeasure μ α a`
  carries a strictly positive Dirac atom $\ge 1 - \alpha$ at $\{a\}$, hence cannot be
  represented as `volume.withDensity (fun b ↦ ENNReal.ofReal (g b))`.
- `erratum17_torusSpectralWeight_inv_not_summable` and
  `erratum17_torusGreen_spectral_not_summable`: for $d \ge 1$ and $\alpha \in [0, 1)$, neither
  $w_r^{-1}$ nor the spectral expansion terms in `PropB` are summable over
  $\mathbb{Z}^d$ (nor over $\mathbb{N}^d$).
- `erratum18_sqrt_torusSpectralWeight_inv_not_summable`: $w_r^{-1/2}$ is not summable over
  $\mathbb{Z}^d$ (nor over $\mathbb{N}^d$) for $d \ge 1$, $\alpha \in [0, 1)$.
- `erratum18_torusGaussianField_not_memLp`: for $d \ge 1$, $\alpha \in [0, 1)$, and any
  finite measure space $(\Omega, P)$, no measurable random field $g \in L^2(\mathbb{T}^d \times
  \Omega)$ has `mFourierCoeff` variance $w_r^{-1}$ (Bessel's inequality vs. uniform lower bound
  $w_r^{-1} \ge \frac{1-\alpha}{1+\alpha} > 0$).

## Source correspondence

- `GaussianCircle21SPARevision.tex` lines 521–554 and lines 1362–1401.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators ENNReal
open MeasureTheory

public section

private lemma nonempty_fin_of_one_le {d : ℕ} (hd : 1 ≤ d) : Nonempty (Fin d) :=
  ⟨⟨0, hd⟩⟩

private lemma infinite_fin_to_int {d : ℕ} (hd : 1 ≤ d) : Infinite (Fin d → ℤ) := by
  have : Nonempty (Fin d) := nonempty_fin_of_one_le hd
  let i₀ : Fin d := Classical.arbitrary (Fin d)
  exact Infinite.of_injective (fun n : ℤ ↦ Pi.single i₀ n) fun m n h ↦ by
    have h1 := congrFun h i₀
    simpa [Pi.single_eq_same] using h1

private lemma infinite_fin_to_nat {d : ℕ} (hd : 1 ≤ d) : Infinite (Fin d → ℕ) := by
  have : Nonempty (Fin d) := nonempty_fin_of_one_le hd
  let i₀ : Fin d := Classical.arbitrary (Fin d)
  exact Infinite.of_injective (fun n : ℕ ↦ Pi.single i₀ n) fun m n h ↦ by
    have h1 := congrFun h i₀
    simpa [Pi.single_eq_same] using h1

private lemma torusKilledGreenMeasure_singleton_ge {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) (α : ℝ) (a : UnitAddTorus (Fin d)) :
    ENNReal.ofReal (1 - α) ≤ torusKilledGreenMeasure μ α a {a} := by
  rw [torusKilledGreenMeasure_eq_dirac_add_postStep μ α a, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton a), mul_one]
  exact le_self_add

private lemma unitAddCircle_volume_singleton_zero (x : UnitAddCircle) :
    (volume : Measure UnitAddCircle) {x} = 0 := by
  have hle : ({x} : Set UnitAddCircle) ⊆ Metric.closedBall x 0 :=
    fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, Metric.mem_closedBall, dist_self]
  refine measure_mono_null hle ?_
  rw [AddCircle.volume_closedBall]
  simp

private lemma torusVolume_singleton_zero {d : ℕ} (hd : 1 ≤ d)
    (a : UnitAddTorus (Fin d)) :
    (volume : Measure (UnitAddTorus (Fin d))) {a} = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  let s : Set (UnitAddTorus (Fin d)) := {y : UnitAddTorus (Fin d) | y i₀ = a i₀}
  have hsub : ({a} : Set (UnitAddTorus (Fin d))) ⊆ s := fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst hy; rfl
  refine measure_mono_null hsub ?_
  have hs_pre : s = (fun y : UnitAddTorus (Fin d) ↦ y i₀) ⁻¹' {a i₀} := rfl
  have hvol_eq : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  have hpi : (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure UnitAddCircle) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)]
    simp [hvol_eq]
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) i₀
  have hpre := hmp.measure_preimage (measurableSet_singleton (a i₀)).nullMeasurableSet
  rw [hpi, hs_pre, hpre]
  exact unitAddCircle_volume_singleton_zero (a i₀)

/-- **Erratum 17a (`PropB`, `GaussianCircle21SPARevision.tex:521-554`)**:
for every dimension $d \ge 1$, $\alpha \in [0, 1)$, $a \in \mathbb{T}^d$, and step probability
measure $\mu$, the killed Green measure `torusKilledGreenMeasure μ α a` has an atom of mass
$\ge 1 - \alpha > 0$ at `{a}` while `volume {a} = 0`, so it is NOT absolutely continuous with
respect to Lebesgue/Haar `volume` and possesses NO density `g : UnitAddTorus (Fin d) → ℝ`
(`torusKilledGreenMeasure μ α a ≠ volume.withDensity (fun b ↦ ENNReal.ofReal (g b))`). -/
theorem erratum17_torusKilledGreen_not_absCont {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (UnitAddTorus (Fin d))) {α : ℝ} (hα1 : α < 1)
    (a : UnitAddTorus (Fin d)) (g : UnitAddTorus (Fin d) → ℝ) :
    torusKilledGreenMeasure μ α a ≠
      volume.withDensity (fun b ↦ ENNReal.ofReal (g b)) := by
  intro heq
  have h1 : ENNReal.ofReal (1 - α) ≤ torusKilledGreenMeasure μ α a {a} :=
    torusKilledGreenMeasure_singleton_ge μ α a
  have h0 : volume.withDensity (fun b ↦ ENNReal.ofReal (g b)) {a} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton a),
      Measure.restrict_singleton, torusVolume_singleton_zero hd a,
      zero_smul, lintegral_zero_measure]
  rw [heq, h0, le_zero_iff, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- Lower bound $w_r^{-1} \ge \frac{1 - \alpha}{1 + \alpha} > 0$ for all $r \in \mathbb{Z}^d$. -/
lemma inv_torusSpectralWeight_ge_lower {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) (r : Fin d → ℤ) :
    (1 - α) / (1 + α) ≤ (torusSpectralWeight α ρ r)⁻¹ := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1pα_pos : 0 < 1 + α := by linarith
  have hρ_ge : -1 ≤ ρ r := (abs_le.mp (hρ r)).1
  have hw_le : torusSpectralWeight α ρ r ≤ (1 + α) / (1 - α) := by
    rw [torusSpectralWeight_def]
    have hmul : (α / (1 - α)) * (1 - ρ r) ≤ (α / (1 - α)) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hα0 h1α_pos.le)
    have hid : 1 + (α / (1 - α)) * 2 = (1 + α) / (1 - α) := by
      field_simp [h1α_pos.ne']; ring
    linarith
  have hw_pos : 0 < torusSpectralWeight α ρ r := pos_torusSpectralWeight hα0 hα1 hρ r
  calc (1 - α) / (1 + α) = ((1 + α) / (1 - α))⁻¹ := by
        field_simp [h1α_pos.ne', h1pα_pos.ne']
    _ ≤ (torusSpectralWeight α ρ r)⁻¹ :=
        inv_anti₀ hw_pos hw_le

/-- **Erratum 17b (`PropB`, `GaussianCircle21SPARevision.tex:534-538`)**:
for $d \ge 1$ and $\alpha \in [0, 1)$, the spectral eigenvalues $(w_r)^{-1}$ are bounded below
by $(1 - \alpha)/(1 + \alpha) > 0$, so neither `fun r : Fin d → ℤ ↦ (w r)⁻¹` nor its restriction
to `Fin d → ℕ` is summable. -/
theorem erratum17_torusSpectralWeight_inv_not_summable {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) :
    ¬ Summable (fun r : Fin d → ℤ ↦ (torusSpectralWeight α ρ r)⁻¹) ∧
      ¬ Summable (fun r : Fin d → ℕ ↦ (torusSpectralWeight α ρ (fun i ↦ (r i : ℤ)))⁻¹) := by
  have hc_pos : 0 < (1 - α) / (1 + α) := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα1
    have h2 : 0 < 1 + α := by linarith
    positivity
  have hZ : ¬ Summable (fun r : Fin d → ℤ ↦ (torusSpectralWeight α ρ r)⁻¹) := by
    intro hsum
    have : Infinite (Fin d → ℤ) := infinite_fin_to_int hd
    exact not_le_of_gt hc_pos (le_of_tendsto_of_tendsto' tendsto_const_nhds
      hsum.tendsto_cofinite_zero fun r ↦ inv_torusSpectralWeight_ge_lower hα0 hα1 hρ r)
  have hN : ¬ Summable (fun r : Fin d → ℕ ↦ (torusSpectralWeight α ρ (fun i ↦ (r i : ℤ)))⁻¹) := by
    intro hsum
    have : Infinite (Fin d → ℕ) := infinite_fin_to_nat hd
    exact not_le_of_gt hc_pos (le_of_tendsto_of_tendsto' tendsto_const_nhds
      hsum.tendsto_cofinite_zero fun r ↦
        inv_torusSpectralWeight_ge_lower hα0 hα1 hρ (fun i ↦ (r i : ℤ)))
  exact ⟨hZ, hN⟩

/-- **Erratum 17c (`PropB`, `GaussianCircle21SPARevision.tex:534-538`)**:
for any $d \ge 1$, $\mu$ with real characteristic function, $\alpha \in [0, 1)$, and
$a, b \in \mathbb{T}^d$, the literal spectral expansion series in `PropB` fails to
converge (`¬ Summable`) over both $\mathbb{Z}^d$ and $\mathbb{N}^d$ because its terms have
modulus `‖(w_r)⁻¹ e^{2πi (a-b)·r}‖ = w_r⁻¹ ≥ (1 - α)/(1 + α) > 0`. -/
theorem erratum17_torusGreen_spectral_not_summable {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ℤ) → ℝ} (hρ_char : ∀ r, torusCharFun μ r = (ρ r : ℂ))
    (a b : UnitAddTorus (Fin d)) :
    ¬ Summable (fun r : Fin d → ℤ ↦
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ *
          UnitAddTorus.mFourier r (a - b)) ∧
      ¬ Summable (fun r : Fin d → ℕ ↦
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ (fun i ↦ (r i : ℤ))))⁻¹ *
          UnitAddTorus.mFourier (fun i ↦ (r i : ℤ)) (a - b)) := by
  have hρ_bd : ∀ r, |ρ r| ≤ 1 := fun r ↦ by
    have hnorm := norm_torusCharFun_le_one μ r
    rwa [hρ_char r, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hc_pos : 0 < (1 - α) / (1 + α) := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα1
    have h2 : 0 < 1 + α := by linarith
    positivity
  have hnorm_ge : ∀ r : Fin d → ℤ,
      (1 - α) / (1 + α) ≤
        ‖(1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ *
          UnitAddTorus.mFourier r (a - b)‖ := fun r ↦ by
    have hw : 1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r) =
        (torusSpectralWeight α ρ r : ℂ) := by
      rw [hρ_char r, torusSpectralWeight_def]; push_cast; rfl
    rw [hw, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (pos_torusSpectralWeight hα0 hα1 hρ_bd r).le,
      UnitAddTorus.norm_mFourier_apply, mul_one]
    exact inv_torusSpectralWeight_ge_lower hα0 hα1 hρ_bd r
  have hZ : ¬ Summable (fun r : Fin d → ℤ ↦
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ *
        UnitAddTorus.mFourier r (a - b)) := by
    intro hsum
    have : Infinite (Fin d → ℤ) := infinite_fin_to_int hd
    have h0 := hsum.tendsto_cofinite_zero.norm
    rw [norm_zero] at h0
    exact not_le_of_gt hc_pos (le_of_tendsto_of_tendsto' tendsto_const_nhds h0 hnorm_ge)
  have hN : ¬ Summable (fun r : Fin d → ℕ ↦
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ (fun i ↦ (r i : ℤ))))⁻¹ *
        UnitAddTorus.mFourier (fun i ↦ (r i : ℤ)) (a - b)) := by
    intro hsum
    have : Infinite (Fin d → ℕ) := infinite_fin_to_nat hd
    have h0 := hsum.tendsto_cofinite_zero.norm
    rw [norm_zero] at h0
    exact not_le_of_gt hc_pos (le_of_tendsto_of_tendsto' tendsto_const_nhds h0
      fun r ↦ hnorm_ge (fun i ↦ (r i : ℤ)))
  exact ⟨hZ, hN⟩

/-- **Erratum 18a (`GFTorus`, `GaussianCircle21SPARevision.tex:1377-1381`)**:
for $d \ge 1$ and $\alpha \in [0, 1)$, `(Real.sqrt (torusSpectralWeight α ρ r))⁻¹` is not
summable (nor square-summable) over $\mathbb{Z}^d$ or $\mathbb{N}^d$, since
$w_r^{-1/2} \ge \sqrt{(1-\alpha)/(1+\alpha)} > 0$ for all $r$. -/
theorem erratum18_sqrt_torusSpectralWeight_inv_not_summable {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) :
    ¬ Summable (fun r : Fin d → ℤ ↦ (Real.sqrt (torusSpectralWeight α ρ r))⁻¹) ∧
      ¬ Summable (fun r : Fin d → ℕ ↦
        (Real.sqrt (torusSpectralWeight α ρ (fun i ↦ (r i : ℤ))))⁻¹) := by
  have hc_pos : 0 < Real.sqrt ((1 - α) / (1 + α)) := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα1
    have h2 : 0 < 1 + α := by linarith
    positivity
  have hge : ∀ r : Fin d → ℤ,
      Real.sqrt ((1 - α) / (1 + α)) ≤ (Real.sqrt (torusSpectralWeight α ρ r))⁻¹ := fun r ↦ by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (inv_torusSpectralWeight_ge_lower hα0 hα1 hρ r)
  have hZ : ¬ Summable (fun r : Fin d → ℤ ↦ (Real.sqrt (torusSpectralWeight α ρ r))⁻¹) := by
    intro hsum
    have : Infinite (Fin d → ℤ) := infinite_fin_to_int hd
    exact not_le_of_gt hc_pos
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum.tendsto_cofinite_zero hge)
  have hN : ¬ Summable (fun r : Fin d → ℕ ↦
      (Real.sqrt (torusSpectralWeight α ρ (fun i ↦ (r i : ℤ))))⁻¹) := by
    intro hsum
    have : Infinite (Fin d → ℕ) := infinite_fin_to_nat hd
    exact not_le_of_gt hc_pos (le_of_tendsto_of_tendsto' tendsto_const_nhds
      hsum.tendsto_cofinite_zero fun r ↦ hge (fun i ↦ (r i : ℤ)))
  exact ⟨hZ, hN⟩

/-- **Erratum 18b (`GFTorus`, `GaussianCircle21SPARevision.tex:1362-1401`)**:
for every $d \ge 1$, $\alpha \in [0, 1)$, real spectral sequence $|\rho_r| \le 1$, and any
finite measure space $(\Omega, P)$, **there exists NO joint $L^2(\mathbb{T}^d \times \Omega)$
function** $g \in L^2(\mathrm{volume} \otimes P)$ whose spatial Fourier-mode inner products have
variance $w_r^{-1} = (1 + \frac{\alpha}{1-\alpha}(1 - \rho_r))^{-1}$. Equivalently, no pointwise
$L^2$-regular field $g_b(\omega)$ can satisfy the strong decomposition in `GFTorus`
(lines 1377–1381), because by Bessel's inequality for any finite $S \subset \mathbb{Z}^d$,
$$|S| \cdot \frac{1 - \alpha}{1 + \alpha} \le \sum_{r \in S} w_r^{-1}
= \sum_{r \in S} \|\widehat{g}(r)\|^2_{L^2(P)} \le \|g\|^2_{L^2(\mathbb{T}^d \times \Omega)}
< \infty.$$ -/
theorem erratum18_torusGaussianField_not_memLp {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ℤ) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) :
    ¬ ∃ g : UnitAddTorus (Fin d) → Ω → ℂ,
      MemLp (Function.uncurry g) 2
        ((volume : Measure (UnitAddTorus (Fin d))).prod P) ∧
        ∀ r : Fin d → ℤ,
          ∫ ω, ‖∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b * g b ω ∂volume‖ ^ 2 ∂P =
            (torusSpectralWeight α ρ r)⁻¹ := by
  rintro ⟨g, hg_mem, hvar⟩
  have hint_sq : Integrable (fun p : UnitAddTorus (Fin d) × Ω ↦ ‖Function.uncurry g p‖ ^ 2)
      ((volume : Measure (UnitAddTorus (Fin d))).prod P) := hg_mem.norm.integrable_sq
  have hslice_mem : ∀ᵐ ω ∂P,
      MemLp (fun b : UnitAddTorus (Fin d) ↦ g b ω) 2
        (volume : Measure (UnitAddTorus (Fin d))) := by
    have hae_meas : ∀ᵐ ω ∂P,
        AEStronglyMeasurable (fun b : UnitAddTorus (Fin d) ↦ g b ω)
          (volume : Measure (UnitAddTorus (Fin d))) :=
      hg_mem.aestronglyMeasurable.prodMk_right
    have hae_int : ∀ᵐ ω ∂P,
        Integrable (fun b : UnitAddTorus (Fin d) ↦ ‖g b ω‖ ^ 2)
          (volume : Measure (UnitAddTorus (Fin d))) :=
      hint_sq.prod_left_ae
    filter_upwards [hae_meas, hae_int] with ω hmeas hint
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
  have hslice_bessel : ∀ S : Finset (Fin d → ℤ), ∀ᵐ ω ∂P,
      ∑ r ∈ S, ‖∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b * g b ω ∂volume‖ ^ 2 ≤
        ∫ b : UnitAddTorus (Fin d), ‖g b ω‖ ^ 2 ∂volume := by
    intro S
    filter_upwards [hslice_mem] with ω hω
    have hparseval : HasSum (fun r : Fin d → ℤ ↦
          ‖UnitAddTorus.mFourierCoeff (hω.toLp (fun b ↦ g b ω) :
            UnitAddTorus (Fin d) → ℂ) r‖ ^ 2)
        (∫ b : UnitAddTorus (Fin d), ‖g b ω‖ ^ 2 ∂volume) := by
      have hgen : ∀ {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))}
          [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h : μ₁ = μ₂)
          (h1 : MemLp (fun b : UnitAddTorus (Fin d) ↦ g b ω) 2 μ₁),
          (∀ h2 : MemLp (fun b : UnitAddTorus (Fin d) ↦ g b ω) 2 μ₂,
            HasSum (fun r : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff
              (h2.toLp (fun b ↦ g b ω) : UnitAddTorus (Fin d) → ℂ) r‖ ^ 2)
              (∫ b : UnitAddTorus (Fin d), ‖h2.toLp (fun b ↦ g b ω) b‖ ^ 2 ∂μ₂)) →
          HasSum (fun r : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff
            (h1.toLp (fun b ↦ g b ω) : UnitAddTorus (Fin d) → ℂ) r‖ ^ 2)
            (∫ b : UnitAddTorus (Fin d), ‖h1.toLp (fun b ↦ g b ω) b‖ ^ 2 ∂μ₁) := by
        intro μ₁ μ₂ _ _ h h1 H; subst h; exact H h1
      have hsum_Lp := hgen (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)) hω
        (fun h2 ↦ UnitAddTorus.hasSum_sq_mFourierCoeff (h2.toLp (fun b ↦ g b ω)))
      have hint_eq : ∫ b : UnitAddTorus (Fin d), ‖hω.toLp (fun b ↦ g b ω) b‖ ^ 2 ∂volume =
          ∫ b : UnitAddTorus (Fin d), ‖g b ω‖ ^ 2 ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hω.coeFn_toLp] with b hb
        rw [hb]
      rwa [hint_eq] at hsum_Lp
    have hcoeff_eq : ∀ r : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff (hω.toLp (fun b ↦ g b ω) :
          UnitAddTorus (Fin d) → ℂ) r =
          ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b * g b ω ∂volume := by
      intro r
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae ?_
      filter_upwards [hω.coeFn_toLp] with b hb
      rw [smul_eq_mul, hb]
    simp_rw [hcoeff_eq] at hparseval
    exact sum_le_hasSum S (fun r _ ↦ sq_nonneg _) hparseval
  have hint_outer : Integrable (fun ω ↦ ∫ b : UnitAddTorus (Fin d), ‖g b ω‖ ^ 2 ∂volume) P :=
    hint_sq.swap.integral_prod_left
  have hint_lhs : ∀ r : Fin d → ℤ,
      Integrable (fun ω ↦
        ‖∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b * g b ω ∂volume‖ ^ 2) P := by
    intro r
    have hint_fubini : Integrable (fun p : UnitAddTorus (Fin d) × Ω ↦
        UnitAddTorus.mFourier (-r) p.1 * g p.1 p.2)
        ((volume : Measure (UnitAddTorus (Fin d))).prod P) := by
      have hm : AEStronglyMeasurable (fun p : UnitAddTorus (Fin d) × Ω ↦
          UnitAddTorus.mFourier (-r) p.1)
          ((volume : Measure (UnitAddTorus (Fin d))).prod P) :=
        ((UnitAddTorus.mFourier (-r)).continuous.measurable.comp
          measurable_fst).aestronglyMeasurable
      exact ((hg_mem.integrable one_le_two).bdd_mul hm
        (Filter.Eventually.of_forall fun p ↦ by rw [UnitAddTorus.norm_mFourier_apply]))
    have hae_meas_r : AEStronglyMeasurable (fun ω ↦
        ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b * g b ω ∂volume) P :=
      hint_fubini.integral_prod_right.aestronglyMeasurable
    have hbound_r : ∀ᵐ ω ∂P,
        ‖∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b * g b ω ∂volume‖ ^ 2 ≤
          ∫ b : UnitAddTorus (Fin d), ‖g b ω‖ ^ 2 ∂volume := by
      filter_upwards [hslice_bessel {r}] with ω hω
      simpa using hω
    exact hint_outer.mono' (hae_meas_r.norm.pow 2) (by
      filter_upwards [hbound_r] with ω hω
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hω)
  have hsum_le_norm : ∀ S : Finset (Fin d → ℤ),
      ∑ r ∈ S, (torusSpectralWeight α ρ r)⁻¹ ≤
        ∫ ω, (∫ b : UnitAddTorus (Fin d), ‖g b ω‖ ^ 2 ∂volume) ∂P := by
    intro S
    have hint_sum : Integrable (fun ω ↦ ∑ r ∈ S,
        ‖∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b * g b ω ∂volume‖ ^ 2) P := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert r S' hr ih =>
          simp_rw [Finset.sum_insert hr]
          exact (hint_lhs r).add ih
    calc ∑ r ∈ S, (torusSpectralWeight α ρ r)⁻¹
        = ∑ r ∈ S, ∫ ω,
            ‖∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b * g b ω ∂volume‖ ^ 2 ∂P :=
          Finset.sum_congr rfl fun r _ ↦ (hvar r).symm
      _ = ∫ ω, ∑ r ∈ S,
            ‖∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b * g b ω ∂volume‖ ^ 2 ∂P :=
          (integral_finsetSum S fun r _ ↦ hint_lhs r).symm
      _ ≤ ∫ ω, (∫ b : UnitAddTorus (Fin d), ‖g b ω‖ ^ 2 ∂volume) ∂P :=
          integral_mono_ae hint_sum hint_outer (hslice_bessel S)
  let B : ℝ := ∫ ω, (∫ b : UnitAddTorus (Fin d), ‖g b ω‖ ^ 2 ∂volume) ∂P
  have hc_pos : 0 < (1 - α) / (1 + α) := by
    have h1 : 0 < 1 - α := sub_pos.mpr hα1
    have h2 : 0 < 1 + α := by linarith
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (B / ((1 - α) / (1 + α)))
  have : Nonempty (Fin d) := nonempty_fin_of_one_le hd
  let i₀ : Fin d := Classical.arbitrary (Fin d)
  let S : Finset (Fin d → ℤ) := (Finset.range N).image (fun k : ℕ ↦ Pi.single i₀ (k : ℤ))
  have hcard : S.card = N := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range N
    · intro a b hab
      have h1 := congrFun hab i₀
      simpa [Pi.single_eq_same] using h1
  have hlow : (N : ℝ) * ((1 - α) / (1 + α)) ≤ ∑ r ∈ S, (torusSpectralWeight α ρ r)⁻¹ := by
    calc (N : ℝ) * ((1 - α) / (1 + α))
        = ∑ _r ∈ S, (1 - α) / (1 + α) := by simp [hcard]
      _ ≤ ∑ r ∈ S, (torusSpectralWeight α ρ r)⁻¹ :=
          Finset.sum_le_sum fun r _ ↦ inv_torusSpectralWeight_ge_lower hα0 hα1 hρ r
  have hlt : B < (N : ℝ) * ((1 - α) / (1 + α)) := (div_lt_iff₀ hc_pos).mp hN
  linarith [hsum_le_norm S]

end

end Papers.arxiv_2602_19469
