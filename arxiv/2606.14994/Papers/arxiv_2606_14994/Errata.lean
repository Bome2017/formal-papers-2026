module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Sobolev Spaces and Their
   Applications to Partial Differential Equations", arXiv:2606.14994 (v1),
   https://arxiv.org/abs/2606.14994v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14994.Defs
public import Papers.arxiv_2606_14994.EllipticRegularity
public import Papers.arxiv_2606_14994.SobolevEmbedding

import PaperLib.Analysis.Distribution.Leibniz
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2606.14994v1`)

Compiling counterexamples on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for each
verified mathematical discrepancy in Shihan Kanungo's *Sobolev Spaces and Their Applications to
Partial Differential Equations* (`arXiv:2606.14994v1`), together with intended-domain witnesses
confirming joint satisfiability of the Sobolev embedding and elliptic regularity hypotheses.

## Main declarations

* `erratum_hm_l2_definition_collapses_for_neg`, `erratum_delta_mem_neg_sobolev_not_lp`:
  `main.tex:279-282` (restricting $H^m$ to $L^2$ collapses $H^m$ to $L^2$ for $m \le 0$ and
  excludes $\delta_0 \in H^m(\mathbb{R}^n)$ for $m < -n/2$).
* `erratum_sobolev_embedding_const_depends_on_k`: `main.tex:293-299` (under the $2\pi$ Fourier
  convention, no constant $C$ depending only on $m - k$ bounds
  $\|\widehat{\partial^\alpha f}\|_{L^1}$ uniformly across all $k \in \mathbb{N}$).
* `erratum_multiplier_fails_for_unbound_m`: `main.tex:329-333` (for $a = 1$ and $m = 3$, a
  $C_0(\mathbb{R})$ multiplier with $\int (1 + |\xi|^2)^{1/2} |\widehat{\phi}| < \infty$ need not
  preserve $H^3(\mathbb{R})$).
* `erratum_heat_symbol_exponent_two_false`: `main.tex:531-533` ($|\xi| |(\xi, \tau)|^2 \le C
  |i\tau + |\xi|^2|$ fails along $\tau = 0$ as $|\xi| \to \infty$).
* `erratum_heat_global_h2_false`: `main.tex:535-537` ($u, (\partial_t - \Delta_x) u \in H^2$ does
  not imply $u \in H^{s+1}$ for general $s \in \mathbb{R}$).
* `nonvacuity_sobolev_embedding_witness`, `nonvacuity_elliptic_regularity_witness`: intended-domain
  joint non-vacuity witnesses for `sobolevEmbeddingCLM`, `elliptic_regularity_local`, and
  `harmonic_distribution_is_smooth`.
-/

public section
noncomputable section

open Complex Filter FourierTransform Function LineDeriv MeasureTheory Module Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Convolution Distributions ENNReal NNReal Real
  SchwartzMap Topology ZeroAtInfty

namespace Papers.arxiv_2606_14994

/-! ### Private Helpers -/

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma nontrivial_euclideanSpace_of_neZero (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨0, stdBasis n ⟨0, NeZero.pos n⟩, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congrArg norm h)⟩⟩

private def testToSchwartz {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (TestFunction.toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM

private lemma testToSchwartz_apply {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin n)) : testToSchwartz φ x = (φ x : ℂ) := by
  simp [testToSchwartz]

private lemma integral_fourier_schwartz_mul_fourierInv {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : ∫ x, 𝓕 η x * 𝓕⁻ h x = ∫ ξ, η ξ * h ξ := by
  let w : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (memLp_one_iff_integrable.2 hh).toLp h
  have hw := Lp.fourierInv_toTemperedDistribution_apply w hh
    (memLp_one_iff_integrable.2 hh).coeFn_toLp (𝓕 η)
  rw [TemperedDistribution.fourierInv_apply, FourierTransform.fourierInv_fourier_eq,
    Lp.toTemperedDistribution_apply] at hw
  have hr : ∫ ξ, η ξ • w ξ = ∫ ξ, η ξ * h ξ :=
    integral_congr_ae ((memLp_one_iff_integrable.2 hh).coeFn_toLp.mono fun ξ hξ ↦ by
      change η ξ • (memLp_one_iff_integrable.2 hh).toLp h ξ = _; rw [hξ, smul_eq_mul])
  simpa only [smul_eq_mul] using hw.symm.trans hr

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma not_memLp_two_of_forall_le_norm {h : E1 → ℂ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ x, c ≤ ‖h x‖) : ¬ MemLp h 2 (volume : Measure E1) := fun hh ↦ by
  have : Nontrivial E1 := nontrivial_euclideanSpace_of_neZero 1
  have hc_mem : MemLp (fun _ : E1 ↦ c) 2 volume :=
    hh.norm.mono' aestronglyMeasurable_const (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg hc.le]; exact hle x)
  rcases (memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).mp hc_mem with rfl | hfin
  · exact lt_irrefl 0 hc
  · have hv1_pos : 0 < (volume (Metric.ball (0 : E1) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
        ((measure_mono (subset_univ _)).trans_lt hfin).ne
    let R : ℝ :=
      (volume (Set.univ : Set E1)).toReal / (volume (Metric.ball (0 : E1) 1)).toReal + 1
    have hR : 0 ≤ R := by positivity
    have hball : volume (Metric.ball (0 : E1) R) ≤ volume (Set.univ : Set E1) :=
      measure_mono (subset_univ _)
    rw [(volume : Measure E1).addHaar_ball 0 hR, finrank_euclideanSpace_fin, pow_one] at hball
    have hleR := ENNReal.toReal_mono hfin.ne hball
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR] at hleR
    have hgt : (volume (Set.univ : Set E1)).toReal <
        R * (volume (Metric.ball (0 : E1) 1)).toReal := by
      dsimp only [R]; rw [add_mul, one_mul, div_mul_cancel₀ _ hv1_pos.ne']; linarith
    linarith

/-! ### Part A: Compiling Counterexamples for Source Discrepancies (`arXiv:2606.14994v1`) -/

/-- **Counterexample 1a (`main.tex:279-282`).** For $m \le 0$, every $f \in L^2(\mathbb{R}^n)$
automatically satisfies $(1 + |\xi|^2)^{m/2} \widehat{f}(\xi) \in L^2(\mathbb{R}^n)$, so defining
$H^m$ as a subset of $L^2$ collapses $H^m$ to $L^2$ for all $m \le 0$. -/
theorem erratum_hm_l2_definition_collapses_for_neg (n : ℕ) {m : ℝ} (hm : m ≤ 0)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖ξ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ) *
        (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) 2 volume := by
  let Ff : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := 𝓕 f
  have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖ξ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ξ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne')
  refine (Lp.memLp Ff).norm.mono' (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Ff))
    (.of_forall fun ξ ↦ ?_)
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hle : (1 + ‖ξ‖ ^ 2) ^ (m / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (by linarith)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- **Counterexample 1b (`main.tex:279-282`).** For $n \ge 1$ and $m < -n/2$, the Dirac delta
distribution $\delta_0 \in \mathcal{S}'(\mathbb{R}^n, \mathbb{C})$ belongs to $H^m(\mathbb{R}^n)$
yet is not represented by any function in $L^2(\mathbb{R}^n)$. -/
theorem erratum_delta_mem_neg_sobolev_not_lp (n : ℕ) [NeZero n] {m : ℝ} (hm : m < -(n : ℝ) / 2) :
    (TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin n)) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)).MemSobolev m 2 ∧
      ¬ ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        (TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin n)) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = f := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by simp
  refine ⟨TemperedDistribution.memSobolev_delta (by linarith) 0, fun hf ↦ ?_⟩
  have h0 := (TemperedDistribution.memSobolev_delta_iff 0
    (0 : EuclideanSpace ℝ (Fin n))).mp (TemperedDistribution.memSobolev_zero_iff.mpr hf)
  linarith [n.cast_nonneg (α := ℝ)]

/-- **Counterexample 2 (`main.tex:293-299`).** Under the $2\pi$ Fourier convention
$\mathcal{F}(\partial^\alpha f)(\xi) = (2\pi i \xi)^\alpha \widehat{f}(\xi)$, fixing $n = 1$ and
Sobolev excess $m - k = 1 > 1/2$, no single constant $C$ independent of $k$ can satisfy
$\|\widehat{\partial^\alpha f}\|_{L^1} \le C \|f\|_{H^{k+1}}$ for all $k \in \mathbb{N}$. -/
theorem erratum_sobolev_embedding_const_depends_on_k :
    ¬ ∃ C : ℝ, ∀ (k : ℕ) (f : H^{(k : ℝ) + 1}(EuclideanSpace ℝ (Fin 1), ℂ))
      (α : MultiIndex 1), multiIndexAbs α ≤ k →
        ∀ g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
          𝓕 (partialDerivTemperedCLM α f.toDistr) = (g : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) →
          ‖g‖ ≤ C * ‖f‖ := by
  rintro ⟨C, hC⟩
  let U : Set E1 := {ξ : E1 | 1 < ξ 0 ∧ ξ 0 < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const)
  have hU_ne : U.Nonempty := ⟨(3 / 2 : ℝ) • stdBasis 1 0, by
    have h0 : ((3 / 2 : ℝ) • stdBasis 1 0) 0 = 3 / 2 := by rw [stdBasis_def]; simp [PiLp.smul_apply]
    dsimp only [U]; rw [Set.mem_ofPred_eq, h0]; norm_num⟩
  obtain ⟨φ₀, hφ₀_supp, hφ₀_nonneg, hφ₀_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens E1)) (n := ⊤) (μ := volume)
      hU_open hU_ne (subset_univ U)
  let ψ : 𝓢(E1, ℂ) := testToSchwartz φ₀
  let u : 𝓢(E1, ℂ) := 𝓕⁻ ψ
  have hFu : 𝓕 u = ψ := FourierTransform.fourier_fourierInv_eq ψ
  let B : ℝ := ‖ψ.toLp 2 (volume : Measure E1)‖
  have hbound : ∀ m : ℕ, (2 * π) ^ (2 * m + 1) ≤ max 0 C * (5 ^ (m + 1) * B) := fun m ↦ by
    let k : ℕ := 2 * m + 1
    let fk : H^{(k : ℝ) + 1}(E1, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM ((k : ℝ) + 1) 2 u
    let α : MultiIndex 1 := Pi.single 0 k
    let M : E1 → ℂ := fun ξ ↦ complexSymbolMonomial ((2 * π) • ξ) α
    have hM_tg : M.HasTemperateGrowth := hasTemperateGrowth_complexSymbolMonomial_two_pi α
    let hk : 𝓢(E1, ℂ) := SchwartzMap.smulLeftCLM ℂ M ψ
    let g : Lp ℂ 1 (volume : Measure E1) := hk.toLp 1 volume
    have hg_eq : 𝓕 (partialDerivTemperedCLM α fk.toDistr) = (g : 𝓢'(E1, ℂ)) := by
      rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM, fourier_partialDerivTemperedCLM,
        TemperedDistribution.fourier_toTemperedDistributionCLM_eq, hFu]
      ext η; rw [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply,
        Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ((hk.coeFn_toLp 1 volume).mono fun ξ hξ ↦ ?_)
      change (SchwartzMap.smulLeftCLM ℂ M η) ξ • ψ ξ = η ξ • g ξ
      rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hM_tg η ξ, smul_eq_mul, smul_eq_mul,
        SchwartzMap.smulLeftCLM_apply_apply hM_tg ψ ξ, smul_eq_mul]; ring
    have hstep := hC k fk α (by simp [α]) g hg_eq
    have hg_low : (2 * π) ^ k ≤ ‖g‖ := by
      have hg_norm : ‖g‖ = ∫ ξ, ‖hk ξ‖ := (L1.norm_eq_integral_norm g).trans <|
        integral_congr_ae ((hk.coeFn_toLp 1 volume).mono fun ξ hξ ↦ congrArg norm hξ)
      have hφ_int : Integrable (φ₀ : E1 → ℝ) volume :=
        φ₀.contDiff.continuous.integrable_of_hasCompactSupport φ₀.hasCompactSupport
      have hpt (ξ : E1) : (2 * π) ^ k * φ₀ ξ ≤ ‖hk ξ‖ := by
        rw [show hk ξ = M ξ • ψ ξ from SchwartzMap.smulLeftCLM_apply_apply hM_tg ψ ξ,
          testToSchwartz_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hφ₀_nonneg ξ)]
        by_cases hξ : ξ ∈ tsupport (φ₀ : E1 → ℝ)
        · have hUξ : 1 < ξ 0 ∧ ξ 0 < 2 := hφ₀_supp hξ
          have hM_norm : ‖M ξ‖ = (2 * π) ^ k * |ξ 0| ^ k := by
            dsimp only [M, α]
            rw [complexSymbolMonomial_smul, multiIndexAbs_single, norm_mul, norm_pow,
              Complex.norm_real, Real.norm_of_nonneg (by positivity),
              norm_complexSymbolMonomial, multiIndexPow_single, abs_pow]
          have h1 : (1 : ℝ) ≤ |ξ 0| ^ k :=
            one_le_pow₀ ((by linarith : (1 : ℝ) ≤ ξ 0).trans (le_abs_self _))
          rw [hM_norm]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1)
            (hφ₀_nonneg ξ)
        · simp [image_eq_zero_of_notMem_tsupport hξ]
      calc (2 * π) ^ k = ∫ ξ, (2 * π) ^ k * φ₀ ξ := by rw [integral_const_mul, hφ₀_int, mul_one]
        _ ≤ ∫ ξ, ‖hk ξ‖ := integral_mono (hφ_int.const_mul _) hk.integrable.norm hpt
        _ = ‖g‖ := hg_norm.symm
    have hfk_up : ‖fk‖ ≤ 5 ^ (m + 1) * B := by
      rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, hFu]
      have hexp : ((k : ℝ) + 1) / 2 = ((m + 1 : ℕ) : ℝ) := by dsimp only [k]; push_cast; ring
      have hw_meas : AEStronglyMeasurable
          (fun ξ : E1 ↦ (((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) + 1) / 2) : ℝ) : ℂ) • ψ ξ) volume :=
        (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun ξ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos
            (sq_nonneg ‖ξ‖)).ne')).aestronglyMeasurable.smul ψ.continuous.aestronglyMeasurable
      have heLp : eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) + 1) / 2) : ℝ) : ℂ) • ψ ξ) 2 volume ≤
          ENNReal.ofReal (5 ^ (m + 1)) * eLpNorm ψ 2 volume := by
        calc eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) + 1) / 2) : ℝ) : ℂ) • ψ ξ) 2 volume
            ≤ eLpNorm (((5 : ℝ) ^ (m + 1)) • (ψ : E1 → ℂ)) 2 volume :=
              eLpNorm_mono hw_meas fun ξ ↦ by
                rw [hexp, Real.rpow_natCast, Pi.smul_apply, smul_eq_mul, norm_mul, norm_smul,
                  Complex.norm_real, Real.norm_of_nonneg (by positivity),
                  Real.norm_of_nonneg (by positivity)]
                by_cases hξ : ξ ∈ tsupport (φ₀ : E1 → ℝ)
                · have hUξ : 1 < ξ 0 ∧ ξ 0 < 2 := hφ₀_supp hξ
                  have hnsq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 := by
                    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
                  exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by positivity) (by rw [hnsq]; nlinarith) _) (norm_nonneg _)
                · have h0 : ψ ξ = 0 := by
                    rw [testToSchwartz_apply, image_eq_zero_of_notMem_tsupport hξ, ofReal_zero]
                  simp [h0]
          _ = ENNReal.ofReal (5 ^ (m + 1)) * eLpNorm ψ 2 volume := by
              rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      have hB_eq : (eLpNorm ψ 2 volume).toReal = B := by
        dsimp only [B]; rw [Lp.norm_def, eLpNorm_congr_ae (ψ.coeFn_toLp 2 volume)]
      calc (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) + 1) / 2) : ℝ) : ℂ) • ψ ξ) 2
              volume).toReal
          ≤ (ENNReal.ofReal (5 ^ (m + 1)) * eLpNorm ψ 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ψ.memLp 2 volume).eLpNorm_ne_top) heLp
        _ = 5 ^ (m + 1) * B := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hB_eq]
    exact hg_low.trans (hstep.trans ((mul_le_mul_of_nonneg_right (le_max_right 0 C)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hfk_up (le_max_left 0 C))))
  have h2pi : (4 : ℝ) ≤ 2 * π := by linarith [Real.one_le_pi_div_two]
  have hgrow : ∀ j : ℕ, (j : ℝ) < (16 / 5 : ℝ) ^ j := fun j ↦ by
    induction j with
    | zero => norm_num
    | succ j ih =>
      push_cast; rw [pow_succ]; linarith [show (1 : ℝ) ≤ (16 / 5 : ℝ) ^ j from one_le_pow₀
        (by norm_num)]
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 C * (5 * B))
  have hpow : (4 : ℝ) * 16 ^ m ≤ (2 * π) ^ (2 * m + 1) :=
    (mul_le_mul h2pi (pow_le_pow_left₀ (by norm_num) (by nlinarith : (16 : ℝ) ≤ (2 * π) ^ 2) m)
      (by positivity) (by positivity)).trans_eq (by rw [← pow_mul, mul_comm 2 m, pow_succ'])
  have h5pos : (0 : ℝ) < 5 ^ m := by positivity
  have hdiv : 4 * (16 / 5 : ℝ) ^ m ≤ max 0 C * (5 * B) :=
    le_of_mul_le_mul_right (by
      calc 4 * (16 / 5 : ℝ) ^ m * 5 ^ m = 4 * 16 ^ m := by
            rw [div_pow, mul_assoc, div_mul_cancel₀ _ h5pos.ne']
        _ ≤ max 0 C * (5 ^ (m + 1) * B) := hpow.trans (hbound m)
        _ = max 0 C * (5 * B) * 5 ^ m := by ring) h5pos
  linarith [hgrow m, show (1 : ℝ) ≤ (16 / 5 : ℝ) ^ m from one_le_pow₀ (by norm_num)]

/-- **Counterexample 3 (`main.tex:329-333`, `thm: multiply by smooth functions`).** On
$\mathbb{R}^1$ with $a = 1 > 0$ and $m = 3$, there exist $\phi \in C_0(\mathbb{R}, \mathbb{C})$ with
$\int (1 + |\xi|^2)^{1/2} |\widehat{\phi}(\xi)|\, d\xi < \infty$ and $f \in \mathcal{S}(\mathbb{R},
\mathbb{C}) \subseteq H^3(\mathbb{R}, \mathbb{C})$ whose pointwise product $\phi f \in L^2$ does
not belong to $H^3(\mathbb{R}, \mathbb{C})$. -/
theorem erratum_multiplier_fails_for_unbound_m :
    ∃ (φ : C₀(EuclideanSpace ℝ (Fin 1), ℂ)) (φHat : EuclideanSpace ℝ (Fin 1) → ℂ)
      (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
      (prodLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
      AEStronglyMeasurable φHat volume ∧
      (∀ η : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ), ∫ x, 𝓕 η x * φ x = ∫ ξ, η ξ * φHat ξ) ∧
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖φHat ξ‖) volume ∧
      (f : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)).MemSobolev 3 2 ∧
      (prodLp : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume] (fun x ↦ φ x * f x) ∧
      ¬ (prodLp : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)).MemSobolev 3 2 := by
  have hfin : (finrank ℝ E1 : ℝ) = 1 := by simp
  let ψReal : E1 → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-(3 / 2 : ℝ))
  let φHat : E1 → ℂ := fun ξ ↦ (ψReal ξ : ℂ)
  have hψReal_cont : Continuous ψReal :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne'
  have hφHat_cont : Continuous φHat := Complex.continuous_ofReal.comp hψReal_cont
  have hφHat_int : Integrable φHat volume :=
    ((integrable_rpow_neg_one_add_norm_sq (E := E1) (μ := volume) (r := 3)
      (by linarith)).congr (.of_forall fun ξ ↦ by dsimp only [ψReal]; congr 1; ring)).ofReal
  have hφHat_wt : Integrable (fun ξ : E1 ↦ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖φHat ξ‖) volume := by
    refine (integrable_rpow_neg_one_add_norm_sq (E := E1) (μ := volume) (r := 2)
      (by linarith)).congr (.of_forall fun ξ ↦ ?_)
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    dsimp only [φHat, ψReal]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos]
    congr 1; ring
  let φ : C₀(E1, ℂ) :=
    { toFun := 𝓕⁻ φHat, continuous_toFun := hφHat_int.continuous_fourierInv
      zero_at_infty' := Real.fourierInv_eq_fourier_comp_neg φHat ▸
        tendsto_integral_exp_inner_smul_cocompact (fun ξ ↦ φHat (-ξ)) }
  have hφ_coe : (φ : E1 → ℂ) = 𝓕⁻ φHat := rfl
  obtain ⟨χ₀, hχ₀_supp, hχ₀_nonneg, hχ₀_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens E1))
      (U := Metric.ball (0 : E1) 1) (n := ⊤) (μ := volume)
      Metric.isOpen_ball (Metric.nonempty_ball.mpr one_pos) (subset_univ _)
  let χS : 𝓢(E1, ℂ) := testToSchwartz χ₀
  let f : 𝓢(E1, ℂ) := 𝓕⁻ χS
  let prod : E1 → ℂ := fun x ↦ φ x * f x
  have hprod_L2 : MemLp prod 2 volume :=
    ((f.memLp 2 volume).norm.const_mul ‖φ‖).mono'
      (φ.continuous.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right
          (BoundedContinuousFunction.norm_coe_le_norm φ.toBCF x) (norm_nonneg _))
  let prodLp : Lp ℂ 2 (volume : Measure E1) := hprod_L2.toLp prod
  refine ⟨φ, φHat, f, prodLp, hφHat_cont.aestronglyMeasurable,
    fun η ↦ integral_fourier_schwartz_mul_fourierInv hφHat_int η, hφHat_wt,
    f.memSobolev, hprod_L2.coeFn_toLp, fun hmem3 ↦ ?_⟩
  let conv : E1 → ℂ := φHat ⋆[ContinuousLinearMap.mul ℂ ℂ] (χS : E1 → ℂ)
  have hconv_int : Integrable conv volume :=
    hφHat_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) χS.integrable
  have hconv_inv (x : E1) : 𝓕⁻ conv x = prod x := by
    have hcomp_neg : (fun ξ ↦ conv (-ξ)) =
        (fun t ↦ φHat (-t)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t ↦ χS (-t)) := by
      ext ξ; dsimp only [conv, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
      rw [← integral_neg_eq_self (fun t ↦ φHat t * χS (-ξ - t)) volume]
      exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; congr 2; abel)
    have hf_inv : 𝓕⁻ (χS : E1 → ℂ) x = f x := (SchwartzMap.fourierInv_coe χS).symm ▸ rfl
    rw [Real.fourierInv_eq_fourier_comp_neg, hcomp_neg,
      Real.fourier_mul_convolution_eq hφHat_int.comp_neg χS.integrable.comp_neg x,
      ← Real.fourierInv_eq_fourier_comp_neg, ← Real.fourierInv_eq_fourier_comp_neg,
      ← hφ_coe, hf_inv]
  have hF_prod (η : 𝓢(E1, ℂ)) : (𝓕 (prodLp : 𝓢'(E1, ℂ))) η = ∫ ξ, η ξ * conv ξ := by
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    refine (integral_congr_ae (hprod_L2.coeFn_toLp.mono fun x hx ↦ ?_)).trans
      (integral_fourier_schwartz_mul_fourierInv hconv_int η)
    change (𝓕 η) x • prodLp x = (𝓕 η) x * 𝓕⁻ conv x; rw [hx, hconv_inv x, smul_eq_mul]
  obtain ⟨G, hG⟩ := TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mp hmem3
  let w3 : E1 → ℂ := fun x ↦ (((1 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)
  have hw3_tg : w3.HasTemperateGrowth := by dsimp only [w3]; fun_prop
  have hw3_loc : LocallyIntegrable (fun ξ ↦ w3 ξ * conv ξ) volume := fun x ↦ by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
      hw3_tg.1.continuous.continuousOn
    have hcB := hconv_int.integrableOn (s := Metric.closedBall x 1)
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
      (hcB.norm.const_mul (max 0 M)).mono'
        (hw3_tg.1.continuous.aestronglyMeasurable.restrict.mul hcB.aestronglyMeasurable) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_right _ _))
      (norm_nonneg _)
  have hG_ae : (G : E1 → ℂ) =ᵐ[volume] fun ξ ↦ w3 ξ * conv ξ :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq G hw3_loc fun η ↦ by
      rw [← hG, TemperedDistribution.smulLeftCLM_apply_apply, hF_prod]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      change (SchwartzMap.smulLeftCLM ℂ w3 η) ξ * conv ξ = η ξ • (w3 ξ * conv ξ)
      rw [SchwartzMap.smulLeftCLM_apply_apply hw3_tg η ξ, smul_eq_mul, smul_eq_mul]; ring
  have hlow (ξ : E1) : (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖w3 ξ * conv ξ‖ := by
    have hχ_int : Integrable (χ₀ : E1 → ℝ) volume :=
      χ₀.contDiff.continuous.integrable_of_hasCompactSupport χ₀.hasCompactSupport
    have hconv_eq : conv ξ = ((∫ y : E1, ψReal (ξ - y) * χ₀ y : ℝ) : ℂ) := by
      rw [show conv ξ = ∫ y : E1, φHat (ξ - y) * χS y by
        simp [conv, MeasureTheory.convolution_eq_swap]]
      have hfun : (fun y : E1 ↦ φHat (ξ - y) * χS y) =
          fun y ↦ ((ψReal (ξ - y) * χ₀ y : ℝ) : ℂ) :=
        funext fun y ↦ by rw [testToSchwartz_apply]; simp [φHat]
      rw [hfun, integral_complex_ofReal (fun y ↦ ψReal (ξ - y) * χ₀ y)]
    have hpt (y : E1) : (3 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (-(3 / 2 : ℝ)) * χ₀ y ≤
        ψReal (ξ - y) * χ₀ y := by
      by_cases hy : y ∈ tsupport (χ₀ : E1 → ℝ)
      · have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hχ₀_supp hy
        have htri : ‖ξ - y‖ ≤ ‖ξ‖ + 1 := (norm_sub_le ξ y).trans (by linarith)
        have hsq : 1 + ‖ξ - y‖ ^ 2 ≤ 3 * (1 + ‖ξ‖ ^ 2) := by
          have h1 : ‖ξ - y‖ ^ 2 ≤ (‖ξ‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖ξ‖ - 1)]
        have hpos1 : (0 : ℝ) < 1 + ‖ξ - y‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
        have hpos2 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
        have hrpow : (3 * (1 + ‖ξ‖ ^ 2)) ^ (-(3 / 2 : ℝ)) ≤ ψReal (ξ - y) :=
          Real.rpow_le_rpow_of_nonpos hpos1 hsq (by norm_num)
        rw [Real.mul_rpow (by norm_num) hpos2.le] at hrpow
        exact mul_le_mul_of_nonneg_right hrpow (hχ₀_nonneg y)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hprod_int : Integrable (fun y ↦ ψReal (ξ - y) * χ₀ y) volume :=
      hχ_int.mono' ((hψReal_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hχ_int.aestronglyMeasurable) (.of_forall fun y ↦ by
          have hle1 : ψReal (ξ - y) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ - y‖]) (by norm_num)
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hχ₀_nonneg y))]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (hχ₀_nonneg y))
    have hint_le : (3 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (-(3 / 2 : ℝ)) ≤
        ∫ y, ψReal (ξ - y) * χ₀ y := by
      calc (3 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (-(3 / 2 : ℝ))
          = ∫ y, (3 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (-(3 / 2 : ℝ)) * χ₀ y := by
              rw [integral_const_mul, hχ₀_int, mul_one]
        _ ≤ ∫ y, ψReal (ξ - y) * χ₀ y := integral_mono (hχ_int.const_mul _) hprod_int hpt
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    have hconv_nonneg : 0 ≤ ∫ y, ψReal (ξ - y) * χ₀ y :=
      integral_nonneg fun y ↦ mul_nonneg (by positivity) (hχ₀_nonneg y)
    rw [norm_mul, hconv_eq, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.norm_of_nonneg hconv_nonneg]
    calc (3 : ℝ) ^ (-(3 / 2 : ℝ)) = (1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) *
          ((3 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (-(3 / 2 : ℝ))) := by
          rw [mul_left_comm, ← Real.rpow_add hpos]; norm_num
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((3 : ℝ) / 2) * ∫ y, ψReal (ξ - y) * χ₀ y :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
  exact not_memLp_two_of_forall_le_norm (by positivity) hlow ((Lp.memLp G).ae_eq hG_ae)

/-- **Counterexample 4 (`main.tex:531-533`).** For $n \ge 1$, the stated large-frequency heat-symbol
inequality $|\xi| |(\xi, \tau)|^2 \le C |P(\xi, \tau)|$ fails along the spatial slice $\tau = 0$,
where the left-hand side grows like $|\xi|^3$ while $|P(\xi, 0)| = |\xi|^2$. -/
theorem erratum_heat_symbol_exponent_two_false {n : ℕ} [NeZero n] :
    ¬ ∃ C > 0, ∃ R > 0, ∀ (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      R < Real.sqrt (‖ξ‖ ^ 2 + τ ^ 2) →
        ‖ξ‖ * (Real.sqrt (‖ξ‖ ^ 2 + τ ^ 2)) ^ 2 ≤ C * ‖heatSymbol ξ τ‖ := by
  rintro ⟨C, _, R, hR, hbound⟩
  let t : ℝ := max (R + 1) (C + 1)
  have htR : R < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have htC : C + 1 ≤ t := le_max_right _ _
  have ht_pos : 0 < t := hR.trans htR
  let ξ : EuclideanSpace ℝ (Fin n) := t • stdBasis n ⟨0, NeZero.pos n⟩
  have hnorm_ξ : ‖ξ‖ = t := by simp [ξ, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hsqrt : Real.sqrt (‖ξ‖ ^ 2 + (0 : ℝ) ^ 2) = t := by
    rw [hnorm_ξ, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq ht_pos.le]
  have hsym : ‖heatSymbol ξ 0‖ = t ^ 2 := by
    rw [heatSymbol_def, Complex.ofReal_zero, mul_zero, zero_add, hnorm_ξ, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg t)]
  have hineq := hbound ξ 0 (hsqrt.symm ▸ htR)
  rw [hsqrt, hnorm_ξ, hsym] at hineq
  linarith [le_of_mul_le_mul_right hineq (sq_pos_of_pos ht_pos)]

/-- **Counterexample 5 (`main.tex:535-537`, `lem: regularity for heat all of Rd`).** Assuming
$u \in H^2(\mathbb{R}^{n+1})$ and $(\partial_t - \Delta_x) u \in H^2(\mathbb{R}^{n+1})$ does not
imply $u \in H^{s+1}(\mathbb{R}^{n+1})$ for general $s \in \mathbb{R}$: taking $s = 5$ and applying
a Bessel potential of order $-(n + 1)/2 - 5$ to $\delta_0$ produces $u \in H^4 \subseteq H^2$ with
$(\partial_t - \Delta_x) u \in H^2$ yet $u \notin H^6$. -/
theorem erratum_heat_global_h2_false (n : ℕ) :
    ∃ (s : ℝ) (u : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ)),
      u.MemSobolev 2 2 ∧ ((heatPDO n).applyTempered u).MemSobolev 2 2 ∧
      ¬ u.MemSobolev (s + 1) 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) :=
    nontrivial_euclideanSpace_of_neZero (n + 1)
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
  let r : ℝ := -(((n + 1 : ℕ) : ℝ) / 2 + 5)
  let u : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ) :=
    TemperedDistribution.besselPotential _ ℂ r (TemperedDistribution.delta 0)
  have hiff (t : ℝ) : u.MemSobolev t 2 ↔ t < 5 := by
    rw [TemperedDistribution.memSobolev_besselPotential_iff,
      TemperedDistribution.memSobolev_delta_iff, hfin]
    dsimp only [r]; constructor <;> intro h <;> linarith
  have hu4 : u.MemSobolev 4 2 := (hiff 4).mpr (by norm_num)
  have hPu : ((heatPDO n).applyTempered u).MemSobolev 2 2 := by
    convert (heatPDO n).memSobolev_applyTempered hu4 using 2; norm_num
  exact ⟨5, u, hu4.mono (by norm_num), hPu, by rw [hiff]; norm_num⟩

/-! ### Part B: Intended-Domain Joint Non-Vacuity Witnesses -/

/-- **Non-vacuity witness for the Sobolev Embedding Theorem (`sobolevEmbeddingCLM`).** Exhibits a
nonzero function $f \in H^2(\mathbb{R}, \mathbb{C})$ (satisfying $2 > 1 + 1/2$) whose image in
$C_0^1(\mathbb{R}, \mathbb{C})$ under `sobolevEmbeddingCLM` is nonzero. -/
theorem nonvacuity_sobolev_embedding_witness :
    ∃ f : H^{2}(EuclideanSpace ℝ (Fin 1), ℂ),
      f ≠ 0 ∧ sobolevEmbeddingCLM (n := 1) (k := 1) (m := 2) (by norm_num) f ≠ 0 := by
  obtain ⟨φ₀, -, -, hφ₀_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens E1))
      (U := Metric.ball (0 : E1) 1) (n := ⊤) (μ := volume)
      Metric.isOpen_ball (Metric.nonempty_ball.mpr one_pos) (subset_univ _)
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens E1)) (n := ⊤)
    φ₀.hasCompactSupport (subset_univ _)
  let η : 𝓢(E1, ℂ) := testToSchwartz φ₀
  let χS : 𝓢(E1, ℂ) := testToSchwartz χ
  let f : H^{2}(E1, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM 2 2 η
  have hne : sobolevEmbeddingCLM (n := 1) (k := 1) (m := 2) (by norm_num) f ≠ 0 := fun h0 ↦ by
    have hrep := sobolevEmbeddingCLM_represents (n := 1) (k := 1) (m := 2) (by norm_num) f χS
    rw [h0, SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.coe_apply] at hrep
    simp only [C0kSpace.coe_zero, Pi.zero_apply, mul_zero, integral_zero] at hrep
    have h1 : ∫ x : E1, χS x • η x = (1 : ℂ) := by
      have hfun : (fun x : E1 ↦ χS x • η x) = fun x ↦ ((φ₀ x : ℝ) : ℂ) := funext fun x ↦ by
        rw [testToSchwartz_apply, testToSchwartz_apply, smul_eq_mul]
        by_cases hx : x ∈ tsupport (φ₀ : E1 → ℝ)
        · rw [subset_of_mem_nhdsSet hχ1 hx, Complex.ofReal_one, one_mul]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      rw [hfun, integral_complex_ofReal (fun x : E1 ↦ φ₀ x), hφ₀_int, Complex.ofReal_one]
    exact one_ne_zero (h1.symm.trans hrep)
  exact ⟨f, fun hf0 ↦ hne (by simp [hf0]), hne⟩

/-- **Non-vacuity witness for the Elliptic Regularity Theorem (`elliptic_regularity_local` and
`harmonic_distribution_is_smooth`).** On the open unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$,
the non-constant affine harmonic distribution $u(x_1, x_2) = x_1$ is nonzero, satisfies
$\Delta u = 0$, and jointly satisfies all hypotheses and conclusions of `elliptic_regularity_local`
and `harmonic_distribution_is_smooth`. -/
theorem nonvacuity_elliptic_regularity_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
    ∃ u : 𝓓'(Ω, ℂ),
      u ≠ 0 ∧ (laplacianPDO 2).IsElliptic ∧ (laplacianPDO 2).applyDistr Ω u = 0 ∧
      (∀ s : ℝ, Distribution.MemLocalSobolev Ω s ((laplacianPDO 2).applyDistr Ω u) ∧
        Distribution.MemLocalSobolev Ω (s + (2 : ℕ)) u) ∧
      ∃ g : EuclideanSpace ℝ (Fin 2) → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) g Ω ∧ u = Distribution.ofFun Ω g volume ⊤ := by
  intro Ω
  let L₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let g₀ : E2 → ℂ := fun x ↦ (L₀ x : ℂ)
  have hg₀_smooth : ContDiff ℝ (⊤ : ℕ∞) g₀ := Complex.ofRealCLM.contDiff.comp L₀.contDiff
  have hg₀_loc : LocallyIntegrableOn g₀ Ω volume :=
    (hg₀_smooth.continuous.locallyIntegrable (μ := volume)).locallyIntegrableOn Ω
  have hc1_loc : LocallyIntegrableOn (fun _ : E2 ↦ (1 : ℂ)) Ω volume :=
    locallyIntegrableOn_const (1 : ℂ)
  let u₁ : 𝓓'(Ω, ℂ) := Distribution.ofFun Ω (fun _ : E2 ↦ (1 : ℂ)) volume ⊤
  let u : 𝓓'(Ω, ℂ) := Distribution.ofFun Ω g₀ volume ⊤
  have hu_eq : u = Distribution.smulLeftCLM (L₀.contDiff : ContDiff ℝ (⊤ : ℕ∞) L₀) u₁ := by
    dsimp only [u, u₁]
    rw [Distribution.smulLeftCLM_ofFun (L₀.contDiff : ContDiff ℝ (⊤ : ℕ∞) L₀) hc1_loc]
    congr 1; ext x; simp [g₀, Complex.real_smul]
  have hderiv_u₁ (v : E2) : (∂_{v} u₁ : 𝓓'(Ω, ℂ)) = 0 := by
    ext φ; rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hc1_loc]
    have hint : ∫ x : E2, (∂_{v} φ : 𝓓(Ω, ℝ)) x • (1 : ℂ) = 0 := by
      have hfun : (fun x : E2 ↦ (∂_{v} φ : 𝓓(Ω, ℝ)) x • (1 : ℂ)) =
          fun x ↦ ((lineDeriv ℝ (φ : E2 → ℝ) x v : ℝ) : ℂ) :=
        funext fun x ↦ by rw [TestFunction.lineDerivOp_apply, Complex.real_smul, mul_one]
      rw [hfun, integral_complex_ofReal (fun x : E2 ↦ lineDeriv ℝ (φ : E2 → ℝ) x v),
        TestFunction.integral_lineDeriv_eq_zero φ v, Complex.ofReal_zero]
    rw [hint, neg_zero]; rfl
  have hlap : (laplacianPDO 2).applyDistr Ω u = 0 := by
    rw [ConstCoeffPDO.applyDistr_apply]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [laplacianPDO_coeff]; split_ifs with hα
    · obtain ⟨i, rfl⟩ := hα
      have h2 : (Pi.single i 2 : MultiIndex 2) = Pi.single i 1 + Pi.single i 1 := by
        ext j; by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      rw [one_smul, h2, partialDerivDistrCLM_add, partialDerivDistrCLM_single_one,
        partialDerivDistrCLM_single_one, hu_eq,
        Distribution.lineDerivOp_smulLeftCLM_clm L₀ u₁ (stdBasis 2 i), hderiv_u₁, map_zero,
        add_zero]
      change ∂_{stdBasis 2 i} (L₀ (stdBasis 2 i) • u₁) = 0
      rw [LineDeriv.lineDerivOp_smul, hderiv_u₁, smul_zero]
    · simp
  have hu_ne : u ≠ 0 := by
    let c₀ : E2 := (1 / 2 : ℝ) • stdBasis 2 0
    let Upos : Set E2 := Metric.ball c₀ (1 / 4)
    have hUpos_sub : Upos ⊆ (Ω : Set E2) := fun x hx ↦ by
      change x ∈ Metric.ball (0 : E2) 1; rw [Metric.mem_ball, dist_zero_right]
      have hdist : ‖x - c₀‖ < 1 / 4 := by simpa [Upos, Metric.mem_ball, dist_eq_norm] using hx
      have hc₀ : ‖c₀‖ = 1 / 2 := by simp [c₀, norm_smul]
      linarith [norm_sub_norm_le x c₀]
    obtain ⟨φpos, hφpos_supp, hφpos_nonneg, hφpos_int⟩ :=
      TestFunction.exists_nonneg_integral_eq_one (Ω := Ω) (n := ⊤) (μ := volume)
        Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num)) hUpos_sub
    intro hu0
    have heval : u φpos = 0 := by simp [hu0]
    rw [Distribution.ofFun_apply hg₀_loc] at heval
    have hre : ∫ x : E2, φpos x * L₀ x = 0 := by
      have hc : ∫ x : E2, φpos x • g₀ x = ((∫ x : E2, φpos x * L₀ x : ℝ) : ℂ) := by
        have hfun : (fun x : E2 ↦ φpos x • g₀ x) = fun x ↦ ((φpos x * L₀ x : ℝ) : ℂ) :=
          funext fun x ↦ by simp [g₀, Complex.real_smul]
        rw [hfun, integral_complex_ofReal (fun x : E2 ↦ φpos x * L₀ x)]
      exact Complex.ofReal_eq_zero.mp (hc.symm.trans heval)
    have hφ_int : Integrable (φpos : E2 → ℝ) volume :=
      φpos.contDiff.continuous.integrable_of_hasCompactSupport φpos.hasCompactSupport
    have hprod_int : Integrable (fun x : E2 ↦ φpos x * L₀ x) volume :=
      (φpos.contDiff.continuous.mul L₀.continuous).integrable_of_hasCompactSupport
        (φpos.hasCompactSupport.mul_right)
    have hpt (x : E2) : (1 / 4 : ℝ) * φpos x ≤ φpos x * L₀ x := by
      by_cases hx : x ∈ tsupport (φpos : E2 → ℝ)
      · have hxB : ‖x - c₀‖ < 1 / 4 := by
          simpa [Upos, Metric.mem_ball, dist_eq_norm] using hφpos_supp hx
        have hc₀0 : c₀ 0 = 1 / 2 := by dsimp only [c₀]; rw [stdBasis_def]; simp [PiLp.smul_apply]
        have hcoord : |x 0 - 1 / 2| ≤ ‖x - c₀‖ := by
          simpa [hc₀0, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c₀) 0
        have hx0 : (1 / 4 : ℝ) ≤ L₀ x := by
          change (1 / 4 : ℝ) ≤ x 0; linarith [(abs_le.mp (hcoord.trans hxB.le)).1]
        nlinarith [hφpos_nonneg x]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hpos : (1 / 4 : ℝ) ≤ ∫ x : E2, φpos x * L₀ x := by
      calc (1 / 4 : ℝ) = ∫ x : E2, (1 / 4 : ℝ) * φpos x := by
            rw [integral_const_mul, hφpos_int, mul_one]
        _ ≤ ∫ x : E2, φpos x * L₀ x := integral_mono (hφ_int.const_mul _) hprod_int hpt
    linarith
  refine ⟨u, hu_ne, laplacianPDO_isElliptic 2, hlap, fun s ↦ ?_,
    harmonic_distribution_is_smooth hlap⟩
  have hLu_mem : Distribution.MemLocalSobolev Ω s ((laplacianPDO 2).applyDistr Ω u) := by
    rw [hlap]; exact Distribution.MemLocalSobolev.zero Ω s
  exact ⟨hLu_mem, elliptic_regularity_local (laplacianPDO_isElliptic 2) hLu_mem⟩

end Papers.arxiv_2606_14994
