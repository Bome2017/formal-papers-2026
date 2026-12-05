module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import «Papers».arxiv_2606_26065.Defs

import PaperLib.Analysis.OperatorIdeal.BirmanSolomyakSobolev.Cwikel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import «Papers».arxiv_2606_26065.SchattenFlattenings

/-!
# Continuous Soft-Incidence Flattenings

Formalizes Section 2.2 of `arXiv:2606.26065` ("Localized Centered Second-Chaos Operators"):
soft-incidence Schur fiber estimates, continuous operator-norm bounds
for the four oriented flattenings, common Hilbert--Schmidt norm bounds, and Schatten
$\mathcal{S}_r$ interpolation.

## Main declarations

* `Papers.arxiv_2606_26065.softSchur_F1_fiber_bound`,
  `Papers.arxiv_2606_26065.softSchur_F2_fiber_bound`,
  `Papers.arxiv_2606_26065.softSchur_F3_first_fiber_bound`,
  `Papers.arxiv_2606_26065.softSchur_F3_second_fiber_bound`: soft-incidence Schur fiber bounds
  (`\eqref{eq:schur-F1-fiber}`--`\eqref{eq:schur-F3-second}`).
* `Papers.arxiv_2606_26065.modelKernel`, `Papers.arxiv_2606_26065.modelF1`,
  `Papers.arxiv_2606_26065.modelF2`, `Papers.arxiv_2606_26065.modelF3`,
  `Papers.arxiv_2606_26065.modelF4`: model four-linear kernel (`\eqref{eq:model-kernel}`) and its
  four oriented integral flattenings.
* `Papers.arxiv_2606_26065.opNorm_modelF1_le`, `Papers.arxiv_2606_26065.opNorm_modelF2_le`,
  `Papers.arxiv_2606_26065.opNorm_modelF3_add_F4_le`: continuous operator-norm bounds
  (`\eqref{eq:opF1}`--`\eqref{eq:opF34}`).
* `Papers.arxiv_2606_26065.hilbertSchmidtNorm_modelF_le`: common Hilbert--Schmidt bound
  (`\eqref{eq:HS}`).
* `Papers.arxiv_2606_26065.schatten_modelF1_le`, `Papers.arxiv_2606_26065.schatten_modelF2_le`,
  `Papers.arxiv_2606_26065.schatten_modelF3_add_F4_le`: Schatten $\mathcal{S}_r$ flattening
  bounds (`\eqref{eq:Sr1}`--`\eqref{eq:Sr34}`).

## Source correspondence

Formalizes Section 2.2 (`\label{lem:soft-schur}`--`\label{prop:Schatten}`) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_26065

/-! ### 1. Cutoff Bounds, Scaling, and Soft-Incidence Schur Fibers -/

private lemma rhoScale_sq_le_nine {d : ℕ} (cs : CutoffSystem d) (jN : ℕ) (ξ : FreqSpace d) :
    rhoScale cs jN ξ ^ 2 ≤ 9 := by
  have h := cs.linfty_bound ((dyadicScale jN)⁻¹ • ξ) 0 0
  have h1 : |cs.rho ((dyadicScale jN)⁻¹ • ξ)| ≤ 3 := by
    linarith [abs_nonneg (cs.chiIn 0), abs_nonneg (cs.chiOut 0)]
  rw [rhoScale_apply, ← sq_abs]; nlinarith [abs_nonneg (cs.rho ((dyadicScale jN)⁻¹ • ξ))]

private lemma chiInScale_sq_le_nine {d : ℕ} (cs : CutoffSystem d) (jQ : ℕ) (q : FreqSpace d) :
    chiInScale cs jQ q ^ 2 ≤ 9 := by
  have h := cs.linfty_bound 0 ((dyadicScale jQ)⁻¹ • q) 0
  have h1 : |cs.chiIn ((dyadicScale jQ)⁻¹ • q)| ≤ 3 := by
    linarith [abs_nonneg (cs.rho 0), abs_nonneg (cs.chiOut 0)]
  rw [chiInScale_apply, ← sq_abs]; nlinarith [abs_nonneg (cs.chiIn ((dyadicScale jQ)⁻¹ • q))]

private lemma chiOutScale_sq_le_nine {d : ℕ} (cs : CutoffSystem d) (jM : ℕ) (n : FreqSpace d) :
    chiOutScale cs jM n ^ 2 ≤ 9 := by
  have h := cs.linfty_bound 0 0 ((dyadicScale jM)⁻¹ • n)
  have h1 : |cs.chiOut ((dyadicScale jM)⁻¹ • n)| ≤ 3 := by
    linarith [abs_nonneg (cs.rho 0), abs_nonneg (cs.chiIn 0)]
  rw [chiOutScale_apply, ← sq_abs]; nlinarith [abs_nonneg (cs.chiOut ((dyadicScale jM)⁻¹ • n))]

private lemma integrable_inv_smul_sq {d : ℕ} {f : FreqSpace d → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (j : ℕ) :
    Integrable (fun x : FreqSpace d ↦ f ((dyadicScale j)⁻¹ • x) ^ 2) volume :=
  (((hf_cont.pow 2).integrable_of_hasCompactSupport (hf_supp.mono' fun _ hx ↦ subset_tsupport _
    (by simp only [Function.mem_support, Pi.pow_apply, ne_eq, sq_eq_zero_iff] at hx
        exact hx))).comp_smul (inv_ne_zero (dyadicScale_pos j).ne'))

private lemma integral_inv_smul_sq {d : ℕ} (f : FreqSpace d → ℝ) (j : ℕ) :
    ∫ x : FreqSpace d, f ((dyadicScale j)⁻¹ • x) ^ 2 ∂volume =
      (dyadicScale j) ^ (d : ℝ) * ∫ u : FreqSpace d, f u ^ 2 ∂volume := by
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun u : FreqSpace d ↦ f u ^ 2)
    (dyadicScale_pos j).le, finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_natCast]

private lemma softSchur_threeLeg_helper {d : ℕ} (cs : CutoffSystem d) {χ : FreqSpace d → ℝ}
    (hχ_cont : Continuous χ) (hχ_supp : HasCompactSupport χ) (sk : SoftIncidenceKernel d)
    (jN jX : ℕ) (shift : FreqSpace d → FreqSpace d → FreqSpace d → FreqSpace d) :
    ∫ p : FreqSpace d × FreqSpace d × FreqSpace d,
      |sk.kernel p.1| * cs.rho ((dyadicScale jN)⁻¹ • p.2.1) ^ 2 *
        χ ((dyadicScale jX)⁻¹ • p.2.2) ^ 2 *
        cs.rho ((dyadicScale jN)⁻¹ • shift p.1 p.2.1 p.2.2) ^ 2 ∂volume ≤
      (9 * (∫ u : FreqSpace d, cs.rho u ^ 2 ∂volume) * (∫ x : FreqSpace d, χ x ^ 2 ∂volume)) *
        (∫ z, |sk.kernel z| ∂volume) * (dyadicScale jN) ^ (d : ℝ) *
        (dyadicScale jX) ^ (d : ℝ) := by
  have h_dom : Integrable (fun p : FreqSpace d × FreqSpace d × FreqSpace d ↦
      9 * (|sk.kernel p.1| * (cs.rho ((dyadicScale jN)⁻¹ • p.2.1) ^ 2 *
        χ ((dyadicScale jX)⁻¹ • p.2.2) ^ 2))) volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (sk.integrable.abs.mul_prod
      ((integrable_inv_smul_sq cs.smooth_rho.continuous cs.compactSupport_rho jN).mul_prod
        (integrable_inv_smul_sq hχ_cont hχ_supp jX))).const_mul 9
  calc _ ≤ ∫ p : FreqSpace d × FreqSpace d × FreqSpace d,
          9 * (|sk.kernel p.1| * (cs.rho ((dyadicScale jN)⁻¹ • p.2.1) ^ 2 *
            χ ((dyadicScale jX)⁻¹ • p.2.2) ^ 2)) ∂volume := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) h_dom
          (.of_forall fun p ↦ ?_)
        have h9 : cs.rho ((dyadicScale jN)⁻¹ • shift p.1 p.2.1 p.2.2) ^ 2 ≤ 9 := by
          simpa only [rhoScale_apply] using rhoScale_sq_le_nine cs jN _
        have hbase : 0 ≤ |sk.kernel p.1| * cs.rho ((dyadicScale jN)⁻¹ • p.2.1) ^ 2 *
            χ ((dyadicScale jX)⁻¹ • p.2.2) ^ 2 := by positivity
        nlinarith
    _ = 9 * ((∫ z, |sk.kernel z| ∂volume) *
          ((∫ ℓ, cs.rho ((dyadicScale jN)⁻¹ • ℓ) ^ 2 ∂volume) *
            (∫ x, χ ((dyadicScale jX)⁻¹ • x) ^ 2 ∂volume))) := by
        rw [integral_const_mul, Measure.volume_eq_prod, Measure.volume_eq_prod,
          integral_prod_mul (fun z : FreqSpace d ↦ |sk.kernel z|)
            (fun r : FreqSpace d × FreqSpace d ↦
              cs.rho ((dyadicScale jN)⁻¹ • r.1) ^ 2 * χ ((dyadicScale jX)⁻¹ • r.2) ^ 2),
          integral_prod_mul (fun ℓ : FreqSpace d ↦ cs.rho ((dyadicScale jN)⁻¹ • ℓ) ^ 2)
            (fun x : FreqSpace d ↦ χ ((dyadicScale jX)⁻¹ • x) ^ 2)]
    _ = _ := by rw [integral_inv_smul_sq, integral_inv_smul_sq]; ring

/-- Soft-incidence Schur fiber bound for the `F₁` orientation `\eqref{eq:schur-F1-fiber}`
(Lemma `lem:soft-schur`). -/
theorem softSchur_F1_fiber_bound {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sk : SoftIncidenceKernel d) (jN jQ : ℕ) (n : FreqSpace d),
      ∫ p : FreqSpace d × FreqSpace d × FreqSpace d,
        |sk.kernel p.1| * rhoScale cs jN p.2.1 ^ 2 * chiInScale cs jQ p.2.2 ^ 2 *
          rhoScale cs jN (n - p.2.2 - p.2.1 - p.1) ^ 2 ∂volume ≤
        C * (∫ z, |sk.kernel z| ∂volume) *
          (dyadicScale jN) ^ (d : ℝ) * (dyadicScale jQ) ^ (d : ℝ) := by
  have := integral_nonneg (μ := volume) fun u : FreqSpace d ↦ sq_nonneg (cs.rho u)
  have := integral_nonneg (μ := volume) fun x : FreqSpace d ↦ sq_nonneg (cs.chiIn x)
  refine ⟨9 * (∫ u, cs.rho u ^ 2 ∂volume) * (∫ x, cs.chiIn x ^ 2 ∂volume), by positivity,
    fun sk jN jQ n ↦ ?_⟩
  simp only [rhoScale_apply, chiInScale_apply]
  exact softSchur_threeLeg_helper cs cs.smooth_chiIn.continuous
    cs.compactSupport_chiIn sk jN jQ fun z ℓ q ↦ n - q - ℓ - z

/-- Soft-incidence Schur fiber bound for the `F₂` orientation `\eqref{eq:schur-F2-fiber}`
(Lemma `lem:soft-schur`). -/
theorem softSchur_F2_fiber_bound {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sk : SoftIncidenceKernel d) (jN jM : ℕ) (q : FreqSpace d),
      ∫ p : FreqSpace d × FreqSpace d × FreqSpace d,
        |sk.kernel p.1| * rhoScale cs jN p.2.1 ^ 2 * chiOutScale cs jM p.2.2 ^ 2 *
          rhoScale cs jN (p.2.2 - q - p.2.1 - p.1) ^ 2 ∂volume ≤
        C * (∫ z, |sk.kernel z| ∂volume) *
          (dyadicScale jN) ^ (d : ℝ) * (dyadicScale jM) ^ (d : ℝ) := by
  have := integral_nonneg (μ := volume) fun u : FreqSpace d ↦ sq_nonneg (cs.rho u)
  have := integral_nonneg (μ := volume) fun y : FreqSpace d ↦ sq_nonneg (cs.chiOut y)
  refine ⟨9 * (∫ u, cs.rho u ^ 2 ∂volume) * (∫ y, cs.chiOut y ^ 2 ∂volume), by positivity,
    fun sk jN jM q ↦ ?_⟩
  simp only [rhoScale_apply, chiOutScale_apply]
  exact softSchur_threeLeg_helper cs cs.smooth_chiOut.continuous
    cs.compactSupport_chiOut sk jN jM fun z ℓ n ↦ n - q - ℓ - z

/-- First soft-incidence Schur fiber bound for `F₃` `\eqref{eq:schur-F3-first}`
(Lemma `lem:soft-schur`). -/
theorem softSchur_F3_first_fiber_bound {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sk : SoftIncidenceKernel d) (jN jQ : ℕ) (η n : FreqSpace d),
      ∫ p : FreqSpace d × FreqSpace d,
        |sk.kernel p.1| * chiInScale cs jQ p.2 ^ 2 *
          rhoScale cs jN (n - p.2 - η - p.1) ^ 2 ∂volume ≤
        C * (∫ z, |sk.kernel z| ∂volume) * (dyadicScale jQ) ^ (d : ℝ) := by
  let iin : ℝ := ∫ x : FreqSpace d, cs.chiIn x ^ 2 ∂volume
  have hiin : 0 ≤ iin := integral_nonneg (μ := volume) fun _ ↦ sq_nonneg _
  refine ⟨9 * iin, by positivity, fun sk jN jQ η n ↦ ?_⟩
  simp only [rhoScale_apply, chiInScale_apply]
  have h_dom : Integrable (fun p : FreqSpace d × FreqSpace d ↦
      9 * (|sk.kernel p.1| * cs.chiIn ((dyadicScale jQ)⁻¹ • p.2) ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact (sk.integrable.abs.mul_prod
      (integrable_inv_smul_sq cs.smooth_chiIn.continuous cs.compactSupport_chiIn jQ)).const_mul 9
  calc _ ≤ ∫ p : FreqSpace d × FreqSpace d,
          9 * (|sk.kernel p.1| * cs.chiIn ((dyadicScale jQ)⁻¹ • p.2) ^ 2) ∂volume := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) h_dom
          (.of_forall fun p ↦ ?_)
        have h9 : cs.rho ((dyadicScale jN)⁻¹ • (n - p.2 - η - p.1)) ^ 2 ≤ 9 := by
          simpa only [rhoScale_apply] using rhoScale_sq_le_nine cs jN _
        have hbase : 0 ≤ |sk.kernel p.1| * cs.chiIn ((dyadicScale jQ)⁻¹ • p.2) ^ 2 := by positivity
        nlinarith
    _ = _ := by
        rw [integral_const_mul, Measure.volume_eq_prod,
          integral_prod_mul (fun z : FreqSpace d ↦ |sk.kernel z|)
            (fun q : FreqSpace d ↦ cs.chiIn ((dyadicScale jQ)⁻¹ • q) ^ 2),
          integral_inv_smul_sq]; dsimp only [iin]; ring

/-- Second soft-incidence Schur fiber bound for `F₃` `\eqref{eq:schur-F3-second}`
(Lemma `lem:soft-schur`). -/
theorem softSchur_F3_second_fiber_bound {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (jN jM : ℕ) (ℓ q z : FreqSpace d),
      ∫ η : FreqSpace d,
        rhoScale cs jN η ^ 2 * chiOutScale cs jM (ℓ + q + η + z) ^ 2 ∂volume ≤
        C * (dyadicScale jM) ^ (d : ℝ) := by
  let iout : ℝ := ∫ y : FreqSpace d, cs.chiOut y ^ 2 ∂volume
  have hiout : 0 ≤ iout := integral_nonneg (μ := volume) fun _ ↦ sq_nonneg _
  refine ⟨9 * iout, by positivity, fun jN jM ℓ q z ↦ ?_⟩
  simp only [rhoScale_apply, chiOutScale_apply]
  have h_dom : Integrable (fun η : FreqSpace d ↦
      9 * cs.chiOut ((dyadicScale jM)⁻¹ • (η + (ℓ + q + z))) ^ 2) volume :=
    ((integrable_inv_smul_sq cs.smooth_chiOut.continuous
      cs.compactSupport_chiOut jM).comp_add_right (ℓ + q + z)).const_mul 9
  calc _ ≤ ∫ η : FreqSpace d,
          9 * cs.chiOut ((dyadicScale jM)⁻¹ • (η + (ℓ + q + z))) ^ 2 ∂volume := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) h_dom
          (.of_forall fun η ↦ ?_)
        dsimp only
        have h9 : cs.rho ((dyadicScale jN)⁻¹ • η) ^ 2 ≤ 9 := by
          simpa only [rhoScale_apply] using rhoScale_sq_le_nine cs jN η
        have harg : ℓ + q + η + z = η + (ℓ + q + z) := by abel_nf
        rw [harg]
        exact mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
    _ = _ := by
        rw [integral_const_mul, integral_add_right_eq_self
          (fun η : FreqSpace d ↦ cs.chiOut ((dyadicScale jM)⁻¹ • η) ^ 2) (ℓ + q + z),
          integral_inv_smul_sq]; dsimp only [iout]; ring

/-- Exchanged high-frequency Schur fiber bound for `F₁` (Lemma `lem:soft-schur`). -/
theorem softSchur_F1_fiber_bound_swap {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sk : SoftIncidenceKernel d) (jN jQ : ℕ) (n : FreqSpace d),
      ∫ p : FreqSpace d × FreqSpace d × FreqSpace d,
        |sk.kernel p.1| * rhoScale cs jN p.2.1 ^ 2 * chiInScale cs jQ p.2.2 ^ 2 *
          rhoScale cs jN (n - p.2.2 - p.1 - p.2.1) ^ 2 ∂volume ≤
        C * (∫ z, |sk.kernel z| ∂volume) *
          (dyadicScale jN) ^ (d : ℝ) * (dyadicScale jQ) ^ (d : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := softSchur_F1_fiber_bound cs
  refine ⟨C, hC0, fun sk jN jQ n ↦ (le_of_eq ?_).trans (hC sk jN jQ n)⟩
  refine integral_congr_ae (.of_forall fun p ↦ ?_); abel_nf

/-- Exchanged high-frequency Schur fiber bound for `F₂` (Lemma `lem:soft-schur`). -/
theorem softSchur_F2_fiber_bound_swap {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sk : SoftIncidenceKernel d) (jN jM : ℕ) (q : FreqSpace d),
      ∫ p : FreqSpace d × FreqSpace d × FreqSpace d,
        |sk.kernel p.1| * rhoScale cs jN p.2.1 ^ 2 * chiOutScale cs jM p.2.2 ^ 2 *
          rhoScale cs jN (p.2.2 - q - p.1 - p.2.1) ^ 2 ∂volume ≤
        C * (∫ z, |sk.kernel z| ∂volume) *
          (dyadicScale jN) ^ (d : ℝ) * (dyadicScale jM) ^ (d : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := softSchur_F2_fiber_bound cs
  refine ⟨C, hC0, fun sk jN jM q ↦ (le_of_eq ?_).trans (hC sk jN jM q)⟩
  refine integral_congr_ae (.of_forall fun p ↦ ?_); abel_nf

/-- Exchanged high-frequency first Schur fiber bound for `F₄` (Lemma `lem:soft-schur`). -/
theorem softSchur_F4_first_fiber_bound {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sk : SoftIncidenceKernel d) (jN jQ : ℕ) (ℓ n : FreqSpace d),
      ∫ p : FreqSpace d × FreqSpace d,
        |sk.kernel p.1| * chiInScale cs jQ p.2 ^ 2 *
          rhoScale cs jN (n - p.2 - ℓ - p.1) ^ 2 ∂volume ≤
        C * (∫ z, |sk.kernel z| ∂volume) * (dyadicScale jQ) ^ (d : ℝ) :=
  softSchur_F3_first_fiber_bound cs

/-- Exchanged high-frequency second Schur fiber bound for `F₄` (Lemma `lem:soft-schur`). -/
theorem softSchur_F4_second_fiber_bound {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (jN jM : ℕ) (η q z : FreqSpace d),
      ∫ ℓ : FreqSpace d,
        rhoScale cs jN ℓ ^ 2 * chiOutScale cs jM (ℓ + q + η + z) ^ 2 ∂volume ≤
        C * (dyadicScale jM) ^ (d : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := softSchur_F3_second_fiber_bound cs
  refine ⟨C, hC0, fun jN jM η q z ↦ (le_of_eq ?_).trans (hC jN jM η q z)⟩
  refine integral_congr_ae (.of_forall fun ℓ ↦ ?_); abel_nf

/-! ### 2. Model Kernel, Flattenings, Operator-Norm, and Hilbert--Schmidt Bounds -/

/-- Two-variable frequency `L²(ℝ^d × ℝ^d)` space. -/
abbrev L2Freq2 (d : ℕ) := Lp ℝ 2 (volume : Measure (FreqSpace d × FreqSpace d))

/-- Three-variable frequency `L²(ℝ^d × ℝ^d × ℝ^d)` space. -/
abbrev L2Freq3 (d : ℕ) := Lp ℝ 2 (volume : Measure (FreqSpace d × FreqSpace d × FreqSpace d))

/-- Model four-linear kernel `H(ℓ, η, q, n) = A_N ρ_N(ℓ) ρ_N(η) χ_Q(q) χ_M(n) k(n - q - ℓ - η)`
(`\eqref{eq:model-kernel}`). -/
def modelKernel (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (jN jQ jM : ℕ) (x : JointFreq d) : ℝ :=
  aN * rhoScale cs jN x.1 * rhoScale cs jN x.2.1 *
    chiInScale cs jQ x.2.2.1 * chiOutScale cs jM x.2.2.2 *
    sk.kernel (x.2.2.2 - x.2.2.1 - x.1 - x.2.1)

/-- Definitional expansion of `modelKernel`. -/
lemma modelKernel_def (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (jN jQ jM : ℕ) :
    modelKernel d aN cs sk jN jQ jM = fun x : JointFreq d ↦
      aN * rhoScale cs jN x.1 * rhoScale cs jN x.2.1 *
        chiInScale cs jQ x.2.2.1 * chiOutScale cs jM x.2.2.2 *
        sk.kernel (x.2.2.2 - x.2.2.1 - x.1 - x.2.1) := by
  unfold modelKernel; rfl

/-- Evaluation of `modelKernel`. -/
@[simp, grind =]
lemma modelKernel_apply (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (jN jQ jM : ℕ) (x : JointFreq d) :
    modelKernel d aN cs sk jN jQ jM x =
      aN * rhoScale cs jN x.1 * rhoScale cs jN x.2.1 *
        chiInScale cs jQ x.2.2.1 * chiOutScale cs jM x.2.2.2 *
        sk.kernel (x.2.2.2 - x.2.2.1 - x.1 - x.2.1) := by
  unfold modelKernel; rfl

private lemma measurePreserving_prodAssoc {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [SFinite ν] [SFinite ρ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × (β × γ))
      ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) := by
  refine ⟨MeasurableEquiv.prodAssoc.measurable,
    Measure.ext_of_lintegral _ fun (g : α × (β × γ) → ℝ≥0∞) hg ↦ ?_⟩
  rw [lintegral_map hg MeasurableEquiv.prodAssoc.measurable,
    lintegral_prod (fun z ↦ g (MeasurableEquiv.prodAssoc z))
      (hg.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable,
    lintegral_prod g hg.aemeasurable,
    lintegral_prod (fun x : α × β ↦ ∫⁻ y : γ, g (MeasurableEquiv.prodAssoc (x, y)) ∂ρ)
      (Measurable.lintegral_prod_right'
        (hg.comp MeasurableEquiv.prodAssoc.measurable)).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have hga : Measurable (fun p : β × γ ↦ g (a, p.1, p.2)) :=
    hg.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  rw [lintegral_prod _ hga.aemeasurable]; rfl

private def perm1Equiv (d : ℕ) :
    FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) ≃ᵐ JointFreq d :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc))

private def perm2Equiv (d : ℕ) :
    FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) ≃ᵐ JointFreq d :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm))))

private def perm4Equiv (d : ℕ) :
    (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) ≃ᵐ JointFreq d :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc))

private def perm3Equiv (d : ℕ) :
    (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) ≃ᵐ JointFreq d :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)))))

private lemma perm4Equiv_apply (d : ℕ)
    (p : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d)) :
    perm4Equiv d p = (p.1.1, p.2.1, p.2.2, p.1.2) := by
  rcases p with ⟨⟨ℓ, n⟩, ⟨η, q⟩⟩; rfl

private lemma perm3Equiv_apply (d : ℕ)
    (p : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d)) :
    perm3Equiv d p = (p.2.1, p.1.1, p.2.2, p.1.2) := by
  rcases p with ⟨⟨η, n⟩, ⟨ℓ, q⟩⟩; rfl

private lemma measurePreserving_perm1 (d : ℕ) : MeasurePreserving (perm1Equiv d) volume volume := by
  simp only [Measure.volume_eq_prod, perm1Equiv]
  exact Measure.measurePreserving_swap.trans ((measurePreserving_prodAssoc _ _ _).trans
    ((MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _)))

private lemma measurePreserving_perm2 (d : ℕ) : MeasurePreserving (perm2Equiv d) volume volume := by
  simp only [Measure.volume_eq_prod, perm2Equiv]
  exact Measure.measurePreserving_swap.trans ((measurePreserving_prodAssoc _ _ _).trans
    ((MeasurePreserving.id _).prod ((measurePreserving_prodAssoc _ _ _).trans
      ((MeasurePreserving.id _).prod Measure.measurePreserving_swap))))

private lemma measurePreserving_perm4 (d : ℕ) : MeasurePreserving (perm4Equiv d) volume volume := by
  simp only [Measure.volume_eq_prod, perm4Equiv]
  exact (measurePreserving_prodAssoc _ _ _).trans ((MeasurePreserving.id _).prod
    (Measure.measurePreserving_swap.trans (measurePreserving_prodAssoc _ _ _)))

private lemma measurePreserving_perm3 (d : ℕ) : MeasurePreserving (perm3Equiv d) volume volume := by
  simp only [Measure.volume_eq_prod, perm3Equiv]
  exact Measure.measurePreserving_swap.trans ((measurePreserving_prodAssoc _ _ _).trans
    ((MeasurePreserving.id _).prod (Measure.measurePreserving_swap.trans
      ((measurePreserving_prodAssoc _ _ _).trans
        ((MeasurePreserving.id _).prod Measure.measurePreserving_swap)))))

private def shearEtaEquiv (d : ℕ) : JointFreq d ≃ᵐ JointFreq d where
  toFun x := (x.1, x.2.2.2 - x.2.2.1 - x.1 - x.2.1, x.2.2.1, x.2.2.2)
  invFun x := (x.1, x.2.2.2 - x.2.2.1 - x.1 - x.2.1, x.2.2.1, x.2.2.2)
  left_inv x := by refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; abel_nf
  right_inv x := by refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; abel_nf
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma measurePreserving_shearEtaEquiv (d : ℕ) :
    MeasurePreserving (shearEtaEquiv d) volume volume := by
  refine ⟨(shearEtaEquiv d).measurable,
    Measure.ext_of_lintegral _ fun (g : JointFreq d → ℝ≥0∞) hg ↦ ?_⟩
  rw [lintegral_map hg (shearEtaEquiv d).measurable]; simp only [Measure.volume_eq_prod]
  rw [lintegral_prod g hg.aemeasurable, lintegral_prod (fun z ↦ g ((shearEtaEquiv d) z))
    (hg.comp (shearEtaEquiv d).measurable).aemeasurable]
  refine lintegral_congr fun ℓ ↦ ?_
  rw [lintegral_prod_symm (f := fun r : FreqSpace d × FreqSpace d × FreqSpace d ↦
      g ((shearEtaEquiv d) (ℓ, r)))
      (hg.comp ((shearEtaEquiv d).measurable.comp
        (measurable_const.prodMk measurable_id))).aemeasurable,
    lintegral_prod_symm (f := fun r : FreqSpace d × FreqSpace d × FreqSpace d ↦ g (ℓ, r))
      (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  refine lintegral_congr fun (p : FreqSpace d × FreqSpace d) ↦ ?_
  simp only [shearEtaEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  exact lintegral_sub_left_eq_self (fun z ↦ g (ℓ, z, p.1, p.2)) (p.2 - p.1 - ℓ)

private lemma memLp_modelKernel_and_integral_sq {d : ℕ} (aN : ℝ) (cs : CutoffSystem d)
    (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ) :
    MemLp (modelKernel d aN cs sk jN jQ jM) 2 volume ∧
      ∫ x : JointFreq d, modelKernel d aN cs sk jN jQ jM x ^ 2 ∂volume ≤
        9 * (∫ u : FreqSpace d, cs.rho u ^ 2 ∂volume) *
          (∫ x : FreqSpace d, cs.chiIn x ^ 2 ∂volume) *
          (∫ y : FreqSpace d, cs.chiOut y ^ 2 ∂volume) *
          aN ^ 2 * (eLpNorm sk.kernel 2 volume).toReal ^ 2 *
          (dyadicScale jN) ^ (d : ℝ) * (dyadicScale jQ) ^ (d : ℝ) *
          (dyadicScale jM) ^ (d : ℝ) := by
  let mp := measurePreserving_shearEtaEquiv d
  let g : JointFreq d → ℝ := fun x ↦
    aN * rhoScale cs jN x.1 * rhoScale cs jN (x.2.2.2 - x.2.2.1 - x.1 - x.2.1) *
      chiInScale cs jQ x.2.2.1 * chiOutScale cs jM x.2.2.2 * sk.kernel x.2.1
  have hcomp : modelKernel d aN cs sk jN jQ jM ∘ shearEtaEquiv d = g := by
    ext x; simp [modelKernel_apply, shearEtaEquiv, g]
  have hk2_int : Integrable (fun z : FreqSpace d ↦ sk.kernel z ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using
      sk.memLp_two.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hk2_eq : ∫ z : FreqSpace d, sk.kernel z ^ 2 ∂volume =
      (eLpNorm sk.kernel 2 volume).toReal ^ 2 := by
    have hnorm : ‖sk.memLp_two.toLp sk.kernel‖ ^ 2 =
        ∫ z : FreqSpace d, sk.kernel z ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [sk.memLp_two.coeFn_toLp] with z hz
      rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← hnorm, Lp.norm_toLp]
  have hg_sq_dom : Integrable (fun x : JointFreq d ↦
      (9 * aN ^ 2) * (rhoScale cs jN x.1 ^ 2 * (sk.kernel x.2.1 ^ 2 *
        (chiInScale cs jQ x.2.2.1 ^ 2 * chiOutScale cs jM x.2.2.2 ^ 2)))) volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.volume_eq_prod]
    simp only [rhoScale_apply, chiInScale_apply, chiOutScale_apply]
    exact ((integrable_inv_smul_sq cs.smooth_rho.continuous cs.compactSupport_rho jN).mul_prod
      (hk2_int.mul_prod
        ((integrable_inv_smul_sq cs.smooth_chiIn.continuous cs.compactSupport_chiIn jQ).mul_prod
          (integrable_inv_smul_sq cs.smooth_chiOut.continuous
            cs.compactSupport_chiOut jM)))).const_mul (9 * aN ^ 2)
  have hg_meas : AEStronglyMeasurable g volume := by
    have hc : Continuous (fun x : JointFreq d ↦
        aN * rhoScale cs jN x.1 * rhoScale cs jN (x.2.2.2 - x.2.2.1 - x.1 - x.2.1) *
          chiInScale cs jQ x.2.2.1 * chiOutScale cs jM x.2.2.2) := by
      have hr := cs.smooth_rho.continuous; have hci := cs.smooth_chiIn.continuous
      have hco := cs.smooth_chiOut.continuous
      simp only [rhoScale_apply, chiInScale_apply, chiOutScale_apply]; fun_prop
    exact hc.aestronglyMeasurable.mul
      (sk.memLp_two.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd))
  have hg_ptwise : ∀ x : JointFreq d, g x ^ 2 ≤
      (9 * aN ^ 2) * (rhoScale cs jN x.1 ^ 2 * (sk.kernel x.2.1 ^ 2 *
        (chiInScale cs jQ x.2.2.1 ^ 2 * chiOutScale cs jM x.2.2.2 ^ 2))) := fun x ↦ by
    have h9 := rhoScale_sq_le_nine cs jN (x.2.2.2 - x.2.2.1 - x.1 - x.2.1)
    have hbase : 0 ≤ aN ^ 2 * rhoScale cs jN x.1 ^ 2 * chiInScale cs jQ x.2.2.1 ^ 2 *
        chiOutScale cs jM x.2.2.2 ^ 2 * sk.kernel x.2.1 ^ 2 := by positivity
    have hsq : g x ^ 2 = (aN ^ 2 * rhoScale cs jN x.1 ^ 2 * chiInScale cs jQ x.2.2.1 ^ 2 *
        chiOutScale cs jM x.2.2.2 ^ 2 * sk.kernel x.2.1 ^ 2) *
        rhoScale cs jN (x.2.2.2 - x.2.2.1 - x.1 - x.2.1) ^ 2 := by dsimp only [g]; ring
    rw [hsq]; nlinarith
  have hg_sq_int : Integrable (fun x : JointFreq d ↦ g x ^ 2) volume :=
    hg_sq_dom.mono' (hg_meas.pow 2)
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_ptwise x)
  refine ⟨?_, ?_⟩
  · have hback := ((memLp_two_iff_integrable_sq hg_meas).2 hg_sq_int).comp_measurePreserving mp
    have hid : g ∘ shearEtaEquiv d = modelKernel d aN cs sk jN jQ jM := by
      ext x; simp [g, shearEtaEquiv]
    rwa [hid] at hback
  · rw [← mp.integral_comp' (fun x ↦ modelKernel d aN cs sk jN jQ jM x ^ 2)]
    have hcomp_sq : (fun x ↦ modelKernel d aN cs sk jN jQ jM (shearEtaEquiv d x) ^ 2) =
        fun x ↦ g x ^ 2 := by ext x; exact congrArg (· ^ 2) (congrFun hcomp x)
    rw [hcomp_sq]
    calc ∫ x : JointFreq d, g x ^ 2 ∂volume
        ≤ ∫ x : JointFreq d, (9 * aN ^ 2) * (rhoScale cs jN x.1 ^ 2 * (sk.kernel x.2.1 ^ 2 *
            (chiInScale cs jQ x.2.2.1 ^ 2 * chiOutScale cs jM x.2.2.2 ^ 2))) ∂volume :=
          integral_mono hg_sq_int hg_sq_dom hg_ptwise
      _ = _ := by
          rw [integral_const_mul, Measure.volume_eq_prod, Measure.volume_eq_prod,
            Measure.volume_eq_prod,
            integral_prod_mul (fun ℓ : FreqSpace d ↦ rhoScale cs jN ℓ ^ 2)
              (fun y : FreqSpace d × FreqSpace d × FreqSpace d ↦ sk.kernel y.1 ^ 2 *
                (chiInScale cs jQ y.2.1 ^ 2 * chiOutScale cs jM y.2.2 ^ 2)),
            integral_prod_mul (fun z : FreqSpace d ↦ sk.kernel z ^ 2)
              (fun r : FreqSpace d × FreqSpace d ↦
                chiInScale cs jQ r.1 ^ 2 * chiOutScale cs jM r.2 ^ 2),
            integral_prod_mul (fun q : FreqSpace d ↦ chiInScale cs jQ q ^ 2)
              (fun n : FreqSpace d ↦ chiOutScale cs jM n ^ 2)]
          simp only [rhoScale_apply, chiInScale_apply, chiOutScale_apply]
          rw [integral_inv_smul_sq, integral_inv_smul_sq, integral_inv_smul_sq, hk2_eq]; ring

private def kernelF1 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) :
    L2Freq3 d →L[ℝ] L2Freq d :=
  MeasureTheory.hilbertSchmidtIntegralCLM
    ((hH.comp_measurePreserving (measurePreserving_perm1 d)).toLp (H ∘ perm1Equiv d))

private def kernelF2 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) :
    L2Freq3 d →L[ℝ] L2Freq d :=
  MeasureTheory.hilbertSchmidtIntegralCLM
    ((hH.comp_measurePreserving (measurePreserving_perm2 d)).toLp (H ∘ perm2Equiv d))

private def kernelF3 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) :
    L2Freq2 d →L[ℝ] L2Freq2 d :=
  MeasureTheory.hilbertSchmidtIntegralCLM
    ((hH.comp_measurePreserving (measurePreserving_perm3 d)).toLp (H ∘ perm3Equiv d))

private def kernelF4 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) :
    L2Freq2 d →L[ℝ] L2Freq2 d :=
  MeasureTheory.hilbertSchmidtIntegralCLM
    ((hH.comp_measurePreserving (measurePreserving_perm4 d)).toLp (H ∘ perm4Equiv d))

/-- First oriented integral flattening `F₁ : L²_{ℓ,η,q} → L²_n` of `modelKernel`. -/
def modelF1 (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (jN jQ jM : ℕ) : L2Freq3 d →L[ℝ] L2Freq d :=
  kernelF1 (modelKernel d aN cs sk jN jQ jM)
    (memLp_modelKernel_and_integral_sq aN cs sk jN jQ jM).1

/-- Second oriented integral flattening `F₂ : L²_{ℓ,η,n} → L²_q` of `modelKernel`. -/
def modelF2 (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (jN jQ jM : ℕ) : L2Freq3 d →L[ℝ] L2Freq d :=
  kernelF2 (modelKernel d aN cs sk jN jQ jM)
    (memLp_modelKernel_and_integral_sq aN cs sk jN jQ jM).1

/-- Third oriented integral flattening `F₃ : L²_{ℓ,q} → L²_{η,n}` of `modelKernel`. -/
def modelF3 (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (jN jQ jM : ℕ) : L2Freq2 d →L[ℝ] L2Freq2 d :=
  kernelF3 (modelKernel d aN cs sk jN jQ jM)
    (memLp_modelKernel_and_integral_sq aN cs sk jN jQ jM).1

/-- Fourth oriented integral flattening `F₄ : L²_{η,q} → L²_{ℓ,n}` of `modelKernel`. -/
def modelF4 (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (jN jQ jM : ℕ) : L2Freq2 d →L[ℝ] L2Freq2 d :=
  kernelF4 (modelKernel d aN cs sk jN jQ jM)
    (memLp_modelKernel_and_integral_sq aN cs sk jN jQ jM).1

/-- Square-integrability of `modelKernel`. -/
lemma memLp_modelKernel (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (jN jQ jM : ℕ) : MemLp (modelKernel d aN cs sk jN jQ jM) 2 volume :=
  (memLp_modelKernel_and_integral_sq aN cs sk jN jQ jM).1

/-- Identification of `modelF1` with `hilbertSchmidtIntegralCLM` of a matching `L²` kernel. -/
lemma modelF1_eq_hilbertSchmidtIntegralCLM {d : ℕ} (aN : ℝ) (cs : CutoffSystem d)
    (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ) (K : Lp ℝ 2 (volume.prod volume))
    (hK : (K : FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) → ℝ) =ᵐ[volume.prod volume]
      fun p ↦ modelKernel d aN cs sk jN jQ jM (p.2.1, p.2.2.1, p.2.2.2, p.1)) :
    modelF1 d aN cs sk jN jQ jM = MeasureTheory.hilbertSchmidtIntegralCLM K := by
  dsimp only [modelF1, kernelF1]; congr 1
  refine Lp.ext (Filter.EventuallyEq.trans (MemLp.coeFn_toLp _) ?_)
  exact Filter.EventuallyEq.trans (.of_forall fun p ↦ by rcases p with ⟨_, _, _, _⟩; rfl) hK.symm

/-- Identification of `modelF2` with `hilbertSchmidtIntegralCLM` of a matching `L²` kernel. -/
lemma modelF2_eq_hilbertSchmidtIntegralCLM {d : ℕ} (aN : ℝ) (cs : CutoffSystem d)
    (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ) (K : Lp ℝ 2 (volume.prod volume))
    (hK : (K : FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) → ℝ) =ᵐ[volume.prod volume]
      fun p ↦ modelKernel d aN cs sk jN jQ jM (p.2.1, p.2.2.1, p.1, p.2.2.2)) :
    modelF2 d aN cs sk jN jQ jM = MeasureTheory.hilbertSchmidtIntegralCLM K := by
  dsimp only [modelF2, kernelF2]; congr 1
  refine Lp.ext (Filter.EventuallyEq.trans (MemLp.coeFn_toLp _) ?_)
  exact Filter.EventuallyEq.trans (.of_forall fun p ↦ by rcases p with ⟨_, _, _, _⟩; rfl) hK.symm

/-- Identification of `modelF3` with `hilbertSchmidtIntegralCLM` of a matching `L²` kernel. -/
lemma modelF3_eq_hilbertSchmidtIntegralCLM {d : ℕ} (aN : ℝ) (cs : CutoffSystem d)
    (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ) (K : Lp ℝ 2 (volume.prod volume))
    (hK : (K : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) → ℝ) =ᵐ[volume.prod volume]
      fun p ↦ modelKernel d aN cs sk jN jQ jM (p.2.1, p.1.1, p.2.2, p.1.2)) :
    modelF3 d aN cs sk jN jQ jM = MeasureTheory.hilbertSchmidtIntegralCLM K := by
  dsimp only [modelF3, kernelF3]; congr 1
  refine Lp.ext (Filter.EventuallyEq.trans (MemLp.coeFn_toLp _) ?_)
  exact Filter.EventuallyEq.trans (.of_forall fun p ↦ by
    rw [Function.comp_apply, perm3Equiv_apply]) hK.symm

/-- Identification of `modelF4` with `hilbertSchmidtIntegralCLM` of a matching `L²` kernel. -/
lemma modelF4_eq_hilbertSchmidtIntegralCLM {d : ℕ} (aN : ℝ) (cs : CutoffSystem d)
    (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ) (K : Lp ℝ 2 (volume.prod volume))
    (hK : (K : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) → ℝ) =ᵐ[volume.prod volume]
      fun p ↦ modelKernel d aN cs sk jN jQ jM (p.1.1, p.2.1, p.2.2, p.1.2)) :
    modelF4 d aN cs sk jN jQ jM = MeasureTheory.hilbertSchmidtIntegralCLM K := by
  dsimp only [modelF4, kernelF4]; congr 1
  refine Lp.ext (Filter.EventuallyEq.trans (MemLp.coeFn_toLp _) ?_)
  exact Filter.EventuallyEq.trans (.of_forall fun p ↦ by
    rw [Function.comp_apply, perm4Equiv_apply]) hK.symm

private lemma modelF4_eq_modelF3 (d : ℕ) (aN : ℝ) (cs : CutoffSystem d)
    (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ) :
    modelF4 d aN cs sk jN jQ jM = modelF3 d aN cs sk jN jQ jM := by
  dsimp only [modelF4, modelF3, kernelF4, kernelF3]
  congr 1
  refine Lp.ext (Filter.EventuallyEq.trans (MemLp.coeFn_toLp _) ?_)
  refine Filter.EventuallyEq.trans (.of_forall fun p ↦ ?_) (MemLp.coeFn_toLp _).symm
  simp only [Function.comp_apply, perm4Equiv_apply, perm3Equiv_apply, modelKernel_apply]
  congr 1; · ring
  · congr 1; abel_nf

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ ψ : α → ℝ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    (∫ x, φ x * ψ x ∂μ) ^ 2 ≤ (∫ x, φ x ^ 2 ∂μ) * (∫ x, ψ x ^ 2 ∂μ) := by
  have h1 : ⟪hφ.toLp φ, hψ.toLp ψ⟫ = ∫ x, φ x * ψ x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm {θ : α → ℝ} (hθ : MemLp θ 2 μ) : ⟪hθ.toLp θ, hθ.toLp θ⟫ = ∫ x, θ x ^ 2 ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hθ.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hcs := real_inner_mul_inner_self_le (hφ.toLp φ) (hψ.toLp ψ)
  rw [sq]; rwa [h1, hnorm hφ, hnorm hψ] at hcs

private lemma opNorm_hilbertSchmidtIntegralCLM_schur {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] (K : Lp ℝ 2 (μ.prod ν)) (U V : α × β → ℝ)
    {M_row M_col : ℝ} (hMr : 0 ≤ M_row) (hMc : 0 ≤ M_col)
    (hV_meas : AEStronglyMeasurable V (μ.prod ν))
    (hU_nonneg : ∀ p, 0 ≤ U p) (hV_nonneg : ∀ p, 0 ≤ V p)
    (hK_le : ∀ᵐ p ∂(μ.prod ν), |K p| ≤ U p * V p)
    (hrow : ∀ᵐ x ∂μ, Integrable (fun y ↦ U (x, y) ^ 2) ν ∧ ∫ y, U (x, y) ^ 2 ∂ν ≤ M_row)
    (hcol : ∀ᵐ y ∂ν, Integrable (fun x ↦ V (x, y) ^ 2) μ ∧ ∫ x, V (x, y) ^ 2 ∂μ ≤ M_col) :
    ‖MeasureTheory.hilbertSchmidtIntegralCLM K‖ ≤ Real.sqrt (M_row * M_col) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have hf_sq_int : Integrable (fun y : β ↦ f y ^ 2) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hf_sq_eq : ∫ y : β, f y ^ 2 ∂ν = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun y ↦ by simp [sq])
  let W : α × β → ℝ := fun p ↦ V p ^ 2 * f p.2 ^ 2
  have hW_meas : AEStronglyMeasurable W (μ.prod ν) :=
    (hV_meas.pow 2).mul (((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).pow 2)
  have hW_lint : ∫⁻ p, ENNReal.ofReal (W p) ∂(μ.prod ν) ≤ ENNReal.ofReal (M_col * ‖f‖ ^ 2) := by
    rw [lintegral_prod_symm (f := fun p ↦ ENNReal.ofReal (W p))
      (ENNReal.measurable_ofReal.comp_aemeasurable hW_meas.aemeasurable)]
    have hinner_ae : ∀ᵐ y ∂ν, ∫⁻ x : α, ENNReal.ofReal (W (x, y)) ∂μ ≤
        ENNReal.ofReal M_col * ENNReal.ofReal (f y ^ 2) := by
      filter_upwards [hcol] with y hy
      have hfac : ∀ x : α, ENNReal.ofReal (W (x, y)) =
          ENNReal.ofReal (f y ^ 2) * ENNReal.ofReal (V (x, y) ^ 2) := fun x ↦ by
        dsimp [W]; rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
      simp_rw [hfac, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        mul_comm (ENNReal.ofReal M_col),
        ← ofReal_integral_eq_lintegral_ofReal hy.1 (.of_forall fun _ ↦ sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hy.2) zero_le
    calc ∫⁻ y : β, ∫⁻ x : α, ENNReal.ofReal (W (x, y)) ∂μ ∂ν
        ≤ ∫⁻ y : β, ENNReal.ofReal M_col * ENNReal.ofReal (f y ^ 2) ∂ν :=
          lintegral_mono_ae hinner_ae
      _ = ENNReal.ofReal M_col * ∫⁻ y : β, ENNReal.ofReal (f y ^ 2) ∂ν :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (M_col * ‖f‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hf_sq_int (.of_forall fun _ ↦ sq_nonneg _),
            hf_sq_eq, ENNReal.ofReal_mul hMc]
  have hW_int : Integrable W (μ.prod ν) := ⟨hW_meas, by
    have hnorm : ∀ p, ‖W p‖ₑ = ENNReal.ofReal (W p) := fun p ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp [W]; positivity)]
    exact (lintegral_congr hnorm).trans_lt (hW_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hpt : ∀ᵐ x ∂μ,
      MeasureTheory.hilbertSchmidtIntegralCLM K f x ^ 2 ≤ M_row * ∫ y : β, W (x, y) ∂ν := by
    filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM K f,
      Measure.ae_ae_of_ae_prod hK_le, hrow, hW_int.prod_right_ae,
      MeasureTheory.ae_integrable_kernel_mul K f] with x hx hKx hxU hxW hxKf
    rw [hx]
    have hU_memLp : MemLp (fun y ↦ U (x, y)) 2 ν :=
      (memLp_two_iff_integrable_sq
        ((Real.continuous_sqrt.comp_aestronglyMeasurable hxU.1.aestronglyMeasurable).congr
          (.of_forall fun y ↦ Real.sqrt_sq (hU_nonneg (x, y))))).2 hxU.1
    have hVf_sq : ∀ y, (V (x, y) * |f y|) ^ 2 = W (x, y) := fun y ↦ by
      dsimp [W]; rw [mul_pow, sq_abs]
    have hVf_memLp : MemLp (fun y ↦ V (x, y) * |f y|) 2 ν :=
      (memLp_two_iff_integrable_sq
        ((Real.continuous_sqrt.comp_aestronglyMeasurable hxW.aestronglyMeasurable).congr
          (.of_forall fun y ↦ by
            dsimp only
            rw [← hVf_sq y, Real.sqrt_sq (mul_nonneg (hV_nonneg (x, y)) (abs_nonneg _))]))).2
        (hxW.congr (.of_forall fun y ↦ (hVf_sq y).symm))
    have habs : |∫ y, K (x, y) * f y ∂ν| ≤ ∫ y, U (x, y) * (V (x, y) * |f y|) ∂ν := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae hxKf.norm
        (memLp_one_iff_integrable.1 (hU_memLp.mul hVf_memLp)) ?_)
      filter_upwards [hKx] with y hy
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
    calc (∫ y, K (x, y) * f y ∂ν) ^ 2
        ≤ (∫ y, U (x, y) * (V (x, y) * |f y|) ∂ν) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∫ y, U (x, y) ^ 2 ∂ν) * (∫ y, (V (x, y) * |f y|) ^ 2 ∂ν) :=
          sq_integral_mul_le hU_memLp hVf_memLp
      _ ≤ M_row * ∫ y, W (x, y) ∂ν := by
          simp_rw [hVf_sq]
          exact mul_le_mul_of_nonneg_right hxU.2
            (integral_nonneg fun y ↦ by dsimp [W]; positivity)
  have hW_int_x : ∫ x, ∫ y, W (x, y) ∂ν ∂μ ≤ M_col * ‖f‖ ^ 2 := by
    rw [← integral_prod _ hW_int,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun p ↦ by dsimp [W]; positivity) hW_meas]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_lint).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hTf_sq : ‖MeasureTheory.hilbertSchmidtIntegralCLM K f‖ ^ 2 =
      ∫ x, MeasureTheory.hilbertSchmidtIntegralCLM K f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
  have hLHS_int : Integrable (fun x ↦ MeasureTheory.hilbertSchmidtIntegralCLM K f x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (MeasureTheory.hilbertSchmidtIntegralCLM K f)).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
  calc ‖MeasureTheory.hilbertSchmidtIntegralCLM K f‖ ^ 2
      = ∫ x, MeasureTheory.hilbertSchmidtIntegralCLM K f x ^ 2 ∂μ := hTf_sq
    _ ≤ ∫ x, M_row * ∫ y, W (x, y) ∂ν ∂μ :=
        integral_mono_ae hLHS_int (hW_int.integral_prod_left.const_mul _) hpt
    _ = M_row * ∫ x, ∫ y, W (x, y) ∂ν ∂μ := integral_const_mul _ _
    _ ≤ M_row * (M_col * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hW_int_x hMr
    _ = (Real.sqrt (M_row * M_col) * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hMr hMc)]; ring

private def shearLeftEquiv {d : ℕ} {β : Type} [MeasurableSpace β]
    (f : β → FreqSpace d) (hf : Measurable f) : FreqSpace d × β ≃ᵐ FreqSpace d × β where
  toFun p := (p.1 - f p.2, p.2)
  invFun p := (p.1 + f p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (measurable_fst.sub (hf.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd

private lemma measurePreserving_shearLeftEquiv {d : ℕ} {β : Type} [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] (f : β → FreqSpace d) (hf : Measurable f) :
    MeasurePreserving (shearLeftEquiv f hf) (volume.prod ν) (volume.prod ν) := by
  refine ⟨(shearLeftEquiv f hf).measurable,
    Measure.ext_of_lintegral _ fun (g : FreqSpace d × β → ℝ≥0∞) hg ↦ ?_⟩
  rw [lintegral_map hg (shearLeftEquiv f hf).measurable,
    lintegral_prod_symm (f := fun z ↦ g ((shearLeftEquiv f hf) z))
      (hg.comp (shearLeftEquiv f hf).measurable).aemeasurable,
    lintegral_prod_symm (f := g) hg.aemeasurable]
  exact lintegral_congr fun y ↦ lintegral_sub_right_eq_self (fun x ↦ g (x, y)) (f y)

private lemma qmp_sub_fst {d : ℕ} {β : Type} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
    (f : β → FreqSpace d) (hf : Measurable f) :
    QuasiMeasurePreserving (fun p : FreqSpace d × β ↦ p.1 - f p.2) (volume.prod ν) volume :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_shearLeftEquiv ν f hf).quasiMeasurePreserving

private lemma aestronglyMeasurable_sqrt_kernel {d : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (sk : SoftIncidenceKernel d) {f : α → FreqSpace d}
    (hf : QuasiMeasurePreserving f μ volume) :
    AEStronglyMeasurable (fun p ↦ Real.sqrt |sk.kernel (f p)|) μ :=
  (Real.continuous_sqrt.comp_aestronglyMeasurable
    sk.integrable.abs.aestronglyMeasurable).comp_quasiMeasurePreserving hf

private lemma integrable_and_integral_le_of_mp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {e : α ≃ᵐ α} (he : MeasurePreserving e μ μ) {f g : α → ℝ}
    (hcomp : f ∘ e = g) (hg_int : Integrable g μ) {B : ℝ} (hB : ∫ x, g x ∂μ ≤ B) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ B := by
  refine ⟨?_, ?_⟩
  · have h := (he.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding e.symm)).2 hg_int
    have hid : g ∘ e.symm = f := by ext x; simp [← hcomp]
    rwa [hid] at h
  · rw [← he.integral_comp' f]
    exact (integral_congr_ae (.of_forall fun x ↦ congrFun hcomp x)).le.trans hB

private def shearThreeLegEquiv {d : ℕ} (s : ℝ) (c : FreqSpace d) :
    (FreqSpace d × FreqSpace d × FreqSpace d) ≃ᵐ
      (FreqSpace d × FreqSpace d × FreqSpace d) where
  toFun p := (p.2.1, s • c - s • p.2.2 - p.2.1 - p.1, p.2.2)
  invFun y := (s • c - s • y.2.2 - y.1 - y.2.1, y.1, y.2.2)
  left_inv p := by refine Prod.ext ?_ rfl; dsimp only; abel_nf
  right_inv y := by refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; abel_nf
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma measurePreserving_shearThreeLegEquiv {d : ℕ} (s : ℝ) (c : FreqSpace d) :
    MeasurePreserving (shearThreeLegEquiv s c) volume volume := by
  refine ⟨(shearThreeLegEquiv s c).measurable,
    Measure.ext_of_lintegral _ fun (g : FreqSpace d × FreqSpace d × FreqSpace d → ℝ≥0∞) hg ↦ ?_⟩
  rw [lintegral_map hg (shearThreeLegEquiv s c).measurable]; simp only [Measure.volume_eq_prod]
  rw [lintegral_prod_symm (f := fun z ↦ g ((shearThreeLegEquiv s c) z))
      (hg.comp (shearThreeLegEquiv s c).measurable).aemeasurable,
    lintegral_prod (fun q : FreqSpace d × FreqSpace d ↦
      ∫⁻ ℓ : FreqSpace d, g ((shearThreeLegEquiv s c) (ℓ, q)) ∂volume)
      (Measurable.lintegral_prod_left' (hg.comp (shearThreeLegEquiv s c).measurable)).aemeasurable,
    lintegral_prod g hg.aemeasurable]
  refine lintegral_congr fun η ↦ ?_
  rw [lintegral_prod_symm (f := fun r : FreqSpace d × FreqSpace d ↦ g (η, r))
    (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  simp only [shearThreeLegEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  exact lintegral_congr fun x ↦ lintegral_sub_left_eq_self (fun ℓ ↦ g (η, ℓ, x)) (s • c - s • x - η)

private lemma opNorm_threeLeg_schur {d : ℕ} (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (aN C_fib : ℝ) (hC_fib0 : 0 ≤ C_fib) (jN jX : ℕ)
    {χ_base χ_col : FreqSpace d → ℝ}
    (hχb_cont : Continuous χ_base) (hχb_supp : HasCompactSupport χ_base)
    (hχc_cont : Continuous χ_col) (hχc_sq : ∀ x, χ_col x ^ 2 ≤ 9)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (K : Lp ℝ 2 (volume.prod volume))
    (hK_le : ∀ᵐ p : FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) ∂(volume.prod volume),
      |K p| ≤ |aN| * |sk.kernel (s • p.1 - (s • p.2.2.2 + p.2.1 + p.2.2.1))| *
        |rhoScale cs jN p.2.1| * |χ_base ((dyadicScale jX)⁻¹ • p.2.2.2)| *
        |rhoScale cs jN p.2.2.1| * |χ_col p.1|)
    (hfib : ∀ u : FreqSpace d,
      ∫ p : FreqSpace d × FreqSpace d × FreqSpace d,
        |sk.kernel p.1| * rhoScale cs jN p.2.1 ^ 2 * χ_base ((dyadicScale jX)⁻¹ • p.2.2) ^ 2 *
          rhoScale cs jN (s • u - s • p.2.2 - p.2.1 - p.1) ^ 2 ∂volume ≤
        C_fib * (∫ z, |sk.kernel z| ∂volume) *
          (dyadicScale jN) ^ (d : ℝ) * (dyadicScale jX) ^ (d : ℝ)) :
    ‖MeasureTheory.hilbertSchmidtIntegralCLM K‖ ≤
      Real.sqrt (C_fib * 9) * |aN| * (∫ z, |sk.kernel z| ∂volume) *
        (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jX) ^ ((d : ℝ) / 2) := by
  have hk1 : 0 ≤ ∫ z, |sk.kernel z| ∂volume := integral_nonneg fun _ ↦ abs_nonneg _
  let U : FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) → ℝ := fun p ↦
    Real.sqrt |aN| * Real.sqrt |sk.kernel (s • p.1 - (s • p.2.2.2 + p.2.1 + p.2.2.1))| *
      |rhoScale cs jN p.2.1| * |χ_base ((dyadicScale jX)⁻¹ • p.2.2.2)| *
      |rhoScale cs jN p.2.2.1|
  let V : FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) → ℝ := fun p ↦
    Real.sqrt |aN| * Real.sqrt |sk.kernel (s • p.1 - (s • p.2.2.2 + p.2.1 + p.2.2.1))| *
      |χ_col p.1|
  have hqmp : QuasiMeasurePreserving
      (fun p : FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) ↦
        s • p.1 - (s • p.2.2.2 + p.2.1 + p.2.2.1)) (volume.prod volume) volume := by
    rcases hs with rfl | rfl
    · simpa only [one_smul] using
        qmp_sub_fst volume (fun y : FreqSpace d × FreqSpace d × FreqSpace d ↦ y.2.2 + y.1 + y.2.1)
          (by fun_prop)
    · have heq : (fun p : FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) ↦
          (-1 : ℝ) • p.1 - ((-1 : ℝ) • p.2.2.2 + p.2.1 + p.2.2.1)) =
          Neg.neg ∘ (fun p : FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) ↦
            p.1 - (p.2.2.2 - p.2.1 - p.2.2.1)) := by
        ext p; simp only [Function.comp_apply, neg_one_smul]; abel_nf
      rw [heq]
      exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.comp
        (qmp_sub_fst volume (fun y : FreqSpace d × FreqSpace d × FreqSpace d ↦ y.2.2 - y.1 - y.2.1)
          (by fun_prop))
  have hsk_meas := aestronglyMeasurable_sqrt_kernel sk hqmp
  have hV_meas : AEStronglyMeasurable V (volume.prod volume) := by
    have hc : Continuous (fun p : FreqSpace d × (FreqSpace d × FreqSpace d × FreqSpace d) ↦
        Real.sqrt |aN| * |χ_col p.1|) := by fun_prop
    exact (hc.aestronglyMeasurable.mul hsk_meas).congr (.of_forall fun p ↦ by dsimp [V]; ring)
  have hschur := opNorm_hilbertSchmidtIntegralCLM_schur K U V
    (M_row := |aN| * C_fib * (∫ z, |sk.kernel z| ∂volume) *
      (dyadicScale jN) ^ (d : ℝ) * (dyadicScale jX) ^ (d : ℝ))
    (M_col := 9 * |aN| * (∫ z, |sk.kernel z| ∂volume))
    (by positivity [dyadicScale_pos jN, dyadicScale_pos jX]) (by positivity) hV_meas
    (fun p ↦ by dsimp [U]; positivity) (fun p ↦ by dsimp [V]; positivity)
    (hK_le.mono fun p hp ↦ hp.trans_eq (by
      dsimp only [U, V]
      calc |aN| * |sk.kernel (s • p.1 - (s • p.2.2.2 + p.2.1 + p.2.2.1))| *
            |rhoScale cs jN p.2.1| * |χ_base ((dyadicScale jX)⁻¹ • p.2.2.2)| *
            |rhoScale cs jN p.2.2.1| * |χ_col p.1|
          = (Real.sqrt |aN| ^ 2) *
              (Real.sqrt |sk.kernel (s • p.1 - (s • p.2.2.2 + p.2.1 + p.2.2.1))| ^ 2) *
              |rhoScale cs jN p.2.1| * |χ_base ((dyadicScale jX)⁻¹ • p.2.2.2)| *
              |rhoScale cs jN p.2.2.1| * |χ_col p.1| := by
            rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
        _ = _ := by ring))
    (.of_forall fun u ↦ by
      have hdom : Integrable (fun p : FreqSpace d × FreqSpace d × FreqSpace d ↦
          (9 * |aN|) * (|sk.kernel p.1| *
            (rhoScale cs jN p.2.1 ^ 2 * χ_base ((dyadicScale jX)⁻¹ • p.2.2) ^ 2))) volume := by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; simp only [rhoScale_apply]
        exact (sk.integrable.abs.mul_prod
          ((integrable_inv_smul_sq cs.smooth_rho.continuous cs.compactSupport_rho jN).mul_prod
            (integrable_inv_smul_sq hχb_cont hχb_supp jX))).const_mul (9 * |aN|)
      have hmeas_p : AEStronglyMeasurable (fun p : FreqSpace d × FreqSpace d × FreqSpace d ↦
          |aN| * (|sk.kernel p.1| * rhoScale cs jN p.2.1 ^ 2 *
            χ_base ((dyadicScale jX)⁻¹ • p.2.2) ^ 2 *
            rhoScale cs jN (s • u - s • p.2.2 - p.2.1 - p.1) ^ 2)) volume := by
        have hc : Continuous (fun p : FreqSpace d × FreqSpace d × FreqSpace d ↦
            |aN| * rhoScale cs jN p.2.1 ^ 2 * χ_base ((dyadicScale jX)⁻¹ • p.2.2) ^ 2 *
              rhoScale cs jN (s • u - s • p.2.2 - p.2.1 - p.1) ^ 2) := by
          have hr := cs.smooth_rho.continuous; simp only [rhoScale_apply]; fun_prop
        exact (hc.aestronglyMeasurable.mul
          (sk.integrable.abs.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)).congr
          (.of_forall fun p ↦ by simp only [Pi.mul_apply, Function.comp_apply]; ring)
      have hint_p := hdom.mono' hmeas_p (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have h9 := rhoScale_sq_le_nine cs jN (s • u - s • p.2.2 - p.2.1 - p.1)
        have hbase : 0 ≤ |aN| * |sk.kernel p.1| * rhoScale cs jN p.2.1 ^ 2 *
            χ_base ((dyadicScale jX)⁻¹ • p.2.2) ^ 2 := by positivity
        nlinarith)
      refine integrable_and_integral_le_of_mp
        (measurePreserving_shearThreeLegEquiv s u) ?_ hint_p ?_
      · ext (p : FreqSpace d × FreqSpace d × FreqSpace d)
        simp only [Function.comp_apply, U, shearThreeLegEquiv, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _),
          Real.sq_sqrt (abs_nonneg _), sq_abs, sq_abs, sq_abs]
        have hsub : s • u - (s • p.2.2 + p.2.1 + (s • u - s • p.2.2 - p.2.1 - p.1)) = p.1 := by
          abel_nf
        rw [hsub]; ring
      · rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hfib u) (abs_nonneg _)).trans_eq (by ring))
    (.of_forall fun y ↦ by
      have hk_shift : Integrable (fun x : FreqSpace d ↦
          |sk.kernel (s • x - (s • y.2.2 + y.1 + y.2.1))|) volume := by
        rcases hs with rfl | rfl
        · simpa only [one_smul] using sk.integrable.abs.comp_sub_right _
        · have heq : (fun x : FreqSpace d ↦
              |sk.kernel ((-1 : ℝ) • x - ((-1 : ℝ) • y.2.2 + y.1 + y.2.1))|) =
              fun x ↦ |sk.kernel (-((-1 : ℝ) • y.2.2 + y.1 + y.2.1) - x)| := by
            ext x; congr 2; simp only [neg_one_smul]; abel_nf
          rw [heq]; exact sk.integrable.abs.comp_sub_left _
      have hdom := hk_shift.const_mul (9 * |aN|)
      have hmeas : AEStronglyMeasurable (fun x : FreqSpace d ↦ V (x, y) ^ 2) volume := by
        have hc : Continuous (fun x : FreqSpace d ↦ Real.sqrt |aN| * |χ_col x|) := by fun_prop
        have hqmp_x : QuasiMeasurePreserving
            (fun x : FreqSpace d ↦ s • x - (s • y.2.2 + y.1 + y.2.1)) volume volume := by
          rcases hs with rfl | rfl
          · simpa only [one_smul] using
              (measurePreserving_sub_right volume _).quasiMeasurePreserving
          · have heq : (fun x : FreqSpace d ↦ (-1 : ℝ) • x - ((-1 : ℝ) • y.2.2 + y.1 + y.2.1)) =
                Neg.neg ∘ (fun x ↦ x + ((-1 : ℝ) • y.2.2 + y.1 + y.2.1)) := by
              ext x; simp only [Function.comp_apply, neg_one_smul]; abel_nf
            rw [heq]; exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.comp
              (measurePreserving_add_right volume _).quasiMeasurePreserving
        exact ((hc.pow 2).aestronglyMeasurable.mul
          (sk.integrable.abs.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_x)).congr
          (.of_forall fun x ↦ by
            dsimp only [V, Pi.pow_apply, Pi.mul_apply, Function.comp_apply]
            simp only [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring)
      have hV_sq : ∀ x, V (x, y) ^ 2 =
          (|aN| * |sk.kernel (s • x - (s • y.2.2 + y.1 + y.2.1))|) * χ_col x ^ 2 := fun x ↦ by
        dsimp only [V]
        rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _), sq_abs]
      have hint := hdom.mono' hmeas (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), hV_sq x]
        have h9 := hχc_sq x
        have hbase : 0 ≤ |aN| * |sk.kernel (s • x - (s • y.2.2 + y.1 + y.2.1))| := by positivity
        nlinarith)
      refine ⟨hint, ?_⟩
      calc ∫ x, V (x, y) ^ 2 ∂volume
          ≤ ∫ x, (9 * |aN|) * |sk.kernel (s • x - (s • y.2.2 + y.1 + y.2.1))| ∂volume :=
            integral_mono hint hdom fun x ↦ by
              rw [hV_sq x]
              have h9 := hχc_sq x
              have hbase : 0 ≤ |aN| * |sk.kernel (s • x - (s • y.2.2 + y.1 + y.2.1))| := by
                positivity
              nlinarith
        _ = 9 * |aN| * ∫ z, |sk.kernel z| ∂volume := by
            rw [integral_const_mul]
            rcases hs with rfl | rfl
            · simp only [one_smul, integral_sub_right_eq_self (fun z ↦ |sk.kernel z|) _]
            · have heq : (fun x : FreqSpace d ↦
                  |sk.kernel ((-1 : ℝ) • x - ((-1 : ℝ) • y.2.2 + y.1 + y.2.1))|) =
                  fun x ↦ |sk.kernel (-((-1 : ℝ) • y.2.2 + y.1 + y.2.1) - x)| := by
                ext x; congr 2; simp only [neg_one_smul]; abel_nf
              rw [heq, integral_sub_left_eq_self (fun z ↦ |sk.kernel z|) _])
  refine hschur.trans_eq ?_
  have hprod : (|aN| * C_fib * (∫ z, |sk.kernel z| ∂volume) *
      (dyadicScale jN) ^ (d : ℝ) * (dyadicScale jX) ^ (d : ℝ)) *
      (9 * |aN| * (∫ z, |sk.kernel z| ∂volume)) =
      (C_fib * 9) * |aN| ^ 2 * (∫ z, |sk.kernel z| ∂volume) ^ 2 *
        ((dyadicScale jN) ^ (d : ℝ) * (dyadicScale jX) ^ (d : ℝ)) := by ring
  rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq hk1,
    Real.sqrt_mul (Real.rpow_nonneg (dyadicScale_pos jN).le _),
    Real.sqrt_eq_rpow ((dyadicScale jN) ^ (d : ℝ)),
    Real.sqrt_eq_rpow ((dyadicScale jX) ^ (d : ℝ)),
    ← Real.rpow_mul (dyadicScale_pos jN).le, ← Real.rpow_mul (dyadicScale_pos jX).le]
  ring_nf

/-- Continuous operator-norm bound for `F₁` `\eqref{eq:opF1}` (Proposition `prop:op-flat`). -/
theorem opNorm_modelF1_le {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ),
      ‖modelF1 d aN cs sk jN jQ jM‖ ≤
        C * |aN| * (∫ z, |sk.kernel z| ∂volume) *
          (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := softSchur_F1_fiber_bound cs
  refine ⟨Real.sqrt (C₁ * 9), Real.sqrt_nonneg _, fun aN sk jN jQ jM ↦ ?_⟩
  have hK := (memLp_modelKernel_and_integral_sq aN cs sk jN jQ jM).1.comp_measurePreserving
    (measurePreserving_perm1 d)
  dsimp only [modelF1, kernelF1]
  refine opNorm_threeLeg_schur cs sk aN C₁ hC₁0 jN jQ
    cs.smooth_chiIn.continuous cs.compactSupport_chiIn
    (χ_col := fun x ↦ cs.chiOut ((dyadicScale jM)⁻¹ • x))
    (cs.smooth_chiOut.continuous.comp (continuous_const_smul _))
    (fun x ↦ by simpa only [chiOutScale_apply] using chiOutScale_sq_le_nine cs jM x)
    1 (Or.inl rfl) _ (hK.coeFn_toLp.mono fun p hp ↦ ?_) (fun n ↦ ?_)
  · have hperm : perm1Equiv d p = (p.2.1, p.2.2.1, p.2.2.2, p.1) := by unfold perm1Equiv; rfl
    rw [hp, Function.comp_apply, hperm]
    simp only [modelKernel_apply, chiInScale_apply, chiOutScale_apply, abs_mul, one_smul]
    have harg : p.1 - p.2.2.2 - p.2.1 - p.2.2.1 = p.1 - (p.2.2.2 + p.2.1 + p.2.2.1) := by abel_nf
    rw [harg]; exact le_of_eq (by ring)
  · simpa only [one_smul, chiInScale_apply] using hC₁ sk jN jQ n

/-- Continuous operator-norm bound for `F₂` `\eqref{eq:opF2}` (Proposition `prop:op-flat`). -/
theorem opNorm_modelF2_le {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ),
      ‖modelF2 d aN cs sk jN jQ jM‖ ≤
        C * |aN| * (∫ z, |sk.kernel z| ∂volume) *
          (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := softSchur_F2_fiber_bound cs
  refine ⟨Real.sqrt (C₂ * 9), Real.sqrt_nonneg _, fun aN sk jN jQ jM ↦ ?_⟩
  have hK := (memLp_modelKernel_and_integral_sq aN cs sk jN jQ jM).1.comp_measurePreserving
    (measurePreserving_perm2 d)
  dsimp only [modelF2, kernelF2]
  refine opNorm_threeLeg_schur cs sk aN C₂ hC₂0 jN jM
    cs.smooth_chiOut.continuous cs.compactSupport_chiOut
    (χ_col := fun x ↦ cs.chiIn ((dyadicScale jQ)⁻¹ • x))
    (cs.smooth_chiIn.continuous.comp (continuous_const_smul _))
    (fun x ↦ by simpa only [chiInScale_apply] using chiInScale_sq_le_nine cs jQ x)
    (-1) (Or.inr rfl) _ (hK.coeFn_toLp.mono fun p hp ↦ ?_) (fun q ↦ ?_)
  · have hperm : perm2Equiv d p = (p.2.1, p.2.2.1, p.1, p.2.2.2) := by unfold perm2Equiv; rfl
    rw [hp, Function.comp_apply, hperm]
    simp only [modelKernel_apply, chiOutScale_apply, chiInScale_apply, abs_mul]
    have harg : p.2.2.2 - p.1 - p.2.1 - p.2.2.1 =
        (-1 : ℝ) • p.1 - ((-1 : ℝ) • p.2.2.2 + p.2.1 + p.2.2.1) := by module
    rw [harg]; exact le_of_eq (by ring)
  · refine (le_of_eq ?_).trans (hC₂ sk jN jM q)
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have harg : p.2.2 - q - p.2.1 - p.1 =
        (-1 : ℝ) • q - (-1 : ℝ) • p.2.2 - p.2.1 - p.1 := by module
    simp only [chiOutScale_apply]; rw [harg]

private def shearTwoLegREquiv {d : ℕ} (η n : FreqSpace d) :
    (FreqSpace d × FreqSpace d) ≃ᵐ (FreqSpace d × FreqSpace d) where
  toFun p := (n - p.2 - η - p.1, p.2)
  invFun r := (n - r.2 - η - r.1, r.2)
  left_inv p := by refine Prod.ext ?_ rfl; dsimp only; abel_nf
  right_inv r := by refine Prod.ext ?_ rfl; dsimp only; abel_nf
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma measurePreserving_shearTwoLegREquiv {d : ℕ} (η n : FreqSpace d) :
    MeasurePreserving (shearTwoLegREquiv η n) volume volume := by
  refine ⟨(shearTwoLegREquiv η n).measurable,
    Measure.ext_of_lintegral _ fun (g : FreqSpace d × FreqSpace d → ℝ≥0∞) hg ↦ ?_⟩
  rw [lintegral_map hg (shearTwoLegREquiv η n).measurable]; simp only [Measure.volume_eq_prod]
  rw [lintegral_prod_symm (f := fun z ↦ g ((shearTwoLegREquiv η n) z))
    (hg.comp (shearTwoLegREquiv η n).measurable).aemeasurable,
    lintegral_prod_symm (f := g) hg.aemeasurable]
  exact lintegral_congr fun q ↦ lintegral_sub_left_eq_self (fun ℓ ↦ g (ℓ, q)) (n - q - η)

private def shearTwoLegVEquiv {d : ℕ} (ℓ q : FreqSpace d) :
    (FreqSpace d × FreqSpace d) ≃ᵐ (FreqSpace d × FreqSpace d) where
  toFun p := (p.2, ℓ + q + p.2 + p.1)
  invFun w := (w.2 - q - ℓ - w.1, w.1)
  left_inv p := by refine Prod.ext ?_ rfl; dsimp only; abel_nf
  right_inv w := by refine Prod.ext rfl ?_; dsimp only; abel_nf
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma measurePreserving_shearTwoLegVEquiv {d : ℕ} (ℓ q : FreqSpace d) :
    MeasurePreserving (shearTwoLegVEquiv ℓ q) volume volume := by
  refine ⟨(shearTwoLegVEquiv ℓ q).measurable,
    Measure.ext_of_lintegral _ fun (g : FreqSpace d × FreqSpace d → ℝ≥0∞) hg ↦ ?_⟩
  rw [lintegral_map hg (shearTwoLegVEquiv ℓ q).measurable]; simp only [Measure.volume_eq_prod]
  rw [lintegral_prod_symm (f := fun z ↦ g ((shearTwoLegVEquiv ℓ q) z))
    (hg.comp (shearTwoLegVEquiv ℓ q).measurable).aemeasurable,
    lintegral_prod g hg.aemeasurable]
  simp only [shearTwoLegVEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  exact lintegral_congr fun η ↦ lintegral_add_left_eq_self (fun n ↦ g (η, n)) (ℓ + q + η)

/-- Continuous operator-norm bound for `F₃` and `F₄` `\eqref{eq:opF34}`
(Proposition `prop:op-flat`). -/
theorem opNorm_modelF3_add_F4_le {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ),
      ‖modelF3 d aN cs sk jN jQ jM‖ + ‖modelF4 d aN cs sk jN jQ jM‖ ≤
        C * |aN| * (∫ z, |sk.kernel z| ∂volume) *
          (dyadicScale jQ) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) := by
  obtain ⟨C₃₁, hC₃₁0, hC₃₁⟩ := softSchur_F3_first_fiber_bound cs
  obtain ⟨C₃₂, hC₃₂0, hC₃₂⟩ := softSchur_F3_second_fiber_bound cs
  refine ⟨2 * Real.sqrt (C₃₁ * C₃₂), by positivity, fun aN sk jN jQ jM ↦ ?_⟩
  rw [modelF4_eq_modelF3, ← two_mul]
  have hk1 : 0 ≤ ∫ z, |sk.kernel z| ∂volume := integral_nonneg fun _ ↦ abs_nonneg _
  let U : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) → ℝ := fun p ↦
    Real.sqrt |aN| * Real.sqrt |sk.kernel (p.1.2 - (p.2.2 + p.2.1 + p.1.1))| *
      |chiInScale cs jQ p.2.2| * |rhoScale cs jN p.2.1|
  let V : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) → ℝ := fun p ↦
    Real.sqrt |aN| * Real.sqrt |sk.kernel (p.1.2 - (p.2.2 + p.2.1 + p.1.1))| *
      |rhoScale cs jN p.1.1| * |chiOutScale cs jM p.1.2|
  have hK := (memLp_modelKernel_and_integral_sq aN cs sk jN jQ jM).1.comp_measurePreserving
    (measurePreserving_perm3 d)
  let rot : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) ≃ᵐ
      FreqSpace d × (FreqSpace d × (FreqSpace d × FreqSpace d)) :=
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc
  have hrot_mp : MeasurePreserving rot (volume.prod volume) (volume.prod volume) := by
    simp only [rot, Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).trans
      (measurePreserving_prodAssoc _ _ _)
  have hqmp : QuasiMeasurePreserving
      (fun p : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) ↦
        p.1.2 - (p.2.2 + p.2.1 + p.1.1)) (volume.prod volume) volume := by
    have heq : (fun p : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) ↦
        p.1.2 - (p.2.2 + p.2.1 + p.1.1)) =
        (fun q : FreqSpace d × (FreqSpace d × (FreqSpace d × FreqSpace d)) ↦
          q.1 - (q.2.2.2 + q.2.2.1 + q.2.1)) ∘ rot := rfl
    rw [heq]; exact (qmp_sub_fst volume _
      ((continuous_snd.snd.add continuous_snd.fst).add continuous_fst).measurable).comp
      hrot_mp.quasiMeasurePreserving
  have hsk_meas := aestronglyMeasurable_sqrt_kernel sk hqmp
  have hV_meas : AEStronglyMeasurable V (volume.prod volume) := by
    have hc : Continuous (fun p : (FreqSpace d × FreqSpace d) × (FreqSpace d × FreqSpace d) ↦
        Real.sqrt |aN| * |rhoScale cs jN p.1.1| * |chiOutScale cs jM p.1.2|) := by
      have hr := cs.smooth_rho.continuous; have hco := cs.smooth_chiOut.continuous
      simp only [rhoScale_apply, chiOutScale_apply]; fun_prop
    exact (hc.aestronglyMeasurable.mul hsk_meas).congr (.of_forall fun p ↦ by dsimp [V]; ring)
  have hschur := opNorm_hilbertSchmidtIntegralCLM_schur
    (hK.toLp (modelKernel d aN cs sk jN jQ jM ∘ perm3Equiv d)) U V
    (M_row := |aN| * C₃₁ * (∫ z, |sk.kernel z| ∂volume) * (dyadicScale jQ) ^ (d : ℝ))
    (M_col := |aN| * C₃₂ * (∫ z, |sk.kernel z| ∂volume) * (dyadicScale jM) ^ (d : ℝ))
    (by positivity [dyadicScale_pos jQ]) (by positivity [dyadicScale_pos jM]) hV_meas
    (fun p ↦ by dsimp [U]; positivity) (fun p ↦ by dsimp [V]; positivity)
    (hK.coeFn_toLp.mono fun p hp ↦ by
      rw [hp, Function.comp_apply, perm3Equiv_apply]; simp only [U, V, modelKernel_apply, abs_mul]
      have harg : p.1.2 - p.2.2 - p.2.1 - p.1.1 = p.1.2 - (p.2.2 + p.2.1 + p.1.1) := by abel_nf
      rw [harg]
      refine le_of_eq ?_
      calc |aN| * |rhoScale cs jN p.2.1| * |rhoScale cs jN p.1.1| * |chiInScale cs jQ p.2.2| *
            |chiOutScale cs jM p.1.2| * |sk.kernel (p.1.2 - (p.2.2 + p.2.1 + p.1.1))|
          = Real.sqrt |aN| ^ 2 * Real.sqrt |sk.kernel (p.1.2 - (p.2.2 + p.2.1 + p.1.1))| ^ 2 *
              |rhoScale cs jN p.2.1| * |rhoScale cs jN p.1.1| *
              |chiInScale cs jQ p.2.2| * |chiOutScale cs jM p.1.2| := by
            rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]; ring
        _ = _ := by ring)
    (.of_forall fun w ↦ by
      have hdom : Integrable (fun p : FreqSpace d × FreqSpace d ↦
          (9 * |aN|) * (|sk.kernel p.1| * chiInScale cs jQ p.2 ^ 2)) volume := by
        rw [Measure.volume_eq_prod]; simp only [chiInScale_apply]
        exact (sk.integrable.abs.mul_prod
          (integrable_inv_smul_sq cs.smooth_chiIn.continuous cs.compactSupport_chiIn jQ)).const_mul
          (9 * |aN|)
      have hmeas_p : AEStronglyMeasurable (fun p : FreqSpace d × FreqSpace d ↦
          |aN| * (|sk.kernel p.1| * chiInScale cs jQ p.2 ^ 2 *
            rhoScale cs jN (w.2 - p.2 - w.1 - p.1) ^ 2)) volume := by
        have hc : Continuous (fun p : FreqSpace d × FreqSpace d ↦
            |aN| * chiInScale cs jQ p.2 ^ 2 * rhoScale cs jN (w.2 - p.2 - w.1 - p.1) ^ 2) := by
          have hr := cs.smooth_rho.continuous; have hci := cs.smooth_chiIn.continuous
          simp only [rhoScale_apply, chiInScale_apply]; fun_prop
        exact (hc.aestronglyMeasurable.mul
          (sk.integrable.abs.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)).congr
          (.of_forall fun p ↦ by simp only [Pi.mul_apply, Function.comp_apply]; ring)
      have hint_p := hdom.mono' hmeas_p (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have h9 := rhoScale_sq_le_nine cs jN (w.2 - p.2 - w.1 - p.1)
        have hbase : 0 ≤ |aN| * |sk.kernel p.1| * chiInScale cs jQ p.2 ^ 2 := by positivity
        nlinarith)
      refine integrable_and_integral_le_of_mp
        (measurePreserving_shearTwoLegREquiv w.1 w.2) ?_ hint_p ?_
      · ext (p : FreqSpace d × FreqSpace d)
        simp only [Function.comp_apply, U, shearTwoLegREquiv, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _),
          sq_abs, sq_abs]
        have hsub : w.2 - (p.2 + (w.2 - p.2 - w.1 - p.1) + w.1) = p.1 := by abel_nf
        rw [hsub]; ring
      · rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hC₃₁ sk jN jQ w.1 w.2) (abs_nonneg _)).trans_eq (by ring))
    (.of_forall fun r ↦ by
      let g : FreqSpace d × FreqSpace d → ℝ := fun p ↦
        |aN| * |sk.kernel p.1| *
          (rhoScale cs jN p.2 ^ 2 * chiOutScale cs jM (r.1 + r.2 + p.2 + p.1) ^ 2)
      have hg_meas : AEStronglyMeasurable g volume := by
        have hc : Continuous (fun p : FreqSpace d × FreqSpace d ↦
            |aN| * (rhoScale cs jN p.2 ^ 2 * chiOutScale cs jM (r.1 + r.2 + p.2 + p.1) ^ 2)) := by
          have hr := cs.smooth_rho.continuous; have hco := cs.smooth_chiOut.continuous
          simp only [rhoScale_apply, chiOutScale_apply]; fun_prop
        exact (hc.aestronglyMeasurable.mul
          (sk.integrable.abs.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)).congr
          (.of_forall fun p ↦ by dsimp only [g, Pi.mul_apply, Function.comp_apply]; ring)
      have hchi_int := integrable_inv_smul_sq cs.smooth_chiOut.continuous
        cs.compactSupport_chiOut jM
      have hg_lint : ∫⁻ p, ENNReal.ofReal (g p) ∂volume ≤
          ENNReal.ofReal (|aN| * C₃₂ * (∫ z, |sk.kernel z| ∂volume) *
            (dyadicScale jM) ^ (d : ℝ)) := by
        rw [Measure.volume_eq_prod, lintegral_prod (fun p ↦ ENNReal.ofReal (g p))
          (ENNReal.measurable_ofReal.comp_aemeasurable hg_meas.aemeasurable)]
        have hinner : ∀ z : FreqSpace d, ∫⁻ η : FreqSpace d, ENNReal.ofReal (g (z, η)) ∂volume ≤
            ENNReal.ofReal (|aN| * |sk.kernel z|) *
              ENNReal.ofReal (C₃₂ * (dyadicScale jM) ^ (d : ℝ)) := fun z ↦ by
          have hfac : ∀ η, ENNReal.ofReal (g (z, η)) = ENNReal.ofReal (|aN| * |sk.kernel z|) *
              ENNReal.ofReal (rhoScale cs jN η ^ 2 * chiOutScale cs jM (r.1 + r.2 + η + z) ^ 2) :=
            fun η ↦ by dsimp [g]; rw [ENNReal.ofReal_mul (by positivity)]
          simp_rw [hfac, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hdom_η : Integrable (fun η : FreqSpace d ↦
              9 * cs.chiOut ((dyadicScale jM)⁻¹ • (η + (r.1 + r.2 + z))) ^ 2) volume :=
            (hchi_int.comp_add_right (r.1 + r.2 + z)).const_mul 9
          have hint_η : Integrable (fun η : FreqSpace d ↦
              rhoScale cs jN η ^ 2 * chiOutScale cs jM (r.1 + r.2 + η + z) ^ 2) volume := by
            refine hdom_η.mono' (by
              have hr := cs.smooth_rho.continuous; have hco := cs.smooth_chiOut.continuous
              simp only [rhoScale_apply, chiOutScale_apply]; fun_prop) (.of_forall fun η ↦ ?_)
            rw [Real.norm_of_nonneg (by positivity), chiOutScale_apply,
              show r.1 + r.2 + η + z = η + (r.1 + r.2 + z) by abel_nf]
            have h9 := rhoScale_sq_le_nine cs jN η
            nlinarith [sq_nonneg (cs.chiOut ((dyadicScale jM)⁻¹ • (η + (r.1 + r.2 + z))))]
          rw [← ofReal_integral_eq_lintegral_ofReal hint_η (.of_forall fun _ ↦ by positivity)]
          exact ENNReal.ofReal_le_ofReal (hC₃₂ jN jM r.1 r.2 z)
        calc ∫⁻ z : FreqSpace d, ∫⁻ η : FreqSpace d, ENNReal.ofReal (g (z, η)) ∂volume ∂volume
            ≤ ∫⁻ z : FreqSpace d, ENNReal.ofReal (|aN| * |sk.kernel z|) *
                ENNReal.ofReal (C₃₂ * (dyadicScale jM) ^ (d : ℝ)) ∂volume :=
              lintegral_mono hinner
          _ = (∫⁻ z : FreqSpace d, ENNReal.ofReal (|aN| * |sk.kernel z|) ∂volume) *
                ENNReal.ofReal (C₃₂ * (dyadicScale jM) ^ (d : ℝ)) :=
              lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (|aN| * C₃₂ * (∫ z, |sk.kernel z| ∂volume) *
                (dyadicScale jM) ^ (d : ℝ)) := by
              rw [← ofReal_integral_eq_lintegral_ofReal (sk.integrable.abs.const_mul |aN|)
                (.of_forall fun _ ↦ by positivity), integral_const_mul,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      have hg_int : Integrable g volume := ⟨hg_meas, by
        have hnorm : ∀ p, ‖g p‖ₑ = ENNReal.ofReal (g p) := fun p ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp [g]; positivity)]
        exact (lintegral_congr hnorm).trans_lt (hg_lint.trans_lt ENNReal.ofReal_lt_top)⟩
      have hg_bound : ∫ p, g p ∂volume ≤
          |aN| * C₃₂ * (∫ z, |sk.kernel z| ∂volume) * (dyadicScale jM) ^ (d : ℝ) := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (.of_forall fun p ↦ by dsimp [g]; positivity) hg_meas]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_lint).trans_eq
          (ENNReal.toReal_ofReal (by positivity [dyadicScale_pos jM]))
      refine integrable_and_integral_le_of_mp (measurePreserving_shearTwoLegVEquiv r.1 r.2) ?_
        hg_int hg_bound
      ext (p : FreqSpace d × FreqSpace d)
      simp only [Function.comp_apply, V, g, shearTwoLegVEquiv, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _),
        sq_abs, sq_abs]
      have hsub : r.1 + r.2 + p.2 + p.1 - (r.2 + r.1 + p.2) = p.1 := by abel_nf
      rw [hsub]; ring)
  dsimp only [modelF3, kernelF3]
  refine (mul_le_mul_of_nonneg_left hschur (by norm_num)).trans_eq ?_
  have hprod : (|aN| * C₃₁ * (∫ z, |sk.kernel z| ∂volume) * (dyadicScale jQ) ^ (d : ℝ)) *
      (|aN| * C₃₂ * (∫ z, |sk.kernel z| ∂volume) * (dyadicScale jM) ^ (d : ℝ)) =
      (C₃₁ * C₃₂) * |aN| ^ 2 * (∫ z, |sk.kernel z| ∂volume) ^ 2 *
        ((dyadicScale jQ) ^ (d : ℝ) * (dyadicScale jM) ^ (d : ℝ)) := by ring
  rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq hk1,
    Real.sqrt_mul (Real.rpow_nonneg (dyadicScale_pos jQ).le _),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (dyadicScale_pos jQ).le, ← Real.rpow_mul (dyadicScale_pos jM).le]
  ring_nf

/-- Common Hilbert--Schmidt norm identity and upper bound `\eqref{eq:HS}` (Lemma `lem:HS`). -/
theorem hilbertSchmidtNorm_modelF_le {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ),
      (modelF1 d aN cs sk jN jQ jM).hilbertSchmidtNorm =
        (modelF2 d aN cs sk jN jQ jM).hilbertSchmidtNorm ∧
      (modelF2 d aN cs sk jN jQ jM).hilbertSchmidtNorm =
        (modelF3 d aN cs sk jN jQ jM).hilbertSchmidtNorm ∧
      (modelF3 d aN cs sk jN jQ jM).hilbertSchmidtNorm =
        (modelF4 d aN cs sk jN jQ jM).hilbertSchmidtNorm ∧
      (modelF1 d aN cs sk jN jQ jM).hilbertSchmidtNorm ≤
        C * |aN| * (eLpNorm sk.kernel 2 volume).toReal *
          (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / 2) *
          (dyadicScale jM) ^ ((d : ℝ) / 2) := by
  let iProd : ℝ := 9 * (∫ u : FreqSpace d, cs.rho u ^ 2 ∂volume) *
    (∫ x : FreqSpace d, cs.chiIn x ^ 2 ∂volume) * (∫ y : FreqSpace d, cs.chiOut y ^ 2 ∂volume)
  have hiProd0 : 0 ≤ iProd := by
    have := integral_nonneg (μ := volume) fun u : FreqSpace d ↦ sq_nonneg (cs.rho u)
    have := integral_nonneg (μ := volume) fun x : FreqSpace d ↦ sq_nonneg (cs.chiIn x)
    have := integral_nonneg (μ := volume) fun y : FreqSpace d ↦ sq_nonneg (cs.chiOut y)
    dsimp [iProd]; positivity
  refine ⟨Real.sqrt iProd, Real.sqrt_nonneg _, fun aN sk jN jQ jM ↦ ?_⟩
  obtain ⟨hH, hH_int⟩ := memLp_modelKernel_and_integral_sq aN cs sk jN jQ jM
  let K₀ := hH.toLp (modelKernel d aN cs sk jN jQ jM)
  have hnorm_mp {α : Type} [MeasurableSpace α] {μ : Measure α}
      (e : α ≃ᵐ JointFreq d) (he : MeasurePreserving e μ volume) :
      ‖(hH.comp_measurePreserving he).toLp (modelKernel d aN cs sk jN jQ jM ∘ e)‖ = ‖K₀‖ := by
    simp only [K₀, Lp.norm_toLp]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hH.aestronglyMeasurable he)
  have h1 : (modelF1 d aN cs sk jN jQ jM).hilbertSchmidtNorm = ‖K₀‖ := by
    dsimp only [modelF1, kernelF1]
    rw [MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite]
    exact hnorm_mp _ (measurePreserving_perm1 d)
  have h2 : (modelF2 d aN cs sk jN jQ jM).hilbertSchmidtNorm = ‖K₀‖ := by
    dsimp only [modelF2, kernelF2]
    rw [MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite]
    exact hnorm_mp _ (measurePreserving_perm2 d)
  have h3 : (modelF3 d aN cs sk jN jQ jM).hilbertSchmidtNorm = ‖K₀‖ := by
    dsimp only [modelF3, kernelF3]
    rw [MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite]
    exact hnorm_mp _ (measurePreserving_perm3 d)
  have h4 : (modelF4 d aN cs sk jN jQ jM).hilbertSchmidtNorm = ‖K₀‖ := by
    dsimp only [modelF4, kernelF4]
    rw [MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite]
    exact hnorm_mp _ (measurePreserving_perm4 d)
  refine ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm, ?_⟩
  rw [h1]
  have hK₀_sq : ‖K₀‖ ^ 2 = ∫ x : JointFreq d, modelKernel d aN cs sk jN jQ jM x ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hH.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hsq : ‖K₀‖ ^ 2 ≤
      (Real.sqrt iProd * |aN| * (eLpNorm sk.kernel 2 volume).toReal *
        (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / 2) *
        (dyadicScale jM) ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [hK₀_sq]; refine hH_int.trans_eq ?_
    have hpow (j : ℕ) : ((dyadicScale j) ^ ((d : ℝ) / 2)) ^ 2 = (dyadicScale j) ^ (d : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (dyadicScale_pos j).le]; congr 1; norm_num
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hiProd0, sq_abs,
      hpow jN, hpow jQ, hpow jM]
  exact le_of_sq_le_sq hsq
    (by positivity [dyadicScale_pos jN, dyadicScale_pos jQ, dyadicScale_pos jM])

private lemma schatten_from_opNorm_and_HS {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {r : ℝ} (hr : 2 ≤ r) (T : E →L[ℝ] F) (hT : T.IsHilbertSchmidt)
    (A S : ℝ) (hA0 : 0 ≤ A) (hS0 : 0 ≤ S) (hop : ‖T‖ ≤ A) (hhs : T.hilbertSchmidtNorm ≤ A * S) :
    ((TauCeti.OperatorIdealFamily.schatten ℝ r (by linarith)).gauge T).toReal ≤
      A * S ^ (2 / r) := by
  have hr_pos : 0 < r := by linarith
  have h12r : 0 ≤ 1 - 2 / r := by rw [sub_nonneg, div_le_one hr_pos]; exact hr
  have h2r : 0 ≤ 2 / r := by positivity
  have hop0 := norm_nonneg T
  have hhs0 := T.hilbertSchmidtNorm_nonneg
  calc ((TauCeti.OperatorIdealFamily.schatten ℝ r (by linarith)).gauge T).toReal
      ≤ ‖T‖ ^ (1 - 2 / r) * T.hilbertSchmidtNorm ^ (2 / r) :=
        schatten_gauge_rpow_le_opNorm_mul_hilbertSchmidt hr hT
    _ ≤ A ^ (1 - 2 / r) * (A * S) ^ (2 / r) := by gcongr
    _ = A * S ^ (2 / r) := by
        rw [Real.mul_rpow hA0 hS0, ← mul_assoc, ← Real.rpow_add_of_nonneg hA0 h12r h2r,
          sub_add_cancel, Real.rpow_one]

private lemma isHilbertSchmidt_hilbertSchmidtIntegralCLM
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite ν] (K : Lp ℝ 2 (μ.prod ν)) :
    (MeasureTheory.hilbertSchmidtIntegralCLM K).IsHilbertSchmidt := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 ν)
  exact (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).2
    (MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b K)

private lemma schatten_model_bound {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {r : ℝ} (hr : 2 ≤ r) (aN : ℝ) (sk : SoftIncidenceKernel d)
    (j1 j2 j3 : ℕ) (Cop Chs : ℝ)
    (T : E →L[ℝ] F) (hT : T.IsHilbertSchmidt)
    (hop : ‖T‖ ≤ Cop * |aN| * (∫ z, |sk.kernel z| ∂volume) *
      (dyadicScale j1) ^ ((d : ℝ) / 2) * (dyadicScale j2) ^ ((d : ℝ) / 2))
    (hhs : T.hilbertSchmidtNorm ≤ Chs * |aN| * (eLpNorm sk.kernel 2 volume).toReal *
      (dyadicScale j1) ^ ((d : ℝ) / 2) * (dyadicScale j2) ^ ((d : ℝ) / 2) *
      (dyadicScale j3) ^ ((d : ℝ) / 2)) :
    ((TauCeti.OperatorIdealFamily.schatten ℝ r (by linarith)).gauge T).toReal ≤
      (max Cop 1 * max Chs 1) * |aN| * sk.const *
        (dyadicScale j1) ^ ((d : ℝ) / 2) * (dyadicScale j2) ^ ((d : ℝ) / 2) *
        (dyadicScale j3) ^ ((d : ℝ) / r) := by
  have hk1 : ∫ z, |sk.kernel z| ∂volume ≤ sk.const := by
    rw [SoftIncidenceKernel.const_def]; exact le_max_left _ _
  have hk2 : (eLpNorm sk.kernel 2 volume).toReal ≤ sk.const := by
    rw [SoftIncidenceKernel.const_def]; exact le_max_right _ _
  have hck : 0 ≤ sk.const := (integral_nonneg fun _ ↦ abs_nonneg _).trans hk1
  have hd1 := Real.rpow_nonneg (dyadicScale_pos j1).le ((d : ℝ) / 2)
  have hd2 := Real.rpow_nonneg (dyadicScale_pos j2).le ((d : ℝ) / 2)
  have hd3 := Real.rpow_nonneg (dyadicScale_pos j3).le ((d : ℝ) / 2)
  have hc1 : Cop ≤ max Cop 1 * max Chs 1 :=
    (le_max_left Cop 1).trans (le_mul_of_one_le_right (by positivity) (le_max_right Chs 1))
  have hc2 : Chs ≤ max Cop 1 * max Chs 1 :=
    (le_max_left Chs 1).trans (le_mul_of_one_le_left (by positivity) (le_max_right Cop 1))
  let A : ℝ := (max Cop 1 * max Chs 1) * |aN| * sk.const *
    (dyadicScale j1) ^ ((d : ℝ) / 2) * (dyadicScale j2) ^ ((d : ℝ) / 2)
  refine (schatten_from_opNorm_and_HS hr T hT A ((dyadicScale j3) ^ ((d : ℝ) / 2))
    (by dsimp [A]; positivity) hd3 (hop.trans (by dsimp [A]; gcongr))
    (hhs.trans (by dsimp [A]; gcongr))).trans_eq ?_
  dsimp [A]; rw [← Real.rpow_mul (dyadicScale_pos j3).le]; congr 2; field_simp

/-- Schatten `\mathcal{S}_r` flattening bound for `F₁` `\eqref{eq:Sr1}`
(Proposition `prop:Schatten`). -/
theorem schatten_modelF1_le {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (aN : ℝ)
      (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ),
      ((TauCeti.OperatorIdealFamily.schatten ℝ r (by linarith)).gauge
        (modelF1 d aN cs sk jN jQ jM)).toReal ≤
        C * |aN| * sk.const *
          (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / 2) *
          (dyadicScale jM) ^ ((d : ℝ) / r) := by
  obtain ⟨Cop, _, hCop⟩ := opNorm_modelF1_le cs
  obtain ⟨Chs, _, hChs⟩ := hilbertSchmidtNorm_modelF_le cs
  refine ⟨max Cop 1 * max Chs 1, by positivity, fun {r} hr aN sk jN jQ jM ↦ ?_⟩
  exact schatten_model_bound hr aN sk jN jQ jM Cop Chs _
    (isHilbertSchmidt_hilbertSchmidtIntegralCLM _)
    (hCop aN sk jN jQ jM) (hChs aN sk jN jQ jM).2.2.2

/-- Schatten `\mathcal{S}_r` flattening bound for `F₂` `\eqref{eq:Sr2}`
(Proposition `prop:Schatten`). -/
theorem schatten_modelF2_le {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (aN : ℝ)
      (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ),
      ((TauCeti.OperatorIdealFamily.schatten ℝ r (by linarith)).gauge
        (modelF2 d aN cs sk jN jQ jM)).toReal ≤
        C * |aN| * sk.const *
          (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) *
          (dyadicScale jQ) ^ ((d : ℝ) / r) := by
  obtain ⟨Cop, _, hCop⟩ := opNorm_modelF2_le cs
  obtain ⟨Chs, _, hChs⟩ := hilbertSchmidtNorm_modelF_le cs
  refine ⟨max Cop 1 * max Chs 1, by positivity, fun {r} hr aN sk jN jQ jM ↦ ?_⟩
  refine schatten_model_bound hr aN sk jN jM jQ Cop Chs _
    (isHilbertSchmidt_hilbertSchmidtIntegralCLM _) (hCop aN sk jN jQ jM) ?_
  calc (modelF2 d aN cs sk jN jQ jM).hilbertSchmidtNorm
      = (modelF1 d aN cs sk jN jQ jM).hilbertSchmidtNorm := (hChs aN sk jN jQ jM).1.symm
    _ ≤ Chs * |aN| * (eLpNorm sk.kernel 2 volume).toReal *
          (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / 2) *
          (dyadicScale jM) ^ ((d : ℝ) / 2) := (hChs aN sk jN jQ jM).2.2.2
    _ = _ := by ring

/-- Schatten `\mathcal{S}_r` flattening bound for `F₃` and `F₄` `\eqref{eq:Sr34}`
(Proposition `prop:Schatten`). -/
theorem schatten_modelF3_add_F4_le {d : ℕ} (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (aN : ℝ)
      (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ),
      ((TauCeti.OperatorIdealFamily.schatten ℝ r (by linarith)).gauge
          (modelF3 d aN cs sk jN jQ jM)).toReal +
        ((TauCeti.OperatorIdealFamily.schatten ℝ r (by linarith)).gauge
          (modelF4 d aN cs sk jN jQ jM)).toReal ≤
        C * |aN| * sk.const *
          (dyadicScale jQ) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) *
          (dyadicScale jN) ^ ((d : ℝ) / r) := by
  obtain ⟨Cop, _, hCop⟩ := opNorm_modelF3_add_F4_le cs
  obtain ⟨Chs, _, hChs⟩ := hilbertSchmidtNorm_modelF_le cs
  refine ⟨2 * (max Cop 1 * max Chs 1), by positivity, fun {r} hr aN sk jN jQ jM ↦ ?_⟩
  rw [modelF4_eq_modelF3, ← two_mul]
  refine (mul_le_mul_of_nonneg_left (schatten_model_bound hr aN sk jQ jM jN Cop Chs _
    (isHilbertSchmidt_hilbertSchmidtIntegralCLM _)
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hCop aN sk jN jQ jM)) (by
      calc (modelF3 d aN cs sk jN jQ jM).hilbertSchmidtNorm
          = (modelF1 d aN cs sk jN jQ jM).hilbertSchmidtNorm :=
            ((hChs aN sk jN jQ jM).1.trans (hChs aN sk jN jQ jM).2.1).symm
        _ ≤ Chs * |aN| * (eLpNorm sk.kernel 2 volume).toReal *
              (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / 2) *
              (dyadicScale jM) ^ ((d : ℝ) / 2) := (hChs aN sk jN jQ jM).2.2.2
        _ = _ := by ring)) (by norm_num)).trans_eq (by ring)

end Papers.arxiv_2606_26065
