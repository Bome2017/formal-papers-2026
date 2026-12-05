module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_28224.DiskHardy
public import Papers.arxiv_2610_28224.ModelSpace
public import Papers.arxiv_2610_28224.NecessaryConditionsEquilibrium
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2610_28224.HardySpecializations
import Papers.arxiv_2610_28224.NecessaryConditionsCore
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Existence of Norm-Optimal Model Reduction Solutions and Divided-Difference Errata

Formalization of Theorem `thm:ExistLocalOpt` (`eq:divDiffBasis`, `gmt_systems.tex:974-1036`) from
`arXiv:2610.28224`, under standard Lean axioms: errata counterexamples, the repaired
conjugate-denominator Hermite–Genocchi bridge, projection continuity, existence and interior
equilibrium, and the real-interval specialization.
-/

public section
noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Submodule Topology WithLp
open scoped ComplexConjugate ComplexOrder ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2610_28224

private lemma multCount_eq {Ω : Set ℂ} {r : ℕ} (μ : Fin r → ↥Ω) (i : Fin r) :
    multCount μ i = (Finset.univ.filter fun l : Fin r ↦ μ l = μ i).card := rfl
private lemma norm_sub_starProjection_le_of_mem {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (U : Submodule 𝕜 H) [U.HasOrthogonalProjection] (x : H) {v : H}
    (hv : v ∈ U) : ‖x - U.starProjection x‖ ≤ ‖x - v‖ := by
  have hperp : ⟪x - U.starProjection x, U.starProjection x - v⟫_𝕜 = 0 := inner_eq_zero_symm.mp
    ((Submodule.mem_orthogonal _ _).mp (U.sub_starProjection_mem_orthogonal x) _
      (U.sub_mem (U.starProjection_apply_mem x) hv))
  have hsq : ‖x - v‖ ^ 2 = ‖x - U.starProjection x‖ ^ 2 + ‖U.starProjection x - v‖ ^ 2 := by
    rw [show x - v = (x - U.starProjection x) + (U.starProjection x - v) by abel,
      norm_add_sq (𝕜 := 𝕜), hperp]; simp
  nlinarith [sq_nonneg ‖U.starProjection x - v‖, norm_nonneg (x - U.starProjection x),
    norm_nonneg (x - v)]
private lemma inner_eq_zero_of_norm_le_sub_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H} (hmin : ∀ c : ℂ, ‖u‖ ≤ ‖u - c • v‖) : ⟪v, u⟫_ℂ = 0 := by
  let S : Submodule ℂ H := Submodule.span ℂ {v}
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
  let p : H := S.starProjection u
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (S.starProjection_apply_mem u)
  have hperp : ⟪u - p, p⟫_ℂ = 0 := inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp
    (S.sub_starProjection_mem_orthogonal u) _ (S.starProjection_apply_mem u))
  have hsq : ‖u‖ ^ 2 = ‖u - p‖ ^ 2 + ‖p‖ ^ 2 := by
    rw [show u = (u - p) + p by abel, norm_add_sq (𝕜 := ℂ), hperp]; simp
  have hle : ‖u‖ ^ 2 ≤ ‖u - p‖ ^ 2 := by
    simpa [p, hc] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin c)
  have hp0 : p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖p‖]))
  exact (Submodule.mem_orthogonal _ _).mp
    (by simpa [p, hp0] using S.sub_starProjection_mem_orthogonal u) v (Submodule.subset_span rfl)

/-- Unconjugated first-order divided difference on `DiskHardy` with denominator `w₁ - w₀`. -/
@[expose] def tauPaper (w₀ w₁ : ↥(Metric.ball (0 : ℂ) 1)) : DiskHardy := by
  classical
  exact if w₀ ≠ w₁ then (w₁.1 - w₀.1)⁻¹ • (szegoKer w₁ - szegoKer w₀)
    else conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 w₀.1
theorem tauPaper_def : tauPaper = fun w₀ w₁ ↦ by
    classical
    exact if w₀ ≠ w₁ then (w₁.1 - w₀.1)⁻¹ • (szegoKer w₁ - szegoKer w₀)
      else conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 w₀.1 := rfl
@[simp] theorem tauPaper_self (w₀ : ↥(Metric.ball (0 : ℂ) 1)) :
    tauPaper w₀ w₀ = conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 w₀.1 := by
  classical simp [tauPaper_def]
@[simp] theorem tauPaper_of_ne {w₀ w₁ : ↥(Metric.ball (0 : ℂ) 1)} (h : w₀ ≠ w₁) :
    tauPaper w₀ w₁ = (w₁.1 - w₀.1)⁻¹ • (szegoKer w₁ - szegoKer w₀) := by
  classical simp [tauPaper_def, h]

/-- The unconjugated divided difference `tauPaper` on `DiskHardy` is discontinuous at `(0, 0)`. -/
theorem diskHardy_divDiff_not_continuous : ¬ ContinuousAt (Function.uncurry tauPaper)
    ((⟨0, by simp⟩ : ↥(Metric.ball (0 : ℂ) 1)), ⟨0, by simp⟩) := by
  let z₀ : ↥(Metric.ball (0 : ℂ) 1) := ⟨0, by simp⟩
  let zHalf : ↥(Metric.ball (0 : ℂ) 1) := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  intro hcont
  have h0_val : ⟪tauPaper z₀ z₀, szegoKer zHalf⟫_ℂ = (1 / 2 : ℂ) := by
    rw [tauPaper_self, inner_conjWirtingerSlice_eq isOpen_ball (by simp)
        ((DiskHardy.contDiffOn_kernelSliceExt.contDiffAt
          (isOpen_ball.mem_nhds (by simp))).differentiableAt (by simp)) (szegoKer zHalf),
      DiskHardy.iteratedWirtingerDeriv_one_eq_deriv (szegoKer zHalf) (by simp)]
    have hev : (szegoKer zHalf).eval =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (by simp : (0 : ℂ) ∈ Metric.ball 0 1))
        fun z hz ↦ by rw [eval_szegoKer zHalf hz]; simp [zHalf]
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - (1 / 2 : ℂ) * z) (-(1 / 2 : ℂ)) 0 := by
      convert ((hasDerivAt_id (0 : ℂ)).const_mul (-(1 / 2 : ℂ))).const_add 1 using 1
      · ext z; simp [id]; ring
      · ring
    have hd : HasDerivAt (fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹) (1 / 2 : ℂ) 0 := by
      convert hlin.inv (by norm_num) using 1; ring
    rw [hev.deriv_eq, hd.deriv]
  let γ : ℝ → ↥(Metric.ball (0 : ℂ) 1) × ↥(Metric.ball (0 : ℂ) 1) := fun t ↦
    (z₀, ⟨if |t| < 1 then Complex.I * (t : ℂ) else 0, by
      split_ifs with h; · simpa [mem_ball_zero_iff, Complex.norm_real] using h
      · simp⟩)
  have hγ_tend : Tendsto γ (𝓝[≠] (0 : ℝ)) (𝓝 (z₀, z₀)) := by
    rw [nhds_prod_eq]; refine tendsto_const_nhds.prodMk (tendsto_subtype_rng.mpr ?_)
    have hev : (fun t : ℝ ↦ if |t| < 1 then Complex.I * (t : ℂ) else 0) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ Complex.I * (t : ℂ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [mem_ball_zero_iff] using ht) h
    exact ((tendsto_const_nhds.mul Complex.continuous_ofReal.continuousAt.tendsto |>.congr'
      hev.symm).mono_left nhdsWithin_le_nhds).trans (by simp [z₀])
  have hlim_neg : Tendsto (fun t : ℝ ↦ ⟪Function.uncurry tauPaper (γ t), szegoKer zHalf⟫_ℂ)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℂ))) := by
    have hev : (fun t : ℝ ↦ ⟪Function.uncurry tauPaper (γ t), szegoKer zHalf⟫_ℂ) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ -(1 / 2 : ℂ) / (1 - (1 / 2 : ℂ) * (Complex.I * t)) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
        self_mem_nhdsWithin] with t ht ht_ne
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      have hne_sub : z₀ ≠ (γ t).2 := fun h ↦
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht_ne)
          (by have := congrArg Subtype.val h; simpa [γ, z₀, ht] using this.symm)
      change ⟪tauPaper (γ t).1 (γ t).2, szegoKer zHalf⟫_ℂ = _
      rw [show (γ t).1 = z₀ from rfl, tauPaper_of_ne hne_sub]; simp only [γ, ht, ↓reduceIte]
      rw [inner_smul_left, inner_sub_left, inner_szegoKer, inner_szegoKer,
        eval_szegoKer zHalf (mem_ball_zero_iff.mpr (by simpa using ht)),
        eval_szegoKer zHalf (by simp : (0 : ℂ) ∈ Metric.ball 0 1)]
      have hconj2 : starRingEnd ℂ (2 : ℂ) = 2 := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
      simp only [z₀, zHalf, sub_zero, mul_zero, inv_one, map_inv₀, map_div₀, map_one, map_mul,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal, hconj2]
      have hd1 : 1 - (1 / 2 : ℂ) * (Complex.I * t) ≠ 0 := fun h ↦ by
        have hn : ‖(1 / 2 : ℂ) * (Complex.I * t)‖ < 1 := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
        rw [(sub_eq_zero.mp h).symm, norm_one] at hn; linarith
      have hd2 : 2 - Complex.I * (t : ℂ) ≠ 0 := fun h ↦ hd1 (by linear_combination (1 / 2 : ℂ) * h)
      field_simp [hd1, hd2, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ht_ne]; ring
    simpa using (((continuousAt_const (y := (-(1 / 2 : ℂ)))).div
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) - (1 / 2 : ℂ) * (Complex.I * t)) 0)
      (by norm_num)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).congr' hev.symm
  have heq : (1 / 2 : ℂ) = -(1 / 2 : ℂ) := tendsto_nhds_unique
    (h0_val ▸ ((hcont.tendsto.comp hγ_tend).inner tendsto_const_nhds)) hlim_neg
  norm_num at heq

/-- Raw kernel-slice span `span {ξ_{λ_j}}` packaged as a `ClosedSubmodule ℂ H`. -/
@[expose] def rawSliceSubspace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {r : ℕ} (μ : Fin r → ↥Ω) : ClosedSubmodule ℂ H :=
  ⟨Submodule.span ℂ (Set.range fun j : Fin r ↦ RKHS.scalarKer H (μ j)), by
    have : FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun j : Fin r ↦ RKHS.scalarKer H (μ j))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact Submodule.isClosed_of_finiteDimensional _⟩
theorem rawSliceSubspace_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {r : ℕ} (μ : Fin r → ↥Ω) :
    (rawSliceSubspace H Ω μ : Submodule ℂ H) =
      Submodule.span ℂ (Set.range fun j : Fin r ↦ RKHS.scalarKer H (μ j)) := rfl

/-- Raw-slice projection onto `span {ξ_{λ_j}}` is discontinuous at `(0, 0)` on `DiskHardy`. -/
theorem rawSliceProjection_not_continuous :
    let Ω : Set ℂ := Metric.ball 0 1
    let z₀ : ↥Ω := ⟨0, by simp [Ω]⟩
    let zHalf : ↥Ω := ⟨(1 / 2 : ℂ), by simp [Ω]; norm_num⟩
    let G : DiskHardy := szegoKer zHalf - szegoKer z₀
    ¬ ContinuousAt (fun lam : Fin 2 → ↥Ω ↦
      ((rawSliceSubspace DiskHardy Ω lam : Submodule ℂ DiskHardy).starProjection G : DiskHardy))
      (fun _ ↦ z₀) := by
  intro Ω z₀ zHalf G hcont
  let P : (Fin 2 → ↥Ω) → DiskHardy := fun lam ↦
    ((rawSliceSubspace DiskHardy Ω lam : Submodule ℂ DiskHardy).starProjection G : DiskHardy)
  have hP0 : P (fun _ ↦ z₀) = 0 := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
    rw [sub_zero, rawSliceSubspace_coe, Submodule.mem_orthogonal]; intro v hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
    rw [sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_left, scalarKer_diskHardy_eq, inner_sub_right, inner_szegoKer, inner_szegoKer,
      eval_szegoKer zHalf (by simp [Ω] : (0 : ℂ) ∈ Ω),
      eval_szegoKer z₀ (by simp [Ω] : (0 : ℂ) ∈ Ω)]; simp [z₀]
  let lam : ℝ → Fin 2 → ↥Ω := fun t ↦ ![z₀, ⟨if |t| < 1 / 2 then (t : ℂ) else 0, by
    split_ifs with h; · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    · simp [Ω]⟩]
  have hlam_tend : Tendsto lam (𝓝[≠] (0 : ℝ)) (𝓝 (fun _ ↦ z₀)) := by
    refine tendsto_pi_nhds.mpr fun j ↦ ?_; fin_cases j; · exact tendsto_const_nhds
    · refine tendsto_subtype_rng.mpr ?_
      have hev : (fun t : ℝ ↦ if |t| < 1 / 2 then (t : ℂ) else 0) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ ↦ (t : ℂ) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
          fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [mem_ball_zero_iff] using ht) h
      exact ((Complex.continuous_ofReal.continuousAt.tendsto.congr' hev.symm).mono_left
        nhdsWithin_le_nhds).trans (by simp [z₀])
  let v : ℝ → DiskHardy := fun t ↦ (t : ℂ)⁻¹ • (szegoKer (lam t 1) - szegoKer z₀)
  have hv_bound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖v t‖ ≤ 2 ∧ ‖⟪v t, G⟫_ℂ‖ = ‖(2 - (t : ℂ))⁻¹‖ := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with t ht ht_ne
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    have hlam1 : ((lam t 1).1 : ℂ) = t := ite_eq_left_iff.mpr fun h ↦ absurd ht h
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
    have hv_le : ‖v t‖ ≤ 2 := by
      have hsq : ‖v t‖ ^ 2 = (⟪v t, v t⟫_ℂ).re := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
      have hinn : ⟪v t, v t⟫_ℂ = (1 - (t : ℂ) ^ 2)⁻¹ := by
        dsimp only [v]
        rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_szegoKer, inner_szegoKer, inner_szegoKer, inner_szegoKer,
          eval_szegoKer (lam t 1) (lam t 1).2, eval_szegoKer (lam t 1) z₀.2,
          eval_szegoKer z₀ (lam t 1).2, eval_szegoKer z₀ z₀.2, hlam1, show z₀.1 = 0 from rfl,
          Complex.star_def, map_inv₀, Complex.conj_ofReal, map_zero, mul_zero, zero_mul, sub_zero,
          inv_one]
        have h1t : 1 - (t : ℂ) * (t : ℂ) ≠ 0 := fun h0 ↦ by
          have h2 : |t| ^ 2 = 1 := by
            simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq] using
              congrArg (fun z : ℂ ↦ ‖z‖) (sub_eq_zero.mp h0).symm
          nlinarith [abs_nonneg t]
        field_simp [ht_c, h1t, (by simpa [sq] using h1t : 1 - (t : ℂ) ^ 2 ≠ 0)]; ring
      have hre : ((1 - (t : ℂ) ^ 2)⁻¹).re = (1 - t ^ 2)⁻¹ := by
        rw [show (1 - (t : ℂ) ^ 2)⁻¹ = (((1 - t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
      rw [hinn, hre] at hsq
      have h4 : (1 - t ^ 2)⁻¹ ≤ 4 :=
        (inv_le_iff_one_le_mul₀ (by nlinarith [abs_lt.mp ht])).mpr (by nlinarith [abs_lt.mp ht])
      nlinarith [norm_nonneg (v t)]
    refine ⟨hv_le, congrArg (‖·‖) ?_⟩; dsimp only [v, G]
    have hconj2 : starRingEnd ℂ (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    rw [inner_smul_left, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_szegoKer, inner_szegoKer, inner_szegoKer, inner_szegoKer,
      eval_szegoKer zHalf (lam t 1).2, eval_szegoKer zHalf z₀.2,
      eval_szegoKer z₀ (lam t 1).2, eval_szegoKer z₀ z₀.2, hlam1, show z₀.1 = 0 from rfl,
      show zHalf.1 = 1 / 2 from rfl, Complex.star_def, map_inv₀, map_div₀, map_one,
      Complex.conj_ofReal, map_zero, mul_zero, zero_mul, sub_zero, inv_one, hconj2]
    have h2t : 2 - (t : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith [abs_lt.mp ht]
    field_simp [ht_c, h2t, (fun h ↦ h2t (by linear_combination 2 * h) :
      1 - (1 / 2 : ℂ) * (t : ℂ) ≠ 0)]; ring
  have hzero_lim : Tendsto (fun t : ℝ ↦ ‖⟪v t, G⟫_ℂ‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [P, hP0] using ((hcont.tendsto.comp hlam_tend).norm).const_mul (2 : ℝ))
    filter_upwards [hv_bound] with t ⟨hv_le, _⟩
    have hv_mem : v t ∈ (rawSliceSubspace DiskHardy Ω (lam t) : Submodule ℂ DiskHardy) := by
      rw [rawSliceSubspace_coe]; refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · rw [← scalarKer_diskHardy_eq]; exact Submodule.subset_span ⟨1, rfl⟩
      · rw [← scalarKer_diskHardy_eq]; exact Submodule.subset_span ⟨0, rfl⟩
    have horth : ⟪v t, G - P (lam t)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal G) _ hv_mem
    rw [inner_sub_right, sub_eq_zero] at horth; rw [horth]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv_le (norm_nonneg _))
  have hhalf_lim : Tendsto (fun t : ℝ ↦ ‖⟪v t, G⟫_ℂ‖) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    simpa using (((by fun_prop : ContinuousAt (fun t : ℝ ↦ (2 : ℂ) - (t : ℂ)) 0).inv₀
      (by norm_num)).norm.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).congr'
      (hv_bound.mono fun t ⟨_, ht_eq⟩ ↦ ht_eq.symm)
  exact absurd (tendsto_nhds_unique hzero_lim hhalf_lim) (by norm_num)
/-- Even for a `C^∞` antiholomorphic kernel with `ξ_λ ≠ 0`, rank drop `finrank (equibSubspace) < r`
breaks continuity of `P_{V_r(λ̃)}[G]`, witnessed on `{c₀ + c₁ z² + c₂ z³}` with `G = e₁`. -/
theorem rankDrop_equibProjection_not_continuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : RKHS ℂ H ↥(Set.univ : Set ℂ) ℂ) (G : H) (lam₀ : Fin 2 → ↥(Set.univ : Set ℂ)),
      G ∈ genModelSpace H Set.univ 3 ∧
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) (kernelSliceExt H Set.univ) Set.univ ∧
      (∀ z ∈ (Set.univ : Set ℂ), TauCeti.wirtingerDeriv (kernelSliceExt H Set.univ) z 1 = 0) ∧
      (∀ z : ℂ, kernelSliceExt H Set.univ z ≠ 0) ∧
      Module.finrank ℂ (equibSubspace H Set.univ lam₀ : Submodule ℂ H) < 2 ∧
      ¬ ContinuousAt (fun lam : Fin 2 → ↥(Set.univ : Set ℂ) ↦
        ((equibSubspace H Set.univ lam : Submodule ℂ H).starProjection G : H)) lam₀ := by
  let H₀ := EuclideanSpace ℂ (Fin 3)
  let toFun : H₀ →ₗ[ℂ] (↥(Set.univ : Set ℂ) → ℂ) :=
    { toFun := fun c z ↦ c.ofLp 0 + c.ofLp 1 * z.1 ^ 2 + c.ofLp 2 * z.1 ^ 3
      map_add' := fun u v ↦ by
        ext z; rw [Pi.add_apply]; change (u.ofLp 0 + v.ofLp 0) + (u.ofLp 1 + v.ofLp 1) * z.1 ^ 2 +
          (u.ofLp 2 + v.ofLp 2) * z.1 ^ 3 = _; ring
      map_smul' := fun a u ↦ by
        ext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change a * u.ofLp 0 + a * u.ofLp 1 * z.1 ^ 2 + a * u.ofLp 2 * z.1 ^ 3 = _; ring }
  let φ : Fin 3 → H₀ := EuclideanSpace.basisFun (Fin 3) ℂ
  have hφ := (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.linearIndependent
  let H := FinDimFunctionSpace toFun φ hφ
  have hto : Function.Injective toFun := (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
    have h0 : c.ofLp 0 = 0 := by simpa [toFun] using congrFun hc ⟨0, trivial⟩
    have h1 := congrFun hc ⟨1, trivial⟩; have hm1 := congrFun hc ⟨-1, trivial⟩
    simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk] at h1 hm1; norm_num at h1 hm1
    have hc1 : c.ofLp 1 = 0 := by linear_combination (1 / 2 : ℂ) * (h1 + hm1 - 2 * h0)
    have hc2 : c.ofLp 2 = 0 := by linear_combination (1 / 2 : ℂ) * (h1 - hm1)
    apply (WithLp.equiv 2 (Fin 3 → ℂ)).injective; funext i; fin_cases i <;> assumption
  let instR : RKHS ℂ H ↥(Set.univ : Set ℂ) ℂ := FinDimFunctionSpace.rkhsOfInjective hto
  let e : Fin 3 → H := fun k ↦ ⟨φ k⟩
  have he_amb : ∀ k : Fin 3, (e k).toAmbient = φ k := fun k ↦ by
    apply (WithLp.equiv 2 (Fin 3 → ℂ)).injective; funext j
    change (∑ i : Fin 3, (φ k) i • φ i).ofLp j = (φ k).ofLp j
    fin_cases k <;> fin_cases j <;> simp [H₀, φ, EuclideanSpace.basisFun_apply]
  have hinner_e : ∀ (k : Fin 3) (u : H), ⟪e k, u⟫_ℂ = u.coords.ofLp k := fun k u ↦ by
    change ⟪EuclideanSpace.basisFun (Fin 3) ℂ k, u.coords⟫_ℂ = u.coords.ofLp k
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hker_eq : ∀ z : ℂ,
      kernelSliceExt H Set.univ z = e 0 + (star z ^ 2) • e 1 + (star z ^ 3) • e 2 := fun z ↦ by
    apply Papers.arxiv_2610_28224.FinDimFunctionSpace.ext
    apply (WithLp.equiv 2 (Fin 3 → ℂ)).injective; funext k
    change (kernelSliceExt H Set.univ z).coords.ofLp k =
      (φ 0).ofLp k + star z ^ 2 * (φ 1).ofLp k + star z ^ 3 * (φ 2).ofLp k
    rw [← hinner_e k, kernelSliceExt_apply_mem (Set.mem_univ z), RKHS.inner_scalarKer_right]
    change star (toFun (e k).toAmbient ⟨z, trivial⟩) = _
    rw [he_amb k]; fin_cases k <;> simp [toFun, φ, EuclideanSpace.basisFun_apply]
  let ψ : ℂ → H := fun w ↦ e 0 + (w ^ 2) • e 1 + (w ^ 3) • e 2
  have hker_ψ : kernelSliceExt H Set.univ = fun z ↦ ψ (Complex.conjCLE z) :=
    funext fun z ↦ by simp [ψ, hker_eq z]
  have hcd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (kernelSliceExt H Set.univ) Set.univ := by
    have hψ_c : ContDiff ℂ (⊤ : WithTop ℕ∞) ψ := by dsimp [ψ]; fun_prop
    exact hker_ψ ▸ (hψ_c.restrict_scalars ℝ |>.comp Complex.conjCLE.contDiff).contDiffOn
  have hanti : ∀ z ∈ (univ : Set ℂ), TauCeti.wirtingerDeriv (kernelSliceExt H univ) z 1 = 0 :=
    wirtingerDeriv_kernelSliceExt_eq_zero_of_differentiableOn isOpen_univ fun F z _ ↦ by
      have hF : ∑ j : Fin 3, F.coords j • φ j = F.coords := by
        apply (WithLp.equiv 2 (Fin 3 → ℂ)).injective; funext k
        fin_cases k <;> simp [H₀, Fin.sum_univ_three, φ, EuclideanSpace.basisFun_apply]
      have hev : evalExt H Set.univ F =
          fun w : ℂ ↦ F.coords.ofLp 0 + F.coords.ofLp 1 * w ^ 2 + F.coords.ofLp 2 * w ^ 3 := by
        ext w; rw [evalExt_apply_mem F (Set.mem_univ w)]
        change toFun (∑ j : Fin 3, F.coords j • φ j) ⟨w, trivial⟩ = _; rw [hF]; rfl
      rw [hev]; exact (by fun_prop : Differentiable ℂ
        (fun w : ℂ ↦ F.coords.ofLp 0 + F.coords.ofLp 1 * w ^ 2 + F.coords.ofLp 2 * w ^ 3)
        ).differentiableOn z trivial
  have hker_ne : ∀ z : ℂ, kernelSliceExt H Set.univ z ≠ 0 := fun z h0 ↦ by
    have h0' := congrArg (fun u : H ↦ u.coords.ofLp 0) h0; rw [hker_eq z] at h0'
    change (φ 0).ofLp 0 + star z ^ 2 * (φ 1).ofLp 0 + star z ^ 3 * (φ 2).ofLp 0 = 0 at h0'
    simp [φ, EuclideanSpace.basisFun_apply] at h0'
  let lam₀ : Fin 2 → ↥(Set.univ : Set ℂ) := fun _ ↦ ⟨0, trivial⟩
  have hcws0 : conjWirtingerSlice H Set.univ 1 0 = 0 := by
    have hψ0 : HasDerivAt ψ 0 (Complex.conjCLE 0) := by
      rw [map_zero]
      convert ((hasDerivAt_const (0 : ℂ) (e 0)).add
        ((hasDerivAt_pow 2 (0 : ℂ)).smul_const (e 1))).add
        ((hasDerivAt_pow 3 (0 : ℂ)).smul_const (e 2)) using 1; simp
    have hfd0 := (hψ0.hasFDerivAt.restrictScalars ℝ).comp (0 : ℂ) Complex.conjCLE.hasFDerivAt
    rw [conjWirtingerSlice_succ, show conjWirtingerSlice H Set.univ 0 = ψ ∘ Complex.conjCLE
      from funext fun z ↦ by rw [conjWirtingerSlice_zero, hker_ψ]; rfl,
      TauCeti.conjWirtingerDeriv_apply, hfd0.fderiv]; simp
  have hV0_eq : (equibSubspace H Set.univ lam₀ : Submodule ℂ H) = Submodule.span ℂ {e 0} := by
    rw [equibSubspace_coe]; refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, d, hd, rfl⟩
      rw [multCount_eq, show Finset.univ.filter (fun l : Fin 2 ↦ lam₀ l = lam₀ i) = Finset.univ by
        ext l; simp [lam₀], Finset.card_univ, Fintype.card_fin] at hd
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · simp only [lam₀, conjWirtingerSlice_zero, hker_eq 0, star_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero]
        exact Submodule.subset_span rfl
      · simp only [lam₀, hcws0, SetLike.mem_coe, Submodule.zero_mem]
    · rintro _ rfl; refine Submodule.subset_span ⟨0, 0, multCount_pos _ _, ?_⟩
      simp [lam₀, hker_eq 0]
  have hfin_lt : Module.finrank ℂ (equibSubspace H Set.univ lam₀ : Submodule ℂ H) < 2 := by
    rw [hV0_eq, finrank_span_singleton fun h ↦ by
      have h0 := congrArg (fun u : H ↦ u.coords.ofLp 0) h
      change (φ 0).ofLp 0 = 0 at h0; simp [φ, EuclideanSpace.basisFun_apply] at h0]; norm_num
  have he1_gen : e 1 ∈ genModelSpace H Set.univ 3 := by
    let μ : Fin 3 → ↥(Set.univ : Set ℂ) := ![⟨0, trivial⟩, ⟨1, trivial⟩, ⟨-1, trivial⟩]
    refine ⟨μ, fun a b hab ↦ ?_, ?_⟩
    · have hv := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;>
        first | rfl | (simp [μ] at hv; done) | (simp [μ] at hv; norm_num at hv)
    · rw [show e 1 = (1 / 2 : ℂ) • RKHS.scalarKer H (μ 1) +
          (1 / 2 : ℂ) • RKHS.scalarKer H (μ 2) - RKHS.scalarKer H (μ 0) by
        simp_rw [← kernelSliceExt_apply_mem (H := H) (Ω := Set.univ) (Set.mem_univ _), hker_eq]
        simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          star_zero, star_one, star_neg]; norm_num; module]
      exact Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))) (Submodule.subset_span ⟨0, rfl⟩)
  refine ⟨H, inferInstance, inferInstance, inferInstance, instR, e 1, lam₀, he1_gen, hcd, hanti,
    hker_ne, hfin_lt, fun hcont ↦ ?_⟩
  let P : (Fin 2 → ↥(Set.univ : Set ℂ)) → H := fun lam ↦
    ((equibSubspace H Set.univ lam : Submodule ℂ H).starProjection (e 1) : H)
  have hP0 : P lam₀ = 0 := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
    rw [sub_zero, hV0_eq, Submodule.mem_orthogonal]; rintro v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [inner_smul_left, hinner_e 0 (e 1)]; simp [e, φ, EuclideanSpace.basisFun_apply]
  let lamT : ℝ → Fin 2 → ↥(Set.univ : Set ℂ) := fun t ↦ ![⟨0, trivial⟩, ⟨(t : ℂ), trivial⟩]
  have hlamT : Tendsto lamT (𝓝[≠] (0 : ℝ)) (𝓝 lam₀) := by
    refine (tendsto_pi_nhds.mpr fun j ↦ ?_).mono_left nhdsWithin_le_nhds; fin_cases j
    exacts [tendsto_const_nhds, tendsto_subtype_rng.mpr
      Complex.continuous_ofReal.continuousAt.tendsto]
  have hP_tend : Tendsto (fun t : ℝ ↦ P (lamT t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [P, hP0, Function.comp_def] using hcont.tendsto.comp hlamT
  have hP_dist : Tendsto (fun t : ℝ ↦ ‖e 1 - P (lamT t)‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have he2_norm : ‖e 2‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.1 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    let vt : H := ((t : ℂ) ^ 2)⁻¹ • (kernelSliceExt H univ (t : ℂ) - kernelSliceExt H univ 0)
    have hvt_eq : vt = e 1 + (t : ℂ) • e 2 := by
      dsimp only [vt]; rw [hker_eq (t : ℂ), hker_eq 0, Complex.star_def, Complex.conj_ofReal,
        map_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero]
      rw [show e 0 + (t : ℂ) ^ 2 • e 1 + (t : ℂ) ^ 3 • e 2 - e 0 =
          (t : ℂ) ^ 2 • (e 1 + (t : ℂ) • e 2) from by rw [smul_add, smul_smul, ← pow_succ]; module,
        inv_smul_smul₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht))]
    have hvt_mem : vt ∈ (equibSubspace H Set.univ (lamT t) : Submodule ℂ H) := by
      rw [equibSubspace_coe]; refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · refine Submodule.subset_span ⟨1, 0, multCount_pos _ _, ?_⟩; simp [lamT]
      · refine Submodule.subset_span ⟨0, 0, multCount_pos _ _, ?_⟩; simp [lamT]
    refine (norm_sub_starProjection_le_of_mem _ (e 1) hvt_mem).trans_eq ?_
    rw [hvt_eq, show e 1 - (e 1 + (t : ℂ) • e 2) = -((t : ℂ) • e 2) from by module,
      norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, he2_norm, mul_one]
  have he1_zero : ‖e 1‖ = 0 :=
    tendsto_nhds_unique (by simpa using (tendsto_const_nhds.sub hP_tend).norm) hP_dist
  linarith [show ‖e 1‖ = 1 from (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.1 1]
private lemma span_replace_last {𝕜 H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
    (W : Submodule 𝕜 H) {a b w : H} {c : 𝕜} (hc : c ≠ 0) (hw : w ∈ W) (hrec : c • a = b - w) :
    W ⊔ Submodule.span 𝕜 {a} = W ⊔ Submodule.span 𝕜 {b} := by
  refine le_antisymm (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))
    (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))
  · rw [show a = c⁻¹ • (b - w) by rw [← hrec, inv_smul_smul₀ hc]]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.subset_span rfl)) (Submodule.mem_sup_left hw))
  · rw [show b = c • a + w by rw [hrec]; abel]; exact Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_sup_right (Submodule.subset_span rfl))) (Submodule.mem_sup_left hw)
private lemma succAbove_perm_of_ne {m : ℕ} (x : Fin (m + 2)) {f : Fin (m + 1) → Fin (m + 2)}
    (hf_inj : Function.Injective f) (hf_ne : ∀ i, f i ≠ x) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), x.succAbove ∘ σ = f := by
  have hcard : Fintype.card (Fin (m + 1)) = Fintype.card {y : Fin (m + 2) // y ≠ x} := by
    simp [Fintype.card_subtype_compl]
  let e₁ := Equiv.ofBijective (fun i : Fin (m + 1) ↦ (⟨x.succAbove i, x.succAbove_ne i⟩ :
    {y : Fin (m + 2) // y ≠ x})) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h), hcard⟩)
  let e₂ := Equiv.ofBijective (fun i : Fin (m + 1) ↦ (⟨f i, hf_ne i⟩ : {y : Fin (m + 2) // y ≠ x}))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), hcard⟩)
  refine ⟨e₂.trans e₁.symm, funext fun i ↦ ?_⟩
  change (e₁ (e₁.symm (e₂ i))).1 = f i; rw [Equiv.apply_symm_apply]; rfl
private lemma sub_smul_succAbove {𝕜 α H : Type*} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H]
    {M : ℕ} (P : α → Prop) (φ : α → 𝕜) (T : ∀ m : ℕ, (Fin (m + 1) → α) → H)
    (hperm : ∀ m (w : Fin (m + 1) → α) (σ : Equiv.Perm (Fin (m + 1))), T m (w ∘ σ) = T m w)
    (hrec : ∀ m, m + 1 < M → ∀ w : Fin (m + 2) → α, (∀ i, P (w i)) →
      (φ (w (Fin.last (m + 1))) - φ (w 0)) • T (m + 1) w = T m (Fin.tail w) - T m (Fin.init w))
    {m : ℕ} (hm : m + 1 < M) (u : Fin (m + 2) → α) (hu : ∀ i, P (u i))
    {a b : Fin (m + 2)} (hab : a ≠ b) :
    (φ (u b) - φ (u a)) • T (m + 1) u = T m (u ∘ a.succAbove) - T m (u ∘ b.succAbove) := by
  let τ := (Equiv.swap ((Equiv.swap 0 a).symm b) (Fin.last (m + 1))).trans (Equiv.swap 0 a)
  have hτ0 : τ 0 = a := by
    dsimp only [τ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hab (by simpa using congrArg (Equiv.swap 0 a) h))
      (Fin.last_pos (n := m)).ne, Equiv.swap_apply_left]
  have hτl : τ (Fin.last (m + 1)) = b := by simp [τ]
  have hstep := hrec m hm (u ∘ τ) (fun _ ↦ hu _)
  rw [hperm, Function.comp_apply, Function.comp_apply, hτ0, hτl] at hstep
  obtain ⟨σ₁, hσ₁⟩ := succAbove_perm_of_ne a (τ.injective.comp (Fin.succ_injective _)) fun i h ↦
    Fin.succ_ne_zero i (τ.injective (h.trans hτ0.symm))
  obtain ⟨σ₂, hσ₂⟩ := succAbove_perm_of_ne b (τ.injective.comp (Fin.castSucc_injective _)) fun i h ↦
    (Fin.castSucc_lt_last i).ne (τ.injective (h.trans hτl.symm))
  rw [show Fin.tail (u ∘ τ) = (u ∘ a.succAbove) ∘ σ₁ from funext fun i ↦ by
      change u (τ i.succ) = u ((a.succAbove ∘ σ₁) i); rw [hσ₁]; rfl,
    show Fin.init (u ∘ τ) = (u ∘ b.succAbove) ∘ σ₂ from funext fun i ↦ by
      change u (τ i.castSucc) = u ((b.succAbove ∘ σ₂) i); rw [hσ₂]; rfl,
    hperm, hperm] at hstep; exact hstep
private theorem span_tau_eq_hermite_le {𝕜 α H : Type*} [Field 𝕜] [DecidableEq α]
    [AddCommGroup H] [Module 𝕜 H] (M : ℕ) (P : α → Prop) (φ : α → 𝕜) (hφ : Set.InjOn φ {a | P a})
    (T : ∀ m : ℕ, (Fin (m + 1) → α) → H) (S : ℕ → α → H)
    (hperm : ∀ m (w : Fin (m + 1) → α) (σ : Equiv.Perm (Fin (m + 1))), T m (w ∘ σ) = T m w)
    (hconst : ∀ m < M, ∀ a, P a → ∃ c : 𝕜, c ≠ 0 ∧ T m (fun _ ↦ a) = c • S m a)
    (hrec : ∀ m, m + 1 < M → ∀ w : Fin (m + 2) → α, (∀ i, P (w i)) →
      (φ (w (Fin.last (m + 1))) - φ (w 0)) • T (m + 1) w = T m (Fin.tail w) - T m (Fin.init w)) :
    ∀ (m : ℕ), m ≤ M → ∀ (w : Fin m → α), (∀ i, P (w i)) →
      Submodule.span 𝕜 (Set.range fun k : Fin m ↦ T k.1 (Fin.take (k.1 + 1) k.2 w)) =
        Submodule.span 𝕜 {v : H | ∃ (i : Fin m) (d : ℕ),
          d < (Finset.univ.filter fun l : Fin m ↦ w l = w i).card ∧ v = S d (w i)} := by
  have hT_equiv : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) (u₁ : Fin (n₁ + 1) → α) (u₂ : Fin (n₂ + 1) → α),
      (∃ e : Fin (n₁ + 1) ≃ Fin (n₂ + 1), ∀ i, u₂ (e i) = u₁ i) → T n₁ u₁ = T n₂ u₂ := by
    rintro n _ rfl u₁ u₂ ⟨e, he⟩; rw [← hperm n u₂ e]; congr 1; exact funext fun i ↦ (he i).symm
  let H_herm {n : ℕ} (v : Fin n → α) : Submodule 𝕜 H := Submodule.span 𝕜 {y : H | ∃ (i : Fin n)
    (d : ℕ), d < (Finset.univ.filter fun l : Fin n ↦ v l = v i).card ∧ y = S d (v i)}
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmM w hwP; rcases m with _ | m'
    · refine le_antisymm (Submodule.span_le.mpr fun _ ⟨k, _⟩ ↦ k.elim0)
        (Submodule.span_le.mpr fun _ ⟨i, _⟩ ↦ i.elim0)
    · let u : Fin m' → α := Fin.init w; let x : α := w (Fin.last m'); have hxP : P x := hwP _
      have ih_u := ih m' (Nat.lt_succ_self m') (Nat.le_of_succ_le hmM) u fun i ↦ hwP i.castSucc
      have hsplit_lhs : Submodule.span 𝕜 (Set.range fun k : Fin (m' + 1) ↦
            T k.1 (Fin.take (k.1 + 1) k.2 w)) = H_herm u ⊔ Submodule.span 𝕜 {T m' w} := by
        change _ = Submodule.span 𝕜 {y : H | ∃ (i : Fin m') (d : ℕ),
          d < (Finset.univ.filter fun l : Fin m' ↦ u l = u i).card ∧ y = S d (u i)} ⊔ _
        rw [← ih_u, ← Submodule.span_union]; congr 1; ext y
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]; constructor
        · rintro ⟨k, rfl⟩; cases k using Fin.lastCases with
          | last => exact Or.inr rfl | cast k => exact Or.inl ⟨k, rfl⟩
        · rintro (⟨k, rfl⟩ | rfl); exacts [⟨k.castSucc, rfl⟩, ⟨Fin.last m', rfl⟩]
      let I_eq := Finset.univ.filter fun i : Fin m' ↦ u i = x
      let I_ne := Finset.univ.filter fun i : Fin m' ↦ u i ≠ x; let c : ℕ := I_eq.card
      have hcnt_w : (Finset.univ.filter fun i : Fin (m' + 1) ↦ w i = x).card = c + 1 := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
        simp [c, I_eq, u, Fin.init, x]
      have hsplit_rhs : H_herm w = H_herm u ⊔ Submodule.span 𝕜 {S c x} := by
        refine le_antisymm (Submodule.span_le.mpr ?_)
          (sup_le (Submodule.span_le.mpr ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))
        · rintro _ ⟨i, d, hd, rfl⟩; by_cases hix : w i = x
          · rw [hix] at hd ⊢; rw [hcnt_w] at hd; by_cases hdc : d = c
            · subst hdc; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
            · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < I_eq.card)
              have hjx := (Finset.mem_filter.mp hj).2
              exact Submodule.mem_sup_left (Submodule.subset_span
                ⟨j, d, by rw [hjx]; change d < I_eq.card; omega, by rw [hjx]⟩)
          · have hcnt_ne : (Finset.univ.filter fun l : Fin (m' + 1) ↦ w l = w i).card =
                (Finset.univ.filter fun l : Fin m' ↦ u l = w i).card := by
              rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
              simp [show w (Fin.last m') ≠ w i from fun h ↦ hix h.symm, u, Fin.init]
            obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr fun h : i = Fin.last m' ↦ hix (by rw [h])
            rw [hcnt_ne] at hd; exact Submodule.mem_sup_left (subset_span ⟨i', d, hd, rfl⟩)
        · rintro _ ⟨i, d, hd, rfl⟩
          refine Submodule.subset_span ⟨i.castSucc, d, lt_of_lt_of_le hd
            (Finset.card_le_card_of_injOn Fin.castSucc
              (fun _ hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)
              (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)), rfl⟩
        · exact Submodule.subset_span ⟨Fin.last m', c, by rw [hcnt_w]; omega, rfl⟩
      change _ = H_herm w; rw [hsplit_lhs, hsplit_rhs]
      have hcard_sum : c + I_ne.card = m' := by
        simpa [c, I_eq, I_ne, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m'))) (p := fun i : Fin m' ↦ u i = x)
      let y : Fin I_ne.card → α := fun j ↦ u ((I_ne.orderIsoOfFin rfl j).1)
      have hy_ne : ∀ j : Fin I_ne.card, y j ≠ x := fun j ↦
        (Finset.mem_filter.mp ((I_ne.orderIsoOfFin rfl j).2)).2
      let v (j : ℕ) (hj : j ≤ I_ne.card) : Fin (c + j + 1) → α :=
        fun i ↦ if hi : i.1 ≤ c then x else y ⟨i.1 - (c + 1), by omega⟩
      have hv_perm : T m' w = T (c + I_ne.card) (v I_ne.card le_rfl) := by
        let f : Fin (c + I_ne.card + 1) → Fin (m' + 1) := fun i ↦
          if h1 : i.1 < c then ((I_eq.orderIsoOfFin rfl ⟨i.1, h1⟩).1).castSucc
          else if h2 : i.1 = c then Fin.last m'
          else ((I_ne.orderIsoOfFin rfl ⟨i.1 - (c + 1), by omega⟩).1).castSucc
        have hf_inj : Function.Injective f := fun a b hab ↦ by
          rcases lt_trichotomy a.1 c with ha | ha | ha <;>
            rcases lt_trichotomy b.1 c with hb | hb | hb
          · simp only [f, ha, hb, ↓reduceDIte] at hab
            have h := congrArg Fin.val ((I_eq.orderIsoOfFin rfl).injective
              (Subtype.ext (Fin.castSucc_injective _ hab))); exact Fin.ext h
          · simp only [f, ha, hb, lt_irrefl, ↓reduceDIte] at hab
            exact absurd hab (Fin.castSucc_lt_last _).ne
          · simp only [f, ha, show ¬ b.1 < c by omega, show b.1 ≠ c by omega, ↓reduceDIte] at hab
            exact absurd ((Finset.mem_filter.mp ((I_eq.orderIsoOfFin rfl ⟨a.1, ha⟩).2)).2.symm.trans
              (congrArg u (Fin.castSucc_injective _ hab))) (hy_ne ⟨b.1 - (c + 1), by omega⟩).symm
          · simp only [f, ha, hb, lt_irrefl, ↓reduceDIte] at hab
            exact absurd hab.symm (Fin.castSucc_lt_last _).ne
          · exact Fin.ext (ha.trans hb.symm)
          · simp only [f, ha, lt_irrefl, show ¬ b.1 < c by omega, show b.1 ≠ c by omega,
              ↓reduceDIte] at hab; exact absurd hab.symm (Fin.castSucc_lt_last _).ne
          · simp only [f, show ¬ a.1 < c by omega, show a.1 ≠ c by omega, hb, ↓reduceDIte] at hab
            exact absurd ((congrArg u (Fin.castSucc_injective _ hab)).trans
              (Finset.mem_filter.mp ((I_eq.orderIsoOfFin rfl ⟨b.1, hb⟩).2)).2)
              (hy_ne ⟨a.1 - (c + 1), by omega⟩)
          · simp only [f, show ¬ a.1 < c by omega, show a.1 ≠ c by omega, hb, lt_irrefl,
              ↓reduceDIte] at hab; exact absurd hab (Fin.castSucc_lt_last _).ne
          · simp only [f, show ¬ a.1 < c by omega, show a.1 ≠ c by omega,
              show ¬ b.1 < c by omega, show b.1 ≠ c by omega, ↓reduceDIte] at hab
            have h := congrArg Fin.val ((I_ne.orderIsoOfFin rfl).injective
              (Subtype.ext (Fin.castSucc_injective _ hab))); dsimp at h; exact Fin.ext (by omega)
        let e : Fin (c + I_ne.card + 1) ≃ Fin (m' + 1) := Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard_sum]⟩)
        refine (hT_equiv hcard_sum (v I_ne.card le_rfl) w ⟨e, fun i ↦ ?_⟩).symm
        change w (f i) = v I_ne.card le_rfl i; rcases lt_trichotomy i.1 c with hi | hi | hi
        · simp only [f, hi, ↓reduceDIte, v, show i.1 ≤ c by omega]
          exact (Finset.mem_filter.mp ((I_eq.orderIsoOfFin rfl ⟨i.1, hi⟩).2)).2
        · simp only [f, hi, lt_irrefl, ↓reduceDIte, v, le_rfl]; rfl
        · simp only [f, show ¬ i.1 < c by omega, show i.1 ≠ c by omega, ↓reduceDIte, v,
            show ¬ i.1 ≤ c by omega]; rfl
      have hpeel : ∀ (j : ℕ) (hj : j ≤ I_ne.card), H_herm u ⊔ Submodule.span 𝕜 {T (c + j) (v j hj)}
          = H_herm u ⊔ Submodule.span 𝕜 {T c (v 0 (Nat.zero_le _))} := by
        intro j; induction j with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hj1; let z : Fin (c + j + 2) → α := v (j + 1) hj1
          have hzP : ∀ i, P (z i) := fun i ↦ by
            dsimp only [z, v]; split_ifs; · exact hxP
            · exact hwP ((I_ne.orderIsoOfFin rfl _).1).castSucc
          have hstep := sub_smul_succAbove P φ T hperm hrec (by omega : c + j + 1 < M) z hzP
            (a := 0) (b := Fin.last (c + j + 1)) (Fin.last_pos (n := c + j)).ne
          have hzb : z (Fin.last (c + j + 1)) = y ⟨j, hj1⟩ := by
            simp only [z, v, Fin.val_last, show ¬ c + j + 1 ≤ c by omega, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          have hz_init : z ∘ (Fin.last (c + j + 1)).succAbove = v j (Nat.le_of_succ_le hj1) :=
            funext fun i ↦ by simp [Function.comp_apply, Fin.succAbove_last, z, v]
          have htail_mem : T (c + j) (z ∘ (0 : Fin (c + j + 2)).succAbove) ∈ H_herm u := by
            let z' : Fin (c + j + 1) → α := z ∘ (0 : Fin (c + j + 2)).succAbove
            have hmem : T (c + j) z' ∈ H_herm z' := by
              dsimp only [H_herm]; rw [← ih (c + j + 1) (by omega) (by omega) z' fun i ↦ hzP i.succ]
              exact Submodule.subset_span ⟨Fin.last (c + j), by simp⟩
            refine (Submodule.span_le.mpr ?_) hmem; rintro _ ⟨i, d, hd, rfl⟩
            by_cases hiz' : z' i = x
            · have hcnt_x : (Finset.univ.filter fun l : Fin (c + j + 1) ↦ z' l = x).card = c := by
                have heqb : Finset.univ.filter (fun l : Fin (c + j + 1) ↦ z' l = x) =
                    Finset.image (fun a : Fin c ↦ ⟨a.1, by omega⟩) Finset.univ := by
                  ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                    z', Function.comp_apply, Fin.succAbove_zero, Fin.val_succ, z, v]; constructor
                  · intro hl; split_ifs at hl with hlc
                    exacts [⟨⟨l.1, by omega⟩, rfl⟩, absurd hl (hy_ne _)]
                  · rintro ⟨a, rfl⟩; simp [show a.1 + 1 ≤ c by omega]
                rw [heqb, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext
                  (by have := congrArg Fin.val h; dsimp at this; omega)),
                  Finset.card_univ, Fintype.card_fin]
              rw [hiz'] at hd ⊢; rw [hcnt_x] at hd
              obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I_eq.card)
              have hi₀x := (Finset.mem_filter.mp hi₀).2
              exact Submodule.subset_span ⟨i₀, d, by rwa [hi₀x], by rw [hi₀x]⟩
            · obtain ⟨a, ha⟩ : ∃ a : Fin (j + 1), z' i = y ⟨a.1, by omega⟩ := by
                dsimp only [z', Function.comp_apply, Fin.succAbove_zero, z, v] at hiz' ⊢
                split_ifs at hiz' ⊢ with hlc; · exact absurd rfl hiz'
                · exact ⟨⟨i.1 - c, by omega⟩, by congr 1; ext; dsimp; omega⟩
              let idx_u : Fin m' := (I_ne.orderIsoOfFin rfl ⟨a.1, by omega⟩).1
              have hcard_le : (Finset.univ.filter fun l : Fin (c + j + 1) ↦ z' l = z' i).card ≤
                  (Finset.univ.filter fun l : Fin m' ↦ u l = u idx_u).card := by
                let emb : Fin (c + j + 1) → Fin m' := fun l ↦
                  if hl : l.1 < c then (I_eq.orderIsoOfFin rfl ⟨l.1, hl⟩).1
                  else (I_ne.orderIsoOfFin rfl ⟨l.1 - c, by omega⟩).1
                have hl_ge : ∀ l, z' l = z' i → ¬ l.1 < c := fun l hzl hlc ↦ hiz' (hzl.symm.trans
                  (by dsimp only [z', Function.comp_apply, Fin.succAbove_zero, z, v]
                      simp [show l.1 + 1 ≤ c by omega]))
                refine Finset.card_le_card_of_injOn emb (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
                · have hl_eq : z' l = u idx_u := (Finset.mem_filter.mp hl).2.trans ha
                  have hge := hl_ge l (Finset.mem_filter.mp hl).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rw [← hl_eq]
                  simp only [emb, z', Function.comp_apply, Fin.succAbove_zero, Fin.val_succ, z, v,
                    hge, show ¬ l.1 + 1 ≤ c by omega, ↓reduceDIte]
                  change y ⟨l.1 - c, _⟩ = y ⟨l.1 + 1 - (c + 1), _⟩; congr 1; apply Fin.ext
                  dsimp; omega
                · have h1 := hl_ge l₁ (Finset.mem_filter.mp hl₁).2
                  have h2 := hl_ge l₂ (Finset.mem_filter.mp hl₂).2
                  simp only [emb, h1, h2, ↓reduceDIte] at h
                  have h' := congrArg Fin.val ((I_ne.orderIsoOfFin rfl).injective (Subtype.ext h))
                  dsimp at h'; exact Fin.ext (by omega)
              exact Submodule.subset_span ⟨idx_u, d, lt_of_lt_of_le hd hcard_le, congrArg (S d) ha⟩
          rw [show z 0 = x by simp [z, v], hzb, hz_init] at hstep
          have hstep' : (-(φ (y ⟨j, hj1⟩) - φ x)) • T (c + j + 1) z =
              T (c + j) (v j (Nat.le_of_succ_le hj1)) -
                T (c + j) (z ∘ (0 : Fin (c + j + 2)).succAbove) := by rw [neg_smul, hstep, neg_sub]
          change H_herm u ⊔ Submodule.span 𝕜 {T (c + j + 1) z} = _
          rw [span_replace_last (H_herm u)
            (neg_ne_zero.mpr (sub_ne_zero.mpr (hφ.ne (hwP _) hxP (hy_ne ⟨j, hj1⟩))))
            htail_mem hstep', ihj (Nat.le_of_succ_le hj1)]
      obtain ⟨cc, hcc_ne, hcc⟩ := hconst c (by omega) x hxP
      rw [hv_perm, hpeel I_ne.card le_rfl, show v 0 (Nat.zero_le _) = fun _ ↦ x from
        funext fun i ↦ by dsimp [v]; simp [show i.1 ≤ c by omega], hcc]
      exact span_replace_last (H_herm u) (inv_ne_zero hcc_ne) (Submodule.zero_mem _)
        (by simp [inv_smul_smul₀ hcc_ne])
/-- Antiholomorphic `ℝ`-differentiable maps become `ℂ`-differentiable on precomposing `star`. -/
theorem differentiableOn_comp_star {U : Set ℂ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hU : IsOpen U) {k : ℂ → F} (hk_diff : DifferentiableOn ℝ k U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv k z 1 = 0) :
    DifferentiableOn ℂ (fun w ↦ k (star w)) (star ⁻¹' U) := fun w hw ↦ by
  have hk_at := (hk_diff (star w) hw).differentiableAt (hU.mem_nhds hw)
  have ha := hk_anti (star w) hw; rw [TauCeti.wirtingerDeriv_apply] at ha
  exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
    (hk_at.comp w Complex.conjCLE.differentiableAt)).mpr (by
      rw [TauCeti.conjWirtingerDeriv_apply,
        (hk_at.hasFDerivAt.comp w Complex.conjCLE.hasFDerivAt).fderiv]
      simpa [Complex.star_def, sub_eq_add_neg] using ha)).differentiableWithinAt
/-- Antiholomorphicity + `ℝ`-differentiability on open `U` upgrades `k` to `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_of_wirtingerDeriv_eq_zero {U : Set ℂ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (hU : IsOpen U) {k : ℂ → F}
    (hk_diff : DifferentiableOn ℝ k U) (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv k z 1 = 0) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) k U := by
  rw [show k = fun z ↦ (fun w ↦ k (star w)) (Complex.conjCLE z) from funext fun z ↦ by simp]
  exact (((differentiableOn_comp_star hU hk_diff hk_anti).contDiffOn
    (hU.preimage continuous_star) (n := ⊤)).restrict_scalars ℝ).comp
    Complex.conjCLE.contDiff.contDiffOn fun z hz ↦ by simpa using hz
private lemma analyticOnNhd_iteratedDeriv_comp_star {U : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥U ℂ] (hU : IsOpen U)
    (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) (q : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv q fun w ↦ kernelSliceExt H U (star w)) (star ⁻¹' U) := by
  induction q with
  | zero => simpa [iteratedDeriv_zero] using
      (differentiableOn_comp_star hU hk_diff hk_anti).analyticOnNhd (hU.preimage continuous_star)
  | succ q ih => rw [iteratedDeriv_succ]; exact ih.deriv
/-- Iterated conjugate Wirtinger slices match derivatives of `w ↦ kernelSliceExt(star w)`. -/
theorem conjWirtingerSlice_eq_iteratedDeriv_comp_star {U : Set ℂ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥U ℂ]
    (hU : IsOpen U) (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) :
    ∀ (q : ℕ) {z : ℂ}, z ∈ U → conjWirtingerSlice H U q z =
        iteratedDeriv q (fun w ↦ kernelSliceExt H U (star w)) (star z) := by
  let phi : ℂ → H := fun w ↦ kernelSliceExt H U (star w)
  have hq_an := analyticOnNhd_iteratedDeriv_comp_star hU hk_diff hk_anti
  intro q; induction q with
  | zero => intro z _; rw [conjWirtingerSlice_zero, iteratedDeriv_zero]; simp
  | succ q ih =>
    intro z hz; let g := iteratedDeriv q phi
    have hev : conjWirtingerSlice H U q =ᶠ[𝓝 z] fun w ↦ iteratedDeriv q phi (star w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih hw
    rw [conjWirtingerSlice_succ, hev.conjWirtingerDeriv_eq, iteratedDeriv_succ]
    have hg_fd : HasFDerivAt (fun w ↦ g (star w))
        ((((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv g (star z))).restrictScalars ℝ).comp
          (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
      (((hq_an q (star z) (by simpa using hz)).differentiableAt.hasDerivAt).hasFDerivAt
        |>.restrictScalars ℝ).comp z Complex.conjCLE.hasFDerivAt
    rw [TauCeti.conjWirtingerDeriv_apply, hg_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    change (2 : ℂ)⁻¹ • ((Complex.conjCLE (1 : ℂ)) • deriv g (star z) +
      Complex.I • (Complex.conjCLE Complex.I) • deriv g (star z)) = deriv g (star z)
    rw [Complex.conjCLE_apply, Complex.conjCLE_apply, map_one, Complex.conj_I, one_smul, neg_smul,
      smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ (by norm_num), one_smul]
/-- Complex simplex step recurrence on an open convex set `B ⊆ ℂ` for a `ℂ`-differentiable map. -/
theorem sub_smul_simplexAverage_deriv_complex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {m : ℕ} {B : Set ℂ} (hB_open : IsOpen B) (hB_conv : Convex ℝ B)
    {w : Fin (m + 2) → ℂ} (hw : ∀ i, w i ∈ B) {h : ℂ → F} (hh : DifferentiableOn ℂ h B) :
    (w (Fin.last (m + 1)) - w 0) • Lagrange.simplexAverage (deriv h) w =
      Lagrange.simplexAverage h (Fin.tail w) - Lagrange.simplexAverage h (Fin.init w) := by
  have hconv_sub : convexHull ℝ (Set.range w) ⊆ B :=
    hB_conv.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hw)
  have hh'_cont : ContinuousOn (deriv h) (convexHull ℝ (Set.range w)) :=
    ((hh.analyticOnNhd hB_open).deriv.continuousOn).mono hconv_sub
  have hh'_smul : ContinuousOn (fun z ↦ (w (Fin.last (m + 1)) - w 0) • deriv h z)
      (convexHull ℝ (Set.range w)) := continuousOn_const.smul hh'_cont
  have hh_cont : ContinuousOn h (convexHull ℝ (Set.range w)) := hh.continuousOn.mono hconv_sub
  rw [Lagrange.simplexAverage_apply, ← integral_smul,
    TauCeti.setIntegral_fullSimplex_eq_iterated
      (Lagrange.integrableOn_comp_simplexBarycenter hh'_smul) (Fin.last m)]
  let wTop : Fin (m + 1) → ℂ := Fin.cons (w (Fin.last (m + 1))) (fun i : Fin m ↦ w i.succ.castSucc)
  have hslice (y : Fin m → ℝ) (hy : y ∈ TauCeti.coordinateSimplex (Fin m)) :
      ∫ t in Icc 0 (1 - ∑ k, y k), (w (Fin.last (m + 1)) - w 0) •
          deriv h (Lagrange.simplexBarycenter w (toLp 2 ((Fin.last m).insertNth t y))) =
        h (Lagrange.simplexBarycenter wTop (toLp 2 y)) -
          h (Lagrange.simplexBarycenter (Fin.init w) (toLp 2 y)) := by
    set S : ℝ := 1 - ∑ k : Fin m, y k
    have hS : 0 ≤ S := sub_nonneg.mpr ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
    let γ : ℝ → ℂ := fun t ↦ w 0 + (∑ k : Fin m, (y k : ℂ) * (w k.succ.castSucc - w 0)) +
      (t : ℂ) * (w (Fin.last (m + 1)) - w 0)
    have hγ_eq : ∀ t : ℝ,
        Lagrange.simplexBarycenter w (toLp 2 ((Fin.last m).insertNth t y)) = γ t := fun t ↦ by
      rw [Lagrange.simplexBarycenter_eq_add_sum_sub]
      change w 0 + ∑ j : Fin (m + 1),
        (((Fin.last m).insertNth (α := fun _ ↦ ℝ) t y j : ℝ) : ℂ) * (w j.succ - w 0) = γ t
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin m,
          (Fin.last m).insertNth (α := fun _ ↦ ℝ) t y i.castSucc = y i := fun i ↦ by
        rw [← congrFun Fin.succAbove_last i]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last m) t y i
      simp_rw [hcast, Fin.succ_castSucc,
        Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (Fin.last m) t y, Fin.succ_last]
      dsimp only [γ]; ring
    have hγ0 : γ 0 = Lagrange.simplexBarycenter (Fin.init w) (toLp 2 y) := by
      rw [Lagrange.simplexBarycenter_eq_add_sum_sub]; dsimp only [γ, Fin.init]
      simp_rw [show ∀ i : Fin m, i.succ.castSucc = i.castSucc.succ from fun i ↦
        (Fin.succ_castSucc i).symm]; simp [Complex.real_smul]
    have hγS : γ S = Lagrange.simplexBarycenter wTop (toLp 2 y) := by
      rw [Lagrange.simplexBarycenter_eq_add_sum_sub]
      change w 0 + ∑ k : Fin m, (y k : ℂ) * (w k.succ.castSucc - w 0) +
          ((1 - ∑ k : Fin m, y k : ℝ) : ℂ) * (w (Fin.last (m + 1)) - w 0) =
        wTop 0 + ∑ k : Fin m, (y k : ℂ) * (wTop k.succ - wTop 0)
      simp only [wTop, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    have hγ_mem : ∀ t ∈ Icc 0 S, γ t ∈ convexHull ℝ (Set.range w) := fun t ht ↦ by
      rw [← hγ_eq t]; exact Lagrange.simplexBarycenter_mem_convexHull w
        ((TauCeti.toLp_insertNth_mem_fullSimplex_iff (Fin.last m) t y).2 ⟨hy, ht⟩)
    simp_rw [hγ_eq]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS, ← hγS, ← hγ0]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (w (Fin.last (m + 1)) - w 0) t := fun t ↦ by
      simpa [γ, Complex.ofRealCLM_apply] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt
        (x := t)).mul_const (w (Fin.last (m + 1)) - w 0)).const_add
        (w 0 + ∑ k : Fin m, (y k : ℂ) * (w k.succ.castSucc - w 0))
    have hcomp_deriv : ∀ t ∈ Set.uIcc 0 S,
        HasDerivAt (h ∘ γ) ((w (Fin.last (m + 1)) - w 0) • deriv h (γ t)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hS] at ht
      exact (((hh (γ t) (hconv_sub (hγ_mem t ht))).differentiableAt
        (hB_open.mem_nhds (hconv_sub (hγ_mem t ht)))).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt t (hγ_deriv t)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
      ((continuousOn_const.smul (hh'_cont.comp (by fun_prop : Continuous γ).continuousOn
        hγ_mem)).intervalIntegrable_of_Icc hS)
  rw [setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet hslice,
    TauCeti.setIntegral_coordinateSimplex_eq_fullSimplex]; simp only [toLp_ofLp]
  have hsub_top : Set.range wTop ⊆ Set.range w := by
    rintro _ ⟨k, rfl⟩; cases k using Fin.cases with
    | zero => exact ⟨Fin.last (m + 1), rfl⟩ | succ i => exact ⟨i.succ.castSucc, rfl⟩
  have htop_perm : wTop = Fin.tail w ∘ (finRotate (m + 1)).symm := by
    ext k; cases k using Fin.cases with
    | zero =>
      have h0 := (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
      simp [wTop, h0, Fin.tail]
    | succ i =>
      have hsymm : (finRotate (m + 1)).symm i.succ = i.castSucc :=
        (finRotate (m + 1)).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm
      rw [Function.comp_apply, hsymm]; dsimp only [wTop, Fin.tail]
      rw [Fin.cons_succ, Fin.succ_castSucc]
  rw [← Lagrange.simplexAverage_comp_perm h (Fin.tail w) (finRotate (m + 1)).symm, ← htop_perm,
    Lagrange.simplexAverage_apply, Lagrange.simplexAverage_apply]
  exact integral_sub
    (Lagrange.integrableOn_comp_simplexBarycenter (hh_cont.mono (convexHull_mono hsub_top)))
    (Lagrange.integrableOn_comp_simplexBarycenter
      (hh_cont.mono (convexHull_mono fun _ ⟨k, hk⟩ ↦ ⟨k.castSucc, hk⟩)))
/-- Repaired conjugate-denominator divided difference via the Hermite–Genocchi simplex average. -/
@[expose] def tauHG (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Set ℂ) [RKHS ℂ H ↥U ℂ] (q : ℕ) (w : Fin (q + 1) → ℂ) : H :=
  Lagrange.simplexAverage (iteratedDeriv q fun z ↦ kernelSliceExt H U (star z)) (fun i ↦ star (w i))
theorem tauHG_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Set ℂ) [RKHS ℂ H ↥U ℂ] (q : ℕ) : tauHG H U q = fun w ↦ Lagrange.simplexAverage
      (iteratedDeriv q fun z ↦ kernelSliceExt H U (star z)) (fun i ↦ star (w i)) := rfl
@[simp, grind =] theorem tauHG_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Set ℂ) [RKHS ℂ H ↥U ℂ] (q : ℕ) (w : Fin (q + 1) → ℂ) :
    tauHG H U q w = Lagrange.simplexAverage
      (iteratedDeriv q fun z ↦ kernelSliceExt H U (star z)) (fun i ↦ star (w i)) := rfl
theorem tauHG_comp_perm {U : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ↥U ℂ] (q : ℕ) (w : Fin (q + 1) → ℂ)
    (σ : Equiv.Perm (Fin (q + 1))) : tauHG H U q (w ∘ σ) = tauHG H U q w :=
  Lagrange.simplexAverage_comp_perm _ (fun i ↦ star (w i)) σ
theorem tauHG_const_nodes {U : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ↥U ℂ] (hU : IsOpen U)
    (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) (q : ℕ) {z : ℂ}
    (hz : z ∈ U) :
    tauHG H U q (fun _ ↦ z) = ((q.factorial : ℝ)⁻¹ : ℂ) • conjWirtingerSlice H U q z := by
  rw [tauHG_apply, Lagrange.simplexAverage_const_nodes,
    conjWirtingerSlice_eq_iteratedDeriv_comp_star hU hk_diff hk_anti q hz,
    ← algebraMap_smul ℂ, Complex.coe_algebraMap, Complex.ofReal_inv]
theorem continuousOn_tauHG {U B : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ↥U ℂ] (hU : IsOpen U)
    (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ B) (hBU : B ⊆ U) (q : ℕ) :
    ContinuousOn (tauHG H U q) {w : Fin (q + 1) → ℂ | ∀ i, w i ∈ B} := by
  have hB'_conv : Convex ℝ (star ⁻¹' B) := fun x hx y hy a b ha hb hab ↦ by
    simpa [star_add, star_smul] using hB_conv hx hy ha hb hab
  exact (Lagrange.contDiffOn_simplexAverage (m := q) (hB_open.preimage continuous_star) hB'_conv
    ((((analyticOnNhd_iteratedDeriv_comp_star hU hk_diff hk_anti q).mono
      (Set.preimage_mono hBU)).contDiffOn (n := (0 : ℕ∞))
      (hB_open.preimage continuous_star).uniqueDiffOn).restrict_scalars ℝ)).continuousOn.comp
    (continuous_pi fun i ↦ continuous_star.comp (continuous_apply i)).continuousOn
    fun w hw i ↦ Set.mem_preimage.mpr (by simpa using hw i)
theorem sub_smul_tauHG_succ {U B : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ↥U ℂ] (hU : IsOpen U)
    (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ B) (hBU : B ⊆ U) {q : ℕ} {w : Fin (q + 2) → ℂ} (hw : ∀ i, w i ∈ B) :
    (star (w (Fin.last (q + 1))) - star (w 0)) • tauHG H U (q + 1) w =
      tauHG H U q (Fin.tail w) - tauHG H U q (Fin.init w) := by
  have hB'_conv : Convex ℝ (star ⁻¹' B) := fun x hx y hy a b ha hb hab ↦ by
    simpa [star_add, star_smul] using hB_conv hx hy ha hb hab
  have hrec := sub_smul_simplexAverage_deriv_complex (hB_open.preimage continuous_star) hB'_conv
    (w := fun i ↦ star (w i)) (fun i ↦ Set.mem_preimage.mpr (by simpa using hw i))
    (((analyticOnNhd_iteratedDeriv_comp_star hU hk_diff hk_anti q).mono
      (Set.preimage_mono hBU)).differentiableOn)
  rw [← iteratedDeriv_succ] at hrec; rw [tauHG_apply, tauHG_apply, tauHG_apply]; exact hrec
theorem span_tauHG_eq_hermiteSpan {U B : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥U ℂ] (hU : IsOpen U)
    (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ B) (hBU : B ⊆ U) {m : ℕ} (w : Fin m → ℂ) (hw : ∀ i, w i ∈ B) :
    Submodule.span ℂ (Set.range fun k : Fin m ↦ tauHG H U k.1 (Fin.take (k.1 + 1) k.2 w)) =
      Submodule.span ℂ {v : H | ∃ (i : Fin m) (d : ℕ),
        d < (Finset.univ.filter fun l : Fin m ↦ w l = w i).card ∧
        v = conjWirtingerSlice H U d (w i)} := by
  classical
  exact span_tau_eq_hermite_le m (· ∈ B) star (fun _ _ _ _ h ↦ star_injective h)
    (tauHG H U) (conjWirtingerSlice H U) (fun q u σ ↦ tauHG_comp_perm q u σ)
    (fun q _ a ha ↦ ⟨((q.factorial : ℝ)⁻¹ : ℂ), by positivity,
      tauHG_const_nodes hU hk_diff hk_anti q (hBU ha)⟩)
    (fun q _ u hu ↦ sub_smul_tauHG_succ hU hk_diff hk_anti hB_open hB_conv hBU hu) m le_rfl w hw
private lemma gramMatrix_det_ne_zero_of_linearIndependent {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {r : ℕ} {u : Fin r → H}
    (hli : LinearIndependent 𝕜 u) : (Matrix.of fun j k : Fin r ↦ ⟪u j, u k⟫_𝕜).det ≠ 0 := by
  intro hdet; obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet; apply hv_ne
  ext k; have hsum_sq : (‖∑ j : Fin r, v j • u j‖ ^ 2 : ℝ) = 0 := by
    have hinn : ⟪∑ j : Fin r, v j • u j, ∑ k : Fin r, v k • u k⟫_𝕜 = 0 := by
      rw [sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [inner_smul_left, inner_sum]
      have hj0 := congrFun hv_mul j
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj0
      rw [Finset.sum_congr rfl fun x _ ↦ by rw [inner_smul_right, mul_comm], hj0, mul_zero]
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), hinn, map_zero]
  exact Fintype.linearIndependent_iff.mp hli v (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq)) k
private lemma continuousWithinAt_starProjection_of_span_eq {𝕜 X H : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {r : ℕ} {S : Set X} {x₀ : X} (hx₀ : x₀ ∈ S) (b : Fin r → X → H)
    (hb_cont : ∀ k : Fin r, ContinuousWithinAt (b k) S x₀) (V : X → ClosedSubmodule 𝕜 H)
    (hV_span : ∀ᶠ x in 𝓝[S] x₀, (V x : Submodule 𝕜 H) =
      Submodule.span 𝕜 (Set.range fun k : Fin r ↦ b k x))
    (hli : LinearIndependent 𝕜 (fun k : Fin r ↦ b k x₀)) (G : H) :
    ContinuousWithinAt (fun x ↦ ((V x : Submodule 𝕜 H).starProjection G : H)) S x₀ := by
  let M : X → Matrix (Fin r) (Fin r) 𝕜 := fun x ↦ Matrix.of fun j k ↦ ⟪b j x, b k x⟫_𝕜
  let β : X → Fin r → 𝕜 := fun x j ↦ ⟪b j x, G⟫_𝕜
  let P : X → H := fun x ↦ ∑ k : Fin r, ((M x)⁻¹ *ᵥ β x) k • b k x
  have hM_cont : ∀ j k : Fin r, ContinuousWithinAt (fun x ↦ M x j k) S x₀ := fun j k ↦
    (hb_cont j).inner (hb_cont k)
  have hdet_cont : ContinuousWithinAt (fun x ↦ (M x).det) S x₀ :=
    (Continuous.matrix_det (continuous_id :
      Continuous (fun A : Matrix (Fin r) (Fin r) 𝕜 ↦ A))).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr fun j ↦ continuousWithinAt_pi.mpr fun k ↦ hM_cont j k)
  have hdet₀ : (M x₀).det ≠ 0 := gramMatrix_det_ne_zero_of_linearIndependent hli
  have hev_eq : ∀ᶠ x in 𝓝[S] x₀, ((V x : Submodule 𝕜 H).starProjection G : H) = P x := by
    filter_upwards [hV_span, hdet_cont.eventually_ne hdet₀] with x hx_span hx_det
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [hx_span]; exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [hx_span, Submodule.mem_orthogonal]; intro v hv
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hv
      rw [sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [inner_smul_left, inner_sub_right]
      have hj : ⟪b j x, P x⟫_𝕜 = β x j := by
        dsimp only [P]; rw [inner_sum, show (∑ k : Fin r, ⟪b j x, ((M x)⁻¹ *ᵥ β x) k • b k x⟫_𝕜) =
            (M x *ᵥ ((M x)⁻¹ *ᵥ β x)) j by
          simp only [Matrix.mulVec, dotProduct, inner_smul_right, mul_comm]; rfl,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hx_det), Matrix.one_mulVec]
      rw [hj, show ⟪b j x, G⟫_𝕜 = β x j from rfl, sub_self, mul_zero]
  have hP_cont : ContinuousWithinAt P S x₀ := by
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ContinuousWithinAt.smul ?_ (hb_cont k)
    have hinv_cont : ∀ i j : Fin r, ContinuousWithinAt (fun x ↦ (M x)⁻¹ i j) S x₀ := fun i j ↦ by
      rw [show (fun x ↦ (M x)⁻¹ i j) = fun x ↦ (M x).det⁻¹ * ((M x).updateRow j (Pi.single i 1)).det
        from funext fun x ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
          Ring.inverse_eq_inv, Matrix.adjugate_apply]]
      refine (hdet_cont.inv₀ hdet₀).mul ?_
      have hrow : ∀ a b : Fin r,
          ContinuousWithinAt (fun x ↦ ((M x).updateRow j (Pi.single i 1)) a b) S x₀ := fun a b ↦ by
        by_cases ha : a = j
        · subst ha; simp_rw [Matrix.updateRow_self]; exact continuousWithinAt_const
        · simp_rw [Matrix.updateRow_ne ha]; exact hM_cont a b
      exact (Continuous.matrix_det (continuous_id :
        Continuous (fun A : Matrix (Fin r) (Fin r) 𝕜 ↦ A))).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_pi.mpr fun a ↦ continuousWithinAt_pi.mpr fun b ↦ hrow a b)
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      (hinv_cont k j).mul ((hb_cont j).inner continuousWithinAt_const)
  exact hP_cont.congr_of_eventuallyEq hev_eq (hev_eq.self_of_nhdsWithin hx₀)
private lemma continuousOn_clusterProjection {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {r : ℕ} {U K : Set 𝕜} (hU : IsOpen U) (hKU : K ⊆ U)
    (T : ∀ q : ℕ, (Fin (q + 1) → 𝕜) → H) (S_op : ℕ → 𝕜 → H) (V : (Fin r → 𝕜) → ClosedSubmodule 𝕜 H)
    (hV_def : ∀ lam : Fin r → 𝕜, (∀ i, lam i ∈ U) → (V lam : Submodule 𝕜 H) = Submodule.span 𝕜
      {v : H | ∃ (i : Fin r) (d : ℕ),
        d < (Finset.univ.filter fun l : Fin r ↦ lam l = lam i).card ∧ v = S_op d (lam i)})
    (hT_cont : ∀ q < r, ∀ B : Set 𝕜, IsOpen B → Convex ℝ B → B ⊆ U →
      ContinuousOn (T q) {w : Fin (q + 1) → 𝕜 | ∀ i, w i ∈ B})
    (hT_span : ∀ B : Set 𝕜, IsOpen B → Convex ℝ B → B ⊆ U →
      ∀ (m : ℕ), m ≤ r → ∀ (w : Fin m → 𝕜), (∀ i, w i ∈ B) →
        Submodule.span 𝕜 (Set.range fun k : Fin m ↦ T k.1 (Fin.take (k.1 + 1) k.2 w)) =
          Submodule.span 𝕜 {v : H | ∃ (i : Fin m) (d : ℕ),
            d < (Finset.univ.filter fun l : Fin m ↦ w l = w i).card ∧ v = S_op d (w i)})
    (hrank : ∀ μ : Fin r → 𝕜, (∀ i, μ i ∈ K) → Module.finrank 𝕜 (V μ : Submodule 𝕜 H) = r)
    (G : H) : ContinuousOn (fun lam : Fin r → 𝕜 ↦ ((V lam : Submodule 𝕜 H).starProjection G : H))
      {lam : Fin r → 𝕜 | ∀ i, lam i ∈ K} := by
  classical intro lam₀ hlam₀K; rcases r with _ | r'
  · exact continuous_of_discreteTopology.continuousWithinAt
  · let r := r' + 1; have hδ_ex : ∃ δ > 0, (∀ i : Fin r, Metric.ball (lam₀ i) δ ⊆ U) ∧
        (∀ i j : Fin r, lam₀ i ≠ lam₀ j → 2 * δ ≤ dist (lam₀ i) (lam₀ j)) := by
      choose δ₁ hδ₁_pos hδ₁_sub using fun i ↦ Metric.isOpen_iff.mp hU (lam₀ i) (hKU (hlam₀K i))
      let dU := Finset.univ.inf' Finset.univ_nonempty δ₁
      have hdU : 0 < dU := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ₁_pos i
      let diffPairs := Finset.univ.filter fun p : Fin r × Fin r ↦ lam₀ p.1 ≠ lam₀ p.2
      by_cases hne : diffPairs.Nonempty
      · let dSep := diffPairs.inf' hne fun p ↦ (1 / 2 : ℝ) * dist (lam₀ p.1) (lam₀ p.2)
        have hdSep : 0 < dSep := (Finset.lt_inf'_iff hne).mpr fun p hp ↦
          mul_pos (by norm_num) (dist_pos.mpr (Finset.mem_filter.mp hp).2)
        refine ⟨min dU dSep, lt_min hdU hdSep, fun i ↦ (Metric.ball_subset_ball
          ((min_le_left _ _).trans (Finset.inf'_le δ₁ (Finset.mem_univ i)))).trans (hδ₁_sub i),
          fun i j hij ↦ ?_⟩
        have hle := (min_le_right dU dSep).trans (Finset.inf'_le
          (fun p : Fin r × Fin r ↦ (1 / 2 : ℝ) * dist (lam₀ p.1) (lam₀ p.2))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)); linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨dU, hdU, fun i ↦ (Metric.ball_subset_ball (Finset.inf'_le δ₁
          (Finset.mem_univ i))).trans (hδ₁_sub i), fun i j hij ↦ ?_⟩
        have hmem : (i, j) ∈ diffPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        rw [hne] at hmem; exact absurd hmem (Finset.notMem_empty _)
    rcases hδ_ex with ⟨δ, hδ_pos, hball_U, hsep⟩
    let clus (k : Fin r) : Finset (Fin r) := Finset.univ.filter fun j ↦ lam₀ j = lam₀ k
    have hclus_eq : ∀ {j k : Fin r}, lam₀ j = lam₀ k → clus j = clus k := fun hjk ↦ by
      ext l; simp only [clus, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.trans hjk, fun h ↦ h.trans hjk.symm⟩
    let f_set (I : Finset (Fin r)) (lam : Fin r → 𝕜) (p : Fin I.card) : H :=
      T p.1 (Fin.take (p.1 + 1) p.2 fun a ↦ lam (I.orderIsoOfFin rfl a).1)
    have hf_congr : ∀ {I₁ I₂ : Finset (Fin r)} (h : I₁ = I₂) (p : Fin I₁.card) lam,
        f_set I₁ lam p = f_set I₂ lam (p.cast (congrArg Finset.card h)) := by
      rintro _ _ rfl _ _; rfl
    have he_congr : ∀ {I₁ I₂ : Finset (Fin r)} (h : I₁ = I₂) (p : Fin I₁.card),
        (I₁.orderIsoOfFin rfl p).1 =
          (I₂.orderIsoOfFin rfl (p.cast (congrArg Finset.card h))).1 := by rintro _ _ rfl _; rfl
    have hcard_congr : ∀ {I₁ I₂ : Finset (Fin r)} (h : I₁ = I₂) (a : Fin I₁.card) (lam : Fin r → 𝕜),
        (Finset.univ.filter fun l : Fin I₁.card ↦
          lam (I₁.orderIsoOfFin rfl l).1 = lam (I₁.orderIsoOfFin rfl a).1).card =
        (Finset.univ.filter fun l : Fin I₂.card ↦ lam (I₂.orderIsoOfFin rfl l).1 =
            lam (I₂.orderIsoOfFin rfl (a.cast (congrArg Finset.card h))).1).card := by
      rintro _ _ rfl _ _; rfl
    let b (k : Fin r) (lam : Fin r → 𝕜) : H := f_set (clus k) lam
        (((clus k).orderIsoOfFin rfl).symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩)
    let N : Set (Fin r → 𝕜) := Set.pi Set.univ fun i ↦ Metric.ball (lam₀ i) δ
    have hN_open : IsOpen N := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_ball
    have hlam₀_N : lam₀ ∈ N := fun i _ ↦ mem_ball_self hδ_pos
    have hb_cont : ∀ k : Fin r, ContinuousAt (b k) lam₀ := fun k ↦ by
      let pos :=
        ((clus k).orderIsoOfFin rfl).symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
      exact ((hT_cont pos.1 (lt_of_lt_of_le pos.2 ((Finset.card_le_univ _).trans_eq
        (Fintype.card_fin r))) (Metric.ball (lam₀ k) δ) isOpen_ball (convex_ball _ _)
        (hball_U k)).comp (continuous_pi fun _ ↦ continuous_apply _).continuousOn
        fun lam hlam a ↦ by
          have hk_lt := hlam ((clus k).orderIsoOfFin rfl (Fin.castLE pos.2 a)).1 (Set.mem_univ _)
          rwa [Metric.mem_ball,
            (Finset.mem_filter.mp ((clus k).orderIsoOfFin rfl (Fin.castLE pos.2 a)).2).2] at hk_lt
        ).continuousAt (hN_open.mem_nhds hlam₀_N)
    have hV_span : ∀ lam ∈ N, (V lam : Submodule 𝕜 H) =
        Submodule.span 𝕜 (Set.range fun k : Fin r ↦ b k lam) := fun lam hlam ↦ by
      have hlamU : ∀ i, lam i ∈ U := fun i ↦ hball_U i (hlam i (Set.mem_univ _))
      have hcl_span : ∀ i : Fin r, Submodule.span 𝕜 (Set.range (f_set (clus i) lam)) =
          Submodule.span 𝕜 {v : H | ∃ (a : Fin (clus i).card) (d : ℕ),
            d < (Finset.univ.filter fun l : Fin (clus i).card ↦
              lam ((clus i).orderIsoOfFin rfl l).1 =
              lam ((clus i).orderIsoOfFin rfl a).1).card ∧
            v = S_op d (lam ((clus i).orderIsoOfFin rfl a).1)} := fun i ↦
        hT_span _ isOpen_ball (convex_ball _ _) (hball_U i) (clus i).card
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin r))
          (fun a ↦ lam ((clus i).orderIsoOfFin rfl a).1) fun a ↦ by
            rw [Metric.mem_ball, ← (Finset.mem_filter.mp ((clus i).orderIsoOfFin rfl a).2).2]
            exact hlam _ (Set.mem_univ _)
      have hmult_eq : ∀ j : Fin r, (Finset.univ.filter fun l : Fin (clus j).card ↦
            lam ((clus j).orderIsoOfFin rfl l).1 = lam j).card =
          (Finset.univ.filter fun l : Fin r ↦ lam l = lam j).card := fun j ↦ by
        let e := (clus j).orderIsoOfFin rfl
        refine Finset.card_bij (fun l _ ↦ (e l).1)
          (fun _ hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)
          (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun l hl ↦ ?_)
        have hlj : lam l = lam j := (Finset.mem_filter.mp hl).2
        have hl_cl : l ∈ clus j := by
          by_contra hnot
          have hd1 := hsep l j fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have htr := dist_triangle (lam₀ l) (lam l) (lam₀ j)
          have h1 : dist (lam j) (lam₀ l) < δ := hlj ▸ hlam l (Set.mem_univ _)
          have h2 : dist (lam j) (lam₀ j) < δ := hlam j (Set.mem_univ _)
          rw [hlj] at htr; linarith [dist_comm (lam₀ l) (lam j)]
        have he_id : (e (e.symm ⟨l, hl_cl⟩)).1 = l :=
          congrArg Subtype.val (OrderIso.apply_symm_apply e ⟨l, hl_cl⟩)
        exact ⟨e.symm ⟨l, hl_cl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he_id, hlj]⟩, he_id⟩
      have hb_eq : ∀ i : Fin r, Submodule.span 𝕜 (Set.range (f_set (clus i) lam)) ≤
          Submodule.span 𝕜 (Set.range fun k : Fin r ↦ b k lam) := fun i ↦ by
        rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; let k := ((clus i).orderIsoOfFin rfl p).1
        have hcl_eq := hclus_eq (Finset.mem_filter.mp ((clus i).orderIsoOfFin rfl p).2).2
        refine Submodule.subset_span ⟨k, ?_⟩; dsimp only [b]; rw [hf_congr hcl_eq.symm p lam]
        congr 1; apply ((clus k).orderIsoOfFin rfl).injective; apply Subtype.ext
        rw [congrArg Subtype.val (OrderIso.apply_symm_apply ((clus k).orderIsoOfFin rfl) _),
          ← he_congr hcl_eq.symm p]
      refine le_antisymm ?_ ?_
      · rw [hV_def lam hlamU, Submodule.span_le]; rintro _ ⟨j, d, hd, rfl⟩; rw [← hmult_eq j] at hd
        let a :=
          ((clus j).orderIsoOfFin rfl).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        have ha_eq : ((clus j).orderIsoOfFin rfl a).1 = j :=
          congrArg Subtype.val (OrderIso.apply_symm_apply ((clus j).orderIsoOfFin rfl) _)
        have hmem : S_op d (lam ((clus j).orderIsoOfFin rfl a).1) ∈
            Submodule.span 𝕜 (Set.range (f_set (clus j) lam)) := by
          rw [hcl_span j]; exact Submodule.subset_span ⟨a, d, by rwa [ha_eq], rfl⟩
        rw [ha_eq] at hmem; exact hb_eq j hmem
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        have hmem : b k lam ∈ Submodule.span 𝕜 (Set.range (f_set (clus k) lam)) :=
          Submodule.subset_span ⟨_, rfl⟩
        rw [hcl_span k] at hmem; rw [hV_def lam hlamU]; refine Submodule.span_mono ?_ hmem
        rintro _ ⟨a, d, hd, rfl⟩; let j := ((clus k).orderIsoOfFin rfl a).1
        have hjk := hclus_eq (Finset.mem_filter.mp ((clus k).orderIsoOfFin rfl a).2).2
        rw [hcard_congr hjk.symm a lam] at hd
        exact ⟨j, d, by rw [← hmult_eq j]; rwa [congrArg lam (he_congr hjk.symm a)], rfl⟩
    have hli : LinearIndependent 𝕜 (fun k : Fin r ↦ b k lam₀) := by
      refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
      change Fintype.card (Fin r) = Module.finrank 𝕜 ↥(span 𝕜 (range fun k ↦ b k lam₀))
      rw [← hV_span lam₀ hlam₀_N, Fintype.card_fin]; exact (hrank lam₀ hlam₀K).symm
    exact (continuousWithinAt_starProjection_of_span_eq (S := Set.univ) (Set.mem_univ lam₀) b
      (fun k ↦ (hb_cont k).continuousWithinAt) V
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (hN_open.mem_nhds hlam₀_N)) hV_span)
      hli G).continuousAt Filter.univ_mem |>.continuousWithinAt
/-- Continuity of `λ̃ ↦ P_{V_r(λ̃)}[G]` on `K^r` under antiholomorphicity and `finrank = r`. -/
theorem continuousOn_equibProjection {U K : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥U ℂ] (hU : IsOpen U) (hKU : K ⊆ U)
    (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) {r : ℕ}
    (hrank : ∀ μ : Fin r → ↥K,
      Module.finrank ℂ (equibSubspace H U (fun i ↦ ⟨(μ i).1, hKU (μ i).2⟩) : Submodule ℂ H) = r)
    (G : H) : ContinuousOn (fun lam : Fin r → ↥U ↦
      ((equibSubspace H U lam : Submodule ℂ H).starProjection G : H))
      {lam : Fin r → ↥U | ∀ i, (lam i).1 ∈ K} := by
  classical let V : (Fin r → ℂ) → ClosedSubmodule ℂ H := fun lam ↦
    if h : ∀ i, lam i ∈ U then equibSubspace H U (fun i ↦ ⟨lam i, h i⟩) else ⊥
  have hV_eq : ∀ (lam : Fin r → ℂ) (h : ∀ i, lam i ∈ U),
      V lam = equibSubspace H U (fun i ↦ ⟨lam i, h i⟩) := fun lam h ↦ by
    dsimp only [V]; split_ifs; rfl
  have hcont_c : ContinuousOn (fun lam : Fin r → ℂ ↦
      ((V lam : Submodule ℂ H).starProjection G : H)) {lam : Fin r → ℂ | ∀ i, lam i ∈ K} := by
    refine continuousOn_clusterProjection hU hKU (tauHG H U) (conjWirtingerSlice H U) V
      (fun lam hlam ↦ ?_)
      (fun q _ B hBo hBc hBU ↦ continuousOn_tauHG hU hk_diff hk_anti hBo hBc hBU q)
      (fun B hBo hBc hBU m _ w hw ↦ span_tauHG_eq_hermiteSpan hU hk_diff hk_anti hBo hBc hBU w hw)
      (fun μ hμ ↦ ?_) G
    · rw [hV_eq lam hlam, equibSubspace_coe]; congr 2; ext x; simp [multCount_eq, Subtype.ext_iff]
    · rw [hV_eq μ fun i ↦ hKU (hμ i)]; exact hrank fun i ↦ ⟨μ i, hμ i⟩
  refine (hcont_c.comp (continuous_pi fun i ↦ continuous_subtype_val.comp
    (continuous_apply i)).continuousOn fun _ h ↦ h).congr fun lam _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [hV_eq _ fun i ↦ (lam i).2]
/-- Existence of a global minimizer on compact nonempty `K^r` for the Hermite projection error. -/
theorem exists_min_equibProjection {U K : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥U ℂ] (hU : IsOpen U)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hKU : K ⊆ U)
    (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) {r : ℕ}
    (hrank : ∀ μ : Fin r → ↥K,
      Module.finrank ℂ (equibSubspace H U (fun i ↦ ⟨(μ i).1, hKU (μ i).2⟩) : Submodule ℂ H) = r)
    (G : H) : ∃ lamOpt : Fin r → ↥K, ∀ lam : Fin r → ↥K,
      morError G ((equibSubspace H U (fun i ↦ ⟨(lamOpt i).1, hKU (lamOpt i).2⟩)).starProjection G) ≤
        morError G ((equibSubspace H U (fun i ↦ ⟨(lam i).1, hKU (lam i).2⟩)).starProjection G) := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp; obtain ⟨k₀, hk₀⟩ := hK_ne
  let lift : (Fin r → ↥K) → (Fin r → ↥U) := fun lam i ↦ ⟨(lam i).1, hKU (lam i).2⟩
  have hcont_err : Continuous (fun lam : Fin r → ↥K ↦
      morError G ((equibSubspace H U (lift lam) : Submodule ℂ H).starProjection G)) := by
    simp_rw [morError_def]; exact (continuous_const.sub ((continuousOn_equibProjection hU hKU
      hk_diff hk_anti hrank G).comp_continuous (continuous_pi fun i ↦ Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_apply i)) _) fun lam i ↦ (lam i).2)).norm
  obtain ⟨lamOpt, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨fun _ ↦ ⟨k₀, hk₀⟩, Set.mem_univ _⟩ : (Set.univ : Set (Fin r → ↥K)).Nonempty)
    hcont_err.continuousOn
  exact ⟨lamOpt, fun lam ↦ hmin (Set.mem_univ lam)⟩
/-- Any interior local minimizer of the Hermite projection error is a zero of `equibFun`. -/
theorem equibFun_eq_zero_of_isLocalMin_equibProjection {U K : Set ℂ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥U ℂ]
    (hU : IsOpen U) (hKU : K ⊆ U) (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) {r : ℕ} (G : H)
    {lamOpt : Fin r → ↥K}
    (hint : (fun i ↦ (lamOpt i).1) ∈ interior {lam : Fin r → ℂ | ∀ i, lam i ∈ K})
    (hloc : IsLocalMin (fun lam : Fin r → ↥K ↦ morError G ((equibSubspace H U
        (fun i ↦ ⟨(lam i).1, hKU (lam i).2⟩)).starProjection G)) lamOpt) :
    ∀ i : Fin r, equibFun H U G (fun j ↦ ⟨(lamOpt j).1, hKU (lamOpt j).2⟩) i = 0 := by
  classical let lamOpt' : Fin r → ↥U := fun j ↦ ⟨(lamOpt j).1, hKU (lamOpt j).2⟩
  let Gr : H := ((equibSubspace H U lamOpt' : Submodule ℂ H).starProjection G : H)
  have hm_cd := contDiffOn_of_wirtingerDeriv_eq_zero hU hk_diff hk_anti
  intro i; let m_i := multCount lamOpt' i; let z_i := (lamOpt' i).1
  have hm_i_pos : 1 ≤ m_i := multCount_pos lamOpt' i
  rw [show equibFun H U G lamOpt' i = starRingEnd ℂ ⟪G - Gr, conjWirtingerSlice H U m_i z_i⟫_ℂ by
    rw [equibFun_def, ← inner_conjWirtingerSlice_iterated_eq (m := m_i) hU (hm_cd.of_le (by simp))
        G le_rfl z_i (lamOpt' i).2, ← inner_conjWirtingerSlice_iterated_eq (m := m_i) hU
        (hm_cd.of_le (by simp)) Gr le_rfl z_i (lamOpt' i).2, ← inner_sub_right, ← inner_conj_symm],
    map_eq_zero]
  have hδ_ex : ∃ δ > 0, Metric.ball z_i δ ⊆ U ∧
      (∀ lam : Fin r → ℂ, (∀ l, dist (lam l) (lamOpt' l).1 < δ) →
        ∃ (μ : Fin r → ↥K), (∀ l, (μ l).1 = lam l) ∧ morError G Gr ≤ morError G
          ((equibSubspace H U (fun l ↦ ⟨(μ l).1, hKU (μ l).2⟩)).starProjection G)) ∧
      (∀ l : Fin r, (lamOpt' l).1 ≠ z_i → δ ≤ dist z_i (lamOpt' l).1) := by
    rcases Metric.isOpen_iff.mp hU z_i (lamOpt' i).2 with ⟨δ₁, hδ₁, hb₁⟩
    rcases Metric.isOpen_iff.mp isOpen_interior (fun l ↦ (lamOpt l).1) hint with ⟨δ₂, hδ₂, hb₂⟩
    have hloc' : ∀ᶠ lam : Fin r → ↥K in 𝓝 lamOpt, morError G Gr ≤ morError G ((equibSubspace H U
          (fun l ↦ ⟨(lam l).1, hKU (lam l).2⟩)).starProjection G) := hloc
    rw [Metric.eventually_nhds_iff] at hloc'; rcases hloc' with ⟨δ₃, hδ₃, hmin₃⟩
    let diffs : Finset (Fin r) := Finset.univ.filter fun l ↦ (lamOpt' l).1 ≠ z_i
    have hδ₄_ex : ∃ δ₄ > 0, ∀ l : Fin r, (lamOpt' l).1 ≠ z_i → δ₄ ≤ dist z_i (lamOpt' l).1 := by
      by_cases hne : diffs.Nonempty
      · exact ⟨diffs.inf' hne fun l ↦ dist z_i (lamOpt' l).1,
          (Finset.lt_inf'_iff hne).mpr fun l hl ↦ dist_pos.mpr (Finset.mem_filter.mp hl).2.symm,
          fun l hl ↦ Finset.inf'_le (fun a ↦ dist z_i (lamOpt' a).1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; refine ⟨1, one_pos, fun l hl ↦ ?_⟩
        have hmem : l ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
        rw [hne] at hmem; exact absurd hmem (Finset.notMem_empty _)
    rcases hδ₄_ex with ⟨δ₄, hδ₄, hsep₄⟩; let δ := min δ₁ (min δ₂ (min δ₃ δ₄))
    refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)),
      (Metric.ball_subset_ball (min_le_left _ _)).trans hb₁, fun lam hlam ↦ ?_, fun l hl ↦
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hsep₄ l hl)⟩
    have hlamK : ∀ l, lam l ∈ K := interior_subset (hb₂ ((dist_pi_lt_iff hδ₂).mpr fun l ↦
      (hlam l).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    exact ⟨fun l ↦ ⟨lam l, hlamK l⟩, fun _ ↦ rfl, hmin₃ ((dist_pi_lt_iff hδ₃).mpr fun l ↦ by
      rw [Subtype.dist_eq]; exact (hlam l).trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))⟩
  rcases hδ_ex with ⟨δ, hδ_pos, hball_U, hloc_ball, hsep⟩
  let I_i : Finset (Fin r) := Finset.univ.filter fun l ↦ lamOpt' l = lamOpt' i
  let W_in : Submodule ℂ H := Submodule.span ℂ {v : H | ∃ d < m_i, v = conjWirtingerSlice H U d z_i}
  let W_out : Submodule ℂ H := Submodule.span ℂ {v : H | ∃ (l : Fin r) (d : ℕ),
    l ∉ I_i ∧ d < multCount lamOpt' l ∧ v = conjWirtingerSlice H U d (lamOpt' l).1}
  have hGr_sup : Gr ∈ W_in ⊔ W_out := by
    have hGr : Gr ∈ (equibSubspace H U lamOpt' : Submodule ℂ H) := starProjection_apply_mem _ G
    rw [equibSubspace_coe] at hGr; refine (Submodule.span_le.mpr ?_) hGr
    rintro _ ⟨l, d, hd, rfl⟩; by_cases hl : l ∈ I_i
    · have hleq := (Finset.mem_filter.mp hl).2
      refine Submodule.mem_sup_left (Submodule.subset_span ⟨d, ?_, ?_⟩)
      · dsimp only [m_i] at hd ⊢; rw [multCount_eq, hleq, ← multCount_eq] at hd; exact hd
      · dsimp only [z_i]; rw [hleq]
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨l, d, hl, hd, rfl⟩)
  rcases Submodule.mem_sup.mp hGr_sup with ⟨u, hu_in, rest, hrest_out, hGr_eq⟩
  obtain ⟨γ, hγ_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (Submodule.span_mono
    (t := Set.range fun d : Fin m_i ↦ conjWirtingerSlice H U d.1 z_i)
    (by rintro _ ⟨d, hd, h⟩; exact ⟨⟨d, hd⟩, h.symm⟩) hu_in)
  have hV_perp (v) (hv : v ∈ (equibSubspace H U lamOpt' : Submodule ℂ H)) : ⟪G - Gr, v⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((mem_orthogonal _ _).mp (sub_starProjection_mem_orthogonal G) _ hv)
  have hmult_keep : ∀ (lam' : Fin r → ↥U), (∀ l ∈ I_i, dist (lam' l).1 z_i < δ / 2) →
      (∀ l ∉ I_i, lam' l = lamOpt' l) → ∀ l ∉ I_i, multCount lam' l = multCount lamOpt' l := by
    intro lam' hin hout l hl
    have hdist := hsep l fun h ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext h⟩)
    rw [multCount_eq, multCount_eq]; congr 1; ext a; by_cases ha : a ∈ I_i
    · have hne1 : lam' a ≠ lam' l := fun h ↦ by
        have h1 : (lam' a).1 = (lamOpt' l).1 :=
          (congrArg Subtype.val h).trans (congrArg Subtype.val (hout l hl))
        have h3 : dist (lamOpt' l).1 z_i < δ / 2 := h1 ▸ hin a ha
        linarith [dist_triangle z_i (lam' a).1 (lamOpt' l).1, dist_comm (lamOpt' l).1 z_i]
      have hne2 : lamOpt' a ≠ lamOpt' l := fun h ↦
        hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h.symm.trans (Finset.mem_filter.mp ha).2⟩)
      rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hne1, hne2]
    · rw [Finset.mem_filter, Finset.mem_filter]; simp [hout a ha, hout l hl]
  by_cases htop : γ ⟨m_i - 1, Nat.sub_lt hm_i_pos zero_lt_one⟩ = 0
  · have hperp_ball :
        ∀ w ∈ Metric.ball z_i (δ / 2), ⟪conjWirtingerSlice H U 0 w, G - Gr⟫_ℂ = 0 := by
      intro w hw; by_cases hwz : w = z_i
      · subst hwz; rw [inner_eq_zero_symm]
        exact hV_perp _ (by rw [equibSubspace_coe]; exact subset_span ⟨i, 0, hm_i_pos, rfl⟩)
      · let lam_w : Fin r → ℂ := Function.update (fun l ↦ (lamOpt' l).1) i w
        obtain ⟨μ_w, hμ_w, hmin_w⟩ := hloc_ball lam_w fun l ↦ by
          by_cases hli : l = i
          · subst hli; simpa [lam_w] using lt_trans hw (half_lt_self hδ_pos)
          · simp [lam_w, hli, hδ_pos]
        let lam_w' : Fin r → ↥U := fun l ↦ ⟨(μ_w l).1, hKU (μ_w l).2⟩
        have hmult_out := hmult_keep lam_w' (fun l hl ↦ by
          by_cases hli : l = i
          · subst hli; simpa [lam_w', hμ_w, lam_w] using hw
          · simp [lam_w', hμ_w, lam_w, hli, show (lamOpt' l).1 = z_i from
              congrArg Subtype.val (Finset.mem_filter.mp hl).2, half_pos hδ_pos])
          (fun l hl ↦ Subtype.ext (by
            have hli : l ≠ i := fun h ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ rfl⟩)
            simp [lam_w', hμ_w, lam_w, hli]))
        have hGr_mem : Gr ∈ (equibSubspace H U lam_w' : Submodule ℂ H) := by
          rw [← hGr_eq]; refine Submodule.add_mem _ ?_ ((Submodule.span_le.mpr ?_) hrest_out)
          · rw [← hγ_eq]; refine Submodule.sum_mem _ fun d _ ↦ ?_; by_cases hd_top : d.1 = m_i - 1
            · rw [show d = ⟨m_i - 1, Nat.sub_lt hm_i_pos zero_lt_one⟩ from Fin.ext hd_top,
                htop, zero_smul]; exact Submodule.zero_mem _
            · have hd_lt : d.1 < m_i - 1 := by have := d.2; omega
              have hi_mem : i ∈ I_i := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
              obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp
                (by rw [Finset.card_erase_of_mem hi_mem]; change 0 < m_i - 1; omega)
              have hl₀_ne : l₀ ≠ i := (Finset.mem_erase.mp hl₀).1
              have hl₀_eq := (Finset.mem_filter.mp (Finset.mem_erase.mp hl₀).2).2
              have hmult_l₀ : multCount lam_w' l₀ = m_i - 1 := by
                have hset : (Finset.univ.filter fun a : Fin r ↦ lam_w' a = lam_w' l₀) =
                    I_i.erase i := by
                  ext a; simp only [I_i, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_erase, Subtype.ext_iff, lam_w', hμ_w, lam_w]
                  by_cases ha : a = i
                  · rw [ha]; simp [hl₀_ne, hl₀_eq, show w ≠ (lamOpt' i).1 from hwz]
                  · simp [ha, hl₀_ne, hl₀_eq]
                rw [multCount_eq, hset, Finset.card_erase_of_mem hi_mem]; rfl
              refine Submodule.smul_mem _ _ ?_; rw [equibSubspace_coe]
              exact Submodule.subset_span ⟨l₀, d.1, by rw [hmult_l₀]; exact hd_lt,
                by simp [lam_w', hμ_w, lam_w, hl₀_ne, hl₀_eq]; rfl⟩
          · rintro _ ⟨l, d, hl, hd, rfl⟩
            have hli : l ≠ i := fun h ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ rfl⟩)
            rw [equibSubspace_coe]; exact Submodule.subset_span
              ⟨l, d, by rwa [hmult_out l hl], by simp [lam_w', hμ_w, lam_w, hli]⟩
        have hxi_mem : conjWirtingerSlice H U 0 w ∈ (equibSubspace H U lam_w' : Submodule ℂ H) := by
          rw [equibSubspace_coe]
          exact Submodule.subset_span ⟨i, 0, multCount_pos _ _, by simp [lam_w', hμ_w, lam_w]⟩
        change morError G Gr ≤ morError G ((equibSubspace H U lam_w').starProjection G) at hmin_w
        exact inner_eq_zero_of_norm_le_sub_smul fun c ↦ by
          have hle := (by simpa [morError_def] using hmin_w : ‖G - Gr‖ ≤ _).trans
            (norm_sub_starProjection_le_of_mem _ G
              (Submodule.add_mem _ hGr_mem (Submodule.smul_mem _ c hxi_mem)))
          rwa [sub_add_eq_sub_sub] at hle
    have hperp_all : ∀ q : ℕ, ∀ w ∈ Metric.ball z_i (δ / 2),
        ⟪conjWirtingerSlice H U q w, G - Gr⟫_ℂ = 0 := by
      intro q; induction q with
      | zero => exact hperp_ball
      | succ q ih =>
        intro w hw
        obtain ⟨hd, _, hfd1, _⟩ := conjWirtingerSlice_antiholomorphic (m := q + 1) hU
          (hm_cd.of_le (by simp)) hk_anti q (Nat.lt_succ_self q) w
          (hball_U (Metric.ball_subset_ball (half_le_self hδ_pos.le) hw))
        let L : H →L[ℝ] ℂ := (innerSL ℂ (G - Gr)).restrictScalars ℝ
        have hev0 : ((L : H → ℂ) ∘ conjWirtingerSlice H U q) =ᶠ[𝓝 w] 0 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦
            inner_eq_zero_symm.mp (ih u hu)
        have h1 := congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f 1)
          ((L.hasFDerivAt.comp w hd.hasFDerivAt).congr_of_eventuallyEq hev0.symm).fderiv
        change (fderiv ℝ (fun _ : ℂ ↦ (0 : ℂ)) w) 1 =
          ⟪G - Gr, (fderiv ℝ (conjWirtingerSlice H U q) w) 1⟫_ℂ at h1
        simp [hfd1] at h1; exact inner_eq_zero_symm.mp h1.symm
    exact inner_eq_zero_symm.mp (hperp_all m_i z_i (mem_ball_self (half_pos hδ_pos)))
  · have hvar : ∀ (v : ℂ), v = 1 ∨ v = Complex.I → (⟪G - Gr, ∑ d : Fin m_i, γ d •
          (if v = 1 then conjWirtingerSlice H U (d.1 + 1) z_i
            else (-Complex.I) • conjWirtingerSlice H U (d.1 + 1) z_i)⟫_ℂ).re = 0 := by
      intro v hv
      let μ : ℝ → Fin r → ℂ := fun t l ↦ if l ∈ I_i then z_i + (t : ℂ) * v else (lamOpt' l).1
      let g (t : ℝ) : H := (∑ d : Fin m_i, γ d • conjWirtingerSlice H U d.1 (z_i + t * v)) + rest
      have hg0 : g 0 = Gr := by dsimp [g]; simp only [zero_mul, add_zero]; rw [hγ_eq, hGr_eq]
      have hv_norm : ‖v‖ = 1 := by rcases hv with rfl | rfl <;> simp
      have hmin_t : IsLocalMin (fun t : ℝ ↦ ‖G - g t‖) 0 := by
        rw [IsLocalMin, IsMinFilter, _root_.eventually_nhds_iff]
        refine ⟨Metric.ball (0 : ℝ) (δ / 2), ?_, isOpen_ball, mem_ball_self (half_pos hδ_pos)⟩
        intro t ht; rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
        obtain ⟨μ_K, hμ_K, hmin_t⟩ := hloc_ball (μ t) fun l ↦ by
          by_cases hl : l ∈ I_i
          · have hl_eq := (Finset.mem_filter.mp hl).2; simp only [μ, hl, ↓reduceIte, dist_eq_norm]
            rw [show (lamOpt' l).1 = z_i from congrArg Subtype.val hl_eq, add_sub_cancel_left,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one]
            exact ht.trans (half_lt_self hδ_pos)
          · simp [μ, hl, hδ_pos]
        let μ' : Fin r → ↥U := fun l ↦ ⟨(μ_K l).1, hKU (μ_K l).2⟩
        have hgt_mem : g t ∈ (equibSubspace H U μ' : Submodule ℂ H) := by
          have hi_in : i ∈ I_i := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
          have hmult_in : multCount μ' i = m_i := by
            dsimp only [m_i]; rw [multCount_eq, multCount_eq]; congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
            dsimp only [μ']; rw [hμ_K a, hμ_K i]; dsimp only [μ]; simp only [hi_in, ↓reduceIte]
            split_ifs with ha1
            · exact iff_of_true rfl (Subtype.ext_iff.mp (Finset.mem_filter.mp ha1).2)
            · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd
                (Finset.mem_filter.mpr ⟨Finset.mem_univ a, Subtype.ext h⟩) ha1⟩
              have hdist := hsep a fun h0 ↦
                ha1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, Subtype.ext h0⟩)
              rw [h, dist_eq_norm, show z_i - (z_i + (t : ℂ) * v) = -((t : ℂ) * v) by ring,
                norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one] at hdist
              linarith
          have hmult_out := hmult_keep μ' (fun l hl ↦ by
            simp only [μ', hμ_K, μ, hl, ↓reduceIte, dist_eq_norm, add_sub_cancel_left, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one]; exact ht)
            (fun l hl ↦ Subtype.ext (by simp [μ', hμ_K, μ, hl]))
          refine Submodule.add_mem _ (Submodule.sum_mem _ fun d _ ↦
            Submodule.smul_mem _ _ ?_) ((Submodule.span_le.mpr ?_) hrest_out)
          · rw [equibSubspace_coe]; exact Submodule.subset_span
              ⟨i, d.1, by rw [hmult_in]; exact d.2, by simp [μ', hμ_K, μ, hi_in]⟩
          · rintro _ ⟨l, d, hl, hd, rfl⟩; rw [equibSubspace_coe]
            exact Submodule.subset_span ⟨l, d, by rwa [hmult_out l hl], by simp [μ', hμ_K, μ, hl]⟩
        change morError G Gr ≤ morError G ((equibSubspace H U μ').starProjection G) at hmin_t
        simpa [morError_def, hg0] using hmin_t.trans (norm_sub_starProjection_le_of_mem _ G hgt_mem)
      have hanti_cws :=
        conjWirtingerSlice_antiholomorphic (m := m_i) hU (hm_cd.of_le (by simp)) hk_anti
      have hdg_sum := HasDerivAt.fun_sum (u := Finset.univ) fun (d : Fin m_i) _ ↦ by
        obtain ⟨hSd, _, hfd1, hfdI⟩ := hanti_cws d.1 d.2 z_i (lamOpt' i).2
        have hline : HasDerivAt (fun t : ℝ ↦ z_i + (t : ℂ) * v) v 0 := by
          simpa using ((ofRealCLM.hasFDerivAt.hasDerivAt (x := 0)).mul_const v).const_add z_i
        have hcomp := (by simpa using hSd.hasFDerivAt : HasFDerivAt (conjWirtingerSlice H U d.1)
          (fderiv ℝ (conjWirtingerSlice H U d.1) z_i) (z_i + (0 : ℝ) * v)).comp_hasDerivAt 0 hline
        have hval : fderiv ℝ (conjWirtingerSlice H U d.1) z_i v =
            if v = 1 then conjWirtingerSlice H U (d.1 + 1) z_i
            else (-Complex.I) • conjWirtingerSlice H U (d.1 + 1) z_i := by
          rcases hv with rfl | rfl; · simp [hfd1]
          · simp [show (I : ℂ) ≠ 1 from fun h ↦ by simpa using congrArg im h, hfdI]
        exact hval ▸ hcomp.const_smul (γ d)
      have hdg : HasDerivAt g (∑ d : Fin m_i, γ d •
          (if v = 1 then conjWirtingerSlice H U (d.1 + 1) z_i
            else (-Complex.I) • conjWirtingerSlice H U (d.1 + 1) z_i)) 0 := by
        simpa [g] using hdg_sum.add_const rest
      have hinn := HasDerivAt.inner ℂ (by simpa using (hasDerivAt_const 0 G).fun_sub hdg)
        (by simpa using (hasDerivAt_const 0 G).fun_sub hdg)
      have hmin_sq : IsLocalMin (fun t : ℝ ↦ ‖G - g t‖ ^ 2) 0 :=
        hmin_t.mono fun t ht ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht
      have hzero := hmin_sq.hasDerivAt_eq_zero
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hinn |>.congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (G - g t)))
      have hsum_eq : (if v = 1 then ∑ x : Fin m_i, γ x • conjWirtingerSlice H U (x.1 + 1) z_i
          else -∑ x : Fin m_i, γ x • Complex.I • conjWirtingerSlice H U (x.1 + 1) z_i) =
        ∑ d : Fin m_i, γ d • (if v = 1 then conjWirtingerSlice H U (d.1 + 1) z_i
          else (-Complex.I) • conjWirtingerSlice H U (d.1 + 1) z_i) := by
        split_ifs <;> simp [neg_smul]
      rw [hg0, Complex.reCLM_apply, hsum_eq, inner_neg_right, inner_neg_left, Complex.add_re,
        Complex.neg_re, Complex.neg_re, ← inner_conj_symm _ (G - Gr), Complex.conj_re] at hzero
      linarith
    let W : H := ∑ d : Fin m_i, γ d • conjWirtingerSlice H U (d.1 + 1) z_i
    have hreW : (⟪G - Gr, W⟫_ℂ).re = 0 := by simpa [W] using hvar 1 (Or.inl rfl)
    have himW : (⟪G - Gr, (-Complex.I) • W⟫_ℂ).re = 0 := by
      have hIne : (Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this
      simpa [W, hIne, Finset.smul_sum, smul_comm (-Complex.I)] using hvar Complex.I (Or.inr rfl)
    have hW0 : ⟪G - Gr, W⟫_ℂ = 0 := Complex.ext hreW (by
      rw [inner_smul_right, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
        Complex.neg_im, Complex.I_im, zero_sub, neg_one_mul, neg_neg] at himW; exact himW)
    have hsplit : W =
        (∑ d : Fin (m_i - 1), γ ⟨d.1, by omega⟩ • conjWirtingerSlice H U (d.1 + 1) z_i) +
        γ ⟨m_i - 1, Nat.sub_lt hm_i_pos zero_lt_one⟩ • conjWirtingerSlice H U m_i z_i := by
      dsimp only [W]; let e : Fin (m_i - 1 + 1) ≃ Fin m_i := finCongr (Nat.sub_add_cancel hm_i_pos)
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun d _ ↦ ?_) ?_
      · rw [show e d.castSucc = ⟨d.1, by omega⟩ from Fin.ext rfl]
      · rw [show e (Fin.last (m_i - 1)) = ⟨m_i - 1, Nat.sub_lt hm_i_pos zero_lt_one⟩ from
          Fin.ext rfl]; simp [Nat.sub_add_cancel hm_i_pos]
    rw [hsplit, inner_add_right, inner_sum] at hW0
    have hlow : ∑ d : Fin (m_i - 1),
        ⟪G - Gr, γ ⟨d.1, by omega⟩ • conjWirtingerSlice H U (d.1 + 1) z_i⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun d _ ↦ by
        have hdlt : d.1 + 1 < multCount lamOpt' i := by have := d.2; dsimp [m_i] at this; omega
        rw [inner_smul_right, hV_perp _ (by
          rw [equibSubspace_coe]; exact Submodule.subset_span ⟨i, d.1 + 1, hdlt, by dsimp [z_i]⟩),
          mul_zero]
    rw [hlow, zero_add, inner_smul_right, mul_eq_zero] at hW0; exact hW0.resolve_left htop
/-- Existence of a Hermite projection minimizer on compact `K^r` and interior equilibrium. -/
theorem thm_existLocalOpt_repaired {U K : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥U ℂ] (hU : IsOpen U)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hKU : K ⊆ U)
    (hk_diff : DifferentiableOn ℝ (kernelSliceExt H U) U)
    (hk_anti : ∀ z ∈ U, TauCeti.wirtingerDeriv (kernelSliceExt H U) z 1 = 0) {r : ℕ}
    (hrank : ∀ μ : Fin r → ↥K,
      Module.finrank ℂ (equibSubspace H U (fun i ↦ ⟨(μ i).1, hKU (μ i).2⟩) : Submodule ℂ H) = r)
    (G : H) : ∃ lamOpt : Fin r → ↥K, (∀ lam : Fin r → ↥K,
        morError G
          ((equibSubspace H U (fun i ↦ ⟨(lamOpt i).1, hKU (lamOpt i).2⟩)).starProjection G) ≤
        morError G
          ((equibSubspace H U (fun i ↦ ⟨(lam i).1, hKU (lam i).2⟩)).starProjection G)) ∧
      ((fun i ↦ (lamOpt i).1) ∈ interior {lam : Fin r → ℂ | ∀ i, lam i ∈ K} →
        ∀ i : Fin r, equibFun H U G (fun j ↦ ⟨(lamOpt j).1, hKU (lamOpt j).2⟩) i = 0) := by
  obtain ⟨lamOpt, hmin⟩ := exists_min_equibProjection hU hK_comp hK_ne hKU hk_diff hk_anti hrank G
  exact ⟨lamOpt, hmin, fun hint ↦ equibFun_eq_zero_of_isLocalMin_equibProjection hU hKU hk_diff
    hk_anti G hint (Filter.Eventually.of_forall fun lam ↦ hmin lam)⟩
/-- Real Hermite subspace `span {k^{(d)}(μ_i) | d < mult(μ_i)}` as a `ClosedSubmodule ℝ H`. -/
@[expose] def realHermiteSubspace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : ℝ → H) {r : ℕ} (μ : Fin r → ℝ) : ClosedSubmodule ℝ H :=
  let S : Set H := {v : H | ∃ (i : Fin r) (d : ℕ),
    d < (Finset.univ.filter fun l : Fin r ↦ μ l = μ i).card ∧ v = iteratedDeriv d k (μ i)}
  ⟨Submodule.span ℝ S, by
    have : FiniteDimensional ℝ (Submodule.span ℝ S) := FiniteDimensional.span_of_finite ℝ
      ((Set.finite_univ.image fun p : Fin r × Fin (r + 1) ↦
        iteratedDeriv p.2.1 k (μ p.1)).subset (by
        rintro _ ⟨i, d, hd, rfl⟩; exact ⟨(i, ⟨d, lt_of_lt_of_le hd ((Finset.card_filter_le _ _
          ).trans_eq (Fintype.card_fin r) |>.trans (Nat.le_succ r))⟩), Set.mem_univ _, rfl⟩))
    exact Submodule.isClosed_of_finiteDimensional _⟩
theorem realHermiteSubspace_coe (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : ℝ → H) {r : ℕ} (μ : Fin r → ℝ) :
    (realHermiteSubspace H k μ : Submodule ℝ H) = Submodule.span ℝ {v : H | ∃ (i : Fin r) (d : ℕ),
      d < (Finset.univ.filter fun l : Fin r ↦ μ l = μ i).card ∧ v = iteratedDeriv d k (μ i)} := rfl
/-- Real-interval specialization using `Lagrange.hermiteGenocchi` on compact `[a, b] ⊆ U ⊆ ℝ`. -/
theorem exists_min_realHermiteProjection {U : Set ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hU_open : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (hIcc : Set.Icc a b ⊆ U) {k : ℝ → H} {r : ℕ} (hk_cd : ContDiffOn ℝ (r : ℕ∞) k U)
    (hrank : ∀ μ : Fin r → ↥(Set.Icc a b),
      Module.finrank ℝ (realHermiteSubspace H k (fun i ↦ (μ i).1) : Submodule ℝ H) = r) (G : H) :
    ∃ lamOpt : Fin r → ↥(Set.Icc a b), ∀ lam : Fin r → ↥(Set.Icc a b),
      morError G ((realHermiteSubspace H k (fun i ↦ (lamOpt i).1)).starProjection G) ≤
        morError G ((realHermiteSubspace H k (fun i ↦ (lam i).1)).starProjection G) := by
  classical have : CompactSpace ↥(Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hrec_real : ∀ m : ℕ, m + 1 < r → ∀ B : Set ℝ, IsOpen B → Convex ℝ B → B ⊆ U →
      ∀ (w : Fin (m + 2) → ℝ), (∀ i, w i ∈ B) →
      (w (Fin.last (m + 1)) - w 0) • Lagrange.hermiteGenocchi (m + 1) k w =
        Lagrange.hermiteGenocchi m k (Fin.tail w) - Lagrange.hermiteGenocchi m k (Fin.init w) := by
    intro m hm B _ hB_conv hBU w hw
    have hcd1 : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) k U :=
      hk_cd.of_le (by exact_mod_cast (by omega : m + 1 ≤ r))
    have hd_within : ∀ t ∈ convexHull ℝ (Set.range w),
        HasDerivWithinAt (iteratedDeriv m k) (iteratedDeriv (m + 1) k t) B t := fun t ht ↦ by
      have htB : t ∈ B := (hB_conv.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hw)) ht
      rw [iteratedDeriv_succ]
      exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) H).symm.differentiableAt.comp t
        (((hcd1.contDiffAt (hU_open.mem_nhds (hBU htB))).iteratedFDeriv_right
          (by norm_cast; omega)).differentiableAt one_ne_zero)).hasDerivAt.hasDerivWithinAt
    have hcont' : ContinuousOn (iteratedDeriv (m + 1) k) (convexHull ℝ (Set.range w)) :=
      ((hcd1.continuousOn_iteratedDerivWithin (𝕜 := ℝ) le_rfl hU_open.uniqueDiffOn).congr
        fun _ ht ↦ (iteratedDerivWithin_of_isOpen hU_open ht).symm).mono
        ((hB_conv.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hw)).trans hBU)
    simpa [Lagrange.hermiteGenocchi_apply, iteratedDeriv_succ] using
      Lagrange.sub_smul_simplexAverage_deriv_tail_init hB_conv hw hd_within hcont'
  have hcont_err : Continuous (fun lam : Fin r → ↥(Set.Icc a b) ↦
      morError G ((realHermiteSubspace H k (fun i ↦ (lam i).1)).starProjection G)) := by
    simp_rw [morError_def]
    exact (continuous_const.sub ((continuousOn_clusterProjection hU_open hIcc
      (fun m w ↦ Lagrange.hermiteGenocchi m k w) (fun d x ↦ iteratedDeriv d k x)
      (realHermiteSubspace H k) (fun lam _ ↦ realHermiteSubspace_coe H k lam)
      (fun q hq B hBo hBc hBU ↦ (Lagrange.contDiffOn_hermiteGenocchi (k := (0 : ℕ∞)) hBo hBc
        ((hk_cd.mono hBU).of_le (by exact_mod_cast hq.le))).continuousOn)
      (fun B hBo hBc hBU m hm w hw ↦ span_tau_eq_hermite_le r (· ∈ B) id (fun _ _ _ _ h ↦ h)
        (fun q w ↦ Lagrange.hermiteGenocchi q k w) (fun d x ↦ iteratedDeriv d k x)
        (fun q w σ ↦ Lagrange.hermiteGenocchi_comp_perm q k w σ)
        (fun q _ z _ ↦ ⟨(q.factorial : ℝ)⁻¹, by positivity,
          Lagrange.hermiteGenocchi_const_nodes q k z⟩)
        (fun q hq u hu ↦ hrec_real q hq B hBo hBc hBU u hu) m hm w hw)
      (fun μ hμ ↦ hrank fun i ↦ ⟨μ i, hμ i⟩) G).comp_continuous
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))
      fun lam i ↦ (lam i).2)).norm
  obtain ⟨lamOpt, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨fun _ ↦ ⟨a, Set.left_mem_Icc.mpr hab⟩, Set.mem_univ _⟩ :
      (Set.univ : Set (Fin r → ↥(Set.Icc a b))).Nonempty) hcont_err.continuousOn
  exact ⟨lamOpt, fun lam ↦ hmin (Set.mem_univ lam)⟩

end Papers.arxiv_2610_28224
