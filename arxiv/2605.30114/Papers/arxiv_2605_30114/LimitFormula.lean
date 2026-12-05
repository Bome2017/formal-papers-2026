/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, "On the coefficient
   formula for de Branges-Rovnyak norms", arXiv:2605.30114 (v3),
   https://arxiv.org/abs/2605.30114v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30114.Defs
public import PaperLib.Analysis.DeBrangesRovnyak.PythagoreanSmirnov

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences

/-!
# Limit Formula for de Branges–Rovnyak Norms (`arXiv:2605.30114v3`, Section 7)

Formalizes Lemma `\label{L:Tapprox}` and Theorem `\label{T:Tapprox}` of Section 7 of Thomas
Ransford,
*"On the coefficient formula for de Branges--Rovnyak norms"*, `arXiv:2605.30114v3`
(Corollary `\label{C:Tapprox}` is formalized in `Papers.arxiv_2605_30114.UnboundedToeplitz`):

* Lemma `\label{L:Tapprox}` (`lemma_tapprox_wots_iff`): strong convergence to `0` of coanalytic
  Toeplitz operators $T_{\overline{\psi}_\ell}$ on `TauCeti.HardySpace` is equivalent to uniform
  boundedness $\sup_\ell \|\psi_\ell\|_{H^\infty} < \infty$ together with pointwise convergence
  $\psi_\ell(z) \to 0$ on $B(0, 1)$.
* Outer truncation specification `IsOuterTruncation`, existence `exists_isOuterTruncation`, unit
  invertibility `isUnit_of_isOuterTruncation`, and uniqueness `eq_of_isOuterTruncation`.
* Theorem `\label{T:Tapprox}`: for every Pythagorean pair $(a, b)$ (paper $(b, a)$) and outer
  truncations $a_\varepsilon$ with $|a_\varepsilon| = \max\{|a|, \varepsilon\}$ a.e. on
  $\mathbb{T}$ and $a_\varepsilon(0) > 0$, setting $\phi_\varepsilon := b / a_\varepsilon$,
  `tendsto_adjoint_analyticToeplitz_outerTruncation` proves strong $H^2$-norm convergence
  $T_{\overline{\phi}_\varepsilon} f \to g$ when $T_{\overline{b}} f = T_{\overline{a}} g$,
  `limit_formula_mem_hB` proves $\|f\|_{\mathcal{H}(b)}^2 = \|f\|_{H^2}^2 +
  \lim_{\varepsilon \to 0^+} \|T_{\overline{\phi}_\varepsilon} f\|_{H^2}^2$ for $f \in
  \mathcal{H}(b)$, and `limit_formula_not_mem_hB` proves
  $\lim_{\varepsilon \to 0^+} \|T_{\overline{\phi}_\varepsilon} f\|_{H^2}^2 = \infty$ for
  $f \in H^2 \setminus \mathcal{H}(b)$.

## Main declarations

* `Papers.arxiv_2605_30114.IsOuterTruncation`
* `Papers.arxiv_2605_30114.isUnit_of_isOuterTruncation`
* `Papers.arxiv_2605_30114.exists_isOuterTruncation`
* `Papers.arxiv_2605_30114.eq_of_isOuterTruncation`
* `Papers.arxiv_2605_30114.lemma_tapprox_wots_iff`
* `Papers.arxiv_2605_30114.tendsto_adjoint_analyticToeplitz_outerTruncation`
* `Papers.arxiv_2605_30114.limit_formula_mem_hB`
* `Papers.arxiv_2605_30114.limit_formula_not_mem_hB`
* `Papers.arxiv_2605_30114.tendsto_norm_adjoint_analyticToeplitz_outerTruncation_not_mem_hB`

## Source correspondence

* `arXiv_R2.tex`:
  - `\label{L:Tapprox}`: `lemma_tapprox_wots_iff`.
  - `\label{T:Tapprox}` (i): `tendsto_adjoint_analyticToeplitz_outerTruncation`,
    `limit_formula_mem_hB`.
  - `\label{T:Tapprox}` (ii): `limit_formula_not_mem_hB`,
    `tendsto_norm_adjoint_analyticToeplitz_outerTruncation_not_mem_hB`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_30114

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

open TauCeti DeBrangesRovnyak

/-! ### 1. Coanalytic Toeplitz convergence lemma -/

private lemma tendsto_finset_sum' {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_adjoint_analyticToeplitz
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖(analyticToeplitz ψ)†‖ = ‖ψ‖ := by
  rw [ContinuousLinearMap.adjoint.norm_map, norm_analyticToeplitz]

private lemma sum_range_reflect_add_one {M : Type*} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), g (k - m) = ∑ j ∈ Finset.range (k + 1), g j := by
  refine Finset.sum_bij (fun m _ ↦ k - m)
    (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have h1 := Finset.mem_range.mp hm₁
      have h2 := Finset.mem_range.mp hm₂
      omega)
    (fun j hj ↦ ⟨k - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ ↦ rfl)

private lemma norm_sq_adjoint_analyticToeplitz_hardyBasis
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (k : ℕ) :
    ‖((analyticToeplitz ψ)†) (hardyBasis k)‖ ^ 2 =
      ∑ j ∈ Finset.range (k + 1),
        ‖Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) j‖ ^ 2 := by
  have hrepr : ∀ m : ℕ, hardyBasis.repr (((analyticToeplitz ψ)†) (hardyBasis k)) m =
      starRingEnd ℂ (if m ≤ k then
        Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) (k - m) else 0) := fun m ↦ by
    rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, ← HilbertBasis.repr_apply_apply,
      hardyBasis_repr_analyticToeplitz_hardyBasis]
  rw [norm_sq_eq_tsum_hardyBasis_repr]
  have htsum :
      (∑' m : ℕ, ‖hardyBasis.repr (((analyticToeplitz ψ)†) (hardyBasis k)) m‖ ^ 2) =
        ∑ m ∈ Finset.range (k + 1),
          ‖Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) (k - m)‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ by
      have hgt : ¬ m ≤ k := fun hle ↦ hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [hrepr m, hgt]]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [hrepr m, hle]
  exact htsum.trans (sum_range_reflect_add_one
    (fun j ↦ ‖Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) j‖ ^ 2) k)

private lemma norm_diskTaylorCoeff_evalHInftyDisc_le
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (k : ℕ) :
    ‖Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) k‖ ≤ ‖ψ‖ := by
  rw [diskTaylorCoeff_evalHInftyDisc_eq_hardyBasis_repr]
  calc ‖hardyBasis.repr (analyticToeplitz ψ (hardyBasis 0)) k‖
      ≤ ‖analyticToeplitz ψ (hardyBasis 0)‖ := by
        simpa only [hardyBasis_repr] using
          HardySpace.norm_fourierCoeff_le (analyticToeplitz ψ (hardyBasis 0)) k
    _ ≤ ‖analyticToeplitz ψ‖ * ‖hardyBasis 0‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖ψ‖ := by rw [norm_analyticToeplitz, hardyBasis.orthonormal.norm_eq_one 0, mul_one]

private lemma evalHInftyDisc_eq_tsum_diskTaylorCoeff
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.evalHInftyDisc ψ z =
      ∑' k : ℕ, Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) k * z ^ k := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hev : (analyticToeplitz ψ (hardyBasis 0)).diskFunction z =
      Complex.evalHInftyDisc ψ z := by
    rw [diskFunction_analyticToeplitz ψ (hardyBasis 0) hz',
      HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
  rw [← hev, ← (HardySpace.hasSum_diskFunction (analyticToeplitz ψ (hardyBasis 0)) hz').tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [← hardyBasis_repr, diskTaylorCoeff_evalHInftyDisc_eq_hardyBasis_repr]

private lemma tendsto_diskTaylorCoeff_of_bddAbove_of_tendsto
    {ψ : ℕ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    {M : ℝ} (hM : ∀ l : ℕ, ‖ψ l‖ ≤ M)
    (hpt : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun l : ℕ ↦ Complex.evalHInftyDisc (ψ l) z) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun l : ℕ ↦ Complex.diskTaylorCoeff (Complex.evalHInftyDisc (ψ l)) k)
      atTop (𝓝 0) := by
  let r : ℝ := 1 / 2
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  let μ : Measure ℝ := volume.restrict (Icc 0 (2 * Real.pi))
  let F : ℕ → ℝ → ℂ := fun l θ ↦
    deriv (circleMap 0 r) θ • ((1 / (circleMap 0 r θ) ^ (k + 1)) •
      Complex.evalHInftyDisc (ψ l) (circleMap 0 r θ))
  have hcircle_mem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]
    exact hr1
  have hcircle_ne : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ ↦
    norm_ne_zero_iff.mp (by rw [norm_circleMap_zero, abs_of_pos hr0]; exact hr0.ne')
  have hF_meas : ∀ l : ℕ, AEStronglyMeasurable (F l) μ := fun l ↦ by
    have hcont : Continuous (F l) := by
      have hderiv : Continuous (deriv (circleMap 0 r)) := by
        rw [show deriv (circleMap 0 r) = fun θ ↦ circleMap 0 r θ * Complex.I from
          funext (deriv_circleMap 0 r)]
        exact (continuous_circleMap 0 r).mul continuous_const
      have hpow : Continuous fun θ : ℝ ↦ (1 : ℂ) / (circleMap 0 r θ) ^ (k + 1) :=
        continuous_const.div ((continuous_circleMap 0 r).pow (k + 1)) fun θ ↦
          pow_ne_zero _ (hcircle_ne θ)
      have heval : Continuous fun θ : ℝ ↦ Complex.evalHInftyDisc (ψ l) (circleMap 0 r θ) :=
        (Complex.differentiableOn_evalHInftyDisc (ψ l)).continuousOn.comp_continuous
          (continuous_circleMap 0 r) hcircle_mem
      exact hderiv.smul (hpow.smul heval)
    exact hcont.aestronglyMeasurable
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hbound_int : Integrable (fun _ : ℝ ↦ r * (r⁻¹ ^ (k + 1) * M)) μ := integrable_const _
  have hF_bound : ∀ l : ℕ, ∀ᵐ θ ∂μ, ‖F l θ‖ ≤ r * (r⁻¹ ^ (k + 1) * M) := fun l ↦
    Eventually.of_forall fun θ ↦ by
      dsimp only [F]
      rw [smul_eq_mul, smul_eq_mul, norm_mul, deriv_circleMap, norm_mul, norm_circleMap_zero,
        abs_of_pos hr0, Complex.norm_I, mul_one, norm_mul, one_div, norm_inv, norm_pow,
        norm_circleMap_zero, abs_of_pos hr0, ← inv_pow]
      gcongr
      exact (Complex.norm_evalHInftyDisc_le (ψ l) _).trans (hM l)
  have hF_lim : ∀ᵐ θ ∂μ, Tendsto (fun l : ℕ ↦ F l θ) atTop (𝓝 0) :=
    Eventually.of_forall fun θ ↦ by
      have h0 := hpt (circleMap 0 r θ) (hcircle_mem θ)
      simpa [F] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul h0))
  have hint_lim : Tendsto (fun l : ℕ ↦ ∫ θ in Icc 0 (2 * Real.pi), F l θ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : ℝ ↦ r * (r⁻¹ ^ (k + 1) * M)) hF_meas hbound_int hF_bound hF_lim
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcoeff : ∀ l : ℕ,
      Complex.diskTaylorCoeff (Complex.evalHInftyDisc (ψ l)) k =
        (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in Icc 0 (2 * Real.pi), F l θ := fun l ↦ by
    have hci := ((Complex.differentiableOn_evalHInftyDisc (ψ l)).mono hsub
      ).circleIntegral_one_div_sub_pow_smul k (mem_ball_self hr0)
    have hci_eq :
        ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • Complex.evalHInftyDisc (ψ l) z =
          ∫ θ in Icc 0 (2 * Real.pi), F l θ := by
      rw [circleIntegral_def_Icc]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      simp [F]
    rw [Complex.diskTaylorCoeff_def, ← hci_eq]
    have hci' :
        ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • Complex.evalHInftyDisc (ψ l) z =
          ((2 * (Real.pi : ℂ) * Complex.I) / (k.factorial : ℂ)) *
            iteratedDeriv k (Complex.evalHInftyDisc (ψ l)) 0 := by
      simpa only [smul_eq_mul] using hci
    rw [hci']
    field_simp [h2piI]
  simpa only [mul_zero] using
    Tendsto.congr (fun l ↦ (hcoeff l).symm) (tendsto_const_nhds.mul hint_lim)

/-- **Strong convergence to `0` of coanalytic Toeplitz operators**
(`arXiv:2605.30114v3`, Lemma `\label{L:Tapprox}`): for a sequence `ψ : ℕ → H^∞`,
`‖(analyticToeplitz (ψ l))† h‖ → 0` for all `h : HardySpace` if and only if
`sup_l ‖ψ l‖ < ∞` and `ψ l z → 0` pointwise on `ball (0 : ℂ) 1`. -/
theorem lemma_tapprox_wots_iff (ψ : ℕ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (∀ h : HardySpace,
      Tendsto (fun l : ℕ ↦ ‖((analyticToeplitz (ψ l))†) h‖) atTop (𝓝 0)) ↔
    (BddAbove (Set.range fun l : ℕ ↦ ‖ψ l‖) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun l : ℕ ↦ Complex.evalHInftyDisc (ψ l) z) atTop (𝓝 0)) := by
  constructor
  · intro hstrong
    have hbdd_op : ∃ C : ℝ, ∀ l : ℕ, ‖(analyticToeplitz (ψ l))†‖ ≤ C := by
      refine banach_steinhaus fun h ↦ ?_
      have hbdd := (hstrong h).bddAbove_range
      rcases hbdd with ⟨C, hC⟩
      exact ⟨C, fun l ↦ hC ⟨l, rfl⟩⟩
    obtain ⟨C, hC⟩ := hbdd_op
    have hbdd_ψ : BddAbove (Set.range fun l : ℕ ↦ ‖ψ l‖) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨l, rfl⟩
      dsimp only
      rw [← norm_adjoint_analyticToeplitz]
      exact hC l
    refine ⟨hbdd_ψ, fun z hz ↦ ?_⟩
    have hcoeff0 : ∀ k : ℕ,
        Tendsto (fun l : ℕ ↦ Complex.diskTaylorCoeff (Complex.evalHInftyDisc (ψ l)) k)
          atTop (𝓝 0) := fun k ↦ by
      have hsq_lim : Tendsto (fun l : ℕ ↦ ‖((analyticToeplitz (ψ l))†) (hardyBasis k)‖ ^ 2)
          atTop (𝓝 0) := by
        simpa using (hstrong (hardyBasis k)).pow 2
      have hle : ∀ l : ℕ,
          ‖Complex.diskTaylorCoeff (Complex.evalHInftyDisc (ψ l)) k‖ ^ 2 ≤
            ‖((analyticToeplitz (ψ l))†) (hardyBasis k)‖ ^ 2 := fun l ↦ by
        rw [norm_sq_adjoint_analyticToeplitz_hardyBasis]
        exact Finset.single_le_sum
          (f := fun j ↦ ‖Complex.diskTaylorCoeff (Complex.evalHInftyDisc (ψ l)) j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hnorm_sq : Tendsto (fun l : ℕ ↦
          ‖Complex.diskTaylorCoeff (Complex.evalHInftyDisc (ψ l)) k‖ ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_lim
          (fun _ ↦ sq_nonneg _) hle
      have hsqrt := hnorm_sq.sqrt
      simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt
    let M : ℝ := max C 0
    have hM : ∀ l : ℕ, ‖ψ l‖ ≤ M := fun l ↦
      ((norm_adjoint_analyticToeplitz (ψ l)).symm.trans_le (hC l)).trans (le_max_left _ _)
    have hsum_bd : Summable (fun k : ℕ ↦ M * ‖z‖ ^ k) :=
      (summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)).mul_left M
    have htsum_lim :
        Tendsto (fun l : ℕ ↦
          ∑' k : ℕ, Complex.diskTaylorCoeff (Complex.evalHInftyDisc (ψ l)) k * z ^ k)
          atTop (𝓝 (∑' _ : ℕ, (0 : ℂ))) :=
      tendsto_tsum_of_dominated_convergence hsum_bd
        (fun k ↦ by simpa using (hcoeff0 k).mul_const (z ^ k))
        (Eventually.of_forall fun l k ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right
            ((norm_diskTaylorCoeff_evalHInftyDisc_le (ψ l) k).trans (hM l))
            (pow_nonneg (norm_nonneg z) k))
    rw [tsum_zero] at htsum_lim
    exact htsum_lim.congr fun l ↦ (evalHInftyDisc_eq_tsum_diskTaylorCoeff (ψ l) hz).symm
  · rintro ⟨⟨M₀, hM₀⟩, hpt⟩
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM : ∀ l : ℕ, ‖ψ l‖ ≤ M := fun l ↦
      (hM₀ ⟨l, rfl⟩).trans (le_max_left _ _)
    have hcoeff0 : ∀ k : ℕ,
        Tendsto (fun l : ℕ ↦ Complex.diskTaylorCoeff (Complex.evalHInftyDisc (ψ l)) k)
          atTop (𝓝 0) :=
      tendsto_diskTaylorCoeff_of_bddAbove_of_tendsto hM hpt
    have hbasis : ∀ k : ℕ,
        Tendsto (fun l : ℕ ↦ ((analyticToeplitz (ψ l))†) (hardyBasis k)) atTop (𝓝 0) :=
      fun k ↦ by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hsq : Tendsto (fun l : ℕ ↦ ‖((analyticToeplitz (ψ l))†) (hardyBasis k)‖ ^ 2)
            atTop (𝓝 0) := by
          have hsum : Tendsto (fun l : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
              ‖Complex.diskTaylorCoeff (Complex.evalHInftyDisc (ψ l)) j‖ ^ 2)
              atTop (𝓝 (∑ _ ∈ Finset.range (k + 1), (0 : ℝ))) :=
            tendsto_finset_sum' (Finset.range (k + 1)) fun j _ ↦ by
              simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp (hcoeff0 j)).pow 2)
          simp only [Finset.sum_const_zero] at hsum
          exact hsum.congr fun l ↦ (norm_sq_adjoint_analyticToeplitz_hardyBasis (ψ l) k).symm
        have hsqrt := hsq.sqrt
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    have hspan : ∀ v ∈ Submodule.span ℂ (Set.range hardyBasis),
        Tendsto (fun l : ℕ ↦ ((analyticToeplitz (ψ l))†) v) atTop (𝓝 0) := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨k, rfl⟩
        exact hbasis k
      · simp
      · intro x y _ _ hx hy
        simpa only [map_add, add_zero] using hx.add hy
      · intro c x _ hx
        simpa only [map_smul, smul_zero] using hx.const_smul c
    have hdense : Dense (Submodule.span ℂ (Set.range hardyBasis) : Set HardySpace) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span
    intro h
    rw [tendsto_zero_iff_norm_tendsto_zero.symm, Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (2 * (M + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨v, hv_ball, hv_mem⟩ := Metric.dense_iff.mp hdense h δ hδ
    have hv_norm : ‖h - v‖ < δ := by rwa [← dist_eq_norm, dist_comm, ← mem_ball]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan v hv_mem) (ε / 2) (half_pos hε)
    refine ⟨N, fun l hl ↦ ?_⟩
    have hv_bd : ‖((analyticToeplitz (ψ l))†) v‖ < ε / 2 := by
      simpa only [dist_zero_right] using hN l hl
    have hop_bd : ‖(analyticToeplitz (ψ l))†‖ ≤ M := by
      rw [norm_adjoint_analyticToeplitz]
      exact hM l
    have hhv_bd : ‖((analyticToeplitz (ψ l))†) (h - v)‖ < ε / 2 := by
      calc ‖((analyticToeplitz (ψ l))†) (h - v)‖
          ≤ ‖(analyticToeplitz (ψ l))†‖ * ‖h - v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖h - v‖ := mul_le_mul_of_nonneg_right hop_bd (norm_nonneg _)
        _ < (M + 1) * δ := by
            by_cases hM0 : M = 0
            · rw [hM0, zero_mul, zero_add, one_mul]; exact hδ
            · have hMpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
              exact (mul_lt_mul_of_pos_left hv_norm hMpos).trans
                (mul_lt_mul_of_pos_right (by linarith) hδ)
        _ = ε / 2 := by dsimp only [δ]; field_simp [show M + 1 ≠ 0 by positivity]
    rw [dist_zero_right]
    calc ‖((analyticToeplitz (ψ l))†) h‖
        = ‖((analyticToeplitz (ψ l))†) (h - v) + ((analyticToeplitz (ψ l))†) v‖ := by
          rw [← map_add, sub_add_cancel]
      _ ≤ ‖((analyticToeplitz (ψ l))†) (h - v)‖ + ‖((analyticToeplitz (ψ l))†) v‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hhv_bd hv_bd
      _ = ε := add_halves ε

/-! ### 2. Outer truncation $a_\varepsilon$ and limit formula -/

/-- An outer function $a_\varepsilon \in H^\infty$ with $a_\varepsilon(0) > 0$ and
$|a_\varepsilon| = \max\{|a|, \varepsilon\}$ a.e. on $\mathbb{T}$. -/
def IsOuterTruncation (a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (ε : ℝ)
    (aε : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  Complex.IsOuterElement aε ∧ 0 < (Complex.evalHInftyDisc aε 0).re ∧
    (Complex.evalHInftyDisc aε 0).im = 0 ∧
    ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue aε t‖ = max ‖Complex.radialBoundaryValue a t‖ ε

/-- Unfolding lemma for `IsOuterTruncation`. -/
theorem isOuterTruncation_def (a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (ε : ℝ)
    (aε : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsOuterTruncation a ε aε =
      (Complex.IsOuterElement aε ∧ 0 < (Complex.evalHInftyDisc aε 0).re ∧
        (Complex.evalHInftyDisc aε 0).im = 0 ∧
        ∀ᵐ t : UnitAddCircle ∂volume,
          ‖Complex.radialBoundaryValue aε t‖ = max ‖Complex.radialBoundaryValue a t‖ ε) := by rfl

/-- Definitional characterization of `IsOuterTruncation`. -/
@[simp] theorem isOuterTruncation_iff (a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (ε : ℝ)
    (aε : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsOuterTruncation a ε aε ↔
      Complex.IsOuterElement aε ∧ 0 < (Complex.evalHInftyDisc aε 0).re ∧
        (Complex.evalHInftyDisc aε 0).im = 0 ∧
        ∀ᵐ t : UnitAddCircle ∂volume,
          ‖Complex.radialBoundaryValue aε t‖ = max ‖Complex.radialBoundaryValue a t‖ ε := by rfl

/-- Any outer truncation $a_\varepsilon$ for $\varepsilon > 0$ is invertible in $H^\infty$. -/
theorem isUnit_of_isOuterTruncation {a aε : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    {ε : ℝ} (hε : 0 < ε) (haε : IsOuterTruncation a ε aε) : IsUnit aε :=
  Complex.isUnit_of_isOuterElement_of_ae_le_norm haε.1 hε
    (haε.2.2.2.mono fun _ ht ↦ ht.symm ▸ le_max_right _ _)

/-- Existence of an outer truncation $a_\varepsilon \in H^\infty$ for every $a \in H^\infty$ and
$\varepsilon > 0$. -/
theorem exists_isOuterTruncation (a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ aε : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      IsUnit aε ∧ IsOuterTruncation a ε aε ∧ ‖aε‖ ≤ max ‖a‖ ε := by
  obtain ⟨u, _, hu_out, hu_norm, hu_bd⟩ :=
    Complex.exists_isUnit_isOuterElement_ae_norm_eq_max a hε
  let u0 : ℂ := Complex.evalHInftyDisc u 0
  have hu0_pos : 0 < ‖u0‖ :=
    norm_pos_iff.mpr (hu_out.evalHInftyDisc_ne_zero (mem_ball_self zero_lt_one))
  let c : ℂ := starRingEnd ℂ u0 / (‖u0‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]
    rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hu0_pos.le, div_self hu0_pos.ne']
  let aε : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := c • u
  have haε_out : Complex.IsOuterElement aε := hu_out.smul_circle hc_norm
  have haε_0 : Complex.evalHInftyDisc aε 0 = (‖u0‖ : ℂ) := by
    dsimp only [aε]
    rw [Complex.evalHInftyDisc_smul]
    change (starRingEnd ℂ u0 / (‖u0‖ : ℂ)) * u0 = (‖u0‖ : ℂ)
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hu0_pos.ne')]
  have haε_bd : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue aε t‖ = max ‖Complex.radialBoundaryValue a t‖ ε := by
    filter_upwards [hu_out.2.1, hu_bd] with t ⟨Lu, hLu⟩ htu
    rw [(hLu.smul c).radialBoundaryValue_eq, norm_mul, hc_norm, one_mul,
      ← hLu.radialBoundaryValue_eq, htu]
  have haε_trunc : IsOuterTruncation a ε aε :=
    ⟨haε_out, by rw [haε_0, Complex.ofReal_re]; exact hu0_pos,
      by rw [haε_0, Complex.ofReal_im], haε_bd⟩
  have haε_unit : IsUnit aε := isUnit_of_isOuterTruncation hε haε_trunc
  have haε_norm : ‖aε‖ ≤ max ‖a‖ ε := by
    dsimp only [aε]
    rw [norm_smul, hc_norm, one_mul]
    exact hu_norm
  exact ⟨aε, haε_unit, haε_trunc, haε_norm⟩

/-- Uniqueness of the outer truncation $a_\varepsilon$ for $\varepsilon > 0$. -/
theorem eq_of_isOuterTruncation {a a₁ a₂ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    {ε : ℝ} (_hε : 0 < ε) (ha₁ : IsOuterTruncation a ε a₁) (ha₂ : IsOuterTruncation a ε a₂) :
    a₁ = a₂ := by
  have hnorm_ae : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue a₁ t‖ = ‖Complex.radialBoundaryValue a₂ t‖ := by
    filter_upwards [ha₁.2.2.2, ha₂.2.2.2] with t h1 h2
    rw [h1, h2]
  obtain ⟨q₁, hq₁_norm, hq₁_eq⟩ :=
    ha₂.1.div_of_ae_norm_le zero_le_one (hnorm_ae.mono fun _ h ↦ by rw [h, one_mul])
  obtain ⟨q₂, hq₂_norm, hq₂_eq⟩ :=
    ha₁.1.div_of_ae_norm_le zero_le_one (hnorm_ae.mono fun _ h ↦ by rw [← h, one_mul])
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hprod0 : Complex.evalHInftyDisc q₁ 0 * Complex.evalHInftyDisc q₂ 0 = 1 := by
    have hmul : (q₁ * q₂) * a₂ = a₂ := by rw [mul_comm q₁ q₂, mul_assoc, hq₁_eq, hq₂_eq]
    have hval := congrArg (fun x ↦ Complex.evalHInftyDisc x 0) hmul
    rw [Complex.evalHInftyDisc_mul_of_mem _ _ z0.2,
      Complex.evalHInftyDisc_mul_of_mem _ _ z0.2] at hval
    exact mul_right_cancel₀ (ha₂.1.evalHInftyDisc_ne_zero z0.2) (hval.trans (one_mul _).symm)
  have hq₁_0_ge : 1 ≤ ‖Complex.evalHInftyDisc q₁ 0‖ := by
    have h0 := congrArg Norm.norm hprod0
    rw [norm_mul, norm_one] at h0
    have h2 : ‖Complex.evalHInftyDisc q₂ 0‖ ≤ 1 :=
      (Complex.norm_evalHInftyDisc_le q₂ 0).trans hq₂_norm
    nlinarith [norm_nonneg (Complex.evalHInftyDisc q₁ 0)]
  have hq₁_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    (Complex.differentiableOn_evalHInftyDisc q₁) z0.2
    fun w _ ↦ ((Complex.norm_evalHInftyDisc_le q₁ w).trans hq₁_norm).trans hq₁_0_ge
  have h0_eq := congrArg (fun x ↦ Complex.evalHInftyDisc x 0) hq₁_eq
  rw [Complex.evalHInftyDisc_mul_of_mem _ _ z0.2] at h0_eq
  have ha₂_real : Complex.evalHInftyDisc a₂ 0 = ((Complex.evalHInftyDisc a₂ 0).re : ℂ) :=
    Complex.ext rfl (by simp [ha₂.2.2.1])
  have ha₁_real : Complex.evalHInftyDisc a₁ 0 = ((Complex.evalHInftyDisc a₁ 0).re : ℂ) :=
    Complex.ext rfl (by simp [ha₁.2.2.1])
  have hq₁_0_val : Complex.evalHInftyDisc q₁ 0 = 1 := by
    have hdiv : Complex.evalHInftyDisc q₁ 0 =
        (((Complex.evalHInftyDisc a₁ 0).re / (Complex.evalHInftyDisc a₂ 0).re : ℝ) : ℂ) := by
      rw [ha₁_real, ha₂_real] at h0_eq
      push_cast
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr ha₂.2.1.ne') (by simpa using h0_eq)
    have hn1 : ‖Complex.evalHInftyDisc q₁ 0‖ = 1 :=
      le_antisymm ((Complex.norm_evalHInftyDisc_le q₁ 0).trans hq₁_norm) hq₁_0_ge
    rw [hdiv, Complex.norm_of_nonneg (div_nonneg ha₁.2.1.le ha₂.2.1.le)] at hn1
    rw [hdiv, hn1, Complex.ofReal_one]
  have hq₁_one : q₁ = 1 := Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
    have hz := (hq₁_const z.2).trans hq₁_0_val
    rwa [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem q₁.1 z.2] at hz
  rw [hq₁_one, one_mul] at hq₁_eq
  exact hq₁_eq.symm

private lemma evalHInftyDisc_mul_inverse_of_isUnit
    {u : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u)
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.evalHInftyDisc (b * Ring.inverse u) z =
      Complex.evalHInftyDisc b z / Complex.evalHInftyDisc u z := by
  have hinv : Complex.evalHInftyDisc u z * Complex.evalHInftyDisc (Ring.inverse u) z = 1 := by
    rw [← Complex.evalHInftyDisc_mul_of_mem _ _ hz, Ring.mul_inverse_cancel u hu,
      Complex.evalHInftyDisc_one_of_mem hz]
  rw [Complex.evalHInftyDisc_mul_of_mem _ _ hz, eq_inv_of_mul_eq_one_right hinv, div_eq_mul_inv]

private lemma diskTaylorCoeff_congr_ball {g h : ℂ → ℂ}
    (hgh : ∀ z ∈ ball (0 : ℂ) 1, g z = h z) (n : ℕ) :
    Complex.diskTaylorCoeff g n = Complex.diskTaylorCoeff h n := by
  simp only [Complex.diskTaylorCoeff_def]
  congr 1
  exact Filter.EventuallyEq.iteratedDeriv_eq n
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hgh)

private lemma norm_hInfty_mul_inverse_le_one
    {a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    {ε : ℝ} (hε : 0 < ε) {aε : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (haε : IsOuterTruncation a ε aε) :
    ‖a * Ring.inverse aε‖ ≤ 1 := by
  have hu : IsUnit aε := isUnit_of_isOuterTruncation hε haε
  refine Complex.norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one ?_
  let ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := a * Ring.inverse aε
  have hmul : ψ * aε = a := by rw [mul_assoc, Ring.inverse_mul_cancel aε hu, mul_one]
  filter_upwards [Complex.fatouRadialLimitProperty ψ, Complex.fatouRadialLimitProperty aε,
    Complex.fatouRadialLimitProperty a, haε.2.2.2] with t ⟨Lψ, hLψ⟩ ⟨Lε, hLε⟩ ⟨La, hLa⟩ hbd
  have hprod := hLψ.mul hLε
  rw [hmul] at hprod
  have hval : Lψ * Lε = La := hprod.unique hLa
  have hnorm_ε : ‖Lε‖ = max ‖Complex.radialBoundaryValue a t‖ ε := by
    rw [← hLε.radialBoundaryValue_eq, hbd]
  have hLε_pos : 0 < ‖Lε‖ := by
    rw [hnorm_ε]
    exact hε.trans_le (le_max_right _ _)
  rw [hLψ.radialBoundaryValue_eq]
  have hmul_le : ‖Lψ‖ * ‖Lε‖ ≤ ‖Lε‖ := by
    rw [← norm_mul, hval, ← hLa.radialBoundaryValue_eq, hnorm_ε]
    exact le_max_left _ _
  exact (mul_le_iff_le_one_left hLε_pos).mp hmul_le

private lemma tendsto_evalHInftyDisc_div_outerTruncation
    {a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (ha_out : Complex.IsOuterElement a)
    (ha_re : 0 < (Complex.evalHInftyDisc a 0).re)
    (ha_im : (Complex.evalHInftyDisc a 0).im = 0)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε)) :
    ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun ε : ℝ ↦ Complex.evalHInftyDisc (a * Ring.inverse (aε ε)) z)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hnorm0_a : ‖a.1 z0‖ = (Complex.evalHInftyDisc a 0).re := by
    have h0 : a.1 z0 = Complex.evalHInftyDisc a 0 := by
      rw [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem a.1 z0.2]
    rw [h0, Complex.norm_def, Complex.normSq_apply, ha_im, mul_zero, add_zero,
      ← sq, Real.sqrt_sq ha_re.le]
  have hlog_a : Real.log (Complex.evalHInftyDisc a 0).re =
      ∫ t : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue a t‖ ∂volume := by
    rw [← hnorm0_a]
    exact (Complex.isOuterElement_iff.mp ha_out).2.2.2.2
  have hlog_aε : ∀ ε : ℝ, 0 < ε →
      Real.log (Complex.evalHInftyDisc (aε ε) 0).re =
        ∫ t : UnitAddCircle, Real.log (max ‖Complex.radialBoundaryValue a t‖ ε) ∂volume := by
    intro ε hε
    have htr := haε ε hε
    have hnorm0 : ‖(aε ε).1 z0‖ = (Complex.evalHInftyDisc (aε ε) 0).re := by
      have h0 : (aε ε).1 z0 = Complex.evalHInftyDisc (aε ε) 0 := by
        rw [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem (aε ε).1 z0.2]
      rw [h0, Complex.norm_def, Complex.normSq_apply, htr.2.2.1, mul_zero, add_zero,
        ← sq, Real.sqrt_sq htr.2.1.le]
    rw [← hnorm0, (Complex.isOuterElement_iff.mp htr.1).2.2.2.2]
    exact integral_congr_ae (htr.2.2.2.mono fun t ht ↦ congrArg Real.log ht)
  let F : ℝ → UnitAddCircle → ℝ := fun ε t ↦
    Real.log (max ‖Complex.radialBoundaryValue a t‖ ε)
  let bound : UnitAddCircle → ℝ := fun t ↦
    |Real.log ‖Complex.radialBoundaryValue a t‖| + |Real.log (max ‖a‖ 1)|
  have ha_log_int := (Complex.isOuterElement_iff.mp ha_out).2.2.2.1
  have ha_nz := (Complex.isOuterElement_iff.mp ha_out).2.2.1
  have hF_int : Tendsto (fun ε : ℝ ↦ ∫ t : UnitAddCircle, F ε t ∂volume) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue a t‖ ∂volume)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun ε ↦ (Real.measurable_log.comp_aemeasurable
        ((Complex.integrable_radialBoundaryValue_hInfty a
          ).aestronglyMeasurable.norm.aemeasurable.max aemeasurable_const)).aestronglyMeasurable)
      ?_ (ha_log_int.norm.add (integrable_const _)) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      filter_upwards [ha_nz] with t ht
      have hx : 0 < ‖Complex.radialBoundaryValue a t‖ := norm_pos_iff.mpr ht
      have hmax_pos : 0 < max ‖Complex.radialBoundaryValue a t‖ ε := hx.trans_le (le_max_left _ _)
      have hlo : Real.log ‖Complex.radialBoundaryValue a t‖ ≤ F ε t :=
        Real.log_le_log hx (le_max_left _ _)
      have hhi : F ε t ≤ Real.log (max ‖a‖ 1) :=
        Real.log_le_log hmax_pos (max_le ((Complex.norm_radialBoundaryValue_le_norm a t).trans
          (le_max_left _ _)) (hε1.le.trans (le_max_right _ _)))
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log ‖Complex.radialBoundaryValue a t‖),
          abs_nonneg (Real.log (max ‖a‖ 1))],
        by linarith [le_abs_self (Real.log (max ‖a‖ 1)),
          abs_nonneg (Real.log ‖Complex.radialBoundaryValue a t‖)]⟩
    · exact ha_nz.mono fun t ht ↦ by
        have hx : 0 < ‖Complex.radialBoundaryValue a t‖ := norm_pos_iff.mpr ht
        have hmax : Tendsto (fun ε : ℝ ↦ max ‖Complex.radialBoundaryValue a t‖ ε)
            (𝓝[>] (0 : ℝ)) (𝓝 ‖Complex.radialBoundaryValue a t‖) := by
          simpa only [id_eq, max_eq_left (norm_nonneg _)] using
            (tendsto_const_nhds (x := ‖Complex.radialBoundaryValue a t‖)).max
              (continuous_id.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ)))
        exact (Real.continuousAt_log hx.ne').tendsto.comp hmax
  have hlog_lim : Tendsto (fun ε : ℝ ↦ Real.log (Complex.evalHInftyDisc (aε ε) 0).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (Complex.evalHInftyDisc a 0).re)) := by
    rw [hlog_a]
    refine hF_int.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hlog_aε ε hε).symm
  have hre_lim : Tendsto (fun ε : ℝ ↦ (Complex.evalHInftyDisc (aε ε) 0).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.evalHInftyDisc a 0).re) := by
    rw [← Real.exp_log ha_re]
    refine (Real.continuous_exp.continuousAt.tendsto.comp hlog_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Real.exp_log (haε ε hε).2.1
  have haε0_lim : Tendsto (fun ε : ℝ ↦ Complex.evalHInftyDisc (aε ε) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.evalHInftyDisc a 0)) := by
    have hof : Tendsto (fun ε : ℝ ↦ ((Complex.evalHInftyDisc (aε ε) 0).re : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Complex.evalHInftyDisc a 0).re : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hre_lim
    have ha_c : ((Complex.evalHInftyDisc a 0).re : ℂ) = Complex.evalHInftyDisc a 0 :=
      Complex.ext rfl (by simp [ha_im])
    rw [ha_c] at hof
    refine hof.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Complex.ext rfl (by simp [(haε ε hε).2.2.1])
  have ha_ne0 : Complex.evalHInftyDisc a 0 ≠ 0 :=
    ha_out.evalHInftyDisc_ne_zero (mem_ball_self zero_lt_one)
  have hψ0_lim : Tendsto (fun ε : ℝ ↦ Complex.evalHInftyDisc (a * Ring.inverse (aε ε)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← div_self ha_ne0]
    refine ((tendsto_const_nhds (x := Complex.evalHInftyDisc a 0)).div haε0_lim ha_ne0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (evalHInftyDisc_mul_inverse_of_isUnit (isUnit_of_isOuterTruncation hε (haε ε hε))
      a (mem_ball_self zero_lt_one)).symm
  let v : ℝ → HardySpace := fun ε ↦
    analyticToeplitz (a * Ring.inverse (aε ε) - 1) (hardyBasis 0)
  have hv_sq_le : ∀ ε : ℝ, 0 < ε →
      ‖v ε‖ ^ 2 ≤ 2 - 2 * (Complex.evalHInftyDisc (a * Ring.inverse (aε ε)) 0).re := by
    intro ε hε
    let ψ := a * Ring.inverse (aε ε)
    have hv_eq : v ε = analyticToeplitz ψ (hardyBasis 0) - hardyBasis 0 := by
      dsimp only [v, ψ]
      rw [analyticToeplitz_sub, analyticToeplitz_one, sub_apply, one_apply_eq_self]
    rw [hv_eq, norm_sub_sq (𝕜 := ℂ)]
    have hψ_le : ‖analyticToeplitz ψ (hardyBasis 0)‖ ^ 2 ≤ 1 := by
      have h1 : ‖analyticToeplitz ψ (hardyBasis 0)‖ ≤ 1 := by
        calc ‖analyticToeplitz ψ (hardyBasis 0)‖
            ≤ ‖analyticToeplitz ψ‖ * ‖hardyBasis 0‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖ψ‖ := by rw [norm_analyticToeplitz, hardyBasis.orthonormal.norm_eq_one 0, mul_one]
          _ ≤ 1 := norm_hInfty_mul_inverse_le_one hε (haε ε hε)
      nlinarith [norm_nonneg (analyticToeplitz ψ (hardyBasis 0))]
    have he0_sq : ‖hardyBasis 0‖ ^ 2 = 1 := by
      rw [hardyBasis.orthonormal.norm_eq_one 0, one_pow]
    have hre_inner :
        RCLike.re ⟪analyticToeplitz ψ (hardyBasis 0), hardyBasis 0⟫_ℂ =
          (Complex.evalHInftyDisc ψ 0).re := by
      rw [inner_re_symm, ← HilbertBasis.repr_apply_apply,
        ← diskTaylorCoeff_evalHInftyDisc_eq_hardyBasis_repr, Complex.diskTaylorCoeff_zero]
      rfl
    linarith
  have hv_sq_lim : Tendsto (fun ε : ℝ ↦ ‖v ε‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrhs : Tendsto (fun ε : ℝ ↦
        2 - 2 * (Complex.evalHInftyDisc (a * Ring.inverse (aε ε)) 0).re)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hψ0_lim
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hre)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ hv_sq_le ε hε)
  have hv_norm_lim : Tendsto (fun ε : ℝ ↦ ‖v ε‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hv_sq_lim.sqrt
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub_lim :
      Tendsto (fun ε : ℝ ↦ ‖Complex.evalHInftyDisc (a * Ring.inverse (aε ε)) z - 1‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiv_lim : Tendsto (fun ε : ℝ ↦ ‖v ε‖ / √(1 - ‖z‖ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_div] using hv_norm_lim.div_const √(1 - ‖z‖ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv_lim
      (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_)
    have hdiff : Complex.evalHInftyDisc (a * Ring.inverse (aε ε)) z - 1 =
        (v ε).diskFunction z := by
      rw [← Complex.evalHInftyDisc_one_of_mem hz, ← Complex.evalHInftyDisc_sub,
        ← mul_one (Complex.evalHInftyDisc _ z), ← pow_zero z,
        ← HardySpace.diskFunction_hardyBasis 0 z,
        ← diskFunction_analyticToeplitz _ (hardyBasis 0) hz']
    rw [hdiff]
    exact (v ε).norm_diskFunction_le hz'
  rw [← tendsto_sub_nhds_zero_iff]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsub_lim

private lemma exists_subseq_weak_tendsto_of_bdd
    (g : ℕ → HardySpace) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ n : ℕ, ‖g n‖ ≤ C) :
    ∃ (g_lim : HardySpace) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ h : HardySpace, Tendsto (fun n : ℕ ↦ ⟪h, g (σ n)⟫_ℂ) atTop (𝓝 ⟪h, g_lim⟫_ℂ) := by
  let K : Set ℂ := closedBall (0 : ℂ) C
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) C)
  let x : ℕ → (ℕ → K) := fun n k ↦
    ⟨hardyBasis.repr (g n) k, mem_closedBall_zero_iff.mpr (by
      rw [hardyBasis_repr]
      exact (HardySpace.norm_fourierCoeff_le (g n) k).trans (hg n))⟩
  obtain ⟨a, σ, hσ, hsub⟩ := CompactSpace.tendsto_subseq x
  let c : ℕ → ℂ := fun k ↦ (a k).1
  have hc_lim : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ hardyBasis.repr (g (σ n)) k) atTop (𝓝 (c k)) :=
    fun k ↦ by
      simpa only [Function.comp_def, x, c] using
        (continuous_subtype_val.comp
          (continuous_apply (A := fun _ : ℕ ↦ K) k)).continuousAt.tendsto.comp hsub
  have hc_sq_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 ≤ C ^ 2 := fun N ↦ by
    have hsum_lim :
        Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range N, ‖hardyBasis.repr (g (σ n)) k‖ ^ 2)
          atTop (𝓝 (∑ k ∈ Finset.range N, ‖c k‖ ^ 2)) :=
      tendsto_finset_sum' (Finset.range N) fun k _ ↦ ((hc_lim k).norm.pow 2)
    refine le_of_tendsto hsum_lim (Eventually.of_forall fun n ↦ ?_)
    calc ∑ k ∈ Finset.range N, ‖hardyBasis.repr (g (σ n)) k‖ ^ 2
        ≤ ∑' k : ℕ, ‖hardyBasis.repr (g (σ n)) k‖ ^ 2 :=
          (summable_norm_sq_hardyBasis_repr (g (σ n))).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ = ‖g (σ n)‖ ^ 2 := (norm_sq_eq_tsum_hardyBasis_repr (g (σ n))).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg (σ n)) 2
  have hc_sum : Summable fun k : ℕ ↦ ‖c k‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hc_sq_le
  let g_lim : HardySpace := hardySpaceOfSummable hc_sum
  have hg_lim_norm : ‖g_lim‖ ≤ C := by
    have hsq : ‖g_lim‖ ^ 2 ≤ C ^ 2 := by
      rw [norm_sq_hardySpaceOfSummable hc_sum]
      exact hc_sum.tsum_le_of_sum_range_le hc_sq_le
    nlinarith [norm_nonneg g_lim, hC]
  refine ⟨g_lim, σ, hσ, fun h ↦ ?_⟩
  have hbasis : ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ ⟪hardyBasis k, g (σ n)⟫_ℂ) atTop (𝓝 ⟪hardyBasis k, g_lim⟫_ℂ) :=
    fun k ↦ by
      simp_rw [← HilbertBasis.repr_apply_apply]
      rw [hardyBasis_repr_hardySpaceOfSummable hc_sum k]
      exact hc_lim k
  have hspan : ∀ v ∈ Submodule.span ℂ (Set.range hardyBasis),
      Tendsto (fun n : ℕ ↦ ⟪v, g (σ n)⟫_ℂ) atTop (𝓝 ⟪v, g_lim⟫_ℂ) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      exact hbasis k
    · simp only [inner_zero_left, tendsto_const_nhds]
    · intro u w _ _ hu hw
      simp only [inner_add_left]
      exact hu.add hw
    · intro α u _ hu
      simp only [inner_smul_left]
      exact tendsto_const_nhds.mul hu
  have hdense : Dense (Submodule.span ℂ (Set.range hardyBasis) : Set HardySpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (3 * (C + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨v, hv_ball, hv_mem⟩ := Metric.dense_iff.mp hdense h δ hδ
  have hv_norm : ‖h - v‖ < δ := by rwa [← dist_eq_norm, dist_comm, ← mem_ball]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan v hv_mem) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hv_inner : ‖⟪v, g (σ n)⟫_ℂ - ⟪v, g_lim⟫_ℂ‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN n hn
  have hdiff_bd : ∀ y : HardySpace, ‖y‖ ≤ C → ‖⟪h - v, y⟫_ℂ‖ < ε / 3 := fun y hy ↦ by
    calc ‖⟪h - v, y⟫_ℂ‖ ≤ ‖h - v‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ ‖h - v‖ * C := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ < δ * (C + 1) := by
          by_cases hC0 : C = 0
          · rw [hC0, mul_zero, zero_add, mul_one]; exact hδ
          · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
            exact (mul_lt_mul_of_pos_right hv_norm hCpos).trans
              (mul_lt_mul_of_pos_left (by linarith) hδ)
      _ = ε / 3 := by dsimp only [δ]; field_simp [show C + 1 ≠ 0 by positivity]
  rw [dist_eq_norm]
  calc ‖⟪h, g (σ n)⟫_ℂ - ⟪h, g_lim⟫_ℂ‖
      = ‖⟪h - v, g (σ n)⟫_ℂ + (⟪v, g (σ n)⟫_ℂ - ⟪v, g_lim⟫_ℂ) - ⟪h - v, g_lim⟫_ℂ‖ := by
        congr 1; simp only [inner_sub_left]; ring
    _ ≤ ‖⟪h - v, g (σ n)⟫_ℂ + (⟪v, g (σ n)⟫_ℂ - ⟪v, g_lim⟫_ℂ)‖ + ‖⟪h - v, g_lim⟫_ℂ‖ :=
        norm_sub_le _ _
    _ ≤ (‖⟪h - v, g (σ n)⟫_ℂ‖ + ‖⟪v, g (σ n)⟫_ℂ - ⟪v, g_lim⟫_ℂ‖) + ‖⟪h - v, g_lim⟫_ℂ‖ := by
        gcongr; exact norm_add_le _ _
    _ < (ε / 3 + ε / 3) + ε / 3 :=
        add_lt_add (add_lt_add (hdiff_bd _ (hg (σ n))) hv_inner) (hdiff_bd _ hg_lim_norm)
    _ = ε := by ring

/-- **Strong $H^2$-norm convergence of coanalytic Toeplitz truncations** (`arXiv:2605.30114v3`,
Theorem `\label{T:Tapprox}` (i)): for any Pythagorean pair `(a, b)`, outer truncations `aε ε`,
and `F : DeBrangesRovnyakSpace b` with `T_{\overline{b}} f = T_{\overline{a}} g`,
`T_{\overline{\phi}_\varepsilon} f → g` in `HardySpace` as `ε → 0^+`. -/
theorem tendsto_adjoint_analyticToeplitz_outerTruncation
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε))
    (F : DeBrangesRovnyakSpace b) {g : HardySpace}
    (hg : ((analyticToeplitz b)†) (DeBrangesRovnyakSpace.toHardy b F) =
      ((analyticToeplitz a)†) g) :
    Tendsto (fun ε : ℝ ↦
      ((analyticToeplitz (b * Ring.inverse (aε ε)))†) (DeBrangesRovnyakSpace.toHardy b F))
      (𝓝[>] (0 : ℝ)) (𝓝 g) := by
  obtain ⟨_, _, ha_out, ha_re, ha_im, _⟩ := Complex.isPythagoreanPair_iff.mp hab
  let f : HardySpace := DeBrangesRovnyakSpace.toHardy b F
  let φ : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := fun ε ↦ b * Ring.inverse (aε ε)
  rw [Filter.tendsto_iff_seq_tendsto]
  intro x hx
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hx).2
  let y : ℕ → ℝ := fun j ↦ x (j + J)
  have hy_pos : ∀ j : ℕ, 0 < y j := fun j ↦ hJ (j + J) (Nat.le_add_left J j)
  have hy_lim : Tendsto y atTop (𝓝[>] (0 : ℝ)) := hx.comp (tendsto_add_atTop_nat J)
  let ψ : ℕ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1) :=
    fun j ↦ a * Ring.inverse (aε (y j)) - 1
  have hψ_bdd : BddAbove (Set.range fun j : ℕ ↦ ‖ψ j‖) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only [ψ]
    calc ‖a * Ring.inverse (aε (y j)) - 1‖
        ≤ ‖a * Ring.inverse (aε (y j))‖ + ‖(1 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_hInfty_mul_inverse_le_one (hy_pos j) (haε _ (hy_pos j)))
          (by rw [norm_one])
      _ = 2 := by norm_num
  have hψ_pt : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun j : ℕ ↦ Complex.evalHInftyDisc (ψ j) z) atTop (𝓝 0) := fun z hz ↦ by
    have h1 := (tendsto_evalHInftyDisc_div_outerTruncation ha_out ha_re ha_im
      aε haε z hz).comp hy_lim
    simpa only [ψ, Function.comp_def, Complex.evalHInftyDisc_sub,
      Complex.evalHInftyDisc_one_of_mem hz, sub_self] using h1.sub_const 1
  have hg_lim : Tendsto (fun j : ℕ ↦ ‖((analyticToeplitz (ψ j))†) g‖) atTop (𝓝 0) :=
    (lemma_tapprox_wots_iff ψ).mpr ⟨hψ_bdd, hψ_pt⟩ g
  have hψ_eq : ∀ j : ℕ, ((analyticToeplitz (ψ j))†) g = ((analyticToeplitz (φ (y j)))†) f - g :=
    fun j ↦ by
      dsimp only [ψ, φ]
      rw [analyticToeplitz_sub, analyticToeplitz_one, map_sub, sub_apply]
      have hadj1 : (1 : HardySpace →L[ℂ] HardySpace)† = 1 := by
        rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
      have hmul1 :
          ((analyticToeplitz (a * Ring.inverse (aε (y j))))†) g =
            ((analyticToeplitz (b * Ring.inverse (aε (y j))))†) f := by
        rw [analyticToeplitz_mul, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.comp_apply, ← hg, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_comp, ← analyticToeplitz_mul]
      rw [hmul1, hadj1, one_apply_eq_self]
  have hnorm_sub : Tendsto (fun j : ℕ ↦ ‖((analyticToeplitz (φ (y j)))†) f - g‖) atTop (𝓝 0) :=
    hg_lim.congr fun j ↦ by rw [hψ_eq j]
  have hvec_lim : Tendsto (fun j : ℕ ↦ ((analyticToeplitz (φ (y j)))†) f) atTop (𝓝 g) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_sub)
  exact (tendsto_add_atTop_iff_nat J).mp hvec_lim

/-- **Limit norm formula for elements of $\mathcal{H}(b)$** (`arXiv:2605.30114v3`, Theorem
`\label{T:Tapprox}` (i)): for any Pythagorean pair `(a, b)`, outer truncations `aε ε` with
`|aε ε| = max |a| ε` a.e. and `aε ε 0 > 0`, and `F : DeBrangesRovnyakSpace b`, setting
`f := DeBrangesRovnyakSpace.toHardy b F` and `φ_ε := b / aε ε`,
`‖F‖ ^ 2 = ∑' m, |f̂(m)|^2 + lim_{ε → 0^+} ∑' m, |∑' n, conj (φ_ε)̂(n) f̂(m+n)|^2`. -/
theorem limit_formula_mem_hB
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε))
    (F : DeBrangesRovnyakSpace b) :
    Tendsto (fun ε : ℝ ↦
      (∑' m : ℕ, ‖hardyBasis.repr (DeBrangesRovnyakSpace.toHardy b F) m‖ ^ 2) +
        ∑' m : ℕ, ‖∑' n : ℕ,
          starRingEnd ℂ (Complex.diskTaylorCoeff (fun z ↦
            Complex.evalHInftyDisc b z / Complex.evalHInftyDisc (aε ε) z) n) *
          hardyBasis.repr (DeBrangesRovnyakSpace.toHardy b F) (m + n)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖F‖ ^ 2)) := by
  let f : HardySpace := DeBrangesRovnyakSpace.toHardy b F
  obtain ⟨g, hg⟩ := (sarason_tb_ta_iff hab f).mp ⟨F, rfl⟩
  obtain ⟨_, F', ⟨hF'_eq, hF'_norm⟩, _⟩ := sarason_tb_ta_unique_norm_sq hab hg
  have hFF' : F = F' := DeBrangesRovnyakSpace.injective_toHardy b hF'_eq.symm
  have hnorm_F : ‖F‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := hFF' ▸ hF'_norm
  let φ : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := fun ε ↦ b * Ring.inverse (aε ε)
  have hop_lim :
      Tendsto (fun ε : ℝ ↦ ‖((analyticToeplitz (φ ε))†) f‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (‖g‖ ^ 2)) :=
    (tendsto_adjoint_analyticToeplitz_outerTruncation hab aε haε F hg).norm.pow 2
  have hsum_congr :
      (fun ε : ℝ ↦ (∑' m : ℕ, ‖hardyBasis.repr f m‖ ^ 2) +
        ∑' m : ℕ, ‖∑' n : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff (fun z ↦
          Complex.evalHInftyDisc b z / Complex.evalHInftyDisc (aε ε) z) n) *
          hardyBasis.repr f (m + n)‖ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ‖f‖ ^ 2 + ‖((analyticToeplitz (φ ε))†) f‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hu : IsUnit (aε ε) := isUnit_of_isOuterTruncation hε (haε ε hε)
    rw [← norm_sq_eq_tsum_hardyBasis_repr f]
    congr 1
    rw [norm_sq_adjoint_analyticToeplitz_eq (φ ε) f]
    refine tsum_congr fun m ↦ congrArg (· ^ 2) (congrArg Norm.norm (tsum_congr fun n ↦ ?_))
    rw [diskTaylorCoeff_congr_ball
      (fun z hz ↦ (evalHInftyDisc_mul_inverse_of_isUnit hu b hz).symm) n]
  rw [hnorm_F]
  exact ((tendsto_const_nhds (x := ‖f‖ ^ 2)).add hop_lim).congr' hsum_congr.symm

/-- **Divergence of the limit formula outside $\mathcal{H}(b)$** (`arXiv:2605.30114v3`, Theorem
`\label{T:Tapprox}` (ii)): for any Pythagorean pair `(a, b)`, outer truncations `aε ε`, and
`f : HardySpace` with `f ∉ (DeBrangesRovnyakSpace.toHardy b).range`,
`∑' m, |∑' n, conj (φ_ε)̂(n) f̂(m+n)|^2 → ∞` as `ε → 0^+`. -/
theorem limit_formula_not_mem_hB
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε))
    {f : HardySpace} (hf : f ∉ (DeBrangesRovnyakSpace.toHardy b).range) :
    Tendsto (fun ε : ℝ ↦
      ∑' m : ℕ, ‖∑' n : ℕ,
        starRingEnd ℂ (Complex.diskTaylorCoeff (fun z ↦
          Complex.evalHInftyDisc b z / Complex.evalHInftyDisc (aε ε) z) n) *
        hardyBasis.repr f (m + n)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨_, _, ha_out, ha_re, ha_im, _⟩ := Complex.isPythagoreanPair_iff.mp hab
  by_contra hnot
  rw [Filter.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨M, hfreq⟩ := hnot
  have hex_seq : ∀ j : ℕ, ∃ ε : ℝ,
      ε ∈ Ioo (0 : ℝ) (1 / ((j : ℝ) + 1)) ∧
      (∑' m : ℕ, ‖∑' n : ℕ,
        starRingEnd ℂ (Complex.diskTaylorCoeff (fun z ↦
          Complex.evalHInftyDisc b z / Complex.evalHInftyDisc (aε ε) z) n) *
        hardyBasis.repr f (m + n)‖ ^ 2) < M := fun j ↦ by
    have hmem : Ioo (0 : ℝ) (1 / ((j : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    exact (hfreq.and_eventually hmem).exists.imp fun ε ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  choose ε hε_mem hε_lt using hex_seq
  have hε_pos : ∀ j : ℕ, 0 < ε j := fun j ↦ (hε_mem j).1
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun j ↦ (hε_pos j).le) (fun j ↦ (hε_mem j).2.le)
  let φ : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := fun r ↦ b * Ring.inverse (aε r)
  let g : ℕ → HardySpace := fun j ↦ ((analyticToeplitz (φ (ε j)))†) f
  have hg_sq_lt : ∀ j : ℕ, ‖g j‖ ^ 2 < M := fun j ↦ by
    have hu : IsUnit (aε (ε j)) := isUnit_of_isOuterTruncation (hε_pos j) (haε (ε j) (hε_pos j))
    have hnorm_eq : ‖g j‖ ^ 2 =
        ∑' m : ℕ, ‖∑' n : ℕ,
          starRingEnd ℂ (Complex.diskTaylorCoeff (fun z ↦
            Complex.evalHInftyDisc b z / Complex.evalHInftyDisc (aε (ε j)) z) n) *
          hardyBasis.repr f (m + n)‖ ^ 2 := by
      dsimp only [g]
      rw [norm_sq_adjoint_analyticToeplitz_eq (φ (ε j)) f]
      refine tsum_congr fun m ↦ congrArg (· ^ 2) (congrArg Norm.norm (tsum_congr fun n ↦ ?_))
      rw [diskTaylorCoeff_congr_ball
        (fun z hz ↦ (evalHInftyDisc_mul_inverse_of_isUnit hu b hz).symm) n]
    rw [hnorm_eq]
    exact hε_lt j
  have hM_pos : 0 < M := (sq_nonneg ‖g 0‖).trans_lt (hg_sq_lt 0)
  let C : ℝ := √M
  have hg_bd : ∀ j : ℕ, ‖g j‖ ≤ C := fun j ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (g j))]
    exact Real.sqrt_le_sqrt (hg_sq_lt j).le
  obtain ⟨g_lim, σ, hσ, hweak⟩ := exists_subseq_weak_tendsto_of_bdd g (Real.sqrt_nonneg M) hg_bd
  let ψ : ℕ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1) :=
    fun j ↦ a * Ring.inverse (aε (ε (σ j))) - 1
  have hεσ_lim : Tendsto (fun j : ℕ ↦ ε (σ j)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hε_lim.comp hσ.tendsto_atTop) (Eventually.of_forall fun j ↦ hε_pos (σ j))
  have hψ_bdd : BddAbove (Set.range fun j : ℕ ↦ ‖ψ j‖) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only [ψ]
    calc ‖a * Ring.inverse (aε (ε (σ j))) - 1‖
        ≤ ‖a * Ring.inverse (aε (ε (σ j)))‖ +
            ‖(1 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add
          (norm_hInfty_mul_inverse_le_one (hε_pos (σ j)) (haε _ (hε_pos (σ j))))
          (by rw [norm_one])
      _ = 2 := by norm_num
  have hψ_pt : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun j : ℕ ↦ Complex.evalHInftyDisc (ψ j) z) atTop (𝓝 0) := fun z hz ↦ by
    have h1 := (tendsto_evalHInftyDisc_div_outerTruncation ha_out ha_re ha_im
      aε haε z hz).comp hεσ_lim
    simpa only [ψ, Function.comp_def, Complex.evalHInftyDisc_sub,
      Complex.evalHInftyDisc_one_of_mem hz, sub_self] using h1.sub_const 1
  have hnorm_lim : Tendsto (fun j : ℕ ↦
      ‖((analyticToeplitz (ψ j))†) (((analyticToeplitz b)†) f)‖) atTop (𝓝 0) :=
    (lemma_tapprox_wots_iff ψ).mpr ⟨hψ_bdd, hψ_pt⟩ (((analyticToeplitz b)†) f)
  have hψ_op : ∀ j : ℕ,
      ((analyticToeplitz (ψ j))†) (((analyticToeplitz b)†) f) =
        ((analyticToeplitz a)†) (g (σ j)) - ((analyticToeplitz b)†) f := fun j ↦ by
    dsimp only [ψ, g, φ]
    rw [analyticToeplitz_sub, analyticToeplitz_one, map_sub, sub_apply]
    have hadj1 : (1 : HardySpace →L[ℂ] HardySpace)† = 1 := by
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
    have hadj_comp :
        ((analyticToeplitz (a * Ring.inverse (aε (ε (σ j)))))†) (((analyticToeplitz b)†) f) =
          ((analyticToeplitz a)†)
            (((analyticToeplitz (b * Ring.inverse (aε (ε (σ j)))))†) f) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
        ← analyticToeplitz_mul, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_comp, ← analyticToeplitz_mul]
      congr 2
      rw [← mul_assoc, mul_right_comm]
    rw [hadj_comp, hadj1, one_apply_eq_self]
  have hta_norm_lim : Tendsto (fun j : ℕ ↦ ((analyticToeplitz a)†) (g (σ j)))
      atTop (𝓝 (((analyticToeplitz b)†) f)) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
      (hnorm_lim.congr fun j ↦ by rw [hψ_op j]))
  have htb_ta : ((analyticToeplitz b)†) f = ((analyticToeplitz a)†) g_lim := by
    refine ext_inner_left ℂ fun h ↦ ?_
    have hlim1 : Tendsto (fun j : ℕ ↦ ⟪h, ((analyticToeplitz a)†) (g (σ j))⟫_ℂ)
        atTop (𝓝 ⟪h, ((analyticToeplitz b)†) f⟫_ℂ) :=
      ((innerSL ℂ h).continuous.tendsto _).comp hta_norm_lim
    have hlim2 : Tendsto (fun j : ℕ ↦ ⟪h, ((analyticToeplitz a)†) (g (σ j))⟫_ℂ)
        atTop (𝓝 ⟪h, ((analyticToeplitz a)†) g_lim⟫_ℂ) := by
      have heq : ∀ y : HardySpace,
          ⟪h, ((analyticToeplitz a)†) y⟫_ℂ = ⟪analyticToeplitz a h, y⟫_ℂ := fun y ↦
        ContinuousLinearMap.adjoint_inner_right (analyticToeplitz a) h y
      simp_rw [heq]
      exact hweak (analyticToeplitz a h)
    exact tendsto_nhds_unique hlim1 hlim2
  exact hf ((sarason_tb_ta_iff hab f).mpr ⟨g_lim, htb_ta⟩)

/-- Operator-norm divergence outside $\mathcal{H}(b)$ (`arXiv:2605.30114v3`, Theorem
`\label{T:Tapprox}` (ii)): for `f ∉ (DeBrangesRovnyakSpace.toHardy b).range`,
`‖T_{\overline{\phi}_\varepsilon} f‖_{H^2} → ∞` as `ε → 0^+`. -/
theorem tendsto_norm_adjoint_analyticToeplitz_outerTruncation_not_mem_hB
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε))
    {f : HardySpace} (hf : f ∉ (DeBrangesRovnyakSpace.toHardy b).range) :
    Tendsto (fun ε : ℝ ↦ ‖((analyticToeplitz (b * Ring.inverse (aε ε)))†) f‖)
      (𝓝[>] (0 : ℝ)) atTop := by
  have hsum_top := limit_formula_not_mem_hB hab aε haε hf
  have hsq_congr :
      (fun ε : ℝ ↦ ∑' m : ℕ, ‖∑' n : ℕ,
        starRingEnd ℂ (Complex.diskTaylorCoeff (fun z ↦
          Complex.evalHInftyDisc b z / Complex.evalHInftyDisc (aε ε) z) n) *
        hardyBasis.repr f (m + n)‖ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ‖((analyticToeplitz (b * Ring.inverse (aε ε)))†) f‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hu : IsUnit (aε ε) := isUnit_of_isOuterTruncation hε (haε ε hε)
    rw [norm_sq_adjoint_analyticToeplitz_eq (b * Ring.inverse (aε ε)) f]
    refine tsum_congr fun m ↦ congrArg (· ^ 2) (congrArg Norm.norm (tsum_congr fun n ↦ ?_))
    rw [diskTaylorCoeff_congr_ball
      (fun z hz ↦ (evalHInftyDisc_mul_inverse_of_isUnit hu b hz).symm) n]
  have hsq : Tendsto
      (fun ε : ℝ ↦ ‖((analyticToeplitz (b * Ring.inverse (aε ε)))†) f‖ ^ 2)
      (𝓝[>] (0 : ℝ)) atTop := hsum_top.congr' hsq_congr
  rw [Filter.tendsto_atTop] at hsq ⊢
  intro M
  filter_upwards [hsq ((max M 0) ^ 2)] with ε hε
  have hle : max M 0 ≤ ‖((analyticToeplitz (b * Ring.inverse (aε ε)))†) f‖ := by
    nlinarith [norm_nonneg (((analyticToeplitz (b * Ring.inverse (aε ε)))†) f), le_max_right M 0]
  exact (le_max_left M 0).trans hle

end Papers.arxiv_2605_30114

end
