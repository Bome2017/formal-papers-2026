module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Ranjan Bhuia, "Nearly invariant
   subspaces and weighted dual truncated Toeplitz operators", arXiv:2608.03334,
   https://arxiv.org/abs/2608.03334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03334.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.Complex.HardySpace.Sarason
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Hitt's Theorem and Extremal Function for Nearly $S^*$-Invariant Subspaces

Formalizes Theorem 2.1, equation (2.2), and Remark 2.2 of Sudip Ranjan Bhuia, *Nearly invariant
subspaces and weighted dual truncated Toeplitz operators* (`arXiv:2608.03334`).

## Main declarations

* `Papers.arxiv_2608_03334.hitt_literal_counterexample`: counterexample $\mathcal{M} = \theta H^2$
  with $\theta(z) = (1/2 - z)/(1 - z/2)$ showing that the shift-invariant case $\mathcal{M} = h H^2$
  must be included in Hitt's structure theorem.
* `Papers.arxiv_2608_03334.hitt_extremal_unique`,
  `Papers.arxiv_2608_03334.hitt_extremal_sup_eq`, `Papers.arxiv_2608_03334.hitt_theorem`,
  `Papers.arxiv_2608_03334.remark_one_mem_modelSpace_of_eval_zero`: repaired Hitt's theorem
  (dichotomy $\mathcal{M} = h H^2$ or $\mathcal{M} = h K_u$ with $u(0) = 0$), uniqueness and
  extremal-problem characterization of $h$, and $1 \in K_u$ when $u(0) = 0$.

## Source correspondence

- `main.tex` (`arXiv:2608.03334v1`):
  - Theorem 2.1 (`\label{thm:hitt}`, lines 235–248), equation (2.2) (`\label{eqn:extremal}`,
    lines 251–253), and Remark 2.2 (lines 255–265):
    `hitt_literal_counterexample`, `hitt_extremal_unique`, `hitt_extremal_sup_eq`,
    `hitt_theorem`, `remark_one_mem_modelSpace_of_eval_zero`.

## Formalization Notes

- Theorem 2.1 (`\label{thm:hitt}`, `main.tex:235-248`) literally states that every nonzero proper
  closed nearly $S^*$-invariant subspace $\mathcal{M} \subsetneq H^2$ has the form
  $\mathcal{M} = h \mathcal{K}_u$ for an inner function $u$ with $u(0) = 0$. This omits the
  shift-invariant case $\mathcal{M} = \theta H^2$ when $\theta$ is inner with $\theta(0) \neq 0$
  (counterexample: $\theta(z) = (1/2 - z)/(1 - z/2)$, proved in `hitt_literal_counterexample`).
  `hitt_theorem` establishes the sharp repaired dichotomy $\mathcal{M} = h H^2$ or
  $\mathcal{M} = h \mathcal{K}_u$ with $u(0) = 0$.
-/

namespace Papers.arxiv_2608_03334

open MeasureTheory Complex Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

/-! ### Private Hardy-space, radial-limit, and norm helpers -/

private noncomputable abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)
private noncomputable def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma mul_circle_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : Circle) :
    (r : ℂ) * (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]

private lemma one_sub_mul_conj_ne_zero (w z : Metric.ball (0 : ℂ) 1) :
    1 - (w : ℂ) * starRingEnd ℂ (z : ℂ) ≠ 0 := fun hz0 ↦ by
  have hn := congrArg norm (sub_eq_zero.mp hz0)
  rw [norm_one, norm_mul, Complex.norm_conj] at hn
  nlinarith [mem_ball_zero_iff.mp w.2, mem_ball_zero_iff.mp z.2,
    norm_nonneg (w : ℂ), norm_nonneg (z : ℂ)]

private lemma reproducingKernel_zero_eq_hardyBasis_zero :
    TauCeti.HardySpace.reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ =
      TauCeti.hardyBasis 0 := by
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, map_zero, HilbertBasis.repr_self,
    lp.coeFn_single, Pi.single_apply]; rcases n with _ | k <;> simp

private lemma diskFunction_apply_zero_eq_inner (f : TauCeti.HardySpace) :
    f.diskFunction 0 = ⟪TauCeti.hardyBasis 0, f⟫_ℂ := by
  rw [← reproducingKernel_zero_eq_hardyBasis_zero, TauCeti.HardySpace.inner_reproducingKernel]

private lemma diskFunction_apply_zero_eq_repr (f : TauCeti.HardySpace) :
    f.diskFunction 0 = TauCeti.hardyBasis.repr f 0 := by
  rw [diskFunction_apply_zero_eq_inner, HilbertBasis.repr_apply_apply]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) :
    ((TauCeti.toeplitz a (TauCeti.hardyBasis 0) : TauCeti.HardySpace) : L2T) =ᵐ[haarT]
      (a : UnitAddCircle → ℂ) := by
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a
      ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T),
    coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, TauCeti.coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
    smul_eq_mul, mul_one]

private lemma radial_tendsto_subseq (x : TauCeti.HardySpace) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t : UnitAddCircle ∂haarT,
      Tendsto (fun k ↦ x.diskFunction ((radialSeq (φ (ψ k)) : ℂ) * toC t)) atTop
        (𝓝 ((x : L2T) t)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (f := fun k t ↦
    x.diskFunction ((radialSeq (φ k) : ℂ) * toC t)) (g := fun t ↦ (x : L2T) t) two_ne_zero
    (x.tendsto_eLpNorm_diskFunction_sub.comp
      ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
        (Eventually.of_forall radialSeq_lt_one)).comp hφ))).exists_seq_tendsto_ae

private lemma ae_eq_mul_of_diskFunction_eq_mul {f g h : TauCeti.HardySpace}
    (hfg : ∀ w ∈ Metric.ball (0 : ℂ) 1, f.diskFunction w = g.diskFunction w * h.diskFunction w) :
    (f : L2T) =ᵐ[haarT] fun t ↦ (g : L2T) t * (h : L2T) t := by
  obtain ⟨ns₁, h1, hae1⟩ := radial_tendsto_subseq f tendsto_id
  obtain ⟨ns₂, h2, hae2⟩ := radial_tendsto_subseq g h1.tendsto_atTop
  obtain ⟨ns₃, h3, hae3⟩ := radial_tendsto_subseq h (h1.comp h2).tendsto_atTop
  filter_upwards [hae1, hae2, hae3] with t hf hg hh
  exact tendsto_nhds_unique (hf.comp (h2.comp h3).tendsto_atTop)
    (((hg.comp h3.tendsto_atTop).mul hh).congr fun k ↦
      (hfg _ (mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) _)).symm)

private lemma ae_norm_sq_toeplitz (U : LinfT) (hU : U ∈ TauCeti.hardyMultiplierAlgebra)
    (h : TauCeti.HardySpace) :
    (fun t : UnitAddCircle ↦ ‖((TauCeti.toeplitz U h : TauCeti.HardySpace) : L2T) t‖ ^ 2)
      =ᵐ[haarT] fun t ↦ ‖U t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 := by
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hU]
  filter_upwards [Lp.multiplicationOperator_ae U (h : L2T)] with t ht
  rw [ht, smul_eq_mul, norm_mul, mul_pow]

private lemma integrable_norm_sq_mul_norm_sq (U : LinfT)
    (hU : U ∈ TauCeti.hardyMultiplierAlgebra) (h : TauCeti.HardySpace) :
    Integrable (fun t : UnitAddCircle ↦ ‖U t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2) haarT :=
  (Lp.memLp ((TauCeti.toeplitz U h : TauCeti.HardySpace) : L2T)).norm.integrable_sq.congr
    (ae_norm_sq_toeplitz U hU h)

private lemma norm_sq_eq_integral_of_shift_eq_toeplitz {M : Submodule ℂ TauCeti.HardySpace}
    (U : LinfT) (hU : U ∈ TauCeti.hardyMultiplierAlgebra) (e : M) {h : TauCeti.HardySpace}
    (hUs : TauCeti.hardyShift (e : TauCeti.HardySpace) = TauCeti.toeplitz U h) :
    ‖e‖ ^ 2 = ∫ t : UnitAddCircle, ‖U t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 ∂haarT := by
  have hn : ‖e‖ ^ 2 = ‖TauCeti.toeplitz U h‖ ^ 2 := by
    rw [← hUs, TauCeti.norm_hardyShift_apply]; rfl
  rw [hn, ← Submodule.norm_coe (TauCeti.toeplitz U h), ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (ae_norm_sq_toeplitz U hU h)

private lemma inner_proj_reproducingKernel {M : Submodule ℂ TauCeti.HardySpace}
    [CompleteSpace M] (w : Metric.ball (0 : ℂ) 1) (f : M) :
    ⟪M.orthogonalProjectionOnto (TauCeti.HardySpace.reproducingKernel w), f⟫_ℂ =
      (f : TauCeti.HardySpace).diskFunction w := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact TauCeti.HardySpace.inner_reproducingKernel w (f : TauCeti.HardySpace)

private lemma norm_inv_smul_self {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {x : H} (hx : x ≠ 0) : ‖(‖x‖⁻¹ : ℂ) • x‖ = 1 := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, _root_.norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
    inv_mul_cancel₀ hp.ne']

/-! ### Counterexample to literal Hitt's theorem -/

private noncomputable def counterexampleMap (z : ℂ) : ℂ := (1 / 2 - z) / (1 - z / 2)

private lemma counterexample_denom_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 - z / 2 ≠ 0 := fun h0 ↦ by
  have h1 := congrArg norm (sub_eq_zero.mp h0)
  rw [norm_one, norm_div, Complex.norm_ofNat] at h1; linarith

private lemma counterexample_normSq_diff (z : ℂ) :
    Complex.normSq (1 - z / 2) - Complex.normSq (1 / 2 - z) =
      (3 / 4 : ℝ) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]; ring

private lemma counterexample_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖counterexampleMap z‖ ≤ 1 := by
  have hzsq : Complex.normSq z ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hle : Complex.normSq (1 / 2 - z) ≤ Complex.normSq (1 - z / 2) := by
    linarith [counterexample_normSq_diff z]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hle; rw [counterexampleMap, norm_div]
  exact (div_le_one (norm_pos_iff.mpr (counterexample_denom_ne_zero hz))).mpr
    (by nlinarith [norm_nonneg (1 / 2 - z), norm_nonneg (1 - z / 2)])

private lemma counterexample_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : ‖counterexampleMap z‖ = 1 := by
  have hden := counterexample_denom_ne_zero hz.le
  have hzsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have heq : Complex.normSq (1 / 2 - z) = Complex.normSq (1 - z / 2) := by
    linarith [counterexample_normSq_diff z]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at heq
  rw [counterexampleMap, norm_div,
    show ‖1 / 2 - z‖ = ‖1 - z / 2‖ by nlinarith [norm_nonneg (1 / 2 - z), norm_nonneg (1 - z / 2)],
    div_self (norm_ne_zero_iff.mpr hden)]

private lemma counterexample_continuousAt {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContinuousAt counterexampleMap z :=
  (continuousAt_const.sub continuousAt_id).div
    (continuousAt_const.sub (continuousAt_id.div_const 2)) (counterexample_denom_ne_zero hz)

private lemma memLp_counterexample :
    MemLp (fun t : UnitAddCircle ↦ counterexampleMap (toC t)) ∞ haarT := by
  have hcont : Continuous fun t : UnitAddCircle ↦ counterexampleMap (toC t) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (counterexample_continuousAt
      (by rw [Circle.norm_coe])).comp (continuous_subtype_val.comp
        AddCircle.continuous_toCircle).continuousAt
  exact memLp_top_of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦
    (counterexample_norm_eq_one (Circle.norm_coe _)).le)

private noncomputable def counterexampleSymbol : LinfT := memLp_counterexample.toLp _

private lemma counterexampleSymbol_spec :
    TauCeti.IsInnerMultiplier counterexampleSymbol ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.toeplitz counterexampleSymbol (TauCeti.hardyBasis 0)).diskFunction w =
          counterexampleMap w := by
  have hcoe : (counterexampleSymbol : UnitAddCircle → ℂ) =ᵐ[haarT]
      fun t : UnitAddCircle ↦ counterexampleMap (toC t) := memLp_counterexample.coeFn_toLp
  have hlim : ∀ᵐ t ∂haarT, Tendsto (fun n ↦ counterexampleMap ((radialSeq n : ℂ) * toC t))
      atTop (𝓝 (counterexampleSymbol t)) := by
    filter_upwards [hcoe] with t ht; rw [ht]
    exact (counterexample_continuousAt (by rw [Circle.norm_coe])).tendsto.comp
      (by simpa using
        Tendsto.mul_const (toC t) ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radialSeq))
  have hdiff : DifferentiableOn ℂ counterexampleMap (Metric.ball 0 1) :=
    (differentiableOn_const _ |>.sub differentiableOn_id).div
      (differentiableOn_const _ |>.sub (differentiableOn_id.div_const 2))
      fun _ hz ↦ counterexample_denom_ne_zero (mem_ball_zero_iff.mp hz).le
  obtain ⟨halg, hdisk⟩ := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    hdiff (fun _ hw ↦ counterexample_norm_le_one (mem_ball_zero_iff.mp hw).le)
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq hlim
  refine ⟨TauCeti.isInnerMultiplier_iff.mpr ⟨halg, ?_⟩, hdisk⟩
  filter_upwards [hcoe] with t ht; rw [ht]; exact counterexample_norm_eq_one (Circle.norm_coe _)

/-! ### Extremal function uniqueness, extremal problem, and $1 \in \mathcal{K}_u$ -/

private lemma extremal_diskFunction_zero_ne_zero {M : Submodule ℂ TauCeti.HardySpace}
    {h : TauCeti.HardySpace} (hh : IsExtremalFunction M h) : h.diskFunction 0 ≠ 0 := fun hz ↦ by
  have := congrArg Complex.re hz; simp only [Complex.zero_re] at this
  linarith [(isExtremalFunction_iff.mp hh).2.2.1]

private lemma extremal_inner_eq {M : Submodule ℂ TauCeti.HardySpace} {h : TauCeti.HardySpace}
    (hh : IsExtremalFunction M h) {g : TauCeti.HardySpace} (hgM : g ∈ M) :
    g.diskFunction 0 = ⟪h, g⟫_ℂ * h.diskFunction 0 ∧
      ⟪(⟨h, (isExtremalFunction_iff.mp hh).1⟩ : M), ⟨g, hgM⟩⟫_ℂ =
        g.diskFunction 0 / h.diskFunction 0 := by
  have hh' := isExtremalFunction_iff.mp hh; have h0_ne := extremal_diskFunction_zero_ne_zero hh
  let c : ℂ := g.diskFunction 0 / h.diskFunction 0
  have hf0 : (g - c • h).diskFunction 0 = 0 := by
    rw [TauCeti.HardySpace.diskFunction_sub _ _ (by norm_num),
      TauCeti.HardySpace.diskFunction_smul, div_mul_cancel₀ _ h0_ne, sub_self]
  have horth := hh'.2.2.2.2 _ (M.sub_mem hgM (M.smul_mem c hh'.1)) hf0
  rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hh'.2.1] at horth
  have hconj : ⟪h, g⟫_ℂ = c := by
    rw [← inner_conj_symm, show ⟪g, h⟫_ℂ = starRingEnd ℂ c by simpa [sub_eq_zero] using horth,
      starRingEnd_self_apply]
  exact ⟨by rw [hconj]; exact (div_mul_cancel₀ _ h0_ne).symm, hconj⟩

/-- Uniqueness of the extremal function $h \in \mathcal{M}$ for any submodule
$\mathcal{M} \subseteq H^2(\mathbb{T})$. -/
theorem hitt_extremal_unique {M : Submodule ℂ TauCeti.HardySpace}
    {h₁ h₂ : TauCeti.HardySpace}
    (hh₁ : IsExtremalFunction M h₁) (hh₂ : IsExtremalFunction M h₂) : h₁ = h₂ := by
  have h1' := isExtremalFunction_iff.mp hh₁; have h2' := isExtremalFunction_iff.mp hh₂
  have hc1 := (extremal_inner_eq hh₁ h2'.1).2; have hc2 := (extremal_inner_eq hh₂ h1'.1).2
  change ⟪h₁, h₂⟫_ℂ = h₂.diskFunction 0 / h₁.diskFunction 0 at hc1
  change ⟪h₂, h₁⟫_ℂ = h₁.diskFunction 0 / h₂.diskFunction 0 at hc2
  have hle (a b : TauCeti.HardySpace) (ha : IsExtremalFunction M a)
      (hb : IsExtremalFunction M b) (hab : ⟪a, b⟫_ℂ = b.diskFunction 0 / a.diskFunction 0) :
      (b.diskFunction 0).re ≤ (a.diskFunction 0).re := by
    have ha' := isExtremalFunction_iff.mp ha; have hb' := isExtremalFunction_iff.mp hb
    have hnorm : ‖b.diskFunction 0 / a.diskFunction 0‖ ≤ 1 := by
      rw [← hab]; exact (norm_inner_le_norm a b).trans (by rw [ha'.2.1, hb'.2.1, mul_one])
    rw [show a.diskFunction 0 = ((a.diskFunction 0).re : ℂ) from Complex.ext rfl ha'.2.2.2.1,
      show b.diskFunction 0 = ((b.diskFunction 0).re : ℂ) from Complex.ext rfl hb'.2.2.2.1,
      ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm
    exact (div_le_one ha'.2.2.1).mp hnorm.2
  have h0eq : h₂.diskFunction 0 = h₁.diskFunction 0 := Complex.ext
    (le_antisymm (hle h₁ h₂ hh₁ hh₂ hc1) (hle h₂ h₁ hh₂ hh₁ hc2))
    (by rw [h2'.2.2.2.1, h1'.2.2.2.1])
  rw [h0eq, div_self (extremal_diskFunction_zero_ne_zero hh₁)] at hc1
  have hsq : ‖h₁ - h₂‖ ^ 2 = 0 := by
    have hnorm := norm_sub_sq (𝕜 := ℂ) h₁ h₂
    rw [h1'.2.1, h2'.2.1, hc1, RCLike.re_to_complex, Complex.one_re] at hnorm; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Counterexample $\mathcal{M} = \theta H^2$ with $\theta(z) = (1/2 - z)/(1 - z/2)$ showing that
the shift-invariant branch $\mathcal{M} = h H^2$ is genuinely needed in Hitt's structure
theorem. -/
theorem hitt_literal_counterexample :
    ∃ (θ : LinfT) (M : Submodule ℂ TauCeti.HardySpace),
      TauCeti.IsInnerMultiplier θ ∧
      (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction 0 = 1 / 2 ∧
      M = (TauCeti.toeplitz θ).range ∧
      M ≠ ⊥ ∧ M ≠ ⊤ ∧
      IsClosed (M : Set TauCeti.HardySpace) ∧
      IsNearlyBackwardShiftInvariant M ∧
      IsExtremalFunction M (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)) ∧
      ¬ ∃ (u : LinfT) (h : TauCeti.HardySpace),
          TauCeti.IsInnerMultiplier u ∧
          (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction 0 = 0 ∧
          IsExtremalFunction M h ∧
          IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M := by
  let θ := counterexampleSymbol
  let M : Submodule ℂ TauCeti.HardySpace := (TauCeti.toeplitz θ).range
  obtain ⟨hθ, hdisk⟩ := counterexampleSymbol_spec
  let Vθ : TauCeti.HardySpace →ₗᵢ[ℂ] TauCeti.HardySpace :=
    ⟨(TauCeti.toeplitz θ).toLinearMap, TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ⟩
  have h0_eval : (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction 0 = 1 / 2 := by
    simpa [counterexampleMap] using hdisk 0 (Metric.mem_ball_self zero_lt_one)
  have hhalf_eval : (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction (1 / 2) = 0 := by
    simpa [counterexampleMap] using hdisk (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
  have hM_ne : M ≠ ⊥ := fun hbot ↦ by
    have hm : TauCeti.toeplitz θ (TauCeti.hardyBasis 0) ∈ M := ⟨TauCeti.hardyBasis 0, rfl⟩
    rw [hbot, Submodule.mem_bot] at hm; have hn := congrArg norm hm
    rw [TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ,
      TauCeti.hardyBasis.orthonormal.norm_eq_one, norm_zero] at hn; exact one_ne_zero hn
  have hM_proper : M ≠ ⊤ := fun htop ↦ by
    obtain ⟨g, hg⟩ := (LinearMap.mem_range).mp (htop ▸ Submodule.mem_top : TauCeti.hardyBasis 0 ∈ M)
    have hev := congrArg (fun x : TauCeti.HardySpace ↦ x.diskFunction (1 / 2)) hg
    change (TauCeti.toeplitz θ g).diskFunction (1 / 2) =
      (TauCeti.hardyBasis 0).diskFunction (1 / 2) at hev
    rw [TauCeti.diskFunction_toeplitz_apply hθ.mem_hardyMultiplierAlgebra g (by norm_num),
      hhalf_eval, zero_mul, TauCeti.HardySpace.diskFunction_hardyBasis] at hev; norm_num at hev
  have hM_closed : IsClosed (M : Set TauCeti.HardySpace) :=
    TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hθ
  have hM_inv : IsNearlyBackwardShiftInvariant M := by
    rw [isNearlyBackwardShiftInvariant_iff]; refine ⟨hM_closed, ?_⟩
    rintro _ ⟨g, rfl⟩ hg0; change (TauCeti.toeplitz θ g).diskFunction 0 = 0 at hg0
    rw [TauCeti.diskFunction_toeplitz_apply hθ.mem_hardyMultiplierAlgebra g (by norm_num),
      h0_eval, mul_eq_zero] at hg0
    rcases hg0 with h12 | hg0
    · norm_num at h12
    · have hg_repr : TauCeti.hardyBasis.repr g 0 = 0 := by rwa [← diskFunction_apply_zero_eq_repr]
      have hg_shift :
          TauCeti.hardyShift (ContinuousLinearMap.adjoint TauCeti.hardyShift g) = g := by
        rw [HardyModelSpace.hardyShift_adjoint_hardyShift, hg_repr, zero_smul, sub_zero]
      have hcomm := congrArg (· (ContinuousLinearMap.adjoint TauCeti.hardyShift g))
        ((TauCeti.commute_toeplitz_fourierLp_one_iff θ).mpr hθ.mem_hardyMultiplierAlgebra).eq
      have hshift_comm : TauCeti.toeplitz θ g = TauCeti.hardyShift
          (TauCeti.toeplitz θ (ContinuousLinearMap.adjoint TauCeti.hardyShift g)) := by
        conv_lhs => rw [← hg_shift]
        simpa [TauCeti.hardyShift_def, ContinuousLinearMap.mul_def] using hcomm
      change ContinuousLinearMap.adjoint TauCeti.hardyShift (TauCeti.toeplitz θ g) ∈ M
      rw [hshift_comm, HardyModelSpace.adjoint_hardyShift_hardyShift]
      exact ⟨ContinuousLinearMap.adjoint TauCeti.hardyShift g, rfl⟩
  have hExt : IsExtremalFunction M (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)) := by
    rw [isExtremalFunction_iff]
    refine ⟨⟨TauCeti.hardyBasis 0, rfl⟩,
      by rw [TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ,
        TauCeti.hardyBasis.orthonormal.norm_eq_one],
      by rw [h0_eval]; norm_num, by rw [h0_eval]; norm_num, ?_⟩
    rintro _ ⟨g, rfl⟩ hg0; change (TauCeti.toeplitz θ g).diskFunction 0 = 0 at hg0
    rw [TauCeti.diskFunction_toeplitz_apply hθ.mem_hardyMultiplierAlgebra g (by norm_num),
      h0_eval, mul_eq_zero] at hg0
    rcases hg0 with h12 | hg0
    · norm_num at h12
    · change ⟪Vθ g, Vθ (TauCeti.hardyBasis 0)⟫_ℂ = 0
      rw [Vθ.inner_map_map, ← inner_conj_symm, ← diskFunction_apply_zero_eq_inner, hg0, map_zero]
  refine ⟨θ, M, hθ, h0_eval, rfl, hM_ne, hM_proper, hM_closed, hM_inv, hExt, ?_⟩
  rintro ⟨u, h, hu, _, hh_ext, hmul⟩; obtain rfl := hitt_extremal_unique hh_ext hExt
  have hbasis_mem (n : ℕ) : TauCeti.hardyBasis n ∈ HardyModelSpace.hardyModelSpace u := by
    obtain ⟨k, _, hfk⟩ := (isIsometricMultiplier_iff.mp hmul).2
      (TauCeti.toeplitz θ (TauCeti.hardyBasis n)) ⟨TauCeti.hardyBasis n, rfl⟩
    have hkeq : k = TauCeti.hardyBasis n := by
      apply Subtype.ext; apply Lp.ext
      have hfn :
          ((TauCeti.toeplitz θ (TauCeti.hardyBasis n) : TauCeti.HardySpace) : L2T) =ᵐ[haarT]
            fun t ↦ θ t * (TauCeti.hardyBasis n : L2T) t := by
        rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
        exact (Lp.multiplicationOperator_ae θ _).mono fun _ ht ↦ ht
      filter_upwards [hfk, hfn, coe_toeplitz_hardyBasis_zero_ae hθ.mem_hardyMultiplierAlgebra,
        hθ.ae_norm_eq_one] with t htk htn ht0 hnt
      rw [htn, ht0] at htk
      exact (mul_left_cancel₀ (fun hz ↦ by rw [hz, norm_zero] at hnt; exact zero_ne_one hnt)
        htk).symm
    rwa [← hkeq]
  have htop : HardyModelSpace.hardyModelSpace u = ⊤ := eq_top_iff.mpr <| by
    have hclo := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hbasis_mem))
      (HardyModelSpace.isClosed_hardyModelSpace u)
    rwa [TauCeti.hardyBasis.dense_span] at hclo
  have hzero := (HardyModelSpace.mem_hardyModelSpace_iff.mp
    (htop ▸ Submodule.mem_top : TauCeti.toeplitz u (TauCeti.hardyBasis 0) ∈ _))
    (TauCeti.hardyBasis 0)
  rw [inner_self_eq_norm_sq_to_K, TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hu,
    TauCeti.hardyBasis.orthonormal.norm_eq_one] at hzero; norm_num at hzero

/-- The extremal function maximizes $\Re(g(0))$ over the unit sphere of $\mathcal{M}$. -/
theorem hitt_extremal_sup_eq {M : Submodule ℂ TauCeti.HardySpace} {h : TauCeti.HardySpace}
    (hh : IsExtremalFunction M h) :
    sSup { (g.diskFunction 0).re | (g : TauCeti.HardySpace) (_ : g ∈ M ∧ ‖g‖ = 1) } =
      (h.diskFunction 0).re := by
  have hh' := isExtremalFunction_iff.mp hh
  let S : Set ℝ := { (g.diskFunction 0).re | (g : TauCeti.HardySpace) (_ : g ∈ M ∧ ‖g‖ = 1) }
  have hmem : (h.diskFunction 0).re ∈ S := ⟨h, ⟨hh'.1, hh'.2.1⟩, rfl⟩
  have hbd : ∀ r ∈ S, r ≤ (h.diskFunction 0).re := by
    rintro _ ⟨g, ⟨hgM, hgnorm⟩, rfl⟩
    have hre : (g.diskFunction 0).re = (⟪h, g⟫_ℂ).re * (h.diskFunction 0).re := by
      rw [(extremal_inner_eq hh hgM).1, Complex.mul_re, hh'.2.2.2.1, mul_zero, sub_zero]
    have hre_le : (⟪h, g⟫_ℂ).re ≤ 1 := (Complex.re_le_norm _).trans
      ((norm_inner_le_norm h g).trans (by rw [hh'.2.1, hgnorm, mul_one]))
    rw [hre]; exact mul_le_of_le_one_left hh'.2.2.1.le hre_le
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbd) (le_csSup ⟨(h.diskFunction 0).re, hbd⟩ hmem)

/-- When $u$ is inner with $u(0) = 0$, the constant function $1 = e_0$ lies in $\mathcal{K}_u$
and $k_0^u = 1$. -/
theorem remark_one_mem_modelSpace_of_eval_zero {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    (hu0 : (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction 0 = 0) :
    TauCeti.hardyBasis 0 ∈ HardyModelSpace.hardyModelSpace u ∧
      (HardyModelSpace.modelReproducingKernel u ⟨0, Metric.mem_ball_self zero_lt_one⟩ :
        TauCeti.HardySpace) = TauCeti.hardyBasis 0 := by
  have hmem : TauCeti.hardyBasis 0 ∈ HardyModelSpace.hardyModelSpace u := by
    rw [← reproducingKernel_zero_eq_hardyBasis_zero]
    exact (HardyModelSpace.reproducingKernel_mem_hardyModelSpace_iff
      hu.mem_hardyMultiplierAlgebra ⟨0, Metric.mem_ball_self zero_lt_one⟩).mpr hu0
  refine ⟨hmem, ?_⟩
  rw [HardyModelSpace.coe_modelReproducingKernel_eq, reproducingKernel_zero_eq_hardyBasis_zero]
  exact Submodule.starProjection_eq_self_iff.mpr hmem

/-! ### Abstract Hilbert-space and Hitt backward-shift helpers -/

private lemma clm_opNorm_pow_le_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (n : ℕ) : ‖T ^ n‖ ≤ 1 := by
  induction n with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  | succ _ ih =>
    rw [pow_succ]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa only [mul_one] using mul_le_mul ih hT (norm_nonneg _) zero_le_one)

private lemma bessel_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (x : H) :
    ‖⟪e₁, x⟫_ℂ‖ ^ 2 + ‖⟪e₂, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p := ⟪e₁, x⟫_ℂ • e₁ + ⟪e₂, x⟫_ℂ • e₂
  have hyp : ⟪x - p, p⟫_ℂ = 0 := by
    have h1 : ⟪e₁, x - p⟫_ℂ = 0 := by
      simp [p, inner_sub_right, inner_add_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, he₁, he₁₂]
    have h2 : ⟪e₂, x - p⟫_ℂ = 0 := by
      simp [p, inner_sub_right, inner_add_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, he₂, inner_eq_zero_symm.mpr he₁₂]
    rw [← inner_conj_symm, inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp
  have hpyth1 : ‖x‖ * ‖x‖ = ‖x - p‖ * ‖x - p‖ + ‖p‖ * ‖p‖ := by
    simpa only [sub_add_cancel] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - p) p hyp
  rw [← sq, ← sq, ← sq] at hpyth1
  have h12p : ⟪⟪e₁, x⟫_ℂ • e₁, ⟪e₂, x⟫_ℂ • e₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, he₁₂, mul_zero, mul_zero]
  have hpyth2 : ‖p‖ ^ 2 = ‖⟪e₁, x⟫_ℂ‖ ^ 2 + ‖⟪e₂, x⟫_ℂ‖ ^ 2 := by
    simp only [p, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h12p,
      norm_smul, he₁, he₂, mul_one]
  linarith [sq_nonneg ‖x - p‖]

private lemma ker_adjoint_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hTadjTTadj : ContinuousLinearMap.adjoint T ∘L T ∘L ContinuousLinearMap.adjoint T =
      ContinuousLinearMap.adjoint T) (E : Submodule ℂ H) [CompleteSpace E]
    (hE : ∀ x : H, x ∈ E ↔ ContinuousLinearMap.adjoint T x = 0) (f : H) :
    f - T (ContinuousLinearMap.adjoint T f) = E.starProjection f := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · rw [hE, map_sub,
      show ContinuousLinearMap.adjoint T (T (ContinuousLinearMap.adjoint T f)) =
        ContinuousLinearMap.adjoint T f from DFunLike.congr_fun hTadjTTadj f, sub_self]
  · intro e he
    rw [sub_sub_cancel, ← ContinuousLinearMap.adjoint_inner_right, (hE e).mp he, inner_zero_right]

private noncomputable def hittVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (h₀ : H) (w : Metric.ball (0 : ℂ) 1) : H :=
  ∑' n : ℕ, (starRingEnd ℂ (w : ℂ)) ^ n • ((ContinuousLinearMap.adjoint T) ^ n) h₀

private lemma hittVec_summable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) {h₀ : H} (hh₀ : ‖h₀‖ = 1)
    (w : Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ (starRingEnd ℂ (w : ℂ)) ^ n •
      ((ContinuousLinearMap.adjoint T) ^ n) h₀ := by
  have hTadj : ‖ContinuousLinearMap.adjoint T‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg _) (mem_ball_zero_iff.mp w.2)) fun n ↦ ?_
  rw [norm_smul, norm_pow, Complex.norm_conj]
  calc ‖(w : ℂ)‖ ^ n * ‖((ContinuousLinearMap.adjoint T) ^ n) h₀‖
      ≤ ‖(w : ℂ)‖ ^ n * (‖(ContinuousLinearMap.adjoint T) ^ n‖ * ‖h₀‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ ‖(w : ℂ)‖ ^ n * (1 * 1) := by rw [hh₀]; gcongr; exact clm_opNorm_pow_le_one hTadj n
    _ = ‖(w : ℂ)‖ ^ n := by ring

private lemma hittVec_sub_smul_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) {h₀ : H} (hh₀ : ‖h₀‖ = 1)
    (w : Metric.ball (0 : ℂ) 1) :
    hittVec T h₀ w - starRingEnd ℂ (w : ℂ) • ContinuousLinearMap.adjoint T (hittVec T h₀ w) =
      h₀ := by
  let c := starRingEnd ℂ (w : ℂ); let B := ContinuousLinearMap.adjoint T
  have hv := hittVec_summable T hT hh₀ w
  have hpow (n : ℕ) : B ((B ^ n) h₀) = (B ^ (n + 1)) h₀ := by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hmap : B (hittVec T h₀ w) = ∑' n : ℕ, c ^ n • (B ^ (n + 1)) h₀ := by
    change B (∑' n : ℕ, c ^ n • (B ^ n) h₀) = _
    rw [B.map_tsum hv]; exact tsum_congr fun n ↦ by rw [map_smul, hpow n]
  have hsmul : c • B (hittVec T h₀ w) = ∑' n : ℕ, c ^ (n + 1) • (B ^ (n + 1)) h₀ := by
    have hc := (c • ContinuousLinearMap.id ℂ H).map_tsum ((B.summable hv).congr fun n ↦ by
      change B (c ^ n • (B ^ n) h₀) = _; rw [map_smul, hpow n])
    simp only [smul_apply, ContinuousLinearMap.id_apply] at hc
    rw [hmap, hc]; exact tsum_congr fun n ↦ by rw [smul_smul, ← pow_succ']
  exact sub_eq_of_eq_add (hv.tsum_eq_zero_add.trans (by
    rw [pow_zero, one_smul, pow_zero, one_apply_eq_self, hsmul]))

private noncomputable def hittDefectFn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (h₀ e : H) (z : ℂ) : ℂ :=
  z * ∑' n : ℕ, ⟪((ContinuousLinearMap.adjoint T) ^ n) h₀, e⟫_ℂ * z ^ n

private lemma hittDefectFn_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) {h₀ : H} (hh₀ : ‖h₀‖ = 1) (e : H)
    (w : Metric.ball (0 : ℂ) 1) :
    hittDefectFn T h₀ e w = (w : ℂ) * ⟪hittVec T h₀ w, e⟫_ℂ := by
  dsimp only [hittDefectFn]; congr 1
  have hv := hittVec_summable T hT hh₀ w
  have hinner_tsum : ⟪e, hittVec T h₀ w⟫_ℂ =
      ∑' n : ℕ, (starRingEnd ℂ (w : ℂ)) ^ n * ⟪e, ((ContinuousLinearMap.adjoint T) ^ n) h₀⟫_ℂ := by
    simpa [hittVec, innerSL_apply_apply, inner_smul_right] using (innerSL ℂ e).map_tsum hv
  have hsumm : Summable fun n : ℕ ↦
      (starRingEnd ℂ (w : ℂ)) ^ n * ⟪e, ((ContinuousLinearMap.adjoint T) ^ n) h₀⟫_ℂ :=
    ((innerSL ℂ e).summable hv).congr fun n ↦ by simp
  have htsum : starRingEnd ℂ (∑' n : ℕ,
      (starRingEnd ℂ (w : ℂ)) ^ n * ⟪e, ((ContinuousLinearMap.adjoint T) ^ n) h₀⟫_ℂ) =
      ∑' n : ℕ, starRingEnd ℂ ((starRingEnd ℂ (w : ℂ)) ^ n *
        ⟪e, ((ContinuousLinearMap.adjoint T) ^ n) h₀⟫_ℂ) :=
    Complex.conjCLE.toContinuousLinearMap.map_tsum hsumm
  rw [← inner_conj_symm, hinner_tsum, htsum]
  refine tsum_congr fun n ↦ ?_; rw [map_mul, map_pow, starRingEnd_self_apply, inner_conj_symm]; ring

private lemma hittDefectFn_differentiableOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) {h₀ : H}
    (hh₀ : ‖h₀‖ = 1) (e : H) :
    DifferentiableOn ℂ (hittDefectFn T h₀ e) (Metric.ball 0 1) := by
  have hTadj : ‖ContinuousLinearMap.adjoint T‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  let coeff : ℕ → ℂ := fun n ↦ ⟪((ContinuousLinearMap.adjoint T) ^ n) h₀, e⟫_ℂ
  let s : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ coeff
  have hs_rad : 1 ≤ s.radius := s.le_radius_of_bound ‖e‖ (r := 1) fun n ↦ by
    rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
    calc ‖coeff n‖ ≤ ‖((ContinuousLinearMap.adjoint T) ^ n) h₀‖ * ‖e‖ := norm_inner_le_norm _ _
      _ ≤ (‖(ContinuousLinearMap.adjoint T) ^ n‖ * ‖h₀‖) * ‖e‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 * 1) * ‖e‖ := by rw [hh₀]; gcongr; exact clm_opNorm_pow_le_one hTadj n
      _ = ‖e‖ := by ring
  have hs_ball : HasFPowerSeriesOnBall s.sum s 0 1 :=
    (s.hasFPowerSeriesOnBall (zero_lt_one.trans_le hs_rad)).mono zero_lt_one hs_rad
  have hs_sum : s.sum = fun z ↦ ∑' n : ℕ, coeff n * z ^ n := by
    funext z; simp [s, FormalMultilinearSeries.sum, FormalMultilinearSeries.coeff_ofScalars,
      mul_comm]
  have hdiff_s : DifferentiableOn ℂ s.sum (Metric.ball 0 1) := fun z hz ↦
    (hs_ball.analyticAt_of_mem (by
      simpa [← ENNReal.coe_one, Metric.eball_coe] using hz)).differentiableAt.differentiableWithinAt
  rw [hs_sum] at hdiff_s; exact differentiableOn_id.mul hdiff_s

private lemma hitt_hv_inner_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) {h₀ : H} (hh₀ : ‖h₀‖ = 1) (hT_h : T h₀ = 0)
    (E : Submodule ℂ H) [CompleteSpace E]
    (hPE : ∀ f : H, f - T (ContinuousLinearMap.adjoint T f) = E.starProjection f)
    (w z : Metric.ball (0 : ℂ) 1) :
    (1 - (w : ℂ) * starRingEnd ℂ (z : ℂ)) * ⟪hittVec T h₀ w, hittVec T h₀ z⟫_ℂ =
      1 - (w : ℂ) * starRingEnd ℂ (z : ℂ) *
        ⟪E.starProjection (hittVec T h₀ w), E.starProjection (hittVec T h₀ z)⟫_ℂ := by
  have hv_orth (x : Metric.ball (0 : ℂ) 1) :
      ⟪h₀, ContinuousLinearMap.adjoint T (hittVec T h₀ x)⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, hT_h, inner_zero_left]
  have hleft : ⟪hittVec T h₀ w, hittVec T h₀ z⟫_ℂ =
      1 + (w : ℂ) * starRingEnd ℂ (z : ℂ) *
        ⟪ContinuousLinearMap.adjoint T (hittVec T h₀ w),
          ContinuousLinearMap.adjoint T (hittVec T h₀ z)⟫_ℂ := by
    conv_lhs =>
      rw [eq_add_of_sub_eq (hittVec_sub_smul_adjoint T hT hh₀ w),
        eq_add_of_sub_eq (hittVec_sub_smul_adjoint T hT hh₀ z)]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    have h11 : ⟪h₀, h₀⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hh₀]
    have h21 : ⟪ContinuousLinearMap.adjoint T (hittVec T h₀ w), h₀⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hv_orth w, map_zero]
    rw [h11, hv_orth z, h21, mul_zero, mul_zero, add_zero, zero_add]; ring
  have hTT : ⟪ContinuousLinearMap.adjoint T (hittVec T h₀ w),
      ContinuousLinearMap.adjoint T (hittVec T h₀ z)⟫_ℂ =
      ⟪hittVec T h₀ w, hittVec T h₀ z⟫_ℂ -
        ⟪E.starProjection (hittVec T h₀ w), E.starProjection (hittVec T h₀ z)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left,
      show T (ContinuousLinearMap.adjoint T (hittVec T h₀ z)) =
        hittVec T h₀ z - E.starProjection (hittVec T h₀ z) by
        rw [← hPE (hittVec T h₀ z), sub_sub_cancel], inner_sub_right]
    change _ - ⟪hittVec T h₀ w, (E.orthogonalProjectionOnto (hittVec T h₀ z) : H)⟫_ℂ = _
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]; rfl
  rw [hTT] at hleft; linear_combination hleft

private lemma hitt_hv_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) {h₀ : H} (hh₀ : ‖h₀‖ = 1) (hT_h : T h₀ = 0)
    (E : Submodule ℂ H) [CompleteSpace E]
    (hPE : ∀ f : H, f - T (ContinuousLinearMap.adjoint T f) = E.starProjection f)
    (w : Metric.ball (0 : ℂ) 1) :
    ‖(w : ℂ)‖ ^ 2 * ‖E.starProjection (hittVec T h₀ w)‖ ^ 2 ≤ 1 := by
  have hid := congrArg Complex.re (hitt_hv_inner_id T hT hh₀ hT_h E hPE w w)
  have h1 : (1 - (w : ℂ) * starRingEnd ℂ (w : ℂ)) * ⟪hittVec T h₀ w, hittVec T h₀ w⟫_ℂ =
      (((1 - ‖(w : ℂ)‖ ^ 2) * ‖hittVec T h₀ w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h2 : 1 - (w : ℂ) * starRingEnd ℂ (w : ℂ) *
        ⟪E.starProjection (hittVec T h₀ w), E.starProjection (hittVec T h₀ w)⟫_ℂ =
      ((1 - ‖(w : ℂ)‖ ^ 2 * ‖E.starProjection (hittVec T h₀ w)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re] at hid
  have hw_lt : ‖(w : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w : ℂ), mem_ball_zero_iff.mp w.2]
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - ‖(w : ℂ)‖ ^ 2) (sq_nonneg ‖hittVec T h₀ w‖)]

private lemma hardyBasis_repr_adjoint_hardyShift_pow_zero (f : TauCeti.HardySpace) (j : ℕ) :
    TauCeti.hardyBasis.repr (((ContinuousLinearMap.adjoint TauCeti.hardyShift) ^ j) f) 0 =
      TauCeti.hardyBasis.repr f j := by
  induction j generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      HardyModelSpace.hardyBasis_repr_adjoint_hardyShift]

private lemma exists_extremal_of_nearlyInvariant {M : Submodule ℂ TauCeti.HardySpace}
    (hM_ne : M ≠ ⊥) (hM_inv : IsNearlyBackwardShiftInvariant M) :
    ∃ h : TauCeti.HardySpace, IsExtremalFunction M h := by
  classical
  have hM_inv' := isNearlyBackwardShiftInvariant_iff.mp hM_inv
  have : CompleteSpace M := hM_inv'.1.completeSpace_coe
  obtain ⟨f₀, hf₀M, hf₀_ne⟩ : ∃ f₀ ∈ M, f₀ ≠ 0 := by
    by_contra hbot; push Not at hbot
    exact hM_ne (eq_bot_iff.mpr fun f hf ↦ by rw [Submodule.mem_bot]; exact hbot f hf)
  have hex : ∃ n : ℕ, TauCeti.hardyBasis.repr f₀ n ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hf₀_ne (TauCeti.hardyBasis.repr.injective (by ext n; simpa using hzero n))
  let k : ℕ := Nat.find hex
  have hpow_mem (j : ℕ) (hj : j ≤ k) :
      ((ContinuousLinearMap.adjoint TauCeti.hardyShift) ^ j) f₀ ∈ M := by
    induction j with
    | zero => simpa using hf₀M
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hj
      have hm_zero :
          (((ContinuousLinearMap.adjoint TauCeti.hardyShift) ^ m) f₀).diskFunction 0 = 0 := by
        rw [diskFunction_apply_zero_eq_repr, hardyBasis_repr_adjoint_hardyShift_pow_zero]
        exact not_ne_iff.mp (Nat.find_min hex hm_lt)
      have hnext := hM_inv'.2 _ (ih hm_lt.le) hm_zero
      rwa [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hf_ne : (((ContinuousLinearMap.adjoint TauCeti.hardyShift) ^ k) f₀).diskFunction 0 ≠ 0 := by
    rw [diskFunction_apply_zero_eq_repr, hardyBasis_repr_adjoint_hardyShift_pow_zero]
    exact Nat.find_spec hex
  let g₀ : TauCeti.HardySpace := M.starProjection (TauCeti.hardyBasis 0)
  have hg₀M : g₀ ∈ M := Submodule.starProjection_apply_mem M _
  have hg₀_inner (f : M) : ⟪g₀, (f : TauCeti.HardySpace)⟫_ℂ =
      (f : TauCeti.HardySpace).diskFunction 0 := by
    change ⟪(M.orthogonalProjectionOnto (TauCeti.hardyBasis 0) : TauCeti.HardySpace),
      (f : TauCeti.HardySpace)⟫_ℂ = _
    rw [← Submodule.coe_inner, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      ← diskFunction_apply_zero_eq_inner]
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by
    have heq := hg₀_inner ⟨_, hpow_mem k (le_refl k)⟩
    rw [h0, inner_zero_left] at heq; exact hf_ne heq.symm
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀_ne
  have hg₀_eval : g₀.diskFunction 0 = ((‖g₀‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := hg₀_inner ⟨g₀, hg₀M⟩
    rw [inner_self_eq_norm_sq_to_K] at h1; exact h1.symm.trans (by push_cast; rfl)
  let h : TauCeti.HardySpace := (‖g₀‖⁻¹ : ℂ) • g₀
  have hh_eval : h.diskFunction 0 = (‖g₀‖ : ℂ) := by
    rw [TauCeti.HardySpace.diskFunction_smul, hg₀_eval]; push_cast
    have hne : (‖g₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg₀_pos.ne'
    field_simp [hne]
  refine ⟨h, isExtremalFunction_iff.mpr ⟨M.smul_mem _ hg₀M, norm_inv_smul_self hg₀_ne,
    by rw [hh_eval, Complex.ofReal_re]; exact hg₀_pos, by rw [hh_eval, Complex.ofReal_im], ?_⟩⟩
  intro f hfM hf0
  have hfg₀ : ⟪f, g₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hg₀_inner ⟨f, hfM⟩, hf0, map_zero]
  rw [inner_smul_right, hfg₀, mul_zero]

private lemma diskFunction_sub_inner_extremal_zero {M : Submodule ℂ TauCeti.HardySpace}
    {h : TauCeti.HardySpace} (hh : IsExtremalFunction M h) (f : M) :
    ((f : TauCeti.HardySpace) - ⟪(⟨h, (isExtremalFunction_iff.mp hh).1⟩ : M), f⟫_ℂ • h).diskFunction
      0 = 0 := by
  have hinner := (extremal_inner_eq hh f.2).2
  change ⟪(⟨h, (isExtremalFunction_iff.mp hh).1⟩ : M), f⟫_ℂ =
    (f : TauCeti.HardySpace).diskFunction 0 / h.diskFunction 0 at hinner
  rw [hinner, TauCeti.HardySpace.diskFunction_sub _ _ (by norm_num),
    TauCeti.HardySpace.diskFunction_smul,
    div_mul_cancel₀ _ (extremal_diskFunction_zero_ne_zero hh), sub_self]

private lemma isIsometricMultiplier_of_reproducingKernel_iso
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    {h : TauCeti.HardySpace} (kKer : Metric.ball (0 : ℂ) 1 → K) (v : Metric.ball (0 : ℂ) 1 → M)
    (hk_dense : ∀ k : K, (∀ w, ⟪kKer w, k⟫_ℂ = 0) → k = 0)
    (hv_dense : ∀ f : M, (∀ w, ⟪v w, f⟫_ℂ = 0) → f = 0)
    (hinner : ∀ w z, ⟪v w, v z⟫_ℂ = ⟪kKer w, kKer z⟫_ℂ)
    (hdisk : ∀ w, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((v w : M) : TauCeti.HardySpace).diskFunction z =
        h.diskFunction z * ((kKer w : K) : TauCeti.HardySpace).diskFunction z) :
    IsIsometricMultiplier h K M := by
  classical
  let S : Submodule ℂ K := Submodule.span ℂ (Set.range kKer)
  have hS_dense : S.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr <|
    eq_bot_iff.mpr fun k hk ↦
      hk_dense k fun w ↦ (Submodule.mem_orthogonal S k).mp hk _ (Submodule.subset_span ⟨w, rfl⟩)
  let lcK := Finsupp.linearCombination ℂ kKer; let lcM := Finsupp.linearCombination ℂ v
  have hnorm_lc (c : Metric.ball (0 : ℂ) 1 →₀ ℂ) : ‖lcM c‖ = ‖lcK c‖ := by
    have hid : ⟪lcM c, lcM c⟫_ℂ = ⟪lcK c, lcK c⟫_ℂ := by
      simp only [lcM, lcK, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [inner_sum, inner_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hinner w z]
    have h1 : ((‖lcM c‖ ^ 2 : ℝ) : ℂ) = ⟪lcM c, lcM c⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h2 : ((‖lcK c‖ ^ 2 : ℝ) : ℂ) = ⟪lcK c, lcK c⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (Complex.ofReal_inj.mp (h1.trans (hid.trans h2.symm)))
  have hk_mem (k : S) : (k : K) ∈ LinearMap.range lcK := by
    rw [show LinearMap.range lcK = S from Finsupp.range_linearCombination ℂ (v := kKer)]; exact k.2
  let W₀Fun (k : S) : M := lcM (Classical.choose (LinearMap.mem_range.mp (hk_mem k)))
  have hW₀Fun_eq (c : Metric.ball (0 : ℂ) 1 →₀ ℂ) (k : S) (hk : lcK c = k.1) : W₀Fun k = lcM c := by
    have hc₀ := Classical.choose_spec (LinearMap.mem_range.mp (hk_mem k))
    have hdiff : ‖lcM (Classical.choose (LinearMap.mem_range.mp (hk_mem k)) - c)‖ = 0 := by
      rw [hnorm_lc, map_sub, hc₀, hk, sub_self, norm_zero]
    rw [map_sub, norm_eq_zero, sub_eq_zero] at hdiff; exact hdiff
  let W₀ : S →ₗ[ℂ] M :=
    { toFun := W₀Fun
      map_add' := fun k₁ k₂ ↦ by
        obtain ⟨c₁, hc₁⟩ := LinearMap.mem_range.mp (hk_mem k₁)
        obtain ⟨c₂, hc₂⟩ := LinearMap.mem_range.mp (hk_mem k₂)
        rw [hW₀Fun_eq (c₁ + c₂) (k₁ + k₂) (by rw [map_add, hc₁, hc₂]; rfl),
          hW₀Fun_eq c₁ k₁ hc₁, hW₀Fun_eq c₂ k₂ hc₂, map_add]
      map_smul' := fun a k ↦ by
        obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (hk_mem k)
        rw [hW₀Fun_eq (a • c) (a • k) (by rw [map_smul, hc]; rfl),
          hW₀Fun_eq c k hc, map_smul, RingHom.id_apply] }
  have hW₀_norm (k : S) : ‖W₀ k‖ = ‖S.subtype k‖ := by
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (hk_mem k)
    change ‖W₀Fun k‖ = ‖k.1‖; rw [hW₀Fun_eq c k hc, hnorm_lc c, hc]
  have hS_denseRange : DenseRange S.subtype := by
    rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hS_dense
  let W : K →ₗᵢ[ℂ] M := W₀.extendOfIsometry hS_denseRange hW₀_norm
  have hWkw (w : Metric.ball (0 : ℂ) 1) : W (kKer w) = v w := by
    have hk : kKer w ∈ S := Submodule.subset_span (R := ℂ) (Set.mem_range_self w)
    change W (S.subtype ⟨kKer w, hk⟩) = v w; rw [LinearMap.extendOfIsometry_eq]
    exact (hW₀Fun_eq (Finsupp.single w 1) ⟨kKer w, hk⟩ (by simp [lcK])).trans (by simp [lcM])
  have hW_surj : Function.Surjective W := fun f ↦ by
    let R := LinearMap.range W.toLinearMap
    have : CompleteSpace R := W.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
    have horth : Rᗮ = ⊥ := eq_bot_iff.mpr fun g hg ↦ hv_dense g fun w ↦ by
      rw [← hWkw w]
      exact (Submodule.mem_orthogonal R g).mp hg (W (kKer w)) (LinearMap.mem_range_self _ (kKer w))
    have hsub : f - R.starProjection f ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal f
    rw [horth, Submodule.mem_bot, sub_eq_zero] at hsub
    rw [hsub]; exact Submodule.starProjection_apply_mem R f
  have hW_disk (k : K) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      ((W k : M) : TauCeti.HardySpace).diskFunction z =
        h.diskFunction z * (k : TauCeti.HardySpace).diskFunction z := by
    let zB : Metric.ball (0 : ℂ) 1 := ⟨z, hz⟩
    let L₁ : K →L[ℂ] ℂ :=
      TauCeti.HardySpace.diskEvaluation zB ∘L M.subtypeL ∘L W.toContinuousLinearMap
    let L₂ : K →L[ℂ] ℂ := h.diskFunction z • (TauCeti.HardySpace.diskEvaluation zB ∘L K.subtypeL)
    have hker : S ≤ LinearMap.ker (L₁ - L₂).toLinearMap := Submodule.span_le.mpr <| by
      rintro _ ⟨w, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero]
      dsimp only [L₁, L₂]; simp only [ContinuousLinearMap.comp_apply, smul_apply,
        Submodule.subtypeL_apply, LinearIsometry.coe_toContinuousLinearMap,
        TauCeti.HardySpace.diskEvaluation_apply, smul_eq_mul]; rw [hWkw w, hdisk w z hz]
    have htop := Submodule.topologicalClosure_minimal _ hker
      (isClosed_singleton.preimage (L₁ - L₂).continuous)
    rw [hS_dense] at htop; have heq : (L₁ - L₂) k = 0 := htop (by trivial)
    dsimp only [L₁, L₂] at heq; simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      Submodule.subtypeL_apply, LinearIsometry.coe_toContinuousLinearMap,
      TauCeti.HardySpace.diskEvaluation_apply, smul_eq_mul] at heq; exact sub_eq_zero.mp heq
  rw [isIsometricMultiplier_iff]
  refine ⟨fun k hkK ↦ ⟨(W ⟨k, hkK⟩ : TauCeti.HardySpace), (W ⟨k, hkK⟩).2,
      ae_eq_mul_of_diskFunction_eq_mul (hW_disk ⟨k, hkK⟩), W.norm_map ⟨k, hkK⟩⟩,
    fun f hfM ↦ by
      obtain ⟨k, hk⟩ := hW_surj ⟨f, hfM⟩
      have hae := ae_eq_mul_of_diskFunction_eq_mul (hW_disk k)
      rw [hk] at hae; exact ⟨k.1, k.2, hae⟩⟩

private noncomputable def hittBackShift {M : Submodule ℂ TauCeti.HardySpace}
    (hM_bs : ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M)
    {h : TauCeti.HardySpace} (hh : IsExtremalFunction M h) : M →L[ℂ] M :=
  let hM : M := ⟨h, (isExtremalFunction_iff.mp hh).1⟩
  let Q : M →L[ℂ] TauCeti.HardySpace := M.subtypeL - (innerSL ℂ hM).smulRight h
  { toFun := fun f ↦ ⟨ContinuousLinearMap.adjoint TauCeti.hardyShift (Q f),
      hM_bs (Q f) (M.sub_mem f.2 (M.smul_mem _ (isExtremalFunction_iff.mp hh).1))
        (diskFunction_sub_inner_extremal_zero hh f)⟩
    map_add' := fun _ _ ↦ Subtype.ext (by simp)
    map_smul' := fun _ _ ↦ Subtype.ext (by simp)
    cont := continuous_induced_rng.mpr
      ((ContinuousLinearMap.adjoint TauCeti.hardyShift).continuous.comp Q.continuous) }

private lemma hittBackShift_props {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hM_bs : ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M)
    {h : TauCeti.HardySpace} (hh : IsExtremalFunction M h) :
    let T := hittBackShift hM_bs hh; let hM : M := ⟨h, (isExtremalFunction_iff.mp hh).1⟩
    (∀ f : M, ContinuousLinearMap.adjoint T (T f) = f - ⟪hM, f⟫_ℂ • hM) ∧
      ‖T‖ ≤ 1 ∧ T hM = 0 ∧
      (∀ (w : Metric.ball (0 : ℂ) 1) (f : M),
        (w : ℂ) * (T f : TauCeti.HardySpace).diskFunction w =
          (f : TauCeti.HardySpace).diskFunction w - ⟪hM, f⟫_ℂ * h.diskFunction w) := by
  intro T hM; have hh' := isExtremalFunction_iff.mp hh
  let Q (f : M) : TauCeti.HardySpace := (f : TauCeti.HardySpace) - ⟪hM, f⟫_ℂ • h
  have hQ_zero (f : M) : (Q f).diskFunction 0 = 0 := diskFunction_sub_inner_extremal_zero hh f
  have hT_adj_T (f : M) : ContinuousLinearMap.adjoint T (T f) = f - ⟪hM, f⟫_ℂ • hM := by
    refine ext_inner_right ℂ fun g ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
    have hSQ (x : M) :
        TauCeti.hardyShift (ContinuousLinearMap.adjoint TauCeti.hardyShift (Q x)) = Q x := by
      have hrep : TauCeti.hardyBasis.repr (Q x) 0 = 0 := by
        rw [← diskFunction_apply_zero_eq_repr, hQ_zero x]
      rw [HardyModelSpace.hardyShift_adjoint_hardyShift, hrep, zero_smul, sub_zero]
    let S_iso := LinearIsometry.mk TauCeti.hardyShift.toLinearMap TauCeti.norm_hardyShift_apply
    have h1 : ⟪T f, T g⟫_ℂ = ⟪Q f, Q g⟫_ℂ := by
      have hL : ⟪T f, T g⟫_ℂ = ⟪S_iso (ContinuousLinearMap.adjoint TauCeti.hardyShift (Q f)),
          S_iso (ContinuousLinearMap.adjoint TauCeti.hardyShift (Q g))⟫_ℂ :=
        (S_iso.inner_map_map _ _).symm
      rw [hL]; exact congrArg₂ (⟪·, ·⟫_ℂ) (hSQ f) (hSQ g)
    rw [h1]; dsimp only [Q]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    have hhh : ⟪h, h⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hh'.2.1]
    have hfh : ⟪(f : TauCeti.HardySpace), h⟫_ℂ = starRingEnd ℂ ⟪hM, f⟫_ℂ := by
      change ⟪f, hM⟫_ℂ = _; rw [inner_conj_symm]
    have hhg : ⟪h, (g : TauCeti.HardySpace)⟫_ℂ = ⟪hM, g⟫_ℂ := rfl
    have hfg : ⟪(f : TauCeti.HardySpace), (g : TauCeti.HardySpace)⟫_ℂ = ⟪f, g⟫_ℂ := rfl
    rw [hhh, mul_one, hfh, hhg, hfg]; change _ = ⟪f - ⟪hM, f⟫_ℂ • hM, g⟫_ℂ
    rw [inner_sub_left, inner_smul_left, inner_conj_symm]; ring
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hTfn : ⟪T f, T f⟫_ℂ = ((‖T f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hfn : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hre : ‖T f‖ ^ 2 = (⟪T f, T f⟫_ℂ).re := by rw [hTfn, Complex.ofReal_re]
    have hnf : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := by rw [hfn, Complex.ofReal_re]
    rw [hre, ← ContinuousLinearMap.adjoint_inner_left, hT_adj_T, inner_sub_left,
      inner_smul_left, Complex.sub_re, hnf, Complex.conj_mul']
    norm_cast; linarith [sq_nonneg ‖⟪hM, f⟫_ℂ‖]
  have hT_hM : T hM = 0 := Subtype.ext <| by
    have h1 : ⟪hM, hM⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, show ‖hM‖ = 1 from hh'.2.1]; norm_num
    change ContinuousLinearMap.adjoint TauCeti.hardyShift (h - ⟪hM, hM⟫_ℂ • h) = 0
    rw [h1, one_smul, sub_self, map_zero]
  refine ⟨hT_adj_T, hT_norm, hT_hM, fun w f ↦ ?_⟩
  change (w : ℂ) * (ContinuousLinearMap.adjoint TauCeti.hardyShift (Q f)).diskFunction w = _
  rw [HardyModelSpace.mul_diskFunction_adjoint_hardyShift (Q f) (mem_ball_zero_iff.mp w.2),
    hQ_zero f, sub_zero, TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp w.2),
    TauCeti.HardySpace.diskFunction_smul]

private lemma hitt_kM_eq {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (T : M →L[ℂ] M) (hT : ‖T‖ ≤ 1) {h : TauCeti.HardySpace} (hh : IsExtremalFunction M h)
    (hT_mul : ∀ (w : Metric.ball (0 : ℂ) 1) (f : M),
      (w : ℂ) * (T f : TauCeti.HardySpace).diskFunction w =
        (f : TauCeti.HardySpace).diskFunction w -
          ⟪(⟨h, (isExtremalFunction_iff.mp hh).1⟩ : M), f⟫_ℂ * h.diskFunction w)
    (w : Metric.ball (0 : ℂ) 1) :
    M.orthogonalProjectionOnto (TauCeti.HardySpace.reproducingKernel w) =
      starRingEnd ℂ (h.diskFunction w) •
        hittVec T ⟨h, (isExtremalFunction_iff.mp hh).1⟩ w := by
  let hM : M := ⟨h, (isExtremalFunction_iff.mp hh).1⟩
  have hhM_norm : ‖hM‖ = 1 := (isExtremalFunction_iff.mp hh).2.1
  let kMw := M.orthogonalProjectionOnto (TauCeti.HardySpace.reproducingKernel w)
  let A : M →L[ℂ] M := starRingEnd ℂ (w : ℂ) • ContinuousLinearMap.adjoint T
  have hA_norm : ‖A‖ < 1 := by
    have hTadj : ‖ContinuousLinearMap.adjoint T‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
    rw [norm_smul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left hTadj (norm_nonneg _)).trans_lt
      (by rw [mul_one]; exact mem_ball_zero_iff.mp w.2)
  have hdiff_k : (1 - A) kMw = starRingEnd ℂ (h.diskFunction w) • hM := by
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_proj_reproducingKernel w f,
      inner_smul_left, starRingEnd_self_apply]
    have hAf : ⟪A kMw, f⟫_ℂ = (w : ℂ) * (T f : TauCeti.HardySpace).diskFunction w := by
      rw [smul_apply, inner_smul_left, starRingEnd_self_apply,
        ContinuousLinearMap.adjoint_inner_left, inner_proj_reproducingKernel w (T f)]
    rw [hAf, hT_mul w f]; ring
  have hdiff_v : (1 - A) (starRingEnd ℂ (h.diskFunction w) • hittVec T hM w) =
      starRingEnd ℂ (h.diskFunction w) • hM := by
    rw [map_smul, sub_apply, one_apply_eq_self]
    change starRingEnd ℂ (h.diskFunction w) •
      (hittVec T hM w - starRingEnd ℂ (w : ℂ) • ContinuousLinearMap.adjoint T (hittVec T hM w)) = _
    rw [hittVec_sub_smul_adjoint T hT hhM_norm w]
  by_contra hne; let d := kMw - starRingEnd ℂ (h.diskFunction w) • hittVec T hM w
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hker : (1 - A) d = 0 := by rw [map_sub, hdiff_k, hdiff_v, sub_self]
  have hle : ‖d‖ ≤ ‖A‖ * ‖d‖ :=
    (congrArg norm (sub_eq_zero.mp hker)).trans_le (ContinuousLinearMap.le_opNorm _ _)
  nlinarith

private lemma hittDefectFn_lift_multiplier {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (T : M →L[ℂ] M) (hT : ‖T‖ ≤ 1) {h : TauCeti.HardySpace} (hh : IsExtremalFunction M h)
    (hkM_eq : ∀ w : Metric.ball (0 : ℂ) 1,
      M.orthogonalProjectionOnto (TauCeti.HardySpace.reproducingKernel w) =
        starRingEnd ℂ (h.diskFunction w) •
          hittVec T ⟨h, (isExtremalFunction_iff.mp hh).1⟩ w)
    (e : M) (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ‖hittDefectFn T ⟨h, (isExtremalFunction_iff.mp hh).1⟩ e w‖ ≤ 1) :
    ∃ U ∈ TauCeti.hardyMultiplierAlgebra,
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.toeplitz U (TauCeti.hardyBasis 0)).diskFunction w =
          hittDefectFn T ⟨h, (isExtremalFunction_iff.mp hh).1⟩ e w) ∧
      TauCeti.hardyShift (e : TauCeti.HardySpace) = TauCeti.toeplitz U h := by
  let hM : M := ⟨h, (isExtremalFunction_iff.mp hh).1⟩
  have hhM_norm : ‖hM‖ = 1 := (isExtremalFunction_iff.mp hh).2.1
  obtain ⟨U, hU_alg, _, hU_disk⟩ := TauCeti.exists_hardyMultiplier_of_differentiableOn_ball
    (hittDefectFn_differentiableOn T hT hhM_norm e) zero_le_one hbd
  refine ⟨U, hU_alg, hU_disk, ?_⟩
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz; let zB : Metric.ball (0 : ℂ) 1 := ⟨z, hz⟩
  have hmul_z : z * (e : TauCeti.HardySpace).diskFunction z =
      h.diskFunction z * hittDefectFn T hM e z := by
    rw [hittDefectFn_eq T hT hhM_norm e zB, ← inner_proj_reproducingKernel zB e,
      hkM_eq zB, inner_smul_left, starRingEnd_self_apply]; ring
  rw [Pi.zero_apply, TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz),
    TauCeti.diskFunction_hardyShift _ (mem_ball_zero_iff.mp hz),
    TauCeti.diskFunction_toeplitz_apply hU_alg h (mem_ball_zero_iff.mp hz),
    hU_disk z hz, hmul_z, mul_comm (hittDefectFn T hM e z), sub_self]

private lemma hitt_ker_dim_le_one {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (T : M →L[ℂ] M) (hT : ‖T‖ ≤ 1) {h : TauCeti.HardySpace} (hh : IsExtremalFunction M h)
    (E : Submodule ℂ M) [CompleteSpace E]
    (hkM_eq : ∀ w : Metric.ball (0 : ℂ) 1,
      M.orthogonalProjectionOnto (TauCeti.HardySpace.reproducingKernel w) =
        starRingEnd ℂ (h.diskFunction w) • hittVec T ⟨h, (isExtremalFunction_iff.mp hh).1⟩ w)
    (hv_norm_sq : ∀ w : Metric.ball (0 : ℂ) 1,
      ‖(w : ℂ)‖ ^ 2 * ‖E.starProjection (hittVec T ⟨h, (isExtremalFunction_iff.mp hh).1⟩ w)‖ ^ 2
        ≤ 1)
    {e₁ e₂ : M} (he₁E : e₁ ∈ E) (he₂E : e₂ ∈ E)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) : False := by
  let hM : M := ⟨h, (isExtremalFunction_iff.mp hh).1⟩
  have hhM_norm : ‖hM‖ = 1 := (isExtremalFunction_iff.mp hh).2.1
  have hsum_bd (w : Metric.ball (0 : ℂ) 1) :
      ‖hittDefectFn T hM e₁ w‖ ^ 2 + ‖hittDefectFn T hM e₂ w‖ ^ 2 ≤ 1 := by
    let pw : M := E.starProjection (hittVec T hM w)
    have h_in (e : M) (heE : e ∈ E) : ⟪hittVec T hM w, e⟫_ℂ = ⟪pw, e⟫_ℂ := by
      change ⟪hittVec T hM w, (⟨e, heE⟩ : E).1⟫_ℂ =
        ⟪(E.orthogonalProjectionOnto (hittVec T hM w) : M), (⟨e, heE⟩ : E).1⟫_ℂ
      rw [← Submodule.coe_inner, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    have hbes := bessel_two he₁ he₂ he₁₂ pw
    rw [← inner_conj_symm e₁ pw, ← inner_conj_symm e₂ pw, norm_conj, norm_conj] at hbes
    rw [hittDefectFn_eq T hT hhM_norm e₁ w, hittDefectFn_eq T hT hhM_norm e₂ w,
      norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, h_in e₁ he₁E, h_in e₂ he₂E]
    exact (mul_le_mul_of_nonneg_left hbes (sq_nonneg _)).trans (hv_norm_sq w)
  obtain ⟨U₁, hU₁_alg, hU₁_disk, hU₁_shift⟩ := hittDefectFn_lift_multiplier T hT hh hkM_eq e₁
    fun w hw ↦ by have := hsum_bd ⟨w, hw⟩; nlinarith [norm_nonneg (hittDefectFn T hM e₁ w)]
  obtain ⟨U₂, hU₂_alg, hU₂_disk, hU₂_shift⟩ := hittDefectFn_lift_multiplier T hT hh hkM_eq e₂
    fun w hw ↦ by have := hsum_bd ⟨w, hw⟩; nlinarith [norm_nonneg (hittDefectFn T hM e₂ w)]
  obtain ⟨ns₁, h1, hae1⟩ := radial_tendsto_subseq
    (TauCeti.toeplitz U₁ (TauCeti.hardyBasis 0)) tendsto_id
  obtain ⟨ns₂, h2, hae2⟩ := radial_tendsto_subseq
    (TauCeti.toeplitz U₂ (TauCeti.hardyBasis 0)) h1.tendsto_atTop
  have hae_sum_le : ∀ᵐ t : UnitAddCircle ∂haarT, ‖U₁ t‖ ^ 2 + ‖U₂ t‖ ^ 2 ≤ 1 := by
    filter_upwards [hae1, hae2, coe_toeplitz_hardyBasis_zero_ae hU₁_alg,
      coe_toeplitz_hardyBasis_zero_ae hU₂_alg] with t hf1 hf2 hcoe1 hcoe2
    rw [← hcoe1, ← hcoe2]
    refine le_of_tendsto (((hf1.comp h2.tendsto_atTop).norm.pow 2).add (hf2.norm.pow 2))
      (Eventually.of_forall fun k ↦ ?_)
    have hmem : (radialSeq (ns₁ (ns₂ k)) : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 :=
      mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) (AddCircle.toCircle t)
    dsimp only [Function.comp_apply, id_eq]; change _ ≤ 1
    rw [hU₁_disk _ hmem, hU₂_disk _ hmem]; exact hsum_bd ⟨_, hmem⟩
  have hint1 := integrable_norm_sq_mul_norm_sq U₁ hU₁_alg h
  have hint2 := integrable_norm_sq_mul_norm_sq U₂ hU₂_alg h
  have hint : Integrable
      (fun t : UnitAddCircle ↦ (‖U₁ t‖ ^ 2 + ‖U₂ t‖ ^ 2) * ‖(h : L2T) t‖ ^ 2) haarT :=
    (hint1.add hint2).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
  have h2le1 : (2 : ℝ) ≤ 1 := calc
    (2 : ℝ) = ‖e₁‖ ^ 2 + ‖e₂‖ ^ 2 := by rw [he₁, he₂]; norm_num
    _ = (∫ t, ‖U₁ t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 ∂haarT) +
          (∫ t, ‖U₂ t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 ∂haarT) := by
        rw [norm_sq_eq_integral_of_shift_eq_toeplitz U₁ hU₁_alg e₁ hU₁_shift,
          norm_sq_eq_integral_of_shift_eq_toeplitz U₂ hU₂_alg e₂ hU₂_shift]
    _ = ∫ t, (‖U₁ t‖ ^ 2 + ‖U₂ t‖ ^ 2) * ‖(h : L2T) t‖ ^ 2 ∂haarT := by
        rw [← integral_add hint1 hint2]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    _ ≤ ∫ t, ‖(h : L2T) t‖ ^ 2 ∂haarT := by
        refine integral_mono_ae hint (Lp.memLp _).norm.integrable_sq ?_
        filter_upwards [hae_sum_le] with t ht
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = 1 := by
        rw [Lp.integral_norm_sq_eq_norm_sq, Submodule.norm_coe,
          (isExtremalFunction_iff.mp hh).2.1, one_pow]
  linarith

private lemma hitt_dichotomy_with_ker {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    {h : TauCeti.HardySpace} (hh : IsExtremalFunction M h)
    (T : M →L[ℂ] M) (hT_norm : ‖T‖ ≤ 1)
    (hT_hM : T ⟨h, (isExtremalFunction_iff.mp hh).1⟩ = 0)
    (hT_mul : ∀ (w : Metric.ball (0 : ℂ) 1) (f : M),
      (w : ℂ) * (T f : TauCeti.HardySpace).diskFunction w =
        (f : TauCeti.HardySpace).diskFunction w -
          ⟪(⟨h, (isExtremalFunction_iff.mp hh).1⟩ : M), f⟫_ℂ * h.diskFunction w)
    (E : Submodule ℂ M) [CompleteSpace E]
    (hPE_eq : ∀ f : M, f - T (ContinuousLinearMap.adjoint T f) = E.starProjection f) :
    IsIsometricMultiplier h ⊤ M ∨
      ∃ u : LinfT, TauCeti.IsInnerMultiplier u ∧
        (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction 0 = 0 ∧
        IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M := by
  have hh' := isExtremalFunction_iff.mp hh
  let hM : M := ⟨h, hh'.1⟩; have hhM_norm : ‖hM‖ = 1 := hh'.2.1
  have hkM_eq := hitt_kM_eq T hT_norm hh hT_mul
  have hv_disk (w z : Metric.ball (0 : ℂ) 1) :
      ((hittVec T hM w : M) : TauCeti.HardySpace).diskFunction z =
        h.diskFunction z * ⟪hittVec T hM z, hittVec T hM w⟫_ℂ := by
    rw [← inner_proj_reproducingKernel z (hittVec T hM w), hkM_eq z, inner_smul_left,
      starRingEnd_self_apply]
  have hv_inner_id := hitt_hv_inner_id T hT_norm hhM_norm hT_hM E hPE_eq
  have hv_norm_sq := hitt_hv_norm_sq T hT_norm hhM_norm hT_hM E hPE_eq
  have hv_dense (f : M) (hf : ∀ w : Metric.ball (0 : ℂ) 1, ⟪hittVec T hM w, f⟫_ℂ = 0) : f = 0 := by
    apply Subtype.ext; change (f : TauCeti.HardySpace) = 0
    rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]; intro w hw
    rw [Pi.zero_apply, ← inner_proj_reproducingKernel ⟨w, hw⟩ f, hkM_eq ⟨w, hw⟩, inner_smul_left,
      hf ⟨w, hw⟩, mul_zero]
  by_cases hE_bot : E = ⊥
  · left
    have hPE_zero (x : M) : E.starProjection x = 0 := by simp [hE_bot]
    have hv_inner (w z : Metric.ball (0 : ℂ) 1) :
        ⟪hittVec T hM w, hittVec T hM z⟫_ℂ = (1 - (w : ℂ) * starRingEnd ℂ (z : ℂ))⁻¹ := by
      have hid := hv_inner_id w z; rw [hPE_zero, inner_zero_left, mul_zero, sub_zero] at hid
      exact eq_inv_of_mul_eq_one_right hid
    have : CompleteSpace (⊤ : Submodule ℂ TauCeti.HardySpace) :=
      (isClosed_univ : IsClosed ((⊤ : Submodule ℂ TauCeti.HardySpace) :
        Set TauCeti.HardySpace)).completeSpace_coe
    refine isIsometricMultiplier_of_reproducingKernel_iso
      (fun w ↦ ⟨TauCeti.HardySpace.reproducingKernel w, trivial⟩) (hittVec T hM) ?_ hv_dense ?_ ?_
    · intro k hk; apply Subtype.ext; change (k : TauCeti.HardySpace) = 0
      rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]; intro w hw
      rw [Pi.zero_apply, ← TauCeti.HardySpace.inner_reproducingKernel ⟨w, hw⟩
        (k : TauCeti.HardySpace)]; exact hk ⟨w, hw⟩
    · intro w z
      change ⟪hittVec T hM w, hittVec T hM z⟫_ℂ =
        ⟪TauCeti.HardySpace.reproducingKernel w, TauCeti.HardySpace.reproducingKernel z⟫_ℂ
      rw [TauCeti.HardySpace.inner_reproducingKernel,
        TauCeti.HardySpace.diskFunction_reproducingKernel z (mem_ball_zero_iff.mp w.2),
        hv_inner w z, mul_comm (w : ℂ)]
    · intro w z hz; let zB : Metric.ball (0 : ℂ) 1 := ⟨z, hz⟩
      rw [hv_disk w zB, hv_inner zB w,
        TauCeti.HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.mp hz),
        mul_comm (z : ℂ)]
  · right
    obtain ⟨e₀, he₀E, he₀_ne⟩ : ∃ e₀ : M, e₀ ∈ E ∧ e₀ ≠ 0 := by
      by_contra hbot; push Not at hbot
      exact hE_bot (eq_bot_iff.mpr fun e he ↦ by rw [Submodule.mem_bot]; exact hbot e he)
    let e₁ : M := (‖e₀‖⁻¹ : ℂ) • e₀
    have he₁E : e₁ ∈ E := E.smul_mem _ he₀E
    have he₁_norm : ‖e₁‖ = 1 := norm_inv_smul_self he₀_ne
    have hPE_eq_rankOne (x : M) : E.starProjection x = ⟪e₁, x⟫_ℂ • e₁ := by
      let px := E.starProjection x; let r := px - ⟪e₁, px⟫_ℂ • e₁
      have hrE : r ∈ E := E.sub_mem (Submodule.starProjection_apply_mem E x) (E.smul_mem _ he₁E)
      have hr_orth : ⟪e₁, r⟫_ℂ = 0 := by
        simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁_norm]
      have hr0 : r = 0 := by
        by_contra hr_ne
        exact hitt_ker_dim_le_one T hT_norm hh E hkM_eq hv_norm_sq he₁E (E.smul_mem _ hrE)
          he₁_norm (norm_inv_smul_self hr_ne) (by rw [inner_smul_right, hr_orth, mul_zero])
      have hpx_eq : px = ⟪e₁, px⟫_ℂ • e₁ := sub_eq_zero.mp hr0
      have hin : ⟪e₁, px⟫_ℂ = ⟪e₁, x⟫_ℂ := by
        change ⟪(⟨e₁, he₁E⟩ : E).1, (E.orthogonalProjectionOnto x : M)⟫_ℂ =
          ⟪(⟨e₁, he₁E⟩ : E).1, x⟫_ℂ
        rw [← Submodule.coe_inner, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      rwa [hin] at hpx_eq
    have hbd_e₁ : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖hittDefectFn T hM e₁ w‖ ≤ 1 := fun w hw ↦ by
      let wB : Metric.ball (0 : ℂ) 1 := ⟨w, hw⟩
      have hsq : ‖hittDefectFn T hM e₁ w‖ ^ 2 ≤ 1 := by
        have hpe : ‖E.starProjection (hittVec T hM wB)‖ = ‖⟪e₁, hittVec T hM wB⟫_ℂ‖ := by
          rw [hPE_eq_rankOne (hittVec T hM wB), norm_smul, he₁_norm, mul_one]
        rw [hittDefectFn_eq T hT_norm hhM_norm e₁ wB, norm_mul, mul_pow,
          ← inner_conj_symm _ e₁, norm_conj, ← hpe]; exact hv_norm_sq wB
      nlinarith [norm_nonneg (hittDefectFn T hM e₁ w)]
    obtain ⟨U, hU_alg, hU_disk, hU_shift⟩ :=
      hittDefectFn_lift_multiplier T hT_norm hh hkM_eq e₁ hbd_e₁
    have hU0 : (TauCeti.toeplitz U (TauCeti.hardyBasis 0)).diskFunction 0 = 0 := by
      rw [hU_disk 0 (Metric.mem_ball_self zero_lt_one)]; simp [hittDefectFn]
    have hU_inner : TauCeti.IsInnerMultiplier U := by
      rw [TauCeti.isInnerMultiplier_iff]; refine ⟨hU_alg, ?_⟩
      obtain ⟨ns, _, hns⟩ := radial_tendsto_subseq (TauCeti.toeplitz U (TauCeti.hardyBasis 0))
        tendsto_id
      have hae_le : ∀ᵐ t : UnitAddCircle ∂haarT, ‖U t‖ ≤ 1 := by
        filter_upwards [hns, coe_toeplitz_hardyBasis_zero_ae hU_alg] with t ht hcoe
        rw [← hcoe]; refine le_of_tendsto ht.norm (Eventually.of_forall fun k ↦ ?_)
        have hmem : (radialSeq (ns k) : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 :=
          mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) (AddCircle.toCircle t)
        dsimp only [id_eq]; change ‖_‖ ≤ 1; rw [hU_disk _ hmem]; exact hbd_e₁ _ hmem
      have hnorm_U : ∫ t : UnitAddCircle, ‖U t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 ∂haarT = 1 := by
        rw [← norm_sq_eq_integral_of_shift_eq_toeplitz U hU_alg e₁ hU_shift, he₁_norm, one_pow]
      have hint_U := integrable_norm_sq_mul_norm_sq U hU_alg h
      have hint_h : Integrable (fun t : UnitAddCircle ↦ ‖(h : L2T) t‖ ^ 2) haarT :=
        (Lp.memLp _).norm.integrable_sq
      have hdiff_int :
          ∫ t : UnitAddCircle, (1 - ‖U t‖ ^ 2) * ‖(h : L2T) t‖ ^ 2 ∂haarT = 0 := by
        have hfun : (fun t : UnitAddCircle ↦ (1 - ‖U t‖ ^ 2) * ‖(h : L2T) t‖ ^ 2) =
            fun t ↦ ‖(h : L2T) t‖ ^ 2 - ‖U t‖ ^ 2 * ‖(h : L2T) t‖ ^ 2 := by ext t; ring
        rw [hfun, integral_sub hint_h hint_U, Lp.integral_norm_sq_eq_norm_sq, Submodule.norm_coe,
          hh'.2.1, one_pow, hnorm_U, sub_self]
      have hnn : 0 ≤ᵐ[haarT] fun t : UnitAddCircle ↦ (1 - ‖U t‖ ^ 2) * ‖(h : L2T) t‖ ^ 2 := by
        filter_upwards [hae_le] with t ht
        exact mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg (U t)])) (sq_nonneg _)
      have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnn (hint_h.sub hint_U |>.congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring))).mp hdiff_int
      filter_upwards [hae_zero, TauCeti.HardySpace.ae_ne_zero (IsExtremalFunction.ne_zero hh)]
        with t ht hht
      rw [Pi.zero_apply, mul_eq_zero] at ht
      rcases ht with hU1 | hh0
      · have hsq1 : ‖U t‖ ^ 2 = 1 := (sub_eq_zero.mp hU1).symm; nlinarith [norm_nonneg (U t)]
      · exact False.elim (hht (norm_eq_zero.mp (sq_eq_zero_iff.mp hh0)))
    have hv_inner (w z : Metric.ball (0 : ℂ) 1) :
        ⟪hittVec T hM w, hittVec T hM z⟫_ℂ =
          (1 - hittDefectFn T hM e₁ w * starRingEnd ℂ (hittDefectFn T hM e₁ z)) /
            (1 - (w : ℂ) * starRingEnd ℂ (z : ℂ)) := by
      have hid := hv_inner_id w z
      have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁_norm]; norm_num
      rw [hPE_eq_rankOne (hittVec T hM w), hPE_eq_rankOne (hittVec T hM z), inner_smul_left,
        inner_smul_right, he11, mul_one] at hid
      have hprod : (w : ℂ) * starRingEnd ℂ (z : ℂ) *
            (starRingEnd ℂ ⟪e₁, hittVec T hM w⟫_ℂ * ⟪e₁, hittVec T hM z⟫_ℂ) =
          hittDefectFn T hM e₁ w * starRingEnd ℂ (hittDefectFn T hM e₁ z) := by
        rw [hittDefectFn_eq T hT_norm hhM_norm e₁ w, hittDefectFn_eq T hT_norm hhM_norm e₁ z,
          map_mul, inner_conj_symm, inner_conj_symm]; ring
      rw [hprod] at hid
      exact eq_div_of_mul_eq (one_sub_mul_conj_ne_zero w z) (by rw [mul_comm]; exact hid)
    refine ⟨U, hU_inner, hU0, isIsometricMultiplier_of_reproducingKernel_iso
      (HardyModelSpace.modelReproducingKernel U) (hittVec T hM) ?_ hv_dense ?_ ?_⟩
    · intro k hk; apply Subtype.ext; change (k : TauCeti.HardySpace) = 0
      rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]; intro w hw
      rw [Pi.zero_apply, ← HardyModelSpace.inner_modelReproducingKernel U ⟨w, hw⟩ k]
      exact hk ⟨w, hw⟩
    · intro w z
      rw [HardyModelSpace.inner_modelReproducingKernel,
        HardyModelSpace.diskFunction_modelReproducingKernel_of_isInnerMultiplier hU_inner z
          (mem_ball_zero_iff.mp w.2), hU_disk w w.2, hU_disk z z.2, hv_inner w z]; ring
    · intro w z hz; let zB : Metric.ball (0 : ℂ) 1 := ⟨z, hz⟩
      rw [hv_disk w zB, hv_inner zB w,
        HardyModelSpace.diskFunction_modelReproducingKernel_of_isInnerMultiplier hU_inner w
          (mem_ball_zero_iff.mp hz), hU_disk w w.2, hU_disk z hz]; ring

/-- **Repaired Theorem 2.1 (Hitt's theorem).** Every nonzero closed nearly $S^*$-invariant
subspace $\mathcal{M} \subseteq H^2(\mathbb{T})$ admits a unique extremal function
$h \in \mathcal{M}$, and either multiplication by $h$ is an isometry from $H^2(\mathbb{T})$ onto
$\mathcal{M}$ ($\mathcal{M} = h H^2$, shift-invariant case), or there exists an inner multiplier
$u$ with $u(0) = 0$ such that multiplication by $h$ is an isometry from $\mathcal{K}_u$ onto
$\mathcal{M}$ ($\mathcal{M} = h \mathcal{K}_u$). -/
theorem hitt_theorem {M : Submodule ℂ TauCeti.HardySpace}
    (hM_ne : M ≠ ⊥) (hM_inv : IsNearlyBackwardShiftInvariant M) :
    ∃! h : TauCeti.HardySpace,
      IsExtremalFunction M h ∧
        (IsIsometricMultiplier h ⊤ M ∨
          ∃ u : LinfT, TauCeti.IsInnerMultiplier u ∧
            (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction 0 = 0 ∧
            IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) := by
  have hM_inv' := isNearlyBackwardShiftInvariant_iff.mp hM_inv
  have : CompleteSpace M := hM_inv'.1.completeSpace_coe
  obtain ⟨h, hh⟩ := exists_extremal_of_nearlyInvariant hM_ne hM_inv
  let T := hittBackShift hM_inv'.2 hh
  obtain ⟨hT_adj_T, hT_norm, hT_hM, hT_mul⟩ := hittBackShift_props hM_inv'.2 hh
  have hTTadjT : T ∘L ContinuousLinearMap.adjoint T ∘L T = T := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hT_adj_T,
      map_sub, map_smul, hT_hM, smul_zero, sub_zero]
  have hTadjTTadj : ContinuousLinearMap.adjoint T ∘L T ∘L ContinuousLinearMap.adjoint T =
      ContinuousLinearMap.adjoint T := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc] using congrArg ContinuousLinearMap.adjoint hTTadjT
  let E : Submodule ℂ M := LinearMap.ker (ContinuousLinearMap.adjoint T : M →ₗ[ℂ] M)
  have : CompleteSpace E :=
    (isClosed_singleton.preimage (ContinuousLinearMap.adjoint T).continuous).completeSpace_coe
  exact ⟨h, ⟨hh, hitt_dichotomy_with_ker hh T hT_norm hT_hM hT_mul E
    (ker_adjoint_starProjection T hTadjTTadj E fun _ ↦ Iff.rfl)⟩,
    fun _ hh' ↦ hitt_extremal_unique hh'.1 hh⟩


end

end Papers.arxiv_2608_03334
