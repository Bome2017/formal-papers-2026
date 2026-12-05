/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "Hardy Subspaces with Sparse
   Fourier Spectrum and Muntz Space", arXiv:2606.01105, https://arxiv.org/abs/2606.01105.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01105.Defs
public import Papers.arxiv_2606_01105.MuntzGrowth

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Müntz Biorthogonal Systems and Analytic Extensions on $\mathbb{D}$ (Theorem 1.1)

This module formalizes Theorem 1.1 of
`arXiv:2606.01105` (*Hardy Subspaces with Sparse Fourier Spectrum and Müntz Spaces* by Elias
Zikkos):

* `biorthogonalSeq`, `biorthogonalSeq_isBiorthogonal`, `eq_biorthogonalSeq_of_isBiorthogonal`:
  existence and uniqueness of the biorthogonal family $r_\Lambda = \{r_n\}_{n \in \mathbb{N}}
  \subset \overline{M_\Lambda}$ in $L^2(0, 1)$, via orthogonal projection onto
  $\overline{\mathrm{span}}\{t^{\lambda_k} : k \ne n\}$ and the positive Müntz distance bound
  from `MuntzGrowth`.
* `norm_biorthogonalSeq_le`: the subexponential bound
  $\|r_n\|_{L^2(0, 1)} \le \text{muntzNormBound}$.
* `muntzExtension`: the Dirichlet/power series $z \mapsto \sum_{n=0}^\infty \langle f, r_n
  \rangle_{L^2(0, 1)} z^{\lambda_n}$, shown to converge uniformly on compact subsets of
  $\mathbb{D}$ (`tendstoUniformlyOn_muntzExtension_isCompact`), to be analytic on $\mathbb{D}$
  (`analyticOnNhd_muntzExtension`), and when $f \in \overline{M_\Lambda}$, to represent $f$ on
  $(0, 1)$ (`muntzExtension_toLp_eq`).
* `eqOn_ball_of_ae_eq_Ioo`, `eqOn_ball_of_toLp_eq`: identity-theorem uniqueness on $\mathbb{D}$
  from a.e. equality on `(0, 1)`.
* `theorem_1_1_biorthogonal_system`: bundled statement of Theorem 1.1.

## Source correspondence

In `EliasZikkos2026HardyMuntzMay31.tex`:

* Section 1 (`\label{biorthogonalsystem}`, lines 137–149):
  `biorthogonalSeq`, `biorthogonalSeq_isBiorthogonal`, `eq_biorthogonalSeq_of_isBiorthogonal`,
  `muntzExtension`, `tendstoUniformlyOn_muntzExtension_isCompact`, `analyticOnNhd_muntzExtension`,
  `muntzExtension_toLp_eq`, `theorem_1_1_biorthogonal_system`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_01105

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Construction, Biorthogonality, Norm Bound, and Uniqueness -/

private noncomputable def muntzSpanWithout (Λ : ℕ → ℕ) (n : ℕ) : Submodule ℂ UnitIntervalL2 :=
  (Submodule.span ℂ (muntzMonomialLp '' (Λ '' {k : ℕ | k ≠ n}))).topologicalClosure

private lemma isClosed_muntzSpanWithout (Λ : ℕ → ℕ) (n : ℕ) :
    IsClosed (muntzSpanWithout Λ n : Set UnitIntervalL2) :=
  Submodule.isClosed_topologicalClosure _

private lemma muntzSpanWithout_le_muntzClosedSpanSeq (Λ : ℕ → ℕ) (n : ℕ) :
    muntzSpanWithout Λ n ≤ muntzClosedSpanSeq Λ := by
  refine Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono ?_))
  rintro _ ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

private noncomputable def biorthogonalResidual (Λ : ℕ → ℕ) (n : ℕ) : UnitIntervalL2 :=
  let : CompleteSpace (muntzSpanWithout Λ n) :=
    (isClosed_muntzSpanWithout Λ n).completeSpace_coe
  muntzMonomialLp (Λ n) - (muntzSpanWithout Λ n).starProjection (muntzMonomialLp (Λ n))

/-- Explicit construction of the unique biorthogonal family `r_Λ = {r_n}_{n ∈ ℕ}` in
$\overline{M_\Lambda}$ via orthogonal projection onto
$\overline{\mathrm{span}}\{t^{\lambda_k} : k \ne n\}$. -/
def biorthogonalSeq (Λ : ℕ → ℕ) (n : ℕ) : UnitIntervalL2 :=
  let d := biorthogonalResidual Λ n
  (((‖d‖ ^ 2 : ℝ) : ℂ)⁻¹) • d

private lemma biorthogonalSeq_eq (Λ : ℕ → ℕ) (n : ℕ) :
    biorthogonalSeq Λ n =
      (((‖biorthogonalResidual Λ n‖ ^ 2 : ℝ) : ℂ)⁻¹) • biorthogonalResidual Λ n :=
  rfl

private lemma biorthogonalResidual_mem_muntzClosedSpanSeq (Λ : ℕ → ℕ) (n : ℕ) :
    biorthogonalResidual Λ n ∈ muntzClosedSpanSeq Λ := by
  have : CompleteSpace (muntzSpanWithout Λ n) :=
    (isClosed_muntzSpanWithout Λ n).completeSpace_coe
  have hmem1 : muntzMonomialLp (Λ n) ∈ muntzClosedSpanSeq Λ :=
    muntzMonomialLp_apply_mem_muntzClosedSpanSeq Λ n
  have hmem2 : (muntzSpanWithout Λ n).starProjection (muntzMonomialLp (Λ n)) ∈
      muntzClosedSpanSeq Λ :=
    muntzSpanWithout_le_muntzClosedSpanSeq Λ n
      (Submodule.starProjection_apply_mem (muntzSpanWithout Λ n) (muntzMonomialLp (Λ n)))
  exact (muntzClosedSpanSeq Λ).sub_mem hmem1 hmem2

/-- Every element `biorthogonalSeq Λ n` lies in the closed span $\overline{M_\Lambda}$. -/
theorem biorthogonalSeq_mem_muntzClosedSpanSeq (Λ : ℕ → ℕ) (n : ℕ) :
    biorthogonalSeq Λ n ∈ muntzClosedSpanSeq Λ :=
  (muntzClosedSpanSeq Λ).smul_mem _ (biorthogonalResidual_mem_muntzClosedSpanSeq Λ n)

private lemma inner_biorthogonalResidual_ne (Λ : ℕ → ℕ) {n m : ℕ} (hmn : m ≠ n) :
    @inner ℂ UnitIntervalL2 _ (biorthogonalResidual Λ m) (muntzMonomialLp (Λ n)) = 0 := by
  have : CompleteSpace (muntzSpanWithout Λ m) :=
    (isClosed_muntzSpanWithout Λ m).completeSpace_coe
  have hmem : muntzMonomialLp (Λ n) ∈ muntzSpanWithout Λ m := by
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    exact ⟨Λ n, ⟨n, hmn.symm, rfl⟩, rfl⟩
  exact Submodule.starProjection_inner_eq_zero (muntzMonomialLp (Λ m)) (muntzMonomialLp (Λ n)) hmem

private lemma inner_biorthogonalResidual_self (Λ : ℕ → ℕ) (n : ℕ) :
    @inner ℂ UnitIntervalL2 _ (biorthogonalResidual Λ n) (muntzMonomialLp (Λ n)) =
      ((‖biorthogonalResidual Λ n‖ ^ 2 : ℝ) : ℂ) := by
  have : CompleteSpace (muntzSpanWithout Λ n) :=
    (isClosed_muntzSpanWithout Λ n).completeSpace_coe
  let p := (muntzSpanWithout Λ n).starProjection (muntzMonomialLp (Λ n))
  have hp_mem : p ∈ muntzSpanWithout Λ n := Submodule.starProjection_apply_mem _ _
  have hp_orth : @inner ℂ UnitIntervalL2 _ (biorthogonalResidual Λ n) p = 0 :=
    Submodule.starProjection_inner_eq_zero _ p hp_mem
  have hself : @inner ℂ UnitIntervalL2 _ (biorthogonalResidual Λ n) (biorthogonalResidual Λ n) =
      @inner ℂ UnitIntervalL2 _ (biorthogonalResidual Λ n) (muntzMonomialLp (Λ n)) := by
    have hd : biorthogonalResidual Λ n = muntzMonomialLp (Λ n) - p := rfl
    conv_lhs => rhs; rw [hd]
    rw [inner_sub_right, hp_orth, sub_zero]
  rw [← hself]
  simp [inner_self_eq_norm_sq_to_K]

private lemma norm_biorthogonalResidual_ge {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) (n : ℕ) :
    (muntzNormBound Λ n)⁻¹ ≤ ‖biorthogonalResidual Λ n‖ := by
  have : CompleteSpace (muntzSpanWithout Λ n) :=
    (isClosed_muntzSpanWithout Λ n).completeSpace_coe
  have hp_mem : (muntzSpanWithout Λ n).starProjection (muntzMonomialLp (Λ n)) ∈
      (Submodule.span ℂ (muntzMonomialLp '' (Λ '' {k : ℕ | k ≠ n}))).topologicalClosure :=
    Submodule.starProjection_apply_mem (muntzSpanWithout Λ n) (muntzMonomialLp (Λ n))
  exact dist_muntzMonomialLp_closedSpan_ge hΛ n hp_mem

private lemma norm_biorthogonalResidual_pos {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) (n : ℕ) :
    0 < ‖biorthogonalResidual Λ n‖ :=
  lt_of_lt_of_le (inv_pos.mpr (muntzNormBound_pos Λ n)) (norm_biorthogonalResidual_ge hΛ n)

/-- **Theorem 1.1, Biorthogonality**: under the Müntz condition, `biorthogonalSeq Λ` is a
biorthogonal family to $\{t^{\lambda_n}\}$ inside $\overline{M_\Lambda}$. -/
theorem biorthogonalSeq_isBiorthogonal {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) :
    IsBiorthogonalInMuntzSpan Λ (biorthogonalSeq Λ) := by
  refine ⟨biorthogonalSeq_mem_muntzClosedSpanSeq Λ, fun n m ↦ ?_⟩
  rw [biorthogonalSeq_eq, inner_smul_left, map_inv₀, Complex.conj_ofReal]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    rw [inner_biorthogonalResidual_self]
    have hpos : 0 < ‖biorthogonalResidual Λ m‖ := norm_biorthogonalResidual_pos hΛ m
    have hne : ((‖biorthogonalResidual Λ m‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos hpos 2).ne'
    exact inv_mul_cancel₀ hne
  · simp only [hmn, ↓reduceIte]
    rw [inner_biorthogonalResidual_ne Λ hmn, mul_zero]

/-- Subexponential norm bound `‖r_n‖_{L^2(0, 1)} ≤ muntzNormBound Λ n`. -/
theorem norm_biorthogonalSeq_le {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) (n : ℕ) :
    ‖biorthogonalSeq Λ n‖ ≤ muntzNormBound Λ n := by
  have hge : (muntzNormBound Λ n)⁻¹ ≤ ‖biorthogonalResidual Λ n‖ :=
    norm_biorthogonalResidual_ge hΛ n
  have hpos_inv : 0 < (muntzNormBound Λ n)⁻¹ := inv_pos.mpr (muntzNormBound_pos Λ n)
  have hpos_d : 0 < ‖biorthogonalResidual Λ n‖ := lt_of_lt_of_le hpos_inv hge
  rw [biorthogonalSeq_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  have hnorm_eq : (‖biorthogonalResidual Λ n‖ ^ 2)⁻¹ * ‖biorthogonalResidual Λ n‖ =
      ‖biorthogonalResidual Λ n‖⁻¹ := by
    field_simp [hpos_d.ne']
  rw [hnorm_eq]
  calc ‖biorthogonalResidual Λ n‖⁻¹
      ≤ ((muntzNormBound Λ n)⁻¹)⁻¹ := inv_anti₀ hpos_inv hge
    _ = muntzNormBound Λ n := inv_inv _

/-- Uniqueness of any biorthogonal family to $\{t^{\lambda_n}\}$ inside $\overline{M_\Lambda}$. -/
theorem eq_of_isBiorthogonalInMuntzSpan {Λ : ℕ → ℕ} {r r' : ℕ → UnitIntervalL2}
    (hr : IsBiorthogonalInMuntzSpan Λ r) (hr' : IsBiorthogonalInMuntzSpan Λ r') : r = r' := by
  funext m
  have hu_mem : r m - r' m ∈ muntzClosedSpanSeq Λ :=
    (muntzClosedSpanSeq Λ).sub_mem (hr.1 m) (hr'.1 m)
  have horth_gen : ∀ g ∈ muntzMonomialLp '' Set.range Λ,
      @inner ℂ UnitIntervalL2 _ (r m - r' m) g = 0 := by
    rintro g ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [inner_sub_left, hr.2 n m, hr'.2 n m, sub_self]
  have horth_span : ∀ q ∈ Submodule.span ℂ (muntzMonomialLp '' Set.range Λ),
      @inner ℂ UnitIntervalL2 _ (r m - r' m) q = 0 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx => exact horth_gen x hx
    | zero => exact inner_zero_right _
    | add x y _ _ ihx ihy => rw [inner_add_right, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [inner_smul_right, ihx, mul_zero]
  have horth_closed : ∀ v ∈ muntzClosedSpanSeq Λ,
      @inner ℂ UnitIntervalL2 _ (r m - r' m) v = 0 := by
    intro v hv
    let K : Set UnitIntervalL2 := {w | @inner ℂ UnitIntervalL2 _ (r m - r' m) w = 0}
    have hK_closed : IsClosed K :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hspan_sub : (Submodule.span ℂ (muntzMonomialLp '' Set.range Λ) : Set UnitIntervalL2) ⊆
        K := fun q hq ↦ horth_span q hq
    have hcl_sub :
        ((Submodule.span ℂ (muntzMonomialLp '' Set.range Λ)).topologicalClosure :
          Set UnitIntervalL2) ⊆ K := by
      rw [Submodule.topologicalClosure_coe]
      exact hK_closed.closure_subset_iff.mpr hspan_sub
    exact hcl_sub hv
  have hself : @inner ℂ UnitIntervalL2 _ (r m - r' m) (r m - r' m) = 0 :=
    horth_closed (r m - r' m) hu_mem
  exact sub_eq_zero.mp ((@inner_self_eq_zero ℂ UnitIntervalL2 _ _ _ (r m - r' m)).mp hself)

/-- Any biorthogonal sequence in $\overline{M_\Lambda}$ equals `biorthogonalSeq Λ`. -/
theorem eq_biorthogonalSeq_of_isBiorthogonal {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r) : r = biorthogonalSeq Λ :=
  eq_of_isBiorthogonalInMuntzSpan hr (biorthogonalSeq_isBiorthogonal hΛ)

/-- Norm bound for an arbitrary biorthogonal sequence in $\overline{M_\Lambda}$. -/
theorem norm_le_muntzNormBound_of_isBiorthogonal {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r) (n : ℕ) :
    ‖r n‖ ≤ muntzNormBound Λ n := by
  rw [eq_biorthogonalSeq_of_isBiorthogonal hΛ hr]
  exact norm_biorthogonalSeq_le hΛ n

/-! ### 2. Biorthogonal Analytic Extension on $\mathbb{D}$ and Compact Uniform Convergence -/

/-- The analytic extension series $f(z) = \sum_{n=0}^\infty \langle f, r_n \rangle_{L^2(0, 1)}
z^{\lambda_n}$ associated to a biorthogonal family `r` and $f \in L^2(0, 1)$. -/
@[expose] def muntzExtension (Λ : ℕ → ℕ) (r : ℕ → UnitIntervalL2) (f : UnitIntervalL2)
    (z : ℂ) : ℂ :=
  ∑' n : ℕ, @inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n

/-- Definitional unfolding of `muntzExtension`. -/
theorem muntzExtension_def (Λ : ℕ → ℕ) (r : ℕ → UnitIntervalL2) (f : UnitIntervalL2) (z : ℂ) :
    muntzExtension Λ r f z = ∑' n : ℕ, @inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n :=
  rfl

/-- Power-series coefficient sequence indexing `muntzExtension Λ r f` at every exponent `m : ℕ`. -/
@[expose] def muntzPowerCoeff (Λ : ℕ → ℕ) (r : ℕ → UnitIntervalL2) (f : UnitIntervalL2)
    (m : ℕ) : ℂ :=
  Function.extend Λ (fun n : ℕ ↦ @inner ℂ UnitIntervalL2 _ (r n) f) 0 m

@[simp]
theorem muntzPowerCoeff_apply {Λ : ℕ → ℕ} (hΛ : StrictMono Λ) (r : ℕ → UnitIntervalL2)
    (f : UnitIntervalL2) (n : ℕ) :
    muntzPowerCoeff Λ r f (Λ n) = @inner ℂ UnitIntervalL2 _ (r n) f :=
  hΛ.injective.extend_apply _ 0 n

/-- The extended coefficient sequence `muntzPowerCoeff` vanishes outside `Set.range Λ`. -/
theorem muntzPowerCoeff_eq_zero_of_notMem (Λ : ℕ → ℕ) (r : ℕ → UnitIntervalL2)
    (f : UnitIntervalL2) {m : ℕ} (hm : m ∉ Set.range Λ) :
    muntzPowerCoeff Λ r f m = 0 :=
  Function.extend_apply' (fun n : ℕ ↦ @inner ℂ UnitIntervalL2 _ (r n) f) (0 : ℕ → ℂ) m hm

private lemma exists_geom_bound_for_closedBall {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : UnitIntervalL2) (n : ℕ) {z : ℂ}, z ∈ Metric.closedBall (0 : ℂ) ρ →
        ‖@inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n‖ ≤
          (C * ‖f‖) * ((1 + ρ) / 2) ^ n := by
  let ε : ℝ := (1 / ρ - 1) / 2
  have hε : 0 < ε := by
    have h1 : 1 < 1 / ρ := (one_lt_div hρ0).mpr hρ1
    dsimp [ε]; linarith
  obtain ⟨C, hC, hbound⟩ := exists_muntzNormBound_le_mul_pow hΛ hε
  refine ⟨C, hC, fun f n z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have h_rn : ‖r n‖ ≤ C * (1 + ε) ^ Λ n :=
    (norm_le_muntzNormBound_of_isBiorthogonal hΛ hr n).trans (hbound n)
  have hinner : ‖@inner ℂ UnitIntervalL2 _ (r n) f‖ ≤ C * ‖f‖ * (1 + ε) ^ Λ n := by
    calc ‖@inner ℂ UnitIntervalL2 _ (r n) f‖
        ≤ ‖r n‖ * ‖f‖ := norm_inner_le_norm (r n) f
      _ ≤ (C * (1 + ε) ^ Λ n) * ‖f‖ := mul_le_mul_of_nonneg_right h_rn (norm_nonneg f)
      _ = C * ‖f‖ * (1 + ε) ^ Λ n := by ring
  have hpow_z : ‖z ^ Λ n‖ ≤ ρ ^ Λ n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hz (Λ n)
  have hmul_eq : (1 + ε) * ρ = (1 + ρ) / 2 := by
    dsimp [ε]
    field_simp [hρ0.ne']
    ring
  have hq0 : 0 ≤ (1 + ρ) / 2 := by linarith
  have hq1 : (1 + ρ) / 2 ≤ 1 := by linarith
  have hpow_le : ((1 + ρ) / 2) ^ Λ n ≤ ((1 + ρ) / 2) ^ n :=
    pow_le_pow_of_le_one hq0 hq1 (hΛ.1.id_le n)
  calc ‖@inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n‖
      = ‖@inner ℂ UnitIntervalL2 _ (r n) f‖ * ‖z ^ Λ n‖ := norm_mul _ _
    _ ≤ (C * ‖f‖ * (1 + ε) ^ Λ n) * ρ ^ Λ n :=
        mul_le_mul hinner hpow_z (norm_nonneg _) (by positivity)
    _ = (C * ‖f‖) * ((1 + ε) * ρ) ^ Λ n := by rw [mul_assoc, ← mul_pow]
    _ = (C * ‖f‖) * ((1 + ρ) / 2) ^ Λ n := by rw [hmul_eq]
    _ ≤ (C * ‖f‖) * ((1 + ρ) / 2) ^ n :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC.le (norm_nonneg f))

/-- Uniform convergence of `muntzExtension Λ r f` on any closed subdisk `‖z‖ ≤ ρ` (`0 ≤ ρ < 1`). -/
theorem tendstoUniformlyOn_muntzExtension_closedBall {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r) (f : UnitIntervalL2)
    {ρ : ℝ} (hρ1 : ρ < 1) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, @inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n)
      (muntzExtension Λ r f) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  let ρ' : ℝ := max ρ (1 / 2)
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le (by norm_num) (le_max_right ρ (1 / 2))
  have hρ'1 : ρ' < 1 := max_lt hρ1 (by norm_num)
  obtain ⟨C, hC, hbound⟩ := exists_geom_bound_for_closedBall hΛ hr hρ'0 hρ'1
  have hsumm : Summable fun n : ℕ ↦ (C * ‖f‖) * ((1 + ρ') / 2) ^ n :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left (C * ‖f‖)
  refine tendstoUniformlyOn_tsum_nat hsumm fun n z hz ↦ ?_
  have hz' : z ∈ Metric.closedBall (0 : ℂ) ρ' :=
    Metric.closedBall_subset_closedBall (le_max_left ρ (1 / 2)) hz
  exact hbound f n hz'

/-- Uniform convergence of `muntzExtension Λ r f` on every compact subset $K \subset \mathbb{D}$. -/
theorem tendstoUniformlyOn_muntzExtension_isCompact {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r) (f : UnitIntervalL2)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, @inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n)
      (muntzExtension Λ r f) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [tendstoUniformlyOn_empty]
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hlt : ‖z₀‖ < 1 := by
      have hz₀_ball := hK_sub hz₀
      rwa [Metric.mem_ball, dist_zero_right] at hz₀_ball
    have hsub : K ⊆ Metric.closedBall (0 : ℂ) ‖z₀‖ := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hmax hz
    exact (tendstoUniformlyOn_muntzExtension_closedBall hΛ hr f hlt).mono hsub

/-- Local uniform convergence of `muntzExtension Λ r f` on the open unit disk $\mathbb{D}$. -/
theorem tendstoLocallyUniformlyOn_muntzExtension {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r) (f : UnitIntervalL2) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, @inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n)
      (muntzExtension Λ r f) atTop (Metric.ball (0 : ℂ) 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  let ρ : ℝ := (‖z‖ + 1) / 2
  have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hunif := tendstoUniformlyOn_muntzExtension_closedBall hΛ hr f hρ1
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  refine ⟨Metric.ball (0 : ℂ) 1 ∩ Metric.ball (0 : ℂ) ρ,
    inter_mem_nhdsWithin (Metric.ball (0 : ℂ) 1) (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; exact hzρ)), ?_⟩
  filter_upwards [hunif ε hε] with N hN w hw
  exact hN w (Metric.ball_subset_closedBall hw.2)

/-- Summability of the defining series of `muntzExtension Λ r f z` for every $z \in \mathbb{D}$. -/
theorem summable_muntzExtension_term {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r) (f : UnitIntervalL2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ @inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  let ρ : ℝ := max ‖z‖ (1 / 2)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt hz (by norm_num)
  obtain ⟨C, _, hbound⟩ := exists_geom_bound_for_closedBall hΛ hr hρ0 hρ1
  have hsumm : Summable fun n : ℕ ↦ (C * ‖f‖) * ((1 + ρ) / 2) ^ n :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left (C * ‖f‖)
  refine Summable.of_norm_bounded hsumm fun n ↦ hbound f n ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_max_left _ _

/-- Analyticity of `muntzExtension Λ r f` on the open unit disk $\mathbb{D}$. -/
theorem analyticOnNhd_muntzExtension {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r) (f : UnitIntervalL2) :
    AnalyticOnNhd ℂ (muntzExtension Λ r f) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  let ρ : ℝ := (‖z‖ + 1) / 2
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hzρ : z ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [ρ]; linarith
  have hunif : TendstoUniformlyOn
      (fun N : ℕ ↦ fun w : ℂ ↦ ∑ n ∈ Finset.range N, @inner ℂ UnitIntervalL2 _ (r n) f * w ^ Λ n)
      (muntzExtension Λ r f) atTop (Metric.ball (0 : ℂ) ρ) :=
    (tendstoUniformlyOn_muntzExtension_closedBall hΛ hr f hρ1).mono Metric.ball_subset_closedBall
  have hdiff : DifferentiableOn ℂ (muntzExtension Λ r f) (Metric.ball (0 : ℂ) ρ) := by
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn ?_ Metric.isOpen_ball
    refine Eventually.of_forall fun N ↦ ?_
    have hd : Differentiable ℂ
        (fun w : ℂ ↦ ∑ n ∈ Finset.range N, @inner ℂ UnitIntervalL2 _ (r n) f * w ^ Λ n) :=
      fun w ↦ DifferentiableAt.fun_sum fun n _ ↦ (differentiableAt_id.pow (Λ n)).const_mul _
    exact hd.differentiableOn
  exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds hzρ)

/-- `muntzExtension Λ r f` admits the formal power series expansion
`ofScalars ℂ (muntzPowerCoeff Λ r f)` on the unit ball $\mathbb{D}$ around `0`. -/
theorem hasFPowerSeriesOnBall_muntzExtension {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r) (f : UnitIntervalL2) :
    HasFPowerSeriesOnBall (muntzExtension Λ r f)
      (FormalMultilinearSeries.ofScalars ℂ (muntzPowerCoeff Λ r f)) 0 1 where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    let ρ' : ℝ := max (ρ : ℝ) (1 / 2)
    have hρ'0 : 0 < ρ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hρ'1 : ρ' < 1 := max_lt hρ1 (by norm_num)
    obtain ⟨C, _, hbound⟩ := exists_geom_bound_for_closedBall hΛ hr hρ'0 hρ'1
    have hsumm_n : Summable fun n : ℕ ↦
        ‖@inner ℂ UnitIntervalL2 _ (r n) f * ((ρ : ℝ) : ℂ) ^ Λ n‖ := by
      have hs : Summable fun n : ℕ ↦ (C * ‖f‖) * ((1 + ρ') / 2) ^ n :=
        (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left (C * ‖f‖)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hbound f n ?_) hs
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ρ.coe_nonneg]
      exact le_max_left _ _
    have hsumm_m : Summable fun m : ℕ ↦
        ‖FormalMultilinearSeries.ofScalars ℂ (muntzPowerCoeff Λ r f) m‖ * (ρ : ℝ) ^ m := by
      rw [← hΛ.1.injective.summable_iff]
      · refine hsumm_n.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [FormalMultilinearSeries.ofScalars_norm, muntzPowerCoeff_apply hΛ.1,
          norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ρ.coe_nonneg]
      · intro m hm
        have hm_range : m ∉ Set.range Λ := hm
        simp [muntzPowerCoeff_eq_zero_of_notMem _ _ _ hm_range]
    exact (FormalMultilinearSeries.ofScalars ℂ (muntzPowerCoeff Λ r f)).le_radius_of_summable
      hsumm_m
  r_pos := zero_lt_one
  hasSum {z} hz := by
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hz
      exact Metric.mem_ball.mpr hz
    have hsum_n : HasSum (fun n : ℕ ↦ @inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n)
        (muntzExtension Λ r f z) :=
      (summable_muntzExtension_term hΛ hr f hz_ball).hasSum
    rw [zero_add]
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [← hΛ.1.injective.hasSum_iff (f := fun m : ℕ ↦ muntzPowerCoeff Λ r f m * z ^ m)]
    · refine hsum_n.congr_fun fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [muntzPowerCoeff_apply hΛ.1]
    · intro m hm
      rw [muntzPowerCoeff_eq_zero_of_notMem _ _ _ hm, zero_mul]

/-! ### 3. Representation in $L^2(0, 1)$ and Identity Principle on $\mathbb{D}$ -/

private lemma exists_finset_coeffs_of_mem_span (Λ : ℕ → ℕ) {Q : UnitIntervalL2}
    (hQ : Q ∈ Submodule.span ℂ (muntzMonomialLp '' Set.range Λ)) :
    ∃ (S : Finset ℕ) (a : ℕ → ℂ), Q = ∑ n ∈ S, a n • muntzMonomialLp (Λ n) := by
  classical
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hx
    refine ⟨{n}, fun _ ↦ 1, ?_⟩
    simp
  | zero => exact ⟨∅, fun _ ↦ 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Sx, ax, rfl⟩ := ihx
    obtain ⟨Sy, ay, rfl⟩ := ihy
    refine ⟨Sx ∪ Sy, fun n ↦ (if n ∈ Sx then ax n else 0) + (if n ∈ Sy then ay n else 0), ?_⟩
    have hfilx : (Sx ∪ Sy).filter (fun n ↦ n ∈ Sx) = Sx := by
      ext n; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    have hfily : (Sx ∪ Sy).filter (fun n ↦ n ∈ Sy) = Sy := by
      ext n; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    have hx_eq : ∑ n ∈ Sx, ax n • muntzMonomialLp (Λ n) =
        ∑ n ∈ Sx ∪ Sy, (if n ∈ Sx then ax n else 0) • muntzMonomialLp (Λ n) := by
      simp_rw [ite_smul, zero_smul, ← Finset.sum_filter, hfilx]
    have hy_eq : ∑ n ∈ Sy, ay n • muntzMonomialLp (Λ n) =
        ∑ n ∈ Sx ∪ Sy, (if n ∈ Sy then ay n else 0) • muntzMonomialLp (Λ n) := by
      simp_rw [ite_smul, zero_smul, ← Finset.sum_filter, hfily]
    rw [hx_eq, hy_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_smul]
  | smul c x _ ihx =>
    obtain ⟨S, a, rfl⟩ := ihx
    refine ⟨S, fun n ↦ c * a n, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul]

private lemma muntzExtension_finset_sum {Λ : ℕ → ℕ}
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    (S : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) :
    muntzExtension Λ r (∑ n ∈ S, a n • muntzMonomialLp (Λ n)) z =
      ∑ n ∈ S, a n * z ^ Λ n := by
  classical
  dsimp only [muntzExtension]
  have hinner : ∀ k : ℕ,
      @inner ℂ UnitIntervalL2 _ (r k) (∑ n ∈ S, a n • muntzMonomialLp (Λ n)) =
        if k ∈ S then a k else 0 := by
    intro k
    rw [inner_sum]
    have hterm : ∀ n ∈ S,
        @inner ℂ UnitIntervalL2 _ (r k) (a n • muntzMonomialLp (Λ n)) =
          if k = n then a n else 0 := by
      intro n _
      rw [inner_smul_right, hr.2 n k]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_single k (fun n _ hnk ↦ by simp [Ne.symm hnk])
        (fun hk' ↦ False.elim (hk' hk)) |>.trans (by simp)
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hkn : k ≠ n := fun h ↦ hk (h ▸ hn)
      simp [hkn]
  have heq : (fun k : ℕ ↦
      @inner ℂ UnitIntervalL2 _ (r k) (∑ n ∈ S, a n • muntzMonomialLp (Λ n)) * z ^ Λ k) =
      fun k : ℕ ↦ if k ∈ S then a k * z ^ Λ k else 0 := by
    funext k
    rw [hinner k]
    split_ifs <;> simp
  rw [heq, tsum_eq_sum (s := S) (f := fun k ↦ if k ∈ S then a k * z ^ Λ k else 0)
    fun k hk ↦ by simp [hk]]
  refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]

private lemma coeFn_finset_sum_muntzMonomialLp (Λ : ℕ → ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    ((∑ n ∈ S, a n • muntzMonomialLp (Λ n) : UnitIntervalL2) : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun t : ℝ ↦ ∑ n ∈ S, a n * (t : ℂ) ^ Λ n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    filter_upwards [ih,
      Lp.coeFn_add (a k • muntzMonomialLp (Λ k)) (∑ n ∈ S, a n • muntzMonomialLp (Λ n)),
      Lp.coeFn_smul (a k) (muntzMonomialLp (Λ k)),
      coeFn_muntzMonomialLp (Λ k)] with t ht1 ht2 ht3 ht4
    rw [ht2, Pi.add_apply, ht1, ht3, Pi.smul_apply, smul_eq_mul, ht4, muntzMonomial_apply]

private lemma exists_seq_span_tendsto {Λ : ℕ → ℕ} {f : UnitIntervalL2}
    (hf : f ∈ muntzClosedSpanSeq Λ) :
    ∃ Q : ℕ → UnitIntervalL2,
      (∀ m : ℕ, Q m ∈ Submodule.span ℂ (muntzMonomialLp '' Set.range Λ)) ∧
      Tendsto Q atTop (𝓝 f) := by
  rw [muntzClosedSpanSeq_def, muntzClosedSpan_def] at hf
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hf
  have hch : ∀ m : ℕ, ∃ q ∈ Submodule.span ℂ (muntzMonomialLp '' Set.range Λ),
      dist f q < 1 / ((m : ℝ) + 1) :=
    fun m ↦ hf (1 / ((m : ℝ) + 1)) (by positivity)
  choose Q hQ_mem hQ_dist using hch
  refine ⟨Q, hQ_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [dist_comm]
  refine (hQ_dist m).le.trans_lt ?_
  calc 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hm 1)
    _ < ε := hM

private lemma exists_norm_bound_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {Q : ℕ → E} {f : E} (hQ_lim : Tendsto Q atTop (𝓝 f)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖Q m‖ ≤ B := by
  have hnorm_lim : Tendsto (fun m : ℕ ↦ ‖Q m‖) atTop (𝓝 ‖f‖) := hQ_lim.norm
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hnorm_lim 1 zero_lt_one
  refine ⟨‖f‖ + 1 + ∑ k ∈ Finset.range M, ‖Q k‖, by
    have : 0 ≤ ∑ k ∈ Finset.range M, ‖Q k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [norm_nonneg f], fun m ↦ ?_⟩
  by_cases hm : m < M
  · have hle : ‖Q m‖ ≤ ∑ k ∈ Finset.range M, ‖Q k‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)
    linarith [norm_nonneg f]
  · push Not at hm
    have hd := hM m hm
    rw [Real.dist_eq] at hd
    have h1 : ‖Q m‖ - ‖f‖ ≤ |‖Q m‖ - ‖f‖| := le_abs_self _
    have hs : 0 ≤ ∑ k ∈ Finset.range M, ‖Q k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith

private lemma tendsto_muntzExtension_pointwise {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {Q : ℕ → UnitIntervalL2} {f : UnitIntervalL2} (hQ_lim : Tendsto Q atTop (𝓝 f))
    {B : ℝ} (hB : ∀ m : ℕ, ‖Q m‖ ≤ B) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ muntzExtension Λ r (Q m) (t : ℂ)) atTop
      (𝓝 (muntzExtension Λ r f (t : ℂ))) := by
  let ρ : ℝ := max t (1 / 2)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt ht.2 (by norm_num)
  obtain ⟨C, _, hbound⟩ := exists_geom_bound_for_closedBall hΛ hr hρ0 hρ1
  have hsumm : Summable fun n : ℕ ↦ (C * B) * ((1 + ρ) / 2) ^ n :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left (C * B)
  dsimp only [muntzExtension]
  refine tendsto_tsum_of_dominated_convergence hsumm (fun k ↦ ?_) ?_
  · have hcont : ContinuousAt (fun x : UnitIntervalL2 ↦ @inner ℂ UnitIntervalL2 _ (r k) x *
        (t : ℂ) ^ Λ k) f :=
      ((continuous_const.inner continuous_id).mul continuous_const).continuousAt
    exact hcont.tendsto.comp hQ_lim
  · refine Eventually.of_forall fun m k ↦ ?_
    have ht_cb : (t : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact le_max_left _ _
    calc ‖@inner ℂ UnitIntervalL2 _ (r k) (Q m) * (t : ℂ) ^ Λ k‖
        ≤ (C * ‖Q m‖) * ((1 + ρ) / 2) ^ k := hbound (Q m) k ht_cb
      _ ≤ (C * B) * ((1 + ρ) / 2) ^ k := by
          gcongr
          exact hB m

/-- If $f \in \overline{M_\Lambda}$, then its analytic extension `muntzExtension Λ r f` agrees
almost everywhere on `(0, 1)` with `f`. -/
theorem muntzExtension_ae_eq_of_mem {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : UnitIntervalL2} (hf : f ∈ muntzClosedSpanSeq Λ) :
    (f : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun t : ℝ ↦ muntzExtension Λ r f (t : ℂ) := by
  obtain ⟨Q, hQ_mem, hQ_lim⟩ := exists_seq_span_tendsto hf
  obtain ⟨B, _, hB⟩ := exists_norm_bound_of_tendsto hQ_lim
  have hQ_in_meas : TendstoInMeasure unitIntervalMeasure
      (fun m : ℕ ↦ (Q m : ℝ → ℂ)) atTop (f : ℝ → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hQ_lim
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hQ_in_meas.exists_seq_tendsto_ae
  have hQ_ae_ext : ∀ m : ℕ, (Q m : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun t : ℝ ↦ muntzExtension Λ r (Q m) (t : ℂ) := by
    intro m
    obtain ⟨S, a, hQm⟩ := exists_finset_coeffs_of_mem_span Λ (hQ_mem m)
    filter_upwards [coeFn_finset_sum_muntzMonomialLp Λ S a] with t ht
    rw [hQm, ht, muntzExtension_finset_sum hr S a (t : ℂ)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ_ae, ae_all_iff.mpr hQ_ae_ext] with
    t ht hlim_Q hae_Q
  have hlim_sub1 : Tendsto (fun m : ℕ ↦ muntzExtension Λ r (Q (φ m)) (t : ℂ)) atTop
      (𝓝 ((f : ℝ → ℂ) t)) :=
    hlim_Q.congr fun m ↦ hae_Q (φ m)
  have hlim_sub2 : Tendsto (fun m : ℕ ↦ muntzExtension Λ r (Q (φ m)) (t : ℂ)) atTop
      (𝓝 (muntzExtension Λ r f (t : ℂ))) :=
    (tendsto_muntzExtension_pointwise hΛ hr hQ_lim hB ht).comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique hlim_sub1 hlim_sub2

/-- For $f \in \overline{M_\Lambda}$, the restriction of `muntzExtension Λ r f` to `(0, 1)` belongs
to $L^2(0, 1)$. -/
theorem muntzExtension_memLp {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : UnitIntervalL2} (hf : f ∈ muntzClosedSpanSeq Λ) :
    MemLp (fun t : ℝ ↦ muntzExtension Λ r f (t : ℂ)) 2 unitIntervalMeasure :=
  (Lp.memLp f).ae_eq (muntzExtension_ae_eq_of_mem hΛ hr hf)

/-- For $f \in \overline{M_\Lambda}$, `muntzExtension Λ r f` restricts to $f$ in $L^2(0, 1)$. -/
theorem muntzExtension_toLp_eq {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : UnitIntervalL2} (hf : f ∈ muntzClosedSpanSeq Λ) :
    (muntzExtension_memLp hΛ hr hf).toLp (fun t : ℝ ↦ muntzExtension Λ r f (t : ℂ)) = f := by
  refine Lp.ext ?_
  filter_upwards [(muntzExtension_memLp hΛ hr hf).coeFn_toLp,
    muntzExtension_ae_eq_of_mem hΛ hr hf] with t ht1 ht2
  rw [ht1, ht2]

/-- Every $f \in \overline{M_\Lambda}$ has its analytic extension `muntzExtension Λ r f` inside
$\overline{M_\Lambda}(\mathbb{D})$. -/
theorem muntzExtension_mem_muntzAnalyticSpace {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : UnitIntervalL2} (hf : f ∈ muntzClosedSpanSeq Λ) :
    muntzExtension Λ r f ∈ muntzAnalyticSpace Λ := by
  refine ⟨analyticOnNhd_muntzExtension hΛ hr f, muntzExtension_memLp hΛ hr hf, ?_⟩
  rwa [muntzExtension_toLp_eq hΛ hr hf]

/-- **Identity Principle on $\mathbb{D}$ from a.e. equality on `(0, 1)`**: if two analytic
functions on $\mathbb{D}$ agree almost everywhere on `(0, 1)`, they agree everywhere on
$\mathbb{D}$. -/
theorem eqOn_ball_of_ae_eq_Ioo {g₁ g₂ : ℂ → ℂ}
    (hg₁ : AnalyticOnNhd ℂ g₁ (Metric.ball (0 : ℂ) 1))
    (hg₂ : AnalyticOnNhd ℂ g₂ (Metric.ball (0 : ℂ) 1))
    (hae : (fun t : ℝ ↦ g₁ (t : ℂ)) =ᵐ[unitIntervalMeasure] fun t : ℝ ↦ g₂ (t : ℂ)) :
    Set.EqOn g₁ g₂ (Metric.ball (0 : ℂ) 1) := by
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), g₁ z = g₂ z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV_nhds, hV_sub⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let δ : ℝ := min ε (1 / 4)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    let J : Set ℝ := Set.Ioo (1 / 2 : ℝ) (1 / 2 + δ)
    have hJ_sub : J ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ by
      have h1 : δ ≤ 1 / 4 := min_le_right _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hJ_pos : 0 < unitIntervalMeasure J := by
      rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr hJ_sub]
      simp [J, Real.volume_Ioo, hδ]
    have h_not_ae : ¬ (∀ᵐ t ∂unitIntervalMeasure, t ∉ J) := by
      intro h0
      have hm : unitIntervalMeasure J = 0 := by
        rw [ae_iff] at h0
        have hset : {a : ℝ | ¬ a ∉ J} = J := by
          ext x; simp only [Set.mem_ofPred_eq, not_not]
        rwa [hset] at h0
      exact hJ_pos.ne' hm
    have h_exists : ∃ t : ℝ, t ∈ J ∧ g₁ (t : ℂ) = g₂ (t : ℂ) := by
      by_contra hnone
      push Not at hnone
      exact h_not_ae (hae.mono fun t ht hmem ↦ hnone t hmem ht)
    obtain ⟨t, htJ, hteq⟩ := h_exists
    have hne : (t : ℂ) ≠ ((1 / 2 : ℝ) : ℂ) := fun h ↦ by
      have : t = 1 / 2 := Complex.ofReal_injective h
      linarith [htJ.1]
    have hball_t : (t : ℂ) ∈ Metric.ball ((1 / 2 : ℝ) : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr htJ.1)]
      have hle : δ ≤ ε := min_le_left _ _
      linarith [htJ.2]
    exact ⟨(t : ℂ), hV_sub ⟨hball hball_t, hne⟩, hteq⟩
  refine hg₁.eqOn_of_preconnected_of_frequently_eq hg₂ (convex_ball (0 : ℂ) 1).isPreconnected
    ?_ hfreq
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- Identity principle on $\mathbb{D}$ from equality in `UnitIntervalL2`. -/
theorem eqOn_ball_of_toLp_eq {g₁ g₂ : ℂ → ℂ}
    (hg₁ : AnalyticOnNhd ℂ g₁ (Metric.ball (0 : ℂ) 1))
    (hg₂ : AnalyticOnNhd ℂ g₂ (Metric.ball (0 : ℂ) 1))
    (h1 : MemLp (fun t : ℝ ↦ g₁ (t : ℂ)) 2 unitIntervalMeasure)
    (h2 : MemLp (fun t : ℝ ↦ g₂ (t : ℂ)) 2 unitIntervalMeasure)
    (hlp : h1.toLp (fun t : ℝ ↦ g₁ (t : ℂ)) = h2.toLp (fun t : ℝ ↦ g₂ (t : ℂ))) :
    Set.EqOn g₁ g₂ (Metric.ball (0 : ℂ) 1) := by
  refine eqOn_ball_of_ae_eq_Ioo hg₁ hg₂ ?_
  have hfn : (h1.toLp (fun s : ℝ ↦ g₁ (s : ℂ)) : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      (h2.toLp (fun s : ℝ ↦ g₂ (s : ℂ)) : ℝ → ℂ) := by
    rw [hlp]
  filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp, hfn] with t ht1 ht2 ht3
  rw [← ht1, ht3, ht2]

/-- **Theorem 1.1**:
Let $\Lambda = \{\lambda_n\}_{n=0}^\infty \subset \mathbb{N}$ be a strictly increasing sequence
of positive integers satisfying the Müntz condition
$\sum_{n=0}^\infty \frac{1}{\lambda_n} < \infty$.
Then there exists a unique biorthogonal family $r_\Lambda = \{r_n\}_{n \in \mathbb{N}} \subset
\overline{M_\Lambda}$ to $\{t^{\lambda_n}\}$ in $\overline{M_\Lambda}$, and every
$f \in \overline{M_\Lambda}$ extends analytically to $\mathbb{D}$ (so its extension belongs to
$\overline{M_\Lambda}(\mathbb{D})$) via
$$
  f(z) = \sum_{n=0}^\infty \langle f, r_n \rangle_{L^2(0, 1)} z^{\lambda_n},
$$
converging uniformly on every compact subset of $\mathbb{D}$. -/
theorem theorem_1_1_biorthogonal_system {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) :
    ∃ r : ℕ → UnitIntervalL2,
      IsBiorthogonalInMuntzSpan Λ r ∧
      (∀ r' : ℕ → UnitIntervalL2, IsBiorthogonalInMuntzSpan Λ r' → r' = r) ∧
      ∀ f ∈ muntzClosedSpanSeq Λ,
        ∃ F : ℂ → ℂ,
          F ∈ muntzAnalyticSpace Λ ∧
          (∃ hF : MemLp (fun t : ℝ ↦ F (t : ℂ)) 2 unitIntervalMeasure,
            hF.toLp (fun t : ℝ ↦ F (t : ℂ)) = f) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1,
            F z = ∑' n : ℕ, @inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n) ∧
          (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
            TendstoUniformlyOn
              (fun N : ℕ ↦ fun z : ℂ ↦
                ∑ n ∈ Finset.range N, @inner ℂ UnitIntervalL2 _ (r n) f * z ^ Λ n)
              F atTop K) := by
  refine ⟨biorthogonalSeq Λ, biorthogonalSeq_isBiorthogonal hΛ,
    fun r' hr' ↦ eq_biorthogonalSeq_of_isBiorthogonal hΛ hr', fun f hf ↦ ?_⟩
  refine ⟨muntzExtension Λ (biorthogonalSeq Λ) f,
    muntzExtension_mem_muntzAnalyticSpace hΛ (biorthogonalSeq_isBiorthogonal hΛ) hf,
    ⟨muntzExtension_memLp hΛ (biorthogonalSeq_isBiorthogonal hΛ) hf,
      muntzExtension_toLp_eq hΛ (biorthogonalSeq_isBiorthogonal hΛ) hf⟩,
    fun z _ ↦ rfl, fun K hK hK_sub ↦
      tendstoUniformlyOn_muntzExtension_isCompact hΛ (biorthogonalSeq_isBiorthogonal hΛ) f
        hK hK_sub⟩

end Papers.arxiv_2606_01105

end
