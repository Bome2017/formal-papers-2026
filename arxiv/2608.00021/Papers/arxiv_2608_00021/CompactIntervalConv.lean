module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ceren Özden, Arran Fernandez,
   "Unique axiomatisation of fractional integral operators on the real line",
   arXiv:2608.00021 (v1), https://arxiv.org/abs/2608.00021. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.Convolution.Titchmarsh.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2608_00021.Preliminaries

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Convolution and Riemann–Liouville Operators on the Compact Interval $[0, 1]$

This module formalizes the compact-interval operator framework and intermediate Steps 1–5 of
Cartwright and McMullen's uniqueness proof for *Unique axiomatisation of fractional integral
operators on the real line* by Ceren Özden and Arran Fernandez (`arXiv:2608.00021v1`, Sections 3
and 4) inside `Papers.«arxiv-2608.00021»` under standard Lean axioms:

1. **Ambient kernel algebra $A = L^1([0, 1])$ and function spaces $E$**: causal Laplace
   convolution product `convMulLp` and convolution powers `convPowLp` on
   `Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))`, Riemann–Liouville $L^1$ kernels `rlKernelLp`,
   zero-extension `extendZeroCont` for $E = C([0, 1], \mathbb{C})$, and embeddings into
   $L^1([0, 1])$ from $C([0, 1], \mathbb{C})$ and $L^p([0, 1], \mathbb{C})$ for all
   $1 \le p \le \infty$.
2. **Bounded convolution operators (Facts 1 and 2)**: `laplaceConvOpCont` on
   `C(Icc (0 : ℝ) 1, ℂ)` and `laplaceConvOpLp p` on `Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))`
   ($1 \le p \le \infty$), operator norm bounds $\|R_g\| \le \|g\|_{L^1}$, continuous linear maps
   `laplaceConvOpContCLM` and `laplaceConvOpLpCLM`, and multiplicative compatibility
   $R_{g_1 * g_2} = R_{g_1} \circ R_{g_2}$.
3. **Riemann–Liouville fractional integral operators on $[0, 1]$**: `rlIntegralZeroOpCont` and
   `rlIntegralZeroOpLp`, first-order integral evaluation, semigroup law
   $I_0^\alpha \circ I_0^\beta = I_0^{\alpha + \beta}$, positivity, and operator-norm continuity on
   $(0, \infty)$.
4. **Injectivity and commutation (Facts 3, 4, and 5)**: injectivity of $R_g$ whenever the
   initial-vanishing length of $\|g\|$ on $(0, 1)$ is zero, injectivity of $g \mapsto R_g$, and
   commutation of any operator commuting with $I_0^1$ with $R_g$ for all $g \in L^1([0, 1])$ via
   polynomial approximation and Stone–Weierstrass density.

## Main declarations

- `Papers.«arxiv-2608.00021».extendZeroCont`, `Papers.«arxiv-2608.00021».convMulLp`,
  `Papers.«arxiv-2608.00021».convPowLp`, `Papers.«arxiv-2608.00021».rlKernelLp`
- `Papers.«arxiv-2608.00021».laplaceConvOpCont`, `Papers.«arxiv-2608.00021».laplaceConvOpContCLM`,
  `Papers.«arxiv-2608.00021».norm_laplaceConvOpCont_le`
- `Papers.«arxiv-2608.00021».laplaceConvOpLp`, `Papers.«arxiv-2608.00021».laplaceConvOpLpCLM`,
  `Papers.«arxiv-2608.00021».norm_laplaceConvOpLp_le`
- `Papers.«arxiv-2608.00021».rlIntegralZeroOpCont`,
  `Papers.«arxiv-2608.00021».rlIntegralZeroOpCont_comp`,
  `Papers.«arxiv-2608.00021».continuousOn_rlIntegralZeroOpCont`
- `Papers.«arxiv-2608.00021».rlIntegralZeroOpLp`,
  `Papers.«arxiv-2608.00021».rlIntegralZeroOpLp_comp`,
  `Papers.«arxiv-2608.00021».continuousOn_rlIntegralZeroOpLp`
- `Papers.«arxiv-2608.00021».injective_laplaceConvOpCont_of_initialZeroLen_eq_zero`,
  `Papers.«arxiv-2608.00021».injective_laplaceConvOpLp_of_initialZeroLen_eq_zero`,
  `Papers.«arxiv-2608.00021».injective_laplaceConvOpCont`,
  `Papers.«arxiv-2608.00021».injective_laplaceConvOpLp`,
  `Papers.«arxiv-2608.00021».commute_laplaceConvOpCont_of_commute_rlIntegralZeroOpCont_one`,
  `Papers.«arxiv-2608.00021».commute_laplaceConvOpLp_of_commute_rlIntegralZeroOpLp_one`

## Source correspondence

- `arXiv:2608.00021v1`, Section 3 (`\label{Sec:CMstructure}`, `\label{Thm:CMorig}`, Facts 1–5):
  `laplaceConvOpCont`, `laplaceConvOpLp`, `norm_laplaceConvOpCont_le`, `norm_laplaceConvOpLp_le`,
  `laplaceConvOpContCLM`, `laplaceConvOpLpCLM`,
  `injective_laplaceConvOpCont_of_initialZeroLen_eq_zero`,
  `injective_laplaceConvOpLp_of_initialZeroLen_eq_zero`, `injective_laplaceConvOpCont`,
  `injective_laplaceConvOpLp`,
  `commute_laplaceConvOpCont_of_commute_rlIntegralZeroOpCont_one`,
  `commute_laplaceConvOpLp_of_commute_rlIntegralZeroOpLp_one`.
- `arXiv:2608.00021v1`, Section 4 (`\label{Sec:nopos}`, extension to $1 \le p \le \infty$):
  `laplaceConvOpLp` and all Facts 1–5 proved uniformly for all `p : ℝ≥0∞` with `[Fact (1 ≤ p)]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open ContinuousLinearMap Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ComplexOrder ENNReal NNReal Topology

/-! ### Extensions, Embeddings, and the Convolution Algebra $A = L^1([0, 1])$ -/

private lemma ae_eq_Icc_of_ae_eq_Ioo {u v : ℝ → ℂ}
    (h : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) :
    u =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] v := by
  rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Zero extension of a continuous function $f \in C([0, 1], \mathbb{C})$ from $[0, 1]$ to
$\mathbb{R}$. -/
def extendZeroCont (f : C(Icc (0 : ℝ) 1, ℂ)) : ℝ → ℂ :=
  fun x ↦ if hx : x ∈ Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0

lemma extendZeroCont_def (f : C(Icc (0 : ℝ) 1, ℂ)) :
    extendZeroCont f = fun x ↦ if hx : x ∈ Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0 := by
  unfold extendZeroCont; rfl

@[simp, grind =]
theorem extendZeroCont_apply_mem (f : C(Icc (0 : ℝ) 1, ℂ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    extendZeroCont f x = f ⟨x, hx⟩ := by
  rw [extendZeroCont_def]; exact dite_eq_left hx

@[simp, grind =]
theorem extendZeroCont_apply_notMem (f : C(Icc (0 : ℝ) 1, ℂ)) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    extendZeroCont f x = 0 := by
  rw [extendZeroCont_def]; exact dite_eq_right hx

/-- `extendZeroCont f` is continuous on $[0, 1]$. -/
theorem continuousOn_extendZeroCont (f : C(Icc (0 : ℝ) 1, ℂ)) :
    ContinuousOn (extendZeroCont f) (Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun x ↦ (extendZeroCont_apply_mem f x.2).symm

/-- Pointwise norm bound `‖extendZeroCont f x‖ ≤ ‖f‖` for $x \in [0, 1]$. -/
theorem norm_extendZeroCont_le (f : C(Icc (0 : ℝ) 1, ℂ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖extendZeroCont f x‖ ≤ ‖f‖ := by
  rw [extendZeroCont_apply_mem f hx]; exact f.norm_coe_le_norm ⟨x, hx⟩

/-- Integrability of `extendZeroCont f` on $[0, 1]$. -/
theorem integrableOn_extendZeroCont_Icc (f : C(Icc (0 : ℝ) 1, ℂ)) :
    IntegrableOn (extendZeroCont f) (Icc (0 : ℝ) 1) volume :=
  (continuousOn_extendZeroCont f).integrableOn_Icc

/-- Integrability of `extendZeroCont f` on $(0, 1)$. -/
theorem integrableOn_extendZeroCont_Ioo (f : C(Icc (0 : ℝ) 1, ℂ)) :
    IntegrableOn (extendZeroCont f) (Ioo (0 : ℝ) 1) volume :=
  IntegrableOn.mono_set (integrableOn_extendZeroCont_Icc f) Ioo_subset_Icc_self

/-- `MemLp` membership of `extendZeroCont f` in $L^p([0, 1])$ for every $p \in [1, \infty]$. -/
theorem memLp_extendZeroCont_Icc (p : ℝ≥0∞) (f : C(Icc (0 : ℝ) 1, ℂ)) :
    MemLp (extendZeroCont f) p (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine MemLp.of_bound ((continuousOn_extendZeroCont f).aestronglyMeasurable measurableSet_Icc)
    ‖f‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact norm_extendZeroCont_le f hx

/-- Canonical embedding of $C([0, 1], \mathbb{C})$ into $L^1([0, 1])$. -/
def toLpOneUnitOfCont (f : C(Icc (0 : ℝ) 1, ℂ)) :
    Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_extendZeroCont_Icc 1 f).toLp (extendZeroCont f)

lemma toLpOneUnitOfCont_def (f : C(Icc (0 : ℝ) 1, ℂ)) :
    toLpOneUnitOfCont f = (memLp_extendZeroCont_Icc 1 f).toLp (extendZeroCont f) := by
  rw [toLpOneUnitOfCont]

/-- Almost-everywhere agreement of `toLpOneUnitOfCont f` with `extendZeroCont f` on $[0, 1]$. -/
theorem toLpOneUnitOfCont_ae_eq (f : C(Icc (0 : ℝ) 1, ℂ)) :
    (toLpOneUnitOfCont f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] extendZeroCont f := by
  rw [toLpOneUnitOfCont_def]; exact MemLp.coeFn_toLp _

/-- Canonical inclusion of $L^p([0, 1])$ into $L^1([0, 1])$ for $1 \le p \le \infty$. -/
def toLpOneUnitOfLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  ((Lp.memLp f).mono_exponent Fact.out).toLp (f : ℝ → ℂ)

lemma toLpOneUnitOfLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    toLpOneUnitOfLp p f = ((Lp.memLp f).mono_exponent Fact.out).toLp (f : ℝ → ℂ) := by
  rw [toLpOneUnitOfLp]

/-- Almost-everywhere agreement of `toLpOneUnitOfLp p f` with `f` on $[0, 1]$. -/
theorem toLpOneUnitOfLp_ae_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    (toLpOneUnitOfLp p f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (f : ℝ → ℂ) := by
  rw [toLpOneUnitOfLp_def]; exact MemLp.coeFn_toLp _

/-- The constant function $1$ in $C([0, 1], \mathbb{C})$. -/
def constOneCont : C(Icc (0 : ℝ) 1, ℂ) := ContinuousMap.const _ 1

lemma constOneCont_def : constOneCont = ContinuousMap.const _ 1 := by rw [constOneCont]

@[simp, grind =]
theorem constOneCont_apply (x : Icc (0 : ℝ) 1) : constOneCont x = 1 := by
  rw [constOneCont_def]; rfl

/-- The constant function $1$ in $L^p([0, 1])$. -/
def constOneLp (p : ℝ≥0∞) : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_const (1 : ℂ)).toLp (fun _ : ℝ ↦ (1 : ℂ))

lemma constOneLp_def (p : ℝ≥0∞) :
    constOneLp p = (memLp_const (1 : ℂ)).toLp (fun _ : ℝ ↦ (1 : ℂ)) := by
  rw [constOneLp]

/-- Almost-everywhere agreement of `constOneLp p` with `1` on $[0, 1]$. -/
theorem constOneLp_ae_eq (p : ℝ≥0∞) :
    (constOneLp p : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ 1 := by
  rw [constOneLp_def]; exact MemLp.coeFn_toLp _

private lemma norm_lpOne_eq_integral_Icc (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖g‖ = ∫ t in Icc (0 : ℝ) 1, ‖(g : ℝ → ℂ) t‖ :=
  L1.norm_eq_integral_norm g

private lemma norm_lpOne_eq_integral_Ioo (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖g‖ = ∫ t in Ioo (0 : ℝ) 1, ‖(g : ℝ → ℂ) t‖ := by
  rw [norm_lpOne_eq_integral_Icc, setIntegral_congr_set Ioo_ae_eq_Icc.symm]

private lemma integrableOn_lpOne_Ioo (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntegrableOn (g : ℝ → ℂ) (Ioo (0 : ℝ) 1) volume :=
  IntegrableOn.mono_set ((Lp.memLp g).integrable le_rfl) Ioo_subset_Icc_self

private lemma laplaceConv_eq_of_ae_eq_Icc {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (hf : f₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    laplaceConv f₁ g₁ x = laplaceConv f₂ g₂ x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · simp
  · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
      laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le]
    have hf_ind : (Icc (0 : ℝ) 1).indicator f₁ =ᵐ[volume] (Icc (0 : ℝ) 1).indicator f₂ :=
      (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp hf
    have hg_ind : (Icc (0 : ℝ) 1).indicator g₁ =ᵐ[volume] (Icc (0 : ℝ) 1).indicator g₂ :=
      (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp hg
    have hf_sub : (fun y ↦ (Icc (0 : ℝ) 1).indicator f₁ (x - y)) =ᵐ[volume]
        fun y ↦ (Icc (0 : ℝ) 1).indicator f₂ (x - y) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hf_ind
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hf_sub, hg_ind] with y hfy hgy hy
    have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans hx.2⟩
    have hxy_mem : x - y ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hy.2.le, (sub_le_self x hy.1.le).trans hx.2⟩
    calc f₁ (x - y) * g₁ y
        = (Icc (0 : ℝ) 1).indicator f₁ (x - y) * (Icc (0 : ℝ) 1).indicator g₁ y := by
          rw [indicator_of_mem hxy_mem, indicator_of_mem hy_mem]
      _ = (Icc (0 : ℝ) 1).indicator f₂ (x - y) * (Icc (0 : ℝ) 1).indicator g₂ y := by
          rw [hfy, hgy]
      _ = f₂ (x - y) * g₂ y := by
          rw [indicator_of_mem hxy_mem, indicator_of_mem hy_mem]

private lemma ae_integrableOn_laplaceConv_integrand {u v : ℝ → ℂ}
    (hu : IntegrableOn u (Ioo (0 : ℝ) 1) volume) (hv : IntegrableOn v (Ioo (0 : ℝ) 1) volume) :
    ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 →
      IntegrableOn (fun y ↦ u y * v (x - y)) (Ioo 0 x) volume := by
  let U : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator u
  let V : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator v
  have hU : Integrable U volume := (integrable_indicator_iff measurableSet_Ioo).mpr hu
  have hV : Integrable V volume := (integrable_indicator_iff measurableSet_Ioo).mpr hv
  filter_upwards [hU.ae_convolution_exists (mul ℝ ℂ) hV] with x hx hx_mem
  refine (hx.integrableOn).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
  have hy_mem : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hx_mem.2⟩
  have hxy_mem : x - y ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hy.2, (sub_lt_self x hy.1).trans_le hx_mem.2⟩
  simp [U, V, indicator_of_mem hy_mem, indicator_of_mem hxy_mem]

/-- Causal Laplace convolution product on $A = L^1([0, 1])$. -/
def convMulLp (g₁ g₂ : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_posConvolution_mul_complex_Icc le_rfl (Lp.memLp g₁)
    ((Lp.memLp g₂).integrable le_rfl)).toLp (laplaceConv (g₁ : ℝ → ℂ) (g₂ : ℝ → ℂ))

lemma convMulLp_def (g₁ g₂ : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp g₁ g₂ = (memLp_posConvolution_mul_complex_Icc le_rfl (Lp.memLp g₁)
      ((Lp.memLp g₂).integrable le_rfl)).toLp (laplaceConv (g₁ : ℝ → ℂ) (g₂ : ℝ → ℂ)) := by
  rw [convMulLp]

/-- Almost-everywhere evaluation of `convMulLp g₁ g₂` on $[0, 1]$. -/
theorem convMulLp_ae_eq (g₁ g₂ : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    (convMulLp g₁ g₂ : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      laplaceConv (g₁ : ℝ → ℂ) (g₂ : ℝ → ℂ) := by
  rw [convMulLp_def]; exact MemLp.coeFn_toLp _

/-- Commutativity of `convMulLp` on $L^1([0, 1])$. -/
theorem convMulLp_comm (g₁ g₂ : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp g₁ g₂ = convMulLp g₂ g₁ := by
  ext1
  filter_upwards [convMulLp_ae_eq g₁ g₂, convMulLp_ae_eq g₂ g₁] with x h1 h2
  rw [h1, h2, laplaceConv_comm]

/-- Associativity of `convMulLp` on $L^1([0, 1])$. -/
theorem convMulLp_assoc (g₁ g₂ g₃ : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp (convMulLp g₁ g₂) g₃ = convMulLp g₁ (convMulLp g₂ g₃) := by
  ext1
  refine ae_eq_Icc_of_ae_eq_Ioo ?_
  have h1 : (convMulLp (convMulLp g₁ g₂) g₃ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      laplaceConv (laplaceConv (g₁ : ℝ → ℂ) (g₂ : ℝ → ℂ)) (g₃ : ℝ → ℂ) := by
    have hae := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (convMulLp_ae_eq (convMulLp g₁ g₂) g₃)
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    exact hx.trans (laplaceConv_eq_of_ae_eq_Icc (convMulLp_ae_eq g₁ g₂) EventuallyEq.rfl
      (Ioo_subset_Icc_self hx_mem))
  have h2 : (convMulLp g₁ (convMulLp g₂ g₃) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      laplaceConv (g₁ : ℝ → ℂ) (laplaceConv (g₂ : ℝ → ℂ) (g₃ : ℝ → ℂ)) := by
    have hae := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (convMulLp_ae_eq g₁ (convMulLp g₂ g₃))
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    exact hx.trans (laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (convMulLp_ae_eq g₂ g₃)
      (Ioo_subset_Icc_self hx_mem))
  exact h1.trans ((posConvolution_mul_complex_assoc_ae_Ioo (integrableOn_lpOne_Ioo g₁)
    (integrableOn_lpOne_Ioo g₂) (integrableOn_lpOne_Ioo g₃)).trans h2.symm)

@[simp]
theorem convMulLp_zero_left (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp 0 g = 0 := by
  ext1
  filter_upwards [convMulLp_ae_eq 0 g, Lp.coeFn_zero ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)),
    ae_restrict_mem measurableSet_Icc] with x hx hz hx_mem
  rw [hx, hz, Pi.zero_apply,
    laplaceConv_eq_of_ae_eq_Icc (Lp.coeFn_zero ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
      EventuallyEq.rfl hx_mem]
  simp

@[simp]
theorem convMulLp_zero_right (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp g 0 = 0 := by rw [convMulLp_comm, convMulLp_zero_left]

theorem convMulLp_add_left (g₁ g₂ h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp (g₁ + g₂) h = convMulLp g₁ h + convMulLp g₂ h := by
  ext1
  have hsum := Lp.coeFn_add g₁ g₂
  have hrhs := Lp.coeFn_add (convMulLp g₁ h) (convMulLp g₂ h)
  have hint1 := (ae_restrict_iff' measurableSet_Icc).mpr
    (ae_integrableOn_laplaceConv_integrand (integrableOn_lpOne_Ioo g₁) (integrableOn_lpOne_Ioo h))
  have hint2 := (ae_restrict_iff' measurableSet_Icc).mpr
    (ae_integrableOn_laplaceConv_integrand (integrableOn_lpOne_Ioo g₂) (integrableOn_lpOne_Ioo h))
  filter_upwards [convMulLp_ae_eq (g₁ + g₂) h, convMulLp_ae_eq g₁ h, convMulLp_ae_eq g₂ h,
    hrhs, hint1, hint2, ae_restrict_mem measurableSet_Icc] with x hx h1 h2 hadd hi1 hi2 hx_mem
  rw [hx, hadd, Pi.add_apply, h1, h2, laplaceConv_eq_of_ae_eq_Icc hsum EventuallyEq.rfl hx_mem]
  rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
  · simp
  · rw [laplaceConv_def, laplaceConv_def, laplaceConv_def,
      posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hpos.le,
      posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hpos.le,
      posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hpos.le,
      intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    simp [add_mul]

theorem convMulLp_add_right (g h₁ h₂ : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp g (h₁ + h₂) = convMulLp g h₁ + convMulLp g h₂ := by
  rw [convMulLp_comm g, convMulLp_add_left, convMulLp_comm _ g, convMulLp_comm _ g]

theorem convMulLp_smul_left (c : ℂ) (g h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp (c • g) h = c • convMulLp g h := by
  ext1
  have hsm := Lp.coeFn_smul c g
  have hrhs := Lp.coeFn_smul c (convMulLp g h)
  filter_upwards [convMulLp_ae_eq (c • g) h, convMulLp_ae_eq g h, hrhs,
    ae_restrict_mem measurableSet_Icc] with x hx h1 hsm_r hx_mem
  rw [hx, hsm_r, Pi.smul_apply, h1, laplaceConv_eq_of_ae_eq_Icc hsm EventuallyEq.rfl hx_mem]
  rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
  · simp
  · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
      laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le, smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    simp [smul_eq_mul, mul_assoc]

theorem convMulLp_smul_right (c : ℂ) (g h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp g (c • h) = c • convMulLp g h := by
  rw [convMulLp_comm g, convMulLp_smul_left, convMulLp_comm _ g]

theorem convMulLp_sub_left (g₁ g₂ h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp (g₁ - g₂) h = convMulLp g₁ h - convMulLp g₂ h := by
  rw [sub_eq_add_neg, convMulLp_add_left, ← neg_one_smul ℂ g₂, convMulLp_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

theorem convMulLp_sub_right (g h₁ h₂ : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp g (h₁ - h₂) = convMulLp g h₁ - convMulLp g h₂ := by
  rw [convMulLp_comm g, convMulLp_sub_left, convMulLp_comm _ g, convMulLp_comm _ g]

/-- Repeated causal Laplace convolution powers on $A = L^1([0, 1])$. -/
def convPowLp (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    ℕ → Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))
  | 0 => 0
  | 1 => g
  | n + 2 => convMulLp g (convPowLp g (n + 1))

@[simp] theorem convPowLp_zero (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convPowLp g 0 = 0 := by rw [convPowLp]

@[simp] theorem convPowLp_one (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convPowLp g 1 = g := by rw [convPowLp]

theorem convPowLp_succ_of_pos (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) {n : ℕ} (hn : 1 ≤ n) :
    convPowLp g (n + 1) = convMulLp g (convPowLp g n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [convPowLp]

/-- The Riemann–Liouville kernel $h_\alpha$ viewed as an element of $A = L^1([0, 1])$ for
$\alpha > 0$. -/
def rlKernelLp (α : ℝ) (hα : 0 < α) : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_one_iff_integrable.mpr (integrableOn_rlKernel_Icc hα zero_le_one)).toLp (rlKernel α)

lemma rlKernelLp_def (α : ℝ) (hα : 0 < α) :
    rlKernelLp α hα =
      (memLp_one_iff_integrable.mpr (integrableOn_rlKernel_Icc hα zero_le_one)).toLp
        (rlKernel α) := by
  rw [rlKernelLp]

/-- Almost-everywhere agreement of `rlKernelLp α hα` with `rlKernel α` on $[0, 1]$. -/
theorem rlKernelLp_ae_eq (α : ℝ) (hα : 0 < α) :
    (rlKernelLp α hα : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] rlKernel α := by
  rw [rlKernelLp_def]; exact MemLp.coeFn_toLp _

/-- Multiplicative semigroup identity `convMulLp (rlKernelLp α hα) (rlKernelLp β hβ) =
rlKernelLp (α + β) (add_pos hα hβ)` in $L^1([0, 1])$. -/
theorem rlKernelLp_convMulLp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    convMulLp (rlKernelLp α hα) (rlKernelLp β hβ) = rlKernelLp (α + β) (add_pos hα hβ) := by
  ext1
  filter_upwards [convMulLp_ae_eq (rlKernelLp α hα) (rlKernelLp β hβ),
    rlKernelLp_ae_eq (α + β) (add_pos hα hβ), ae_restrict_mem measurableSet_Icc]
    with x hx hrl hx_mem
  rw [hx, hrl, laplaceConv_eq_of_ae_eq_Icc (rlKernelLp_ae_eq α hα) (rlKernelLp_ae_eq β hβ) hx_mem,
    rlKernel_laplaceConv hα hβ]

/-- Convolution power identity `convPowLp (rlKernelLp α hα) m = rlKernelLp (m * α) _` for
$m \ge 1$ and $\alpha > 0$. -/
theorem convPowLp_rlKernelLp {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    convPowLp (rlKernelLp α hα) m =
      rlKernelLp ((m : ℝ) * α) (mul_pos (Nat.cast_pos.mpr hm) hα) := by
  induction m, hm using Nat.le_induction with
  | base => simp [convPowLp_one]
  | succ k hk ih =>
    rw [convPowLp_succ_of_pos _ hk, ih, rlKernelLp_convMulLp]
    congr 1; push_cast; ring

/-- Norm continuity of $\alpha \mapsto h_\alpha$ from $(0, \infty)$ into $L^1([0, 1])$. -/
theorem continuousOn_rlKernelLp :
    ContinuousOn (fun p : {α : ℝ // 0 < α} ↦ rlKernelLp p.1 p.2) Set.univ := by
  rw [continuousOn_univ, Metric.continuous_iff]
  intro ⟨α₀, hα₀⟩ ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_integral_norm_rlKernel_sub zero_le_one hα₀) ε hε)
  refine ⟨δ, hδ, fun ⟨α, hα⟩ hdist ↦ ?_⟩
  rw [dist_eq_norm, norm_lpOne_eq_integral_Icc]
  have hcongr : (∫ t in Icc (0 : ℝ) 1, ‖((rlKernelLp α hα - rlKernelLp α₀ hα₀ :
        Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) t‖) =
      ∫ t in Icc (0 : ℝ) 1, ‖rlKernel α t - rlKernel α₀ t‖ := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [Lp.coeFn_sub (rlKernelLp α hα) (rlKernelLp α₀ hα₀),
      rlKernelLp_ae_eq α hα, rlKernelLp_ae_eq α₀ hα₀] with t hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  rw [hcongr]
  have h0 := hball hdist
  rw [Real.dist_eq, sub_zero] at h0
  exact lt_of_abs_lt h0

/-! ### Bounded Causal Convolution Operators on $C([0, 1])$ and $L^p([0, 1])$ (Facts 1 and 2) -/

private def laplaceConvContMap (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (f : C(Icc (0 : ℝ) 1, ℂ)) : C(Icc (0 : ℝ) 1, ℂ) where
  toFun x := laplaceConv (extendZeroCont f) (g : ℝ → ℂ) x.1
  continuous_toFun :=
    (continuousOn_posConvolution_mul_complex_of_continuousOn_of_integrableOn
      (continuousOn_extendZeroCont f) (integrableOn_lpOne_Ioo g)).comp_continuous
      continuous_subtype_val Subtype.prop

private lemma norm_laplaceConvContMap_le (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (f : C(Icc (0 : ℝ) 1, ℂ)) : ‖laplaceConvContMap g f‖ ≤ ‖g‖ * ‖f‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg g) (norm_nonneg f))]
  intro x
  have hle := norm_posConvolution_mul_complex_le_of_norm_le (norm_nonneg f)
    (fun t ht ↦ norm_extendZeroCont_le f ht) (integrableOn_lpOne_Ioo g) x.2
  rw [← norm_lpOne_eq_integral_Ioo g, mul_comm] at hle
  exact hle

/-- Causal Laplace convolution operator $R_g f = f * g$ on $C([0, 1], \mathbb{C})$ for
$g \in L^1([0, 1])$ (Fact 1 on $C([0, 1])$). -/
def laplaceConvOpCont (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ) :=
  LinearMap.mkContinuous
    { toFun := laplaceConvContMap g
      map_add' := fun f₁ f₂ ↦ by
        ext x
        change laplaceConv (extendZeroCont (f₁ + f₂)) (g : ℝ → ℂ) x.1 =
          laplaceConv (extendZeroCont f₁) (g : ℝ → ℂ) x.1 +
            laplaceConv (extendZeroCont f₂) (g : ℝ → ℂ) x.1
        rcases eq_or_lt_of_le x.2.1 with hx0 | hpos
        · simp [← hx0]
        · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
            laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
            laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le, ← integral_add]
          · refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
            have hxy : x.1 - y ∈ Icc (0 : ℝ) 1 :=
              ⟨sub_nonneg.mpr hy.2.le, (sub_le_self x.1 hy.1.le).trans x.2.2⟩
            simp [extendZeroCont_apply_mem _ hxy, add_mul]
          · have hcont : ContinuousOn (fun y ↦ extendZeroCont f₁ (x.1 - y)) (Icc 0 x.1) :=
              (continuousOn_extendZeroCont f₁).comp
                (continuous_const.sub continuous_id).continuousOn
                fun y hy ↦ ⟨sub_nonneg.mpr hy.2, (sub_le_self x.1 hy.1).trans x.2.2⟩
            have hg_int : IntegrableOn (g : ℝ → ℂ) (Icc 0 x.1) volume :=
              IntegrableOn.mono_set ((Lp.memLp g).integrable le_rfl)
                (Icc_subset_Icc_right x.2.2)
            exact IntegrableOn.mono_set (hg_int.continuousOn_mul hcont isCompact_Icc)
              Ioo_subset_Icc_self
          · have hcont : ContinuousOn (fun y ↦ extendZeroCont f₂ (x.1 - y)) (Icc 0 x.1) :=
              (continuousOn_extendZeroCont f₂).comp
                (continuous_const.sub continuous_id).continuousOn
                fun y hy ↦ ⟨sub_nonneg.mpr hy.2, (sub_le_self x.1 hy.1).trans x.2.2⟩
            have hg_int : IntegrableOn (g : ℝ → ℂ) (Icc 0 x.1) volume :=
              IntegrableOn.mono_set ((Lp.memLp g).integrable le_rfl)
                (Icc_subset_Icc_right x.2.2)
            exact IntegrableOn.mono_set (hg_int.continuousOn_mul hcont isCompact_Icc)
              Ioo_subset_Icc_self
      map_smul' := fun c f ↦ by
        ext x
        rw [RingHom.id_apply]
        change laplaceConv (extendZeroCont (c • f)) (g : ℝ → ℂ) x.1 =
          c * laplaceConv (extendZeroCont f) (g : ℝ → ℂ) x.1
        rcases eq_or_lt_of_le x.2.1 with hx0 | hpos
        · simp [← hx0]
        · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
            laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          have hxy : x.1 - y ∈ Icc (0 : ℝ) 1 :=
            ⟨sub_nonneg.mpr hy.2.le, (sub_le_self x.1 hy.1.le).trans x.2.2⟩
          simp [extendZeroCont_apply_mem _ hxy, mul_assoc] }
    ‖g‖ (norm_laplaceConvContMap_le g)

lemma laplaceConvOpCont_def (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (f : C(Icc (0 : ℝ) 1, ℂ)) (x : Icc (0 : ℝ) 1) :
    laplaceConvOpCont g f x = laplaceConv (extendZeroCont f) (g : ℝ → ℂ) x.1 := by
  rw [laplaceConvOpCont]; rfl

@[simp, grind =]
theorem laplaceConvOpCont_apply (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (f : C(Icc (0 : ℝ) 1, ℂ)) (x : Icc (0 : ℝ) 1) :
    laplaceConvOpCont g f x = laplaceConv (extendZeroCont f) (g : ℝ → ℂ) x.1 :=
  laplaceConvOpCont_def g f x

/-- Operator norm bound `‖laplaceConvOpCont g‖ ≤ ‖g‖` (Fact 1 on $C([0, 1])$). -/
theorem norm_laplaceConvOpCont_le (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖laplaceConvOpCont g‖ ≤ ‖g‖ := by
  rw [laplaceConvOpCont]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Bounded linear assignment $g \mapsto R_g$ from $L^1([0, 1])$ into
$\mathcal{L}(C([0, 1], \mathbb{C}))$ (Fact 2 on $C([0, 1])$). -/
def laplaceConvOpContCLM :
    Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)) :=
  LinearMap.mkContinuous
    { toFun := laplaceConvOpCont
      map_add' := fun g₁ g₂ ↦ by
        ext f x
        rw [add_apply, ContinuousMap.add_apply,
          laplaceConvOpCont_apply, laplaceConvOpCont_apply, laplaceConvOpCont_apply,
          laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (Lp.coeFn_add g₁ g₂) x.2]
        rcases eq_or_lt_of_le x.2.1 with hx0 | hpos
        · simp [← hx0]
        · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
            laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
            laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le, ← integral_add]
          · refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_; simp [mul_add]
          · have hcont : ContinuousOn (fun y ↦ extendZeroCont f (x.1 - y)) (Icc 0 x.1) :=
              (continuousOn_extendZeroCont f).comp
                (continuous_const.sub continuous_id).continuousOn
                fun y hy ↦ ⟨sub_nonneg.mpr hy.2, (sub_le_self x.1 hy.1).trans x.2.2⟩
            have hg_int : IntegrableOn (g₁ : ℝ → ℂ) (Icc 0 x.1) volume :=
              IntegrableOn.mono_set ((Lp.memLp g₁).integrable le_rfl)
                (Icc_subset_Icc_right x.2.2)
            exact IntegrableOn.mono_set (hg_int.continuousOn_mul hcont isCompact_Icc)
              Ioo_subset_Icc_self
          · have hcont : ContinuousOn (fun y ↦ extendZeroCont f (x.1 - y)) (Icc 0 x.1) :=
              (continuousOn_extendZeroCont f).comp
                (continuous_const.sub continuous_id).continuousOn
                fun y hy ↦ ⟨sub_nonneg.mpr hy.2, (sub_le_self x.1 hy.1).trans x.2.2⟩
            have hg_int : IntegrableOn (g₂ : ℝ → ℂ) (Icc 0 x.1) volume :=
              IntegrableOn.mono_set ((Lp.memLp g₂).integrable le_rfl)
                (Icc_subset_Icc_right x.2.2)
            exact IntegrableOn.mono_set (hg_int.continuousOn_mul hcont isCompact_Icc)
              Ioo_subset_Icc_self
      map_smul' := fun c g ↦ by
        ext f x
        rw [RingHom.id_apply, smul_apply, ContinuousMap.smul_apply,
          laplaceConvOpCont_apply, laplaceConvOpCont_apply,
          laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (Lp.coeFn_smul c g) x.2]
        rcases eq_or_lt_of_le x.2.1 with hx0 | hpos
        · simp [← hx0]
        · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
            laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le, smul_eq_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
          simp [smul_eq_mul, mul_left_comm] }
    1 (fun g ↦ by simpa using norm_laplaceConvOpCont_le g)

/-- Multiplicative composition compatibility `laplaceConvOpCont (convMulLp g₁ g₂) =
laplaceConvOpCont g₁ ∘L laplaceConvOpCont g₂` on $C([0, 1], \mathbb{C})$. -/
theorem laplaceConvOpCont_convMulLp (g₁ g₂ : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    laplaceConvOpCont (convMulLp g₁ g₂) = laplaceConvOpCont g₁ ∘L laplaceConvOpCont g₂ := by
  ext f x
  rw [ContinuousLinearMap.comp_apply, laplaceConvOpCont_apply, laplaceConvOpCont_apply,
    laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (convMulLp_ae_eq g₁ g₂) x.2,
    laplaceConv_comm (g₁ : ℝ → ℂ) (g₂ : ℝ → ℂ)]
  have hex : extendZeroCont (laplaceConvOpCont g₂ f) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      laplaceConv (extendZeroCont f) (g₂ : ℝ → ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact extendZeroCont_apply_mem _ ht
  rw [laplaceConv_eq_of_ae_eq_Icc hex EventuallyEq.rfl x.2]
  exact (posConvolution_mul_complex_assoc_eqOn_Icc (continuousOn_extendZeroCont f)
    (integrableOn_lpOne_Ioo g₂) (integrableOn_lpOne_Ioo g₁) x.2).symm

/-- Power compatibility `laplaceConvOpCont (convPowLp g m) = (laplaceConvOpCont g) ^ m` for
$m \ge 1$. -/
theorem laplaceConvOpCont_convPowLp (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    {m : ℕ} (hm : 1 ≤ m) :
    laplaceConvOpCont (convPowLp g m) = (laplaceConvOpCont g) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp [convPowLp_one]
  | succ k hk ih =>
    rw [convPowLp_succ_of_pos _ hk, laplaceConvOpCont_convMulLp, ih, pow_succ',
      ContinuousLinearMap.mul_def]

private lemma memLp_laplaceConv_Icc (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    MemLp (laplaceConv (f : ℝ → ℂ) (g : ℝ → ℂ)) p (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [laplaceConv_def]
  exact memLp_posConvolution_mul_complex_Icc Fact.out (Lp.memLp f) ((Lp.memLp g).integrable le_rfl)

private def laplaceConvLpFun (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_laplaceConv_Icc p g f).toLp (laplaceConv (f : ℝ → ℂ) (g : ℝ → ℂ))

private lemma laplaceConvLpFun_ae_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    (laplaceConvLpFun p g f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      laplaceConv (f : ℝ → ℂ) (g : ℝ → ℂ) :=
  MemLp.coeFn_toLp _

private lemma norm_laplaceConvLpFun_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖laplaceConvLpFun p g f‖ ≤ ‖g‖ * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul, mul_comm]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g)) ?_
  calc eLpNorm (laplaceConvLpFun p g f : ℝ → ℂ) p (volume.restrict (Icc (0 : ℝ) 1))
      = eLpNorm (laplaceConv (f : ℝ → ℂ) (g : ℝ → ℂ)) p (volume.restrict (Icc (0 : ℝ) 1)) :=
        eLpNorm_congr_ae (laplaceConvLpFun_ae_eq p g f)
    _ ≤ eLpNorm (f : ℝ → ℂ) p (volume.restrict (Icc (0 : ℝ) 1)) *
          eLpNorm (g : ℝ → ℂ) 1 (volume.restrict (Icc (0 : ℝ) 1)) := by
        rw [laplaceConv_def]
        exact eLpNorm_posConvolution_mul_complex_Icc_le Fact.out (Lp.memLp f).aestronglyMeasurable
          (Lp.memLp g).aestronglyMeasurable

/-- Causal Laplace convolution operator $R_g f = f * g$ on $L^p([0, 1])$ ($1 \le p \le \infty$) for
$g \in L^1([0, 1])$ (Fact 1 on $L^p([0, 1])$). -/
def laplaceConvOpLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := laplaceConvLpFun p g
      map_add' := fun f₁ f₂ ↦ by
        ext1
        have hsum := Lp.coeFn_add f₁ f₂
        have hrhs := Lp.coeFn_add (laplaceConvLpFun p g f₁) (laplaceConvLpFun p g f₂)
        have hint1 := (ae_restrict_iff' measurableSet_Icc).mpr
          (ae_integrableOn_laplaceConv_integrand
            (integrableOn_lpOne_Ioo (toLpOneUnitOfLp p f₁)) (integrableOn_lpOne_Ioo g))
        have hint2 := (ae_restrict_iff' measurableSet_Icc).mpr
          (ae_integrableOn_laplaceConv_integrand
            (integrableOn_lpOne_Ioo (toLpOneUnitOfLp p f₂)) (integrableOn_lpOne_Ioo g))
        filter_upwards [laplaceConvLpFun_ae_eq p g (f₁ + f₂), laplaceConvLpFun_ae_eq p g f₁,
          laplaceConvLpFun_ae_eq p g f₂, hrhs, hint1, hint2, ae_restrict_mem measurableSet_Icc]
          with x hx h1 h2 hadd hi1 hi2 hx_mem
        rw [hx, hadd, Pi.add_apply, h1, h2,
          laplaceConv_eq_of_ae_eq_Icc hsum EventuallyEq.rfl hx_mem]
        have hsum1 : ((f₁ : ℝ → ℂ) + (f₂ : ℝ → ℂ)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
            ((toLpOneUnitOfLp p f₁ : ℝ → ℂ) + (toLpOneUnitOfLp p f₂ : ℝ → ℂ)) :=
          (toLpOneUnitOfLp_ae_eq p f₁).symm.add (toLpOneUnitOfLp_ae_eq p f₂).symm
        rw [laplaceConv_eq_of_ae_eq_Icc hsum1 EventuallyEq.rfl hx_mem,
          laplaceConv_eq_of_ae_eq_Icc (toLpOneUnitOfLp_ae_eq p f₁).symm EventuallyEq.rfl hx_mem,
          laplaceConv_eq_of_ae_eq_Icc (toLpOneUnitOfLp_ae_eq p f₂).symm EventuallyEq.rfl hx_mem]
        rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
        · simp
        · rw [laplaceConv_def, laplaceConv_def, laplaceConv_def,
            posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hpos.le,
            posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hpos.le,
            posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hpos.le,
            intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
            ← integral_add hi1 hi2]
          refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
          simp [add_mul]
      map_smul' := fun c f ↦ by
        ext1
        have hsm := Lp.coeFn_smul c f
        have hrhs := Lp.coeFn_smul c (laplaceConvLpFun p g f)
        filter_upwards [laplaceConvLpFun_ae_eq p g (c • f), laplaceConvLpFun_ae_eq p g f,
          hrhs, ae_restrict_mem measurableSet_Icc] with x hx h1 hsm_r hx_mem
        rw [RingHom.id_apply]
        rw [hx, hsm_r, Pi.smul_apply, h1, laplaceConv_eq_of_ae_eq_Icc hsm EventuallyEq.rfl hx_mem]
        rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
        · simp
        · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
            laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le, smul_eq_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
          simp [smul_eq_mul, mul_assoc] }
    ‖g‖ (norm_laplaceConvLpFun_le p g)

/-- Almost-everywhere evaluation of `laplaceConvOpLp p g f` on $[0, 1]$. -/
theorem laplaceConvOpLp_coeFn_ae (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    (laplaceConvOpLp p g f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      laplaceConv (f : ℝ → ℂ) (g : ℝ → ℂ) := by
  rw [laplaceConvOpLp]; exact laplaceConvLpFun_ae_eq p g f

/-- Operator norm bound `‖laplaceConvOpLp p g‖ ≤ ‖g‖` (Fact 1 on $L^p([0, 1])$). -/
theorem norm_laplaceConvOpLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖laplaceConvOpLp p g‖ ≤ ‖g‖ := by
  rw [laplaceConvOpLp]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Bounded linear assignment $g \mapsto R_g$ from $L^1([0, 1])$ into
$\mathcal{L}(L^p([0, 1]))$ ($1 \le p \le \infty$) (Fact 2 on $L^p([0, 1])$). -/
def laplaceConvOpLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :=
  LinearMap.mkContinuous
    { toFun := laplaceConvOpLp p
      map_add' := fun g₁ g₂ ↦ by
        ext f : 2
        have hsum := Lp.coeFn_add g₁ g₂
        have hrhs := Lp.coeFn_add (laplaceConvOpLp p g₁ f) (laplaceConvOpLp p g₂ f)
        have hint1 := (ae_restrict_iff' measurableSet_Icc).mpr
          (ae_integrableOn_laplaceConv_integrand
            (integrableOn_lpOne_Ioo (toLpOneUnitOfLp p f)) (integrableOn_lpOne_Ioo g₁))
        have hint2 := (ae_restrict_iff' measurableSet_Icc).mpr
          (ae_integrableOn_laplaceConv_integrand
            (integrableOn_lpOne_Ioo (toLpOneUnitOfLp p f)) (integrableOn_lpOne_Ioo g₂))
        filter_upwards [laplaceConvOpLp_coeFn_ae p (g₁ + g₂) f,
          laplaceConvOpLp_coeFn_ae p g₁ f, laplaceConvOpLp_coeFn_ae p g₂ f,
          hrhs, hint1, hint2, ae_restrict_mem measurableSet_Icc]
          with x hx h1 h2 hadd hi1 hi2 hx_mem
        rw [add_apply]
        rw [hx, hadd, Pi.add_apply, h1, h2,
          laplaceConv_eq_of_ae_eq_Icc (toLpOneUnitOfLp_ae_eq p f).symm hsum hx_mem,
          laplaceConv_eq_of_ae_eq_Icc (toLpOneUnitOfLp_ae_eq p f).symm EventuallyEq.rfl hx_mem,
          laplaceConv_eq_of_ae_eq_Icc (toLpOneUnitOfLp_ae_eq p f).symm EventuallyEq.rfl hx_mem]
        rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
        · simp
        · rw [laplaceConv_def, laplaceConv_def, laplaceConv_def,
            posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hpos.le,
            posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hpos.le,
            posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hpos.le,
            intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
            ← integral_add hi1 hi2]
          refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
          simp [mul_add]
      map_smul' := fun c g ↦ by
        ext f : 2
        have hsm := Lp.coeFn_smul c g
        have hrhs := Lp.coeFn_smul c (laplaceConvOpLp p g f)
        filter_upwards [laplaceConvOpLp_coeFn_ae p (c • g) f,
          laplaceConvOpLp_coeFn_ae p g f, hrhs, ae_restrict_mem measurableSet_Icc]
          with x hx h1 hsm_r hx_mem
        rw [RingHom.id_apply, smul_apply]
        rw [hx, hsm_r, Pi.smul_apply, h1, laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl hsm hx_mem]
        rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
        · simp
        · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
            laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le, smul_eq_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
          simp [smul_eq_mul, mul_left_comm] }
    1 (fun g ↦ by simpa using norm_laplaceConvOpLp_le p g)

/-- Multiplicative composition compatibility `laplaceConvOpLp p (convMulLp g₁ g₂) =
laplaceConvOpLp p g₁ ∘L laplaceConvOpLp p g₂` on $L^p([0, 1])$ ($1 \le p \le \infty$). -/
theorem laplaceConvOpLp_convMulLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g₁ g₂ : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    laplaceConvOpLp p (convMulLp g₁ g₂) = laplaceConvOpLp p g₁ ∘L laplaceConvOpLp p g₂ := by
  ext f : 2
  refine ae_eq_Icc_of_ae_eq_Ioo ?_
  have h1 : (laplaceConvOpLp p (convMulLp g₁ g₂) f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      laplaceConv (toLpOneUnitOfLp p f : ℝ → ℂ)
        (laplaceConv (g₂ : ℝ → ℂ) (g₁ : ℝ → ℂ)) := by
    have hae := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (laplaceConvOpLp_coeFn_ae p (convMulLp g₁ g₂) f)
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    rw [hx, laplaceConv_eq_of_ae_eq_Icc (toLpOneUnitOfLp_ae_eq p f).symm
      (convMulLp_ae_eq g₁ g₂) (Ioo_subset_Icc_self hx_mem),
      laplaceConv_comm (g₁ : ℝ → ℂ) (g₂ : ℝ → ℂ)]
  have h2 : ((laplaceConvOpLp p g₁ ∘L laplaceConvOpLp p g₂) f : ℝ → ℂ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
      laplaceConv (laplaceConv (toLpOneUnitOfLp p f : ℝ → ℂ) (g₂ : ℝ → ℂ))
        (g₁ : ℝ → ℂ) := by
    have hae := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (laplaceConvOpLp_coeFn_ae p g₁ (laplaceConvOpLp p g₂ f))
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    have hcomp : ((laplaceConvOpLp p g₁ ∘L laplaceConvOpLp p g₂) f : ℝ → ℂ) x =
        ((laplaceConvOpLp p g₁) ((laplaceConvOpLp p g₂) f) : ℝ → ℂ) x := rfl
    rw [hcomp, hx, laplaceConv_eq_of_ae_eq_Icc (laplaceConvOpLp_coeFn_ae p g₂ f) EventuallyEq.rfl
      (Ioo_subset_Icc_self hx_mem)]
    have hinner : laplaceConv (f : ℝ → ℂ) (g₂ : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        laplaceConv (toLpOneUnitOfLp p f : ℝ → ℂ) (g₂ : ℝ → ℂ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact laplaceConv_eq_of_ae_eq_Icc (toLpOneUnitOfLp_ae_eq p f).symm EventuallyEq.rfl hy
    exact laplaceConv_eq_of_ae_eq_Icc hinner EventuallyEq.rfl (Ioo_subset_Icc_self hx_mem)
  exact h1.trans ((posConvolution_mul_complex_assoc_ae_Ioo
    (integrableOn_lpOne_Ioo (toLpOneUnitOfLp p f))
    (integrableOn_lpOne_Ioo g₂) (integrableOn_lpOne_Ioo g₁)).symm.trans h2.symm)

/-- Power compatibility `laplaceConvOpLp p (convPowLp g m) = (laplaceConvOpLp p g) ^ m` for
$m \ge 1$. -/
theorem laplaceConvOpLp_convPowLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) {m : ℕ} (hm : 1 ≤ m) :
    laplaceConvOpLp p (convPowLp g m) = (laplaceConvOpLp p g) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp [convPowLp_one]
  | succ k hk ih =>
    rw [convPowLp_succ_of_pos _ hk, laplaceConvOpLp_convMulLp, ih, pow_succ',
      ContinuousLinearMap.mul_def]

/-! ### Riemann–Liouville Fractional Integral Operators on $[0, 1]$ -/

private lemma rlIntegralZero_pos_of_integrable_prod {α x : ℝ} (hα : 0 < α) (hx : x ∈ Ioo (0 : ℝ) 1)
    {u : ℝ → ℂ} (hu_pos : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : ℂ) < u t)
    (hint_prod : IntegrableOn (fun t : ℝ ↦ (((x - t) ^ (α - 1) : ℝ) : ℂ) * u t)
      (Ioo 0 x) volume) :
    (0 : ℂ) < rlIntegralZero α u x := by
  rw [rlIntegralZero_eq_setIntegral_Ioo α u hx.1.le]
  have hsub : Ioo 0 x ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hx.2.le
  have hpos_x : ∀ᵐ t ∂volume.restrict (Ioo 0 x), (0 : ℂ) < u t :=
    ae_restrict_of_ae_restrict_of_subset hsub hu_pos
  have him_zero : (∫ t in Ioo 0 x, (((x - t) ^ (α - 1) : ℝ) : ℂ) * u t).im = 0 := by
    have hcongr : (fun t : ℝ ↦ ((((x - t) ^ (α - 1) : ℝ) : ℂ) * u t).im) =ᵐ[
        volume.restrict (Ioo 0 x)] 0 := by
      filter_upwards [hpos_x] with t ht
      rw [Complex.lt_def] at ht
      simp [ht.2.symm]
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_prod]
    exact integral_eq_zero_of_ae hcongr
  have hre_pos : 0 < (∫ t in Ioo 0 x, (((x - t) ^ (α - 1) : ℝ) : ℂ) * u t).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_prod]
    have hcongr : (fun t : ℝ ↦ Complex.reCLM ((((x - t) ^ (α - 1) : ℝ) : ℂ) * u t)) =
        fun t : ℝ ↦ (x - t) ^ (α - 1) * (u t).re := by
      ext t; simp
    rw [hcongr]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 x)]
        fun t : ℝ ↦ (x - t) ^ (α - 1) * (u t).re := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hpos_x] with t ht ht_mem
      have ht' := Complex.lt_def.mp (ht ht_mem)
      exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht_mem.2.le) _) ht'.1.le
    have hint_re : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1) * (u t).re)
        (Ioo 0 x) volume :=
      (Complex.reCLM.integrable_comp hint_prod).congr (Eventually.of_forall fun t ↦ by simp)
    refine (integral_pos_iff_support_of_nonneg_ae hnonneg hint_re).mpr ?_
    have hae_supp : volume.restrict (Ioo 0 x)
        (Ioo 0 x \ Function.support fun t : ℝ ↦ (x - t) ^ (α - 1) * (u t).re) = 0 := by
      rw [Measure.restrict_apply' measurableSet_Ioo]
      refine measure_mono_null (μ := volume) (t := {t | t ∈ Ioo 0 x ∧ ¬ (0 : ℂ) < u t}) ?_ ?_
      · intro t ht
        refine ⟨ht.1.1, fun hpos ↦ ht.1.2 ?_⟩
        rw [Function.mem_support, mul_ne_zero_iff]
        rw [Complex.lt_def] at hpos
        exact ⟨(Real.rpow_pos_of_pos (sub_pos.mpr ht.1.1.2) _).ne', hpos.1.ne'⟩
      · rw [ae_restrict_iff' measurableSet_Ioo] at hpos_x
        simpa only [ae_iff, not_imp] using hpos_x
    have hpos_meas : 0 < volume.restrict (Ioo 0 x) (Ioo 0 x) := by
      rw [Measure.restrict_apply_self, Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
      exact hx.1
    by_contra hle
    rw [not_lt, nonpos_iff_eq_zero] at hle
    have h0 : volume.restrict (Ioo 0 x) (Ioo 0 x) = 0 := le_antisymm
      (calc volume.restrict (Ioo 0 x) (Ioo 0 x)
          ≤ volume.restrict (Ioo 0 x)
              (Function.support (fun t : ℝ ↦ (x - t) ^ (α - 1) * (u t).re) ∪
                (Ioo 0 x \ Function.support fun t : ℝ ↦ (x - t) ^ (α - 1) * (u t).re)) :=
            measure_mono fun t ht ↦ by
              by_cases hs : t ∈ Function.support (fun t : ℝ ↦ (x - t) ^ (α - 1) * (u t).re)
              · exact Or.inl hs
              · exact Or.inr ⟨ht, hs⟩
        _ ≤ volume.restrict (Ioo 0 x)
              (Function.support fun t : ℝ ↦ (x - t) ^ (α - 1) * (u t).re) +
            volume.restrict (Ioo 0 x)
              (Ioo 0 x \ Function.support fun t : ℝ ↦ (x - t) ^ (α - 1) * (u t).re) :=
            measure_union_le _ _
        _ = 0 := by rw [hle, hae_supp, add_zero])
      bot_le
    exact hpos_meas.ne' h0
  rw [Complex.lt_def]
  have hG : 0 < (Real.Gamma α)⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos hα)
  exact ⟨by simp [mul_pos hG hre_pos], by simp [him_zero]⟩

/-- Almost-everywhere strict positivity of `rlIntegralZero α u` on $(0, 1)$ for $\alpha > 0$
whenever $u \in L^1((0, 1); \mathbb{C})$ satisfies $0 < u(t)$ almost everywhere on $(0, 1)$. -/
theorem rlIntegralZero_ae_pos_of_ae_pos {α : ℝ} (hα : 0 < α) {u : ℝ → ℂ}
    (hu_int : IntegrableOn u (Ioo (0 : ℝ) 1) volume)
    (hu_pos : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : ℂ) < u t) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : ℂ) < rlIntegralZero α u x := by
  have hker_int : IntegrableOn (fun t : ℝ ↦ ((t ^ (α - 1) : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) volume :=
    Complex.ofRealCLM.integrable_comp
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith))
  have hint : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      IntegrableOn (fun y ↦ ((y ^ (α - 1) : ℝ) : ℂ) * u (x - y)) (Ioo 0 x) volume := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_integrableOn_laplaceConv_integrand hker_int hu_int] with x hx hx_mem
    exact hx (Ioo_subset_Icc_self hx_mem)
  filter_upwards [hint, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
  have hsub : IntegrableOn (fun t : ℝ ↦ (((x - t) ^ (α - 1) : ℝ) : ℂ) * u t)
      (Ioo 0 x) volume := by
    have hmp := ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
      (f := fun t : ℝ ↦ (((x - t) ^ (α - 1) : ℝ) : ℂ) * u t)
      (e := MeasurableEquiv.subLeft x) (s := Ioo 0 x))
      (MeasurableEquiv.subLeft x).measurableEmbedding
    have hpre : MeasurableEquiv.subLeft x ⁻¹' Ioo 0 x = Ioo 0 x := by
      ext t
      change 0 < x - t ∧ x - t < x ↔ 0 < t ∧ t < x
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hpre] at hmp
    refine hmp.mp ?_
    exact hx.congr_fun (fun y _ ↦ by
      change ((y ^ (α - 1) : ℝ) : ℂ) * u (x - y) =
        (((x - (x - y)) ^ (α - 1) : ℝ) : ℂ) * u (x - y)
      rw [sub_sub_cancel]) measurableSet_Ioo
  exact rlIntegralZero_pos_of_integrable_prod hα hx_mem hu_pos hsub

/-- The Riemann–Liouville fractional integral operator $I_0^\alpha = R_{h_\alpha}$ on
$C([0, 1], \mathbb{C})$ for $\alpha > 0$. -/
def rlIntegralZeroOpCont (α : ℝ) (hα : 0 < α) :
    C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ) :=
  laplaceConvOpCont (rlKernelLp α hα)

lemma rlIntegralZeroOpCont_def (α : ℝ) (hα : 0 < α) :
    rlIntegralZeroOpCont α hα = laplaceConvOpCont (rlKernelLp α hα) := by
  rw [rlIntegralZeroOpCont]

/-- Pointwise evaluation `(rlIntegralZeroOpCont α hα f) x = rlIntegralZero α (extendZeroCont f) x.1`
for $x \in [0, 1]$. -/
theorem rlIntegralZeroOpCont_apply (α : ℝ) (hα : 0 < α)
    (f : C(Icc (0 : ℝ) 1, ℂ)) (x : Icc (0 : ℝ) 1) :
    rlIntegralZeroOpCont α hα f x = rlIntegralZero α (extendZeroCont f) x.1 := by
  rw [rlIntegralZeroOpCont_def, laplaceConvOpCont_apply, rlIntegralZero_def,
    laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (rlKernelLp_ae_eq α hα) x.2]

/-- First-order integral formula `(rlIntegralZeroOpCont 1 zero_lt_one f) x = ∫ t in 0..x.1, f t`
for $x \in [0, 1]$. -/
theorem rlIntegralZeroOpCont_one_apply (f : C(Icc (0 : ℝ) 1, ℂ)) (x : Icc (0 : ℝ) 1) :
    rlIntegralZeroOpCont 1 zero_lt_one f x = ∫ t in (0 : ℝ)..x.1, extendZeroCont f t := by
  rw [rlIntegralZeroOpCont_apply, rlIntegralZero_eq_intervalIntegral 1 _ x.2.1]
  simp

/-- Semigroup law $I_0^\alpha \circ I_0^\beta = I_0^{\alpha + \beta}$ on $C([0, 1], \mathbb{C})$. -/
theorem rlIntegralZeroOpCont_comp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    rlIntegralZeroOpCont α hα ∘L rlIntegralZeroOpCont β hβ =
      rlIntegralZeroOpCont (α + β) (add_pos hα hβ) := by
  rw [rlIntegralZeroOpCont_def, rlIntegralZeroOpCont_def, rlIntegralZeroOpCont_def,
    ← laplaceConvOpCont_convMulLp, rlKernelLp_convMulLp]

/-- Power formula `(rlIntegralZeroOpCont α hα) ^ m = rlIntegralZeroOpCont (m * α) _` for
$m \ge 1$. -/
theorem rlIntegralZeroOpCont_pow {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    (rlIntegralZeroOpCont α hα) ^ m =
      rlIntegralZeroOpCont ((m : ℝ) * α) (mul_pos (Nat.cast_pos.mpr hm) hα) := by
  rw [rlIntegralZeroOpCont_def, rlIntegralZeroOpCont_def, ← laplaceConvOpCont_convPowLp _ hm,
    convPowLp_rlKernelLp hα hm]

/-- Operator-norm continuity of $\alpha \mapsto I_0^\alpha$ on $(0, \infty)$ for
$C([0, 1], \mathbb{C})$. -/
theorem continuousOn_rlIntegralZeroOpCont :
    ContinuousOn (fun p : {α : ℝ // 0 < α} ↦ rlIntegralZeroOpCont p.1 p.2) Set.univ := by
  have heq : (fun p : {α : ℝ // 0 < α} ↦ rlIntegralZeroOpCont p.1 p.2) =
      fun p : {α : ℝ // 0 < α} ↦ laplaceConvOpContCLM (rlKernelLp p.1 p.2) :=
    funext fun p ↦ rlIntegralZeroOpCont_def p.1 p.2
  rw [heq]
  exact laplaceConvOpContCLM.continuous.comp_continuousOn continuousOn_rlKernelLp

/-- The Riemann–Liouville fractional integral operator $I_0^\alpha = R_{h_\alpha}$ on
$L^p([0, 1])$ ($1 \le p \le \infty$) for $\alpha > 0$. -/
def rlIntegralZeroOpLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (hα : 0 < α) :
    Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) :=
  laplaceConvOpLp p (rlKernelLp α hα)

lemma rlIntegralZeroOpLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (hα : 0 < α) :
    rlIntegralZeroOpLp p α hα = laplaceConvOpLp p (rlKernelLp α hα) := by
  rw [rlIntegralZeroOpLp]

/-- Almost-everywhere evaluation `(rlIntegralZeroOpLp p α hα f) x = rlIntegralZero α f x` on
$[0, 1]$. -/
theorem rlIntegralZeroOpLp_coeFn_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (hα : 0 < α)
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    (rlIntegralZeroOpLp p α hα f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      rlIntegralZero α (f : ℝ → ℂ) := by
  have hae := laplaceConvOpLp_coeFn_ae p (rlKernelLp α hα) f
  rw [← rlIntegralZeroOpLp_def] at hae
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with x hx hx_mem
  rw [hx, rlIntegralZero_def,
    laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (rlKernelLp_ae_eq α hα) hx_mem]

/-- First-order integral formula `(rlIntegralZeroOpLp p 1 zero_lt_one f) x = ∫ t in 0..x, f t`
for almost every $x \in [0, 1]$. -/
theorem rlIntegralZeroOpLp_one_coeFn_ae (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    (rlIntegralZeroOpLp p 1 zero_lt_one f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦ ∫ t in (0 : ℝ)..x, (f : ℝ → ℂ) t := by
  filter_upwards [rlIntegralZeroOpLp_coeFn_ae p 1 zero_lt_one f,
    ae_restrict_mem measurableSet_Icc] with x hx hx_mem
  rw [hx, rlIntegralZero_eq_intervalIntegral 1 _ hx_mem.1]
  simp

/-- Semigroup law $I_0^\alpha \circ I_0^\beta = I_0^{\alpha + \beta}$ on $L^p([0, 1])$
($1 \le p \le \infty$). -/
theorem rlIntegralZeroOpLp_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    rlIntegralZeroOpLp p α hα ∘L rlIntegralZeroOpLp p β hβ =
      rlIntegralZeroOpLp p (α + β) (add_pos hα hβ) := by
  rw [rlIntegralZeroOpLp_def, rlIntegralZeroOpLp_def, rlIntegralZeroOpLp_def,
    ← laplaceConvOpLp_convMulLp, rlKernelLp_convMulLp]

/-- Power formula `(rlIntegralZeroOpLp p α hα) ^ m = rlIntegralZeroOpLp p (m * α) _` for
$m \ge 1$. -/
theorem rlIntegralZeroOpLp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) :
    (rlIntegralZeroOpLp p α hα) ^ m =
      rlIntegralZeroOpLp p ((m : ℝ) * α) (mul_pos (Nat.cast_pos.mpr hm) hα) := by
  rw [rlIntegralZeroOpLp_def, rlIntegralZeroOpLp_def, ← laplaceConvOpLp_convPowLp p _ hm,
    convPowLp_rlKernelLp hα hm]

/-- Operator-norm continuity of $\alpha \mapsto I_0^\alpha$ on $(0, \infty)$ for $L^p([0, 1])$
($1 \le p \le \infty$). -/
theorem continuousOn_rlIntegralZeroOpLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContinuousOn (fun q : {α : ℝ // 0 < α} ↦ rlIntegralZeroOpLp p q.1 q.2) Set.univ := by
  have heq : (fun q : {α : ℝ // 0 < α} ↦ rlIntegralZeroOpLp p q.1 q.2) =
      fun q : {α : ℝ // 0 < α} ↦ laplaceConvOpLpCLM p (rlKernelLp q.1 q.2) :=
    funext fun q ↦ rlIntegralZeroOpLp_def p q.1 q.2
  rw [heq]
  exact (laplaceConvOpLpCLM p).continuous.comp_continuousOn continuousOn_rlKernelLp

/-! ### Injectivity and Commutation Properties (Facts 3, 4, and 5) -/

/-- **Fact 3 on $C([0, 1], \mathbb{C})$**: if the initial-vanishing length of $\|g\|$ on $(0, 1)$ is
$0$, then $R_g : C([0, 1], \mathbb{C}) \to C([0, 1], \mathbb{C})$ is injective. -/
theorem injective_laplaceConvOpCont_of_initialZeroLen_eq_zero
    {g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    (hg : initialZeroLen 1 (fun t ↦ ‖(g : ℝ → ℂ) t‖) = 0) :
    Function.Injective (laplaceConvOpCont g) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hae : posConvolution (extendZeroCont f) (g : ℝ → ℂ)
      (ContinuousLinearMap.mul ℝ ℂ) volume =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact congr_arg (fun φ : C(Icc (0 : ℝ) 1, ℂ) ↦ φ ⟨x, Ioo_subset_Icc_self hx⟩) hf
  have hsum := (posConvolution_complex_ae_eq_zero_Ioo_iff zero_lt_one
    (integrableOn_extendZeroCont_Ioo f) (integrableOn_lpOne_Ioo g)).mp hae
  rw [hg, add_zero] at hsum
  have hf_ae_icc : extendZeroCont f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
    ae_eq_Icc_of_ae_eq_Ioo ((le_initialZeroLen_norm_iff le_rfl).mp hsum)
  ext x
  have hpt := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hf_ae_icc (continuousOn_extendZeroCont f)
    continuousOn_const x.2
  rwa [extendZeroCont_apply_mem f x.2] at hpt

/-- **Fact 3 on $L^p([0, 1])$ ($1 \le p \le \infty$)**: if the initial-vanishing length of $\|g\|$
on $(0, 1)$ is $0$, then $R_g : L^p([0, 1]) \to L^p([0, 1])$ is injective. -/
theorem injective_laplaceConvOpLp_of_initialZeroLen_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    (hg : initialZeroLen 1 (fun t ↦ ‖(g : ℝ → ℂ) t‖) = 0) :
    Function.Injective (laplaceConvOpLp p g) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hae : posConvolution (toLpOneUnitOfLp p f : ℝ → ℂ) (g : ℝ → ℂ)
      (ContinuousLinearMap.mul ℝ ℂ) volume =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    have hae_icc := laplaceConvOpLp_coeFn_ae p g f
    rw [hf] at hae_icc
    have hz := Lp.coeFn_zero ℂ p (volume.restrict (Icc (0 : ℝ) 1))
    have hcongr : posConvolution (toLpOneUnitOfLp p f : ℝ → ℂ) (g : ℝ → ℂ)
        (ContinuousLinearMap.mul ℝ ℂ) volume =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        posConvolution (f : ℝ → ℂ) (g : ℝ → ℂ) (ContinuousLinearMap.mul ℝ ℂ) volume := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact laplaceConv_eq_of_ae_eq_Icc (toLpOneUnitOfLp_ae_eq p f) EventuallyEq.rfl hx
    exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (hcongr.trans (hae_icc.symm.trans hz))
  have hsum := (posConvolution_complex_ae_eq_zero_Ioo_iff zero_lt_one
    (integrableOn_lpOne_Ioo (toLpOneUnitOfLp p f)) (integrableOn_lpOne_Ioo g)).mp hae
  rw [hg, add_zero] at hsum
  have hf1_icc : (toLpOneUnitOfLp p f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
    ae_eq_Icc_of_ae_eq_Ioo ((le_initialZeroLen_norm_iff le_rfl).mp hsum)
  have hf_ae_icc : (f : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
    (toLpOneUnitOfLp_ae_eq p f).symm.trans hf1_icc
  ext1
  exact hf_ae_icc.trans (Lp.coeFn_zero ℂ p (volume.restrict (Icc (0 : ℝ) 1))).symm

private lemma initialZeroLen_norm_rlKernelLp {α : ℝ} (hα : 0 < α) :
    initialZeroLen 1 (fun t ↦ ‖(rlKernelLp α hα : ℝ → ℂ) t‖) = 0 := by
  refine initialZeroLen_eq_of_ae_eq_zero_of_ae_ne_zero le_rfl zero_lt_one
    (by simp [EventuallyEq]) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (rlKernelLp_ae_eq α hα),
    ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  rw [ht, norm_rlKernel hα t, ite_eq_left ht_mem.1]
  exact (div_pos (Real.rpow_pos_of_pos ht_mem.1 _) (Real.Gamma_pos_of_pos hα)).ne'

/-- Injectivity of $I_0^\alpha$ on $C([0, 1], \mathbb{C})$ for every $\alpha > 0$. -/
theorem injective_rlIntegralZeroOpCont {α : ℝ} (hα : 0 < α) :
    Function.Injective (rlIntegralZeroOpCont α hα) :=
  injective_laplaceConvOpCont_of_initialZeroLen_eq_zero (initialZeroLen_norm_rlKernelLp hα)

/-- Injectivity of $I_0^\alpha$ on $L^p([0, 1])$ ($1 \le p \le \infty$) for every $\alpha > 0$. -/
theorem injective_rlIntegralZeroOpLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α) :
    Function.Injective (rlIntegralZeroOpLp p α hα) :=
  injective_laplaceConvOpLp_of_initialZeroLen_eq_zero p (initialZeroLen_norm_rlKernelLp hα)

private lemma eq_zero_of_forall_intervalIntegral_eq_zero
    {g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    (hint : ∀ x ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, (g : ℝ → ℂ) t = 0) : g = 0 := by
  have hg_int : IntervalIntegrable (g : ℝ → ℂ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (Lp.memLp g).integrable le_rfl
  have hderiv := IntervalIntegrable.ae_hasDerivAt_integral hg_int
  rw [uIcc_of_le zero_le_one] at hderiv
  have hae_ioo : (g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hderiv] with x hx hx_mem
    have hd1 : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, (g : ℝ → ℂ) t) ((g : ℝ → ℂ) x) x :=
      hx (Ioo_subset_Icc_self hx_mem) 0 ⟨le_rfl, zero_le_one⟩
    have hev : (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, (g : ℝ → ℂ) t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with y hy
      exact hint y (Ioo_subset_Icc_self hy)
    have hd2 : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, (g : ℝ → ℂ) t) 0 x :=
      (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
    exact hd1.unique hd2
  ext1
  exact (ae_eq_Icc_of_ae_eq_Ioo hae_ioo).trans
    (Lp.coeFn_zero ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))).symm

/-- **Fact 4 on $C([0, 1], \mathbb{C})$**: the map $g \mapsto R_g$ from $L^1([0, 1])$ into
$\mathcal{L}(C([0, 1], \mathbb{C}))$ is injective. -/
theorem injective_laplaceConvOpCont : Function.Injective laplaceConvOpCont := by
  have hinj : Function.Injective laplaceConvOpContCLM := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    refine eq_zero_of_forall_intervalIntegral_eq_zero fun x hx ↦ ?_
    have h1 := congr_arg (fun T : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ) ↦
      T constOneCont ⟨x, hx⟩) hg
    rw [zero_apply, ContinuousMap.zero_apply] at h1
    change laplaceConvOpCont g constOneCont ⟨x, hx⟩ = 0 at h1
    rw [laplaceConvOpCont_apply, laplaceConv_eq_intervalIntegral_of_nonneg _ _ hx.1] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    have hxy : x - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩
    simp [extendZeroCont_apply_mem _ hxy]
  exact hinj

/-- **Fact 4 on $L^p([0, 1])$ ($1 \le p \le \infty$)**: the map $g \mapsto R_g$ from $L^1([0, 1])$
into $\mathcal{L}(L^p([0, 1]))$ is injective. -/
theorem injective_laplaceConvOpLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (laplaceConvOpLp p) := by
  have hinj : Function.Injective (laplaceConvOpLpCLM p) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hae_prim : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (g : ℝ → ℂ) t) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)] 0 := by
      have h1 := laplaceConvOpLp_coeFn_ae p g (constOneLp p)
      have hg0 : laplaceConvOpLp p g = 0 := hg
      rw [hg0, zero_apply] at h1
      filter_upwards [h1, Lp.coeFn_zero ℂ p (volume.restrict (Icc (0 : ℝ) 1)),
        ae_restrict_mem measurableSet_Icc] with x hx hz hx_mem
      rw [Pi.zero_apply]
      rw [hz, Pi.zero_apply,
        laplaceConv_eq_of_ae_eq_Icc (constOneLp_ae_eq p) EventuallyEq.rfl hx_mem,
        laplaceConv_eq_intervalIntegral_of_nonneg _ _ hx_mem.1] at hx
      simpa only [one_mul] using hx.symm
    have hcont_prim : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (g : ℝ → ℂ) t)
        (Icc (0 : ℝ) 1) := by
      have hcongr : EqOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (g : ℝ → ℂ) t)
          (posConvolution (fun _ : ℝ ↦ (1 : ℂ)) (g : ℝ → ℂ) (ContinuousLinearMap.mul ℝ ℂ) volume)
          (Icc (0 : ℝ) 1) := fun x hx ↦ by
        rw [posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hx.1]
        simp
      exact (continuousOn_posConvolution_mul_complex_of_continuousOn_of_integrableOn
        continuousOn_const (integrableOn_lpOne_Ioo g)).congr hcongr
    exact eq_zero_of_forall_intervalIntegral_eq_zero fun x hx ↦
      Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae_prim hcont_prim continuousOn_const hx
  exact hinj

private def monomialLp (k : ℕ) : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  ((k.factorial : ℂ)) • rlKernelLp ((k : ℝ) + 1) (by positivity)

private lemma monomialLp_ae_eq (k : ℕ) :
    (monomialLp k : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x : ℝ ↦ (x : ℂ) ^ k := by
  refine ae_eq_Icc_of_ae_eq_Ioo ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (Lp.coeFn_smul ((k.factorial : ℂ)) (rlKernelLp ((k : ℝ) + 1) (by positivity))),
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rlKernelLp_ae_eq ((k : ℝ) + 1) (by positivity)),
    ae_restrict_mem measurableSet_Ioo] with x hsm hrl hx
  dsimp only [monomialLp] at hsm ⊢
  rw [hsm, Pi.smul_apply, hrl, rlKernel_of_pos hx.1, smul_eq_mul,
    show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast,
    show (k : ℝ) + 1 = ((k : ℝ) + 1) by rfl, Real.Gamma_nat_eq_factorial]
  have hfac : ((k.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  push_cast
  field_simp [hfac]

private lemma coeFn_finset_sum_lpOne (c : ℕ → ℂ) (s : Finset ℕ) :
    ((∑ k ∈ s, c k • monomialLp k : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)]
      ∑ k ∈ s, ((c k • monomialLp k : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) := by
  induction s using Finset.induction with
  | empty => simpa using Lp.coeFn_zero ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • monomialLp a) (∑ k ∈ s, c k • monomialLp k), ih]
      with x hadd hih
    rw [hadd, Pi.add_apply, hih, Pi.add_apply]

private lemma mem_closure_span_monomialLp (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    g ∈ closure (Submodule.span ℂ (range monomialLp) :
      Set (Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hd := BoundedContinuousFunction.toLp_denseRange (α := ℝ) (E := ℂ)
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (p := (1 : ℝ≥0∞)) ℂ ENNReal.one_ne_top
  obtain ⟨ψ, hψ_dist⟩ := Metric.denseRange_iff.mp hd g (ε / 2) (half_pos hε)
  have hre_cont : ContinuousOn (fun x : ℝ ↦ (ψ x).re) (Icc (0 : ℝ) 1) :=
    (Complex.continuous_re.comp ψ.continuous).continuousOn
  have him_cont : ContinuousOn (fun x : ℝ ↦ (ψ x).im) (Icc (0 : ℝ) 1) :=
    (Complex.continuous_im.comp ψ.continuous).continuousOn
  obtain ⟨Pre, hPre⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x : ℝ ↦ (ψ x).re)
    hre_cont (ε / 5) (by positivity)
  obtain ⟨Pim, hPim⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x : ℝ ↦ (ψ x).im)
    him_cont (ε / 5) (by positivity)
  let N : ℕ := max Pre.natDegree Pim.natDegree + 1
  let c : ℕ → ℂ := fun k ↦ (Pre.coeff k : ℂ) + Complex.I * (Pim.coeff k : ℂ)
  let poly : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
    ∑ k ∈ Finset.range N, c k • monomialLp k
  refine ⟨poly, Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
  have hall_terms : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), ∀ k ∈ Finset.range N,
      ((c k • monomialLp k : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) x =
      c k * (x : ℂ) ^ k :=
    (eventually_all_finset (Finset.range N)).mpr fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul (c k) (monomialLp k), monomialLp_ae_eq k] with x hsm hm
      rw [hsm, Pi.smul_apply, hm, smul_eq_mul]
  have hpoly_ae : (poly : ℝ → ℂ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x : ℝ ↦ ((Pre.eval x : ℝ) : ℂ) + Complex.I * ((Pim.eval x : ℝ) : ℂ) := by
    rw [EventuallyEq]
    filter_upwards [coeFn_finset_sum_lpOne c (Finset.range N), hall_terms] with x hx ht
    change ((∑ k ∈ Finset.range N, c k • monomialLp k :
      Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) x = _
    rw [hx, Finset.sum_apply, Finset.sum_congr rfl ht,
      Pre.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left _ _)),
      Pim.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right _ _)),
      Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]; push_cast; ring
  let ψLp := BoundedContinuousFunction.toLp (1 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) 1)) ℂ ψ
  have hdist_psi : dist ψLp poly < ε / 2 := by
    rw [dist_eq_norm, norm_lpOne_eq_integral_Icc]
    have hcongr : (∫ t in Icc (0 : ℝ) 1, ‖((ψLp - poly :
          Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) t‖) =
        ∫ t in Icc (0 : ℝ) 1,
          ‖ψ t - (((Pre.eval t : ℝ) : ℂ) + Complex.I * ((Pim.eval t : ℝ) : ℂ))‖ := by
      refine setIntegral_congr_ae measurableSet_Icc ?_
      rw [← ae_restrict_iff' measurableSet_Icc]
      filter_upwards [Lp.coeFn_sub ψLp poly,
        BoundedContinuousFunction.coeFn_toLp (1 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) 1)) ℂ ψ,
        hpoly_ae] with t hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    rw [hcongr]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖ψ t - (((Pre.eval t : ℝ) : ℂ) + Complex.I * ((Pim.eval t : ℝ) : ℂ))‖ ≤
          ε / 5 + ε / 5 := fun t ht ↦ by
      have hdecomp : ψ t -
          (((Pre.eval t : ℝ) : ℂ) + Complex.I * ((Pim.eval t : ℝ) : ℂ)) =
          (((ψ t).re - Pre.eval t : ℝ) : ℂ) +
            Complex.I * (((ψ t).im - Pim.eval t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdecomp]
      calc ‖(((ψ t).re - Pre.eval t : ℝ) : ℂ) +
              Complex.I * (((ψ t).im - Pim.eval t : ℝ) : ℂ)‖
          ≤ ‖(((ψ t).re - Pre.eval t : ℝ) : ℂ)‖ +
              ‖Complex.I * (((ψ t).im - Pim.eval t : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |Pre.eval t - (ψ t).re| + |Pim.eval t - (ψ t).im| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm ((ψ t).re) _,
              abs_sub_comm ((ψ t).im) _]
        _ ≤ ε / 5 + ε / 5 := add_le_add (hPre t ht).le (hPim t ht).le
    have hmeas : IntegrableOn (fun t : ℝ ↦
        ‖ψ t - (((Pre.eval t : ℝ) : ℂ) + Complex.I * ((Pim.eval t : ℝ) : ℂ))‖)
        (Icc (0 : ℝ) 1) volume := by
      have hcont : ContinuousOn (fun t : ℝ ↦
          ‖ψ t - (((Pre.eval t : ℝ) : ℂ) + Complex.I * ((Pim.eval t : ℝ) : ℂ))‖)
          (Icc (0 : ℝ) 1) :=
        (ψ.continuous.continuousOn.sub
          ((Complex.continuous_ofReal.continuousOn.comp Pre.continuousOn fun _ _ ↦ mem_univ _).add
            (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp Pim.continuousOn
              fun _ _ ↦ mem_univ _)))).norm
      exact hcont.integrableOn_Icc
    calc ∫ t in Icc (0 : ℝ) 1,
          ‖ψ t - (((Pre.eval t : ℝ) : ℂ) + Complex.I * ((Pim.eval t : ℝ) : ℂ))‖
        ≤ ∫ _ in Icc (0 : ℝ) 1, (ε / 5 + ε / 5) :=
          setIntegral_mono_on hmeas (integrableOn_const (by simp)) measurableSet_Icc hpt
      _ = ε / 5 + ε / 5 := by simp
      _ < ε / 2 := by linarith
  change dist g ψLp < ε / 2 at hψ_dist
  calc dist g poly
      ≤ dist g ψLp + dist ψLp poly := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hψ_dist hdist_psi
    _ = ε := add_halves ε

/-- **Fact 5 on $C([0, 1], \mathbb{C})$**: if $T \in \mathcal{L}(C([0, 1], \mathbb{C}))$ commutes
with $I_0^1$, then $T$ commutes with $R_g$ for every $g \in L^1([0, 1])$. -/
theorem commute_laplaceConvOpCont_of_commute_rlIntegralZeroOpCont_one
    {T : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)}
    (hT : T ∘L rlIntegralZeroOpCont 1 zero_lt_one = rlIntegralZeroOpCont 1 zero_lt_one ∘L T)
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    T ∘L laplaceConvOpCont g = laplaceConvOpCont g ∘L T := by
  have hclm : ∀ h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)),
      laplaceConvOpContCLM h = laplaceConvOpCont h := fun h ↦ by
    rw [laplaceConvOpContCLM]; rfl
  let S : Submodule ℂ (Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :=
    { carrier := {h | T ∘L laplaceConvOpCont h = laplaceConvOpCont h ∘L T}
      add_mem' := fun {a b} ha hb ↦ by
        change T ∘L laplaceConvOpCont (a + b) = laplaceConvOpCont (a + b) ∘L T
        change T ∘L laplaceConvOpCont a = laplaceConvOpCont a ∘L T at ha
        change T ∘L laplaceConvOpCont b = laplaceConvOpCont b ∘L T at hb
        rw [← hclm (a + b), map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
          hclm a, hclm b, ha, hb]
      zero_mem' := by
        change T ∘L laplaceConvOpCont 0 = laplaceConvOpCont 0 ∘L T
        rw [← hclm 0]; simp
      smul_mem' := fun c {a} ha ↦ by
        change T ∘L laplaceConvOpCont (c • a) = laplaceConvOpCont (c • a) ∘L T
        change T ∘L laplaceConvOpCont a = laplaceConvOpCont a ∘L T at ha
        rw [← hclm (c • a), map_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
          hclm a, ha] }
  have hS_closed : IsClosed (S : Set (Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))) :=
    isClosed_eq (continuous_const.clm_comp laplaceConvOpContCLM.continuous)
      (laplaceConvOpContCLM.continuous.clm_comp continuous_const)
  have hS_mono : ∀ k : ℕ, monomialLp k ∈ S := fun k ↦ by
    dsimp only [monomialLp]
    refine S.smul_mem ((k.factorial : ℂ)) ?_
    change T ∘L laplaceConvOpCont (rlKernelLp ((k : ℝ) + 1) (by positivity)) =
      laplaceConvOpCont (rlKernelLp ((k : ℝ) + 1) (by positivity)) ∘L T
    have hpow : T ∘L ((rlIntegralZeroOpCont 1 zero_lt_one) ^ (k + 1) :
          C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)) =
        ((rlIntegralZeroOpCont 1 zero_lt_one) ^ (k + 1) :
          C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)) ∘L T := by
      induction k with
      | zero => simpa using hT
      | succ m ih =>
        calc T ∘L ((rlIntegralZeroOpCont 1 zero_lt_one) ^ (m + 1 + 1) :
              C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ))
            = (T ∘L ((rlIntegralZeroOpCont 1 zero_lt_one) ^ (m + 1) :
                C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ))) ∘L
                rlIntegralZeroOpCont 1 zero_lt_one := by
              rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc]
          _ = (((rlIntegralZeroOpCont 1 zero_lt_one) ^ (m + 1) :
                C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)) ∘L T) ∘L
                rlIntegralZeroOpCont 1 zero_lt_one := by rw [ih]
          _ = ((rlIntegralZeroOpCont 1 zero_lt_one) ^ (m + 1 + 1) :
                C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)) ∘L T := by
              rw [ContinuousLinearMap.comp_assoc, hT, ← ContinuousLinearMap.comp_assoc]
              change (((rlIntegralZeroOpCont 1 zero_lt_one) ^ (m + 1) :
                C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)) *
                  rlIntegralZeroOpCont 1 zero_lt_one) ∘L T = _
              rw [← pow_succ]
    have hrl : (rlIntegralZeroOpCont 1 zero_lt_one) ^ (k + 1) =
        rlIntegralZeroOpCont ((k : ℝ) + 1) (by positivity) := by
      simpa using rlIntegralZeroOpCont_pow zero_lt_one (m := k + 1) (by omega)
    rw [← rlIntegralZeroOpCont_def, ← hrl]
    exact hpow
  have hspan : Submodule.span ℂ (range monomialLp) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hS_mono k)
  exact hS_closed.closure_subset_iff.mpr hspan (mem_closure_span_monomialLp g)

/-- **Fact 5 on $L^p([0, 1])$ ($1 \le p \le \infty$)**: if $T \in \mathcal{L}(L^p([0, 1]))$ commutes
with $I_0^1$, then $T$ commutes with $R_g$ for every $g \in L^1([0, 1])$. -/
theorem commute_laplaceConvOpLp_of_commute_rlIntegralZeroOpLp_one (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {T : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hT : T ∘L rlIntegralZeroOpLp p 1 zero_lt_one = rlIntegralZeroOpLp p 1 zero_lt_one ∘L T)
    (g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    T ∘L laplaceConvOpLp p g = laplaceConvOpLp p g ∘L T := by
  have hclm : ∀ h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)),
      laplaceConvOpLpCLM p h = laplaceConvOpLp p h := fun h ↦ by
    rw [laplaceConvOpLpCLM]; rfl
  let S : Submodule ℂ (Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :=
    { carrier := {h | T ∘L laplaceConvOpLp p h = laplaceConvOpLp p h ∘L T}
      add_mem' := fun {a b} ha hb ↦ by
        change T ∘L laplaceConvOpLp p (a + b) = laplaceConvOpLp p (a + b) ∘L T
        change T ∘L laplaceConvOpLp p a = laplaceConvOpLp p a ∘L T at ha
        change T ∘L laplaceConvOpLp p b = laplaceConvOpLp p b ∘L T at hb
        rw [← hclm (a + b), map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
          hclm a, hclm b, ha, hb]
      zero_mem' := by
        change T ∘L laplaceConvOpLp p 0 = laplaceConvOpLp p 0 ∘L T
        rw [← hclm 0]; simp
      smul_mem' := fun c {a} ha ↦ by
        change T ∘L laplaceConvOpLp p (c • a) = laplaceConvOpLp p (c • a) ∘L T
        change T ∘L laplaceConvOpLp p a = laplaceConvOpLp p a ∘L T at ha
        rw [← hclm (c • a), map_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
          hclm a, ha] }
  have hS_closed : IsClosed (S : Set (Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))) :=
    isClosed_eq (continuous_const.clm_comp (laplaceConvOpLpCLM p).continuous)
      ((laplaceConvOpLpCLM p).continuous.clm_comp continuous_const)
  have hS_mono : ∀ k : ℕ, monomialLp k ∈ S := fun k ↦ by
    dsimp only [monomialLp]
    refine S.smul_mem ((k.factorial : ℂ)) ?_
    change T ∘L laplaceConvOpLp p (rlKernelLp ((k : ℝ) + 1) (by positivity)) =
      laplaceConvOpLp p (rlKernelLp ((k : ℝ) + 1) (by positivity)) ∘L T
    have hpow : T ∘L ((rlIntegralZeroOpLp p 1 zero_lt_one) ^ (k + 1) :
          Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
            Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) =
        ((rlIntegralZeroOpLp p 1 zero_lt_one) ^ (k + 1) :
          Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
            Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) ∘L T := by
      induction k with
      | zero => simpa using hT
      | succ m ih =>
        calc T ∘L ((rlIntegralZeroOpLp p 1 zero_lt_one) ^ (m + 1 + 1) :
              Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
                Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)))
            = (T ∘L ((rlIntegralZeroOpLp p 1 zero_lt_one) ^ (m + 1) :
                Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
                  Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)))) ∘L
                rlIntegralZeroOpLp p 1 zero_lt_one := by
              rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc]
          _ = (((rlIntegralZeroOpLp p 1 zero_lt_one) ^ (m + 1) :
                Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
                  Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) ∘L T) ∘L
                rlIntegralZeroOpLp p 1 zero_lt_one := by rw [ih]
          _ = ((rlIntegralZeroOpLp p 1 zero_lt_one) ^ (m + 1 + 1) :
                Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
                  Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) ∘L T := by
              rw [ContinuousLinearMap.comp_assoc, hT, ← ContinuousLinearMap.comp_assoc]
              change (((rlIntegralZeroOpLp p 1 zero_lt_one) ^ (m + 1) :
                Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
                  Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) *
                  rlIntegralZeroOpLp p 1 zero_lt_one) ∘L T = _
              rw [← pow_succ]
    have hrl : (rlIntegralZeroOpLp p 1 zero_lt_one) ^ (k + 1) =
        rlIntegralZeroOpLp p ((k : ℝ) + 1) (by positivity) := by
      simpa using rlIntegralZeroOpLp_pow p zero_lt_one (m := k + 1) (by omega)
    rw [← rlIntegralZeroOpLp_def, ← hrl]
    exact hpow
  have hspan : Submodule.span ℂ (range monomialLp) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hS_mono k)
  exact hS_closed.closure_subset_iff.mpr hspan (mem_closure_span_monomialLp g)

end Papers.arxiv_2608_00021

end
