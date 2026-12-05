module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Fang, Feng Guo, Aman Mishra, P.
   Muthukumar, "Critical Norm Profiles for Finite-Prime Composition Operators on the Hardy Space
   of Dirichlet Series", arXiv:2608.26041 (v1), https://arxiv.org/abs/2608.26041. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Hardy–Hilbert Space of Dirichlet Series and Finite-Prime Coefficient Realization

This module develops the Hardy–Hilbert space $\mathcal{H}^2$ of Dirichlet series on the open right
half-plane $\mathbb{C}_{1/2} = \{s \in \mathbb{C} : \mathrm{Re}\,s > 1/2\}$, its evaluation
functionals and bounded composition operators $C_\varphi$, the finite-prime coefficient operator
$T_{\sigma, \boldsymbol{r}} : \ell^2(\mathbb{N}^+) \to \ell^2(\mathbb{N}^d)$, output Gram operator
$A_{\sigma, \boldsymbol{r}} = T_{\sigma, \boldsymbol{r}} T_{\sigma, \boldsymbol{r}}^*$, and the
Brevig–Perfekt quadratic subordination inequality under standard Lean axioms.

## Main declarations
* `Papers.«arxiv-2608.26041».halfPlaneOneHalf`, `HardyDirichletSpace`, `dirichletCoeffEquiv`,
  `evalHardyDirichletCLM`, `dirichletCompositionOp`, `finitePrimeSymbol`, `coeffOp`,
  `finitePrimeCompositionOp`, `outputGramOp`, `norm_finitePrimeCompositionOp_eq_norm_coeffOp`,
  `outputGramOp_matrix_entry`, `norm_finitePrimeCompositionOp_sq_le`.

## Source correspondence
In `arXiv:2608.26041v1` (`Affine26Aug2026.tex`):
* Section 1.1 (lines 128–170): `HardyDirichletSpace`, `dirichletCoeffEquiv`,
  `dirichletCompositionOp`.
* Section 3 (lines 768–1182, 1710–1739): Proposition 3.1
  (`norm_finitePrimeCompositionOp_eq_norm_coeffOp`), Proposition 3.2 (`outputGramOp_matrix_entry`),
  and quadratic subordination (`norm_finitePrimeCompositionOp_sq_le`).

## Formalization notes
None.
-/

@[expose] public section
open Complex Filter Finset
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Papers.arxiv_2608_26041
/-! ### 1. Genuine Hardy–Hilbert space of Dirichlet series -/

/-- The open right half-plane $\{s \in \mathbb{C} : 1/2 < \mathrm{Re}\,s\}$. -/
def halfPlaneOneHalf : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re}

/-- Unfolding lemma for `halfPlaneOneHalf`. -/
theorem halfPlaneOneHalf_def : halfPlaneOneHalf = {s : ℂ | (1 / 2 : ℝ) < s.re} := rfl

/-- Membership in `halfPlaneOneHalf` is equivalent to `1 / 2 < s.re`. -/
@[simp, grind =]
theorem mem_halfPlaneOneHalf_iff {s : ℂ} : s ∈ halfPlaneOneHalf ↔ (1 / 2 : ℝ) < s.re := Iff.rfl

/-- Evaluation of the Dirichlet series $\sum_{n=1}^{\infty} a_n n^{-s}$ for $a \in \ell^2$. -/
noncomputable def dirichletSeriesEval (a : lp (fun _ : ℕ+ ↦ ℂ) 2) (s : ℂ) : ℂ :=
  ∑' n : ℕ+, a n * (n : ℂ) ^ (-s)

/-- Unfolding lemma for `dirichletSeriesEval`. -/
theorem dirichletSeriesEval_def (a : lp (fun _ : ℕ+ ↦ ℂ) 2) (s : ℂ) :
    dirichletSeriesEval a s = ∑' n : ℕ+, a n * (n : ℂ) ^ (-s) := rfl

private def pnatSuccEquiv : ℕ ≃ ℕ+ :=
  ⟨fun k ↦ ⟨k + 1, k.succ_pos⟩, fun n ↦ (n : ℕ) - 1, fun _ ↦ by simp,
    fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos)⟩
@[simp] private lemma coe_pnatSuccEquiv (k : ℕ) : (pnatSuccEquiv k : ℕ) = k + 1 := rfl
private lemma norm_pnat_cpow_neg (n : ℕ+) (s : ℂ) : ‖(n : ℂ) ^ (-s)‖ = ((n : ℕ) : ℝ) ^ (-s.re) := by
  rw [show (n : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr n.pos) (-s), neg_re]
private lemma hasSum_pnat_rpow_neg_re {σ : ℝ} (hσ : 1 / 2 < σ) :
    HasSum (fun n : ℕ+ ↦ (((n : ℕ) : ℝ) ^ (-σ)) ^ (2 : ℝ)) (riemannZeta (2 * (σ : ℂ))).re := by
  have h0 := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by linarith : 1 < 2 * σ)
  rw [show ((2 * σ : ℝ) : ℂ) = 2 * (σ : ℂ) by push_cast; rfl] at h0
  rw [← pnatSuccEquiv.hasSum_iff]; refine h0.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, coe_pnatSuccEquiv, Nat.cast_add, Nat.cast_one,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]; congr 1; ring
private lemma holderConjugate_two :
    ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
  rw [Real.holderConjugate_iff]; norm_num
private noncomputable def evalKernelLp {σ : ℝ} (hσ : 1 / 2 < σ) : lp (fun _ : ℕ+ ↦ ℝ) 2 :=
  ⟨fun n ↦ ((n : ℕ) : ℝ) ^ (-σ), memℓp_gen <| by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
      (hasSum_pnat_rpow_neg_re hσ).summable⟩
private lemma norm_evalKernelLp_sq {σ : ℝ} (hσ : 1 / 2 < σ) :
    ‖evalKernelLp hσ‖ ^ 2 = (riemannZeta (2 * (σ : ℂ))).re := by
  have hnorm := lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (evalKernelLp hσ)
  rw [show ‖evalKernelLp hσ‖ ^ 2 = ‖evalKernelLp hσ‖ ^ (2 : ℝ≥0∞).toReal by norm_cast]
  exact hnorm.unique <| by
    simpa [evalKernelLp, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
      hasSum_pnat_rpow_neg_re hσ
private lemma summable_norm_mul_pnat_rpow_neg (a : lp (fun _ : ℕ+ ↦ ℂ) 2) {σ : ℝ}
    (hσ : 1 / 2 < σ) : Summable (fun n : ℕ+ ↦ ‖a n‖ * ((n : ℕ) : ℝ) ^ (-σ)) :=
  (lp.summable_mul holderConjugate_two (lp.toNorm a) (evalKernelLp hσ)).congr fun _ ↦ by
    simp [evalKernelLp, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- For $s \in \mathbb{C}_{1/2}$ and $a \in \ell^2(\mathbb{N}^+)$, $\sum_{n \ge 1} a_n n^{-s}$
converges absolutely. -/
theorem summable_dirichletSeries_term (a : lp (fun _ : ℕ+ ↦ ℂ) 2) {s : ℂ}
    (hs : s ∈ halfPlaneOneHalf) : Summable (fun n : ℕ+ ↦ a n * (n : ℂ) ^ (-s)) :=
  Summable.of_norm_bounded (summable_norm_mul_pnat_rpow_neg a hs) fun n ↦ by
    rw [norm_mul, norm_pnat_cpow_neg]
private lemma norm_dirichletSeriesEval_sq_le (a : lp (fun _ : ℕ+ ↦ ℂ) 2) {s : ℂ}
    (hs : s ∈ halfPlaneOneHalf) :
    ‖dirichletSeriesEval a s‖ ^ 2 ≤ (riemannZeta (2 * (s.re : ℂ))).re * ‖a‖ ^ 2 := by
  have hcs := lp.tsum_mul_le_mul_norm holderConjugate_two (lp.toNorm a) (evalKernelLp hs)
  have hle : ‖dirichletSeriesEval a s‖ ≤ ‖a‖ * ‖evalKernelLp hs‖ := calc
    ‖dirichletSeriesEval a s‖ ≤ ∑' n : ℕ+, ‖a n * (n : ℂ) ^ (-s)‖ :=
      norm_tsum_le_tsum_norm (summable_dirichletSeries_term a hs).norm
    _ = ∑' n : ℕ+, ‖(lp.toNorm a) n‖ * ‖(evalKernelLp hs) n‖ := tsum_congr fun n ↦ by
      rw [norm_mul, norm_pnat_cpow_neg]
      simp [evalKernelLp, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    _ ≤ ‖lp.toNorm a‖ * ‖evalKernelLp hs‖ := hcs.2
    _ = ‖a‖ * ‖evalKernelLp hs‖ := by rw [lp.norm_toNorm]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rwa [mul_pow, norm_evalKernelLp_sq hs, mul_comm] at hsq
private lemma dirichletSeriesEval_sub (a b : lp (fun _ : ℕ+ ↦ ℂ) 2) {s : ℂ}
    (hs : s ∈ halfPlaneOneHalf) :
    dirichletSeriesEval (a - b) s = dirichletSeriesEval a s - dirichletSeriesEval b s := by
  simp only [dirichletSeriesEval, lp.coeFn_sub, Pi.sub_apply, sub_mul]
  exact (summable_dirichletSeries_term a hs).tsum_sub (summable_dirichletSeries_term b hs)
private lemma eq_zero_of_dirichletSeriesEval_eq_zero {c : lp (fun _ : ℕ+ ↦ ℂ) 2}
    (hc : ∀ s ∈ halfPlaneOneHalf, dirichletSeriesEval c s = 0) : c = 0 := by
  classical
  by_contra hne
  have hex : ∃ k : ℕ, c (pnatSuccEquiv k) ≠ 0 := by
    by_contra! hall
    exact hne (lp.ext (funext fun n ↦ pnatSuccEquiv.right_inv n ▸ hall ((n : ℕ) - 1)))
  let m₀ : ℕ := Nat.find hex
  have hm₀_ne : c (pnatSuccEquiv m₀) ≠ 0 := Nat.find_spec hex
  have hm₀_min : ∀ k < m₀, c (pnatSuccEquiv k) = 0 := fun k hk ↦ not_ne_iff.mp (Nat.find_min hex hk)
  set M : ℝ := (m₀ : ℝ) + 1; have hM_pos : 0 < M := by positivity
  have hsum2 : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-2 : ℝ)) :=
    (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by norm_num : (1 : ℝ) < 2)).summable
  set S : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ (-2 : ℝ)
  have hbound : ∀ k : ℕ, ‖c (pnatSuccEquiv m₀)‖ ≤ (‖c‖ * M ^ 2 * S) * (M / (M + 1)) ^ k := by
    intro k; set σ : ℝ := (k : ℝ) + 2
    have hσ_mem : (σ : ℂ) ∈ halfPlaneOneHalf := by
      rw [mem_halfPlaneOneHalf_iff, ofReal_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    let g : ℕ+ → ℂ := fun n ↦ c n * (n : ℂ) ^ (-(σ : ℂ))
    have hsum_nat : Summable (fun i : ℕ ↦ g (pnatSuccEquiv i)) :=
      pnatSuccEquiv.summable_iff.mpr (summable_dirichletSeries_term c hσ_mem)
    have hzero : ∑' i : ℕ, g (pnatSuccEquiv i) = 0 :=
      (pnatSuccEquiv.tsum_eq g).trans (hc (σ : ℂ) hσ_mem)
    rw [← hsum_nat.sum_add_tsum_nat_add (m₀ + 1), Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi ↦ by simp [g, hm₀_min i (Finset.mem_range.mp hi)]),
      zero_add] at hzero
    have htail_sum := ((summable_nat_add_iff (m₀ + 1)).mpr hsum_nat).norm
    have hle1 : ‖c (pnatSuccEquiv m₀)‖ * M ^ (-σ) ≤
        ∑' j : ℕ, ‖g (pnatSuccEquiv (j + (m₀ + 1)))‖ := by
      have hn0 : ‖g (pnatSuccEquiv m₀)‖ = ‖c (pnatSuccEquiv m₀)‖ * M ^ (-σ) := by
        dsimp only [g]; rw [norm_mul, norm_pnat_cpow_neg (pnatSuccEquiv m₀) (σ : ℂ), ofReal_re]
        simp [M]
      rw [← hn0, eq_neg_of_add_eq_zero_left hzero, norm_neg]; exact norm_tsum_le_tsum_norm htail_sum
    calc ‖c (pnatSuccEquiv m₀)‖
        = (‖c (pnatSuccEquiv m₀)‖ * M ^ (-σ)) * M ^ σ := by
          rw [mul_assoc, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ ∑' j : ℕ, ‖g (pnatSuccEquiv (j + (m₀ + 1)))‖ * M ^ σ := by
          rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ ≤ ∑' j : ℕ, (‖c‖ * M ^ 2 * (M / (M + 1)) ^ k) * ((j : ℝ) + 1) ^ (-2 : ℝ) := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_) (htail_sum.mul_right _) (hsum2.mul_left _)
          set N : ℝ := ((pnatSuccEquiv (j + (m₀ + 1)) : ℕ) : ℝ)
          have hN_eq : N = (j : ℝ) + (M + 1) := by
            simp only [N, coe_pnatSuccEquiv, M]; push_cast; ring
          have hN_pos : 0 < N := by linarith [Nat.cast_nonneg (α := ℝ) j]
          dsimp only [g]; rw [norm_mul, norm_pnat_cpow_neg, ofReal_re]
          have hcn : ‖c (pnatSuccEquiv (j + (m₀ + 1)))‖ ≤ ‖c‖ := lp.norm_apply_le_norm (by simp) c _
          have hrpow : N ^ (-σ) * M ^ σ = (M / N) ^ k * M ^ 2 * N ^ (-2 : ℝ) := by
            rw [show M ^ σ = M ^ (k : ℝ) * M ^ (2 : ℝ) from Real.rpow_add hM_pos k 2,
              show N ^ (-σ) = N ^ (-(k : ℝ)) * N ^ (-2 : ℝ) by
                rw [show -σ = -(k : ℝ) + (-2 : ℝ) by simp [σ]; ring, Real.rpow_add hN_pos],
              Real.rpow_natCast, Real.rpow_two, Real.rpow_neg hN_pos.le, Real.rpow_natCast,
              div_pow, div_eq_mul_inv]; ring
          have hMN : (M / N) ^ k ≤ (M / (M + 1)) ^ k := pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left hM_pos.le (by positivity)
              (by linarith [Nat.cast_nonneg (α := ℝ) j])) k
          have hNj : N ^ (-2 : ℝ) ≤ ((j : ℝ) + 1) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hN_pos.le, Real.rpow_neg (by positivity)]; simp only [Real.rpow_two]
            exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          calc ‖c (pnatSuccEquiv (j + (m₀ + 1)))‖ * N ^ (-σ) * M ^ σ
              ≤ ‖c‖ * ((M / N) ^ k * M ^ 2 * N ^ (-2 : ℝ)) := by
                rw [mul_assoc, hrpow]; exact mul_le_mul_of_nonneg_right hcn (by positivity)
            _ ≤ ‖c‖ * ((M / (M + 1)) ^ k * M ^ 2 * ((j : ℝ) + 1) ^ (-2 : ℝ)) := by gcongr
            _ = (‖c‖ * M ^ 2 * (M / (M + 1)) ^ k) * ((j : ℝ) + 1) ^ (-2 : ℝ) := by ring
      _ = (‖c‖ * M ^ 2 * S) * (M / (M + 1)) ^ k := by rw [tsum_mul_left]; ring
  have htend : Tendsto (fun k : ℕ ↦ (‖c‖ * M ^ 2 * S) * (M / (M + 1)) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith))).const_mul (‖c‖ * M ^ 2 * S)
  exact hm₀_ne (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound)))

/-- Two $\ell^2$ Dirichlet series agree pointwise on $\mathbb{C}_{1/2}$ iff their coefficient
sequences coincide. -/
theorem dirichletSeriesEval_eqOn_iff {a b : lp (fun _ : ℕ+ ↦ ℂ) 2} :
    Set.EqOn (dirichletSeriesEval a) (dirichletSeriesEval b) halfPlaneOneHalf ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Set.eqOn_refl _ _⟩
  rw [← sub_eq_zero]; exact eq_zero_of_dirichletSeriesEval_eq_zero fun s hs ↦ by
    rw [dirichletSeriesEval_sub a b hs, h hs, sub_self]

/-- The Hardy–Hilbert space $\mathcal{H}^2$ of Dirichlet series on $\mathbb{C}_{1/2}$, modeled as
genuine functions on $\mathbb{C}_{1/2}$ with square-summable Dirichlet coefficients. -/
@[ext]
structure HardyDirichletSpace where
  /-- The underlying function on $\mathbb{C}_{1/2}$. -/
  toFun : halfPlaneOneHalf → ℂ
  /-- Existence of an $\ell^2(\mathbb{N}^+)$ Dirichlet coefficient sequence representing `toFun`. -/
  exists_coeff' : ∃ a : lp (fun _ : ℕ+ ↦ ℂ) 2,
    ∀ s : halfPlaneOneHalf, toFun s = dirichletSeriesEval a s.1

namespace HardyDirichletSpace
/-- Function coercion from `HardyDirichletSpace` to $\mathbb{C}_{1/2} \to \mathbb{C}$. -/
instance instFunLike : FunLike HardyDirichletSpace halfPlaneOneHalf ℂ where
  coe := HardyDirichletSpace.toFun
  coe_injective := by intro f g h; cases f; cases g; congr

/-- Coercion of `HardyDirichletSpace.mk` is its underlying function. -/
@[simp] theorem coe_mk (f : halfPlaneOneHalf → ℂ) (hf) : ⇑(HardyDirichletSpace.mk f hf) = f := rfl

/-- The identically zero Dirichlet series in `HardyDirichletSpace`. -/
instance instZero : Zero HardyDirichletSpace :=
  ⟨⟨0, by exact ⟨0, fun _ ↦ by simp [dirichletSeriesEval]⟩⟩⟩
@[simp] theorem coe_zero : ⇑(0 : HardyDirichletSpace) = 0 := rfl
@[simp] theorem zero_apply (s : halfPlaneOneHalf) : (0 : HardyDirichletSpace) s = 0 := rfl
/-- Pointwise addition on `HardyDirichletSpace`. -/
instance instAdd : Add HardyDirichletSpace where
  add f g := ⟨⇑f + ⇑g, by
    rcases f.exists_coeff' with ⟨a, ha⟩; rcases g.exists_coeff' with ⟨b, hb⟩
    refine ⟨a + b, fun s ↦ ?_⟩; change f.toFun s + g.toFun s = dirichletSeriesEval (a + b) s.1
    rw [ha s, hb s]; simp only [dirichletSeriesEval, lp.coeFn_add, Pi.add_apply, add_mul]
    exact ((summable_dirichletSeries_term a s.2).tsum_add
      (summable_dirichletSeries_term b s.2)).symm⟩
@[simp] theorem coe_add (f g : HardyDirichletSpace) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem add_apply (f g : HardyDirichletSpace) (s : halfPlaneOneHalf) :
    (f + g) s = f s + g s := rfl
/-- Pointwise negation on `HardyDirichletSpace`. -/
instance instNeg : Neg HardyDirichletSpace where
  neg f := ⟨-⇑f, by
    rcases f.exists_coeff' with ⟨a, ha⟩; refine ⟨-a, fun s ↦ ?_⟩
    change -f.toFun s = dirichletSeriesEval (-a) s.1
    rw [ha s]; simp [dirichletSeriesEval, tsum_neg]⟩
@[simp] theorem coe_neg (f : HardyDirichletSpace) : ⇑(-f) = -⇑f := rfl
@[simp] theorem neg_apply (f : HardyDirichletSpace) (s : halfPlaneOneHalf) : (-f) s = -f s := rfl
/-- Pointwise subtraction on `HardyDirichletSpace`. -/
instance instSub : Sub HardyDirichletSpace where
  sub f g := ⟨⇑f - ⇑g, by
    rcases f.exists_coeff' with ⟨a, ha⟩; rcases g.exists_coeff' with ⟨b, hb⟩
    refine ⟨a - b, fun s ↦ ?_⟩; change f.toFun s - g.toFun s = dirichletSeriesEval (a - b) s.1
    rw [ha s, hb s, dirichletSeriesEval_sub a b s.2]⟩
@[simp] theorem coe_sub (f g : HardyDirichletSpace) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem sub_apply (f g : HardyDirichletSpace) (s : halfPlaneOneHalf) :
    (f - g) s = f s - g s := rfl
/-- Pointwise complex scalar multiplication on `HardyDirichletSpace`. -/
instance instSMulComplex : SMul ℂ HardyDirichletSpace where
  smul c f := ⟨c • ⇑f, by
    rcases f.exists_coeff' with ⟨a, ha⟩; refine ⟨c • a, fun s ↦ ?_⟩
    change c * f.toFun s = dirichletSeriesEval (c • a) s.1
    rw [ha s]; simp [dirichletSeriesEval, mul_assoc, tsum_mul_left]⟩
@[simp] theorem coe_smul (c : ℂ) (f : HardyDirichletSpace) : ⇑(c • f) = c • ⇑f := rfl
@[simp] theorem smul_apply (c : ℂ) (f : HardyDirichletSpace) (s : halfPlaneOneHalf) :
    (c • f) s = c * f s := rfl
/-- Pointwise natural-number scalar multiplication on `HardyDirichletSpace`. -/
instance instSMulNat : SMul ℕ HardyDirichletSpace where
  smul n f := ⟨n • ⇑f, by
    rcases f.exists_coeff' with ⟨a, ha⟩; refine ⟨n • a, fun s ↦ ?_⟩
    change n • f.toFun s = dirichletSeriesEval (n • a) s.1
    rw [ha s]; simp [dirichletSeriesEval, nsmul_eq_mul, mul_assoc, tsum_mul_left]⟩
/-- Pointwise integer scalar multiplication on `HardyDirichletSpace`. -/
instance instSMulInt : SMul ℤ HardyDirichletSpace where
  smul z f := ⟨z • ⇑f, by
    rcases f.exists_coeff' with ⟨a, ha⟩; refine ⟨z • a, fun s ↦ ?_⟩
    change z • f.toFun s = dirichletSeriesEval (z • a) s.1
    rw [ha s]; simp [dirichletSeriesEval, zsmul_eq_mul, mul_assoc, tsum_mul_left]⟩

/-- Underlying additive commutative group structure on `HardyDirichletSpace`. -/
@[instance_reducible]
def addCommGroup : AddCommGroup HardyDirichletSpace :=
  Function.Injective.addCommGroup (DFunLike.coe : HardyDirichletSpace → halfPlaneOneHalf → ℂ)
    (by exact DFunLike.coe_injective) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Map sending $f \in \mathcal{H}^2$ to its unique $\ell^2(\mathbb{N}^+)$ coefficient sequence. -/
noncomputable def coeffFn (f : HardyDirichletSpace) : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  f.exists_coeff'.choose
private lemma coeffFn_spec (f : HardyDirichletSpace) (s : halfPlaneOneHalf) :
    dirichletSeriesEval (coeffFn f) s.1 = f s := (f.exists_coeff'.choose_spec s).symm
private lemma coeffFn_injective : Function.Injective coeffFn := fun f g h ↦
  DFunLike.ext f g fun s ↦ by rw [← coeffFn_spec f s, ← coeffFn_spec g s, h]
private lemma coeffFn_add (f g : HardyDirichletSpace) : coeffFn (f + g) = coeffFn f + coeffFn g :=
  dirichletSeriesEval_eqOn_iff.mp fun s hs ↦ by
    rw [coeffFn_spec (f + g) ⟨s, hs⟩, add_apply, ← coeffFn_spec f ⟨s, hs⟩, ← coeffFn_spec g ⟨s, hs⟩]
    simp only [dirichletSeriesEval, lp.coeFn_add, Pi.add_apply, add_mul]
    exact ((summable_dirichletSeries_term _ hs).tsum_add
      (summable_dirichletSeries_term _ hs)).symm
private lemma coeffFn_smul (c : ℂ) (f : HardyDirichletSpace) : coeffFn (c • f) = c • coeffFn f :=
  dirichletSeriesEval_eqOn_iff.mp fun s hs ↦ by
    rw [coeffFn_spec (c • f) ⟨s, hs⟩, smul_apply, ← coeffFn_spec f ⟨s, hs⟩]
    simp [dirichletSeriesEval, mul_assoc, tsum_mul_left]
end HardyDirichletSpace

/-- Normed additive group structure on `HardyDirichletSpace` via $\ell^2(\mathbb{N}^+)$ norms. -/
noncomputable instance instNormedAddCommGroupHardyDirichletSpace :
    NormedAddCommGroup HardyDirichletSpace :=
  let _ := HardyDirichletSpace.addCommGroup
  NormedAddCommGroup.induced HardyDirichletSpace (lp (fun _ : ℕ+ ↦ ℂ) 2)
    ({ toFun := HardyDirichletSpace.coeffFn
       map_zero' := by
         refine dirichletSeriesEval_eqOn_iff.mp fun s hs ↦ ?_
         rw [HardyDirichletSpace.coeffFn_spec 0 ⟨s, hs⟩]; simp [dirichletSeriesEval]
       map_add' := by exact HardyDirichletSpace.coeffFn_add } :
      HardyDirichletSpace →+ lp (fun _ : ℕ+ ↦ ℂ) 2) (by exact HardyDirichletSpace.coeffFn_injective)
/-- Complex inner product space structure on `HardyDirichletSpace` via $\ell^2(\mathbb{N}^+)$. -/
noncomputable instance instInnerProductSpaceHardyDirichletSpace :
    InnerProductSpace ℂ HardyDirichletSpace :=
  { toModule := Function.Injective.module ℂ
      ({ toFun := (DFunLike.coe : HardyDirichletSpace → halfPlaneOneHalf → ℂ)
         map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : HardyDirichletSpace →+ _)
      (by exact DFunLike.coe_injective) (fun _ _ ↦ rfl)
    norm_smul_le := fun c f ↦ by
      change ‖HardyDirichletSpace.coeffFn (c • f)‖ ≤ ‖c‖ * ‖HardyDirichletSpace.coeffFn f‖
      rw [HardyDirichletSpace.coeffFn_smul, norm_smul]
    inner := fun f g ↦ ⟪HardyDirichletSpace.coeffFn f, HardyDirichletSpace.coeffFn g⟫_ℂ
    norm_sq_eq_re_inner := fun f ↦ by
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (HardyDirichletSpace.coeffFn f)
    conj_inner_symm := fun f g ↦ by
      exact inner_conj_symm (𝕜 := ℂ) (HardyDirichletSpace.coeffFn f) (HardyDirichletSpace.coeffFn g)
    add_left := fun f g h ↦ by
      change ⟪HardyDirichletSpace.coeffFn (f + g), HardyDirichletSpace.coeffFn h⟫_ℂ = _
      rw [HardyDirichletSpace.coeffFn_add, inner_add_left]
    smul_left := fun f g c ↦ by
      change ⟪HardyDirichletSpace.coeffFn (c • f), HardyDirichletSpace.coeffFn g⟫_ℂ = _
      rw [HardyDirichletSpace.coeffFn_smul, inner_smul_left] }

/-- The canonical unitary equivalence $\mathcal{H}^2 \simeq_{\mathbb{C}} \ell^2(\mathbb{N}^+)$. -/
noncomputable def dirichletCoeffEquiv : HardyDirichletSpace ≃ₗᵢ[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 where
  toFun := HardyDirichletSpace.coeffFn
  invFun a := ⟨fun s ↦ dirichletSeriesEval a s.1, ⟨a, fun _ ↦ rfl⟩⟩
  left_inv f := by ext s; exact HardyDirichletSpace.coeffFn_spec f s
  right_inv a := by
    let g : HardyDirichletSpace := ⟨fun s ↦ dirichletSeriesEval a s.1, ⟨a, fun _ ↦ rfl⟩⟩
    exact dirichletSeriesEval_eqOn_iff.mp fun s hs ↦ HardyDirichletSpace.coeffFn_spec g ⟨s, hs⟩
  map_add' := by exact HardyDirichletSpace.coeffFn_add
  map_smul' := by exact HardyDirichletSpace.coeffFn_smul
  norm_map' _ := rfl
/-- Completeness of `HardyDirichletSpace`, making $\mathcal{H}^2$ a complex Hilbert space. -/
instance instCompleteSpaceHardyDirichletSpace : CompleteSpace HardyDirichletSpace := by
  exact dirichletCoeffEquiv.toIsometryEquiv.completeSpace

/-- Evaluating `dirichletSeriesEval (dirichletCoeffEquiv f)` at $s \in \mathbb{C}_{1/2}$ gives
$f(s)$. -/
@[simp, grind =] theorem dirichletSeriesEval_dirichletCoeffEquiv (f : HardyDirichletSpace)
    (s : halfPlaneOneHalf) : dirichletSeriesEval (dirichletCoeffEquiv f) s.1 = f s := by
  exact HardyDirichletSpace.coeffFn_spec f s
/-- Applying `dirichletCoeffEquiv.symm a` at $s \in \mathbb{C}_{1/2}$ evaluates the Dirichlet series
with coefficients $a$. -/
@[simp, grind =] theorem dirichletCoeffEquiv_symm_apply (a : lp (fun _ : ℕ+ ↦ ℂ) 2)
    (s : halfPlaneOneHalf) : (dirichletCoeffEquiv.symm a) s = dirichletSeriesEval a s.1 := rfl
/-- Reproducing-kernel Cauchy–Schwarz bound $|f(s)|^2 \le \zeta(2\,\mathrm{Re}\,s)\|f\|^2$. -/
theorem norm_eval_sq_le_zeta_mul_norm_sq (f : HardyDirichletSpace) (s : halfPlaneOneHalf) :
    ‖f s‖ ^ 2 ≤ (riemannZeta (2 * ((s : ℂ).re : ℂ))).re * ‖f‖ ^ 2 := by
  rw [← dirichletSeriesEval_dirichletCoeffEquiv f s, ← dirichletCoeffEquiv.norm_map f]
  simpa using norm_dirichletSeriesEval_sq_le (dirichletCoeffEquiv f) s.2

/-- Pointwise evaluation at $s \in \mathbb{C}_{1/2}$ as a continuous linear functional on
`HardyDirichletSpace`. -/
noncomputable def evalHardyDirichletCLM (s : halfPlaneOneHalf) : HardyDirichletSpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : HardyDirichletSpace ↦ f s, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (riemannZeta (2 * ((s : ℂ).re : ℂ))).re) (by
      intro f; have hz_nn : 0 ≤ (riemannZeta (2 * ((s : ℂ).re : ℂ))).re := by
        rw [← norm_evalKernelLp_sq s.2]; positivity
      have hsq := norm_eval_sq_le_zeta_mul_norm_sq f s
      rw [← Real.sq_sqrt hz_nn, ← mul_pow, sq, sq] at hsq
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq)
/-- Evaluating `evalHardyDirichletCLM s` at `f` yields `f s`. -/
@[simp, grind =] theorem evalHardyDirichletCLM_apply (s : halfPlaneOneHalf)
    (f : HardyDirichletSpace) : evalHardyDirichletCLM s f = f s := rfl

/-- Predicate stating that $\varphi : \mathbb{C} \to \mathbb{C}$ maps $\mathbb{C}_{1/2}$ into itself
and pulls every function in `HardyDirichletSpace` back into `HardyDirichletSpace`. -/
structure InducesDirichletCompositionOp (φ : ℂ → ℂ) : Prop where
  /-- The symbol $\varphi$ maps $\mathbb{C}_{1/2}$ into $\mathbb{C}_{1/2}$. -/
  mapsTo : Set.MapsTo φ halfPlaneOneHalf halfPlaneOneHalf
  /-- Precomposition with $\varphi$ preserves $\mathcal{H}^2$. -/
  comp_mem : ∀ f : HardyDirichletSpace, ∃ g : HardyDirichletSpace,
    ∀ s : halfPlaneOneHalf, g s = f ⟨φ s.1, by exact mapsTo s.2⟩
/-- Algebraic linear map underlying `dirichletCompositionOp`. -/
noncomputable def dirichletCompositionLinearMap (φ : ℂ → ℂ)
    (hφ : InducesDirichletCompositionOp φ) : HardyDirichletSpace →ₗ[ℂ] HardyDirichletSpace where
  toFun f := (hφ.comp_mem f).choose
  map_add' := by
    intro f₁ f₂; refine DFunLike.ext _ _ fun s ↦ ((hφ.comp_mem (f₁ + f₂)).choose_spec s).trans ?_
    change f₁ _ + f₂ _ = (hφ.comp_mem f₁).choose s + (hφ.comp_mem f₂).choose s
    rw [(hφ.comp_mem f₁).choose_spec s, (hφ.comp_mem f₂).choose_spec s]
  map_smul' := by
    intro c f; refine DFunLike.ext _ _ fun s ↦ ((hφ.comp_mem (c • f)).choose_spec s).trans ?_
    change c * f _ = c * (hφ.comp_mem f).choose s; rw [(hφ.comp_mem f).choose_spec s]

/-- The bounded composition operator $C_\varphi : \mathcal{H}^2 \to \mathcal{H}^2$,
$(C_\varphi f)(s) = f(\varphi(s))$, constructed via the closed graph theorem. -/
noncomputable def dirichletCompositionOp (φ : ℂ → ℂ) (hφ : InducesDirichletCompositionOp φ) :
    HardyDirichletSpace →L[ℂ] HardyDirichletSpace where
  toLinearMap := dirichletCompositionLinearMap φ hφ
  cont := by
    refine (dirichletCompositionLinearMap φ hφ).continuous_of_isClosed_graph ?_
    have hgraph : ((dirichletCompositionLinearMap φ hφ).graph :
        Set (HardyDirichletSpace × HardyDirichletSpace)) =
        ⋂ s : halfPlaneOneHalf, {p | evalHardyDirichletCLM s p.2 =
          evalHardyDirichletCLM ⟨φ s.1, by exact hφ.mapsTo s.2⟩ p.1} := by
      ext ⟨f, g⟩; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, evalHardyDirichletCLM_apply]; rw [DFunLike.ext_iff]
      exact ⟨fun h s ↦ (h s).trans ((hφ.comp_mem f).choose_spec s),
        fun h s ↦ (h s).trans ((hφ.comp_mem f).choose_spec s).symm⟩
    rw [hgraph]; exact isClosed_iInter fun s ↦ isClosed_eq
      ((evalHardyDirichletCLM s).continuous.comp continuous_snd)
      ((evalHardyDirichletCLM ⟨φ s.1, by exact hφ.mapsTo s.2⟩).continuous.comp continuous_fst)
/-- Pointwise evaluation of `dirichletCompositionOp`: $(C_\varphi f)(s) = f(\varphi(s))$. -/
@[simp, grind =] theorem dirichletCompositionOp_apply (φ : ℂ → ℂ)
    (hφ : InducesDirichletCompositionOp φ) (f : HardyDirichletSpace) (s : halfPlaneOneHalf) :
    dirichletCompositionOp φ hφ f s = f ⟨φ s.1, by exact hφ.mapsTo s.2⟩ := by
  exact (hφ.comp_mem f).choose_spec s
attribute [irreducible] dirichletCompositionOp

/-! ### 2. Multi-index combinatorics and prime monomials -/
/-- Total degree $|\alpha| = \sum_{j=1}^d \alpha_j$ of $\alpha : \mathrm{Fin}\,d \to \mathbb{N}$. -/
def multiDeg {d : ℕ} (α : Fin d → ℕ) : ℕ := ∑ j, α j
/-- Unfolding lemma for `multiDeg`. -/
theorem multiDeg_def {d : ℕ} (α : Fin d → ℕ) : multiDeg α = ∑ j, α j := rfl
/-- The zero multi-index has total degree `0`. -/
@[simp] theorem multiDeg_zero {d : ℕ} : multiDeg (0 : Fin d → ℕ) = 0 := by simp [multiDeg]

/-- Total degree is additive in multi-indices. -/
theorem multiDeg_add {d : ℕ} (α β : Fin d → ℕ) : multiDeg (α + β) = multiDeg α + multiDeg β := by
  simp [multiDeg, Finset.sum_add_distrib]

/-- A coordinate-supported multi-index `Pi.single j m` has total degree `m`. -/
theorem multiDeg_single {d : ℕ} (j : Fin d) (m : ℕ) : multiDeg (Pi.single j m) = m := by
  simp [multiDeg]

/-- Multi-index factorial $\alpha! = \prod_{j=1}^d \alpha_j!$. -/
def multiFact {d : ℕ} (α : Fin d → ℕ) : ℕ := ∏ j, (α j).factorial
/-- Unfolding lemma for `multiFact`. -/
theorem multiFact_def {d : ℕ} (α : Fin d → ℕ) : multiFact α = ∏ j, (α j).factorial := rfl
/-- Every multi-index factorial is strictly positive. -/
theorem multiFact_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiFact α :=
  Finset.prod_pos fun j _ ↦ Nat.factorial_pos (α j)
/-- The zero multi-index has factorial `1`. -/
@[simp] theorem multiFact_zero {d : ℕ} : multiFact (0 : Fin d → ℕ) = 1 := by simp [multiFact]
/-- The factorial of `Pi.single j m` is `m!`. -/
theorem multiFact_single {d : ℕ} (j : Fin d) (m : ℕ) : multiFact (Pi.single j m) = m.factorial := by
  rw [multiFact, Finset.prod_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
    (by simp)]; simp

/-- Real multi-index monomial $\boldsymbol{r}^\alpha = \prod_{j=1}^d r_j^{\alpha_j}$. -/
def multiPow {d : ℕ} (r : Fin d → ℝ) (α : Fin d → ℕ) : ℝ := ∏ j, (r j) ^ (α j)
/-- Unfolding lemma for `multiPow`. -/
theorem multiPow_def {d : ℕ} (r : Fin d → ℝ) (α : Fin d → ℕ) :
    multiPow r α = ∏ j, (r j) ^ (α j) := rfl
/-- Evaluating `multiPow` at `0` gives `1`. -/
@[simp] theorem multiPow_zero {d : ℕ} (r : Fin d → ℝ) : multiPow r 0 = 1 := by simp [multiPow]
/-- Multi-index powers multiply under addition of exponents. -/
theorem multiPow_add {d : ℕ} (r : Fin d → ℝ) (α β : Fin d → ℕ) :
    multiPow r (α + β) = multiPow r α * multiPow r β := by
  simp only [multiPow, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
/-- Nonnegative weights yield nonnegative multi-index monomials. -/
theorem multiPow_nonneg {d : ℕ} {r : Fin d → ℝ} (hr : ∀ j, 0 ≤ r j) (α : Fin d → ℕ) :
    0 ≤ multiPow r α := Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr j) (α j)
/-- Scaling $r$ by $c$ scales $\boldsymbol{r}^\alpha$ by $c^{|\alpha|}$. -/
theorem multiPow_smul {d : ℕ} (c : ℝ) (r : Fin d → ℝ) (α : Fin d → ℕ) :
    multiPow (c • r) α = c ^ multiDeg α * multiPow r α := by
  simp only [multiPow, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, multiDeg]

/-- Finite set of multi-indices $\alpha : \mathrm{Fin}\,d \to \mathbb{N}$ of total degree $N$. -/
def multiDegFinset (d N : ℕ) : Finset (Fin d → ℕ) :=
  Finset.filter (fun α : Fin d → ℕ ↦ multiDeg α = N)
    (Fintype.piFinset fun _ ↦ Finset.range (N + 1))

/-- Membership in `multiDegFinset d N` holds iff `multiDeg α = N`. -/
@[simp, grind =]
theorem mem_multiDegFinset_iff {d N : ℕ} {α : Fin d → ℕ} :
    α ∈ multiDegFinset d N ↔ multiDeg α = N := by
  simp only [multiDegFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]; intro hN j
  have hj : α j ≤ ∑ i, α i := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α i)) (Finset.mem_univ j)
  rw [← multiDeg_def, hN] at hj; omega
private lemma multiDegFinset_eq_piAntidiag (d N : ℕ) :
    multiDegFinset d N = Finset.piAntidiag Finset.univ N := by
  ext α; simp [mem_multiDegFinset_iff, Finset.mem_piAntidiag, multiDeg]
private lemma cast_multinomial_univ_eq {R : Type*} [Field R] [CharZero R] {d : ℕ}
    (α : Fin d → ℕ) :
    (Nat.multinomial Finset.univ α : R) = ((multiDeg α).factorial : R) / (multiFact α : R) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (multiFact_pos α).ne'), mul_comm]
  exact_mod_cast Nat.multinomial_spec Finset.univ α

/-- Multinomial expansion of $(\sum_j r_j)^N$ over multi-indices of total degree $N$. -/
theorem sum_multiDeg_eq_pow {d : ℕ} (r : Fin d → ℝ) (N : ℕ) :
    (∑ j, r j) ^ N = ∑ α ∈ Finset.filter (fun α : Fin d → ℕ ↦ multiDeg α = N)
      (Fintype.piFinset fun _ ↦ Finset.range (N + 1)),
      ((N.factorial : ℝ) / (multiFact α : ℝ)) * multiPow r α := by
  change (∑ j ∈ Finset.univ, r j) ^ N = ∑ α ∈ multiDegFinset d N, _
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ r N, ← multiDegFinset_eq_piAntidiag]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [cast_multinomial_univ_eq α, mem_multiDegFinset_iff.mp hα, multiPow]

/-- Prime monomial $p^\alpha = \prod_{j=1}^d p_j^{\alpha_j}$ as a positive natural number. -/
def primeMonomial {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, Nat.Prime (p j)) (α : Fin d → ℕ) : ℕ+ :=
  ⟨∏ j, (p j) ^ (α j), by exact Finset.prod_pos fun j _ ↦ pow_pos (hp j).pos (α j)⟩

/-- Coercion of `primeMonomial p hp α` to `ℕ` is $\prod_j p_j^{\alpha_j}$. -/
@[simp, grind =]
theorem coe_primeMonomial {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, Nat.Prime (p j))
    (α : Fin d → ℕ) : (primeMonomial p hp α : ℕ) = ∏ j, (p j) ^ (α j) := rfl

/-- By unique prime factorization, `primeMonomial p hp` is injective for distinct primes. -/
theorem primeMonomial_injective {d : ℕ} {p : Fin d → ℕ} (hp : ∀ j, Nat.Prime (p j))
    (hp_inj : Function.Injective p) : Function.Injective (primeMonomial p hp) := by
  intro α β hαβ
  have hval : ∀ γ : Fin d → ℕ, ∀ j : Fin d,
      ((primeMonomial p hp γ : ℕ)).factorization (p j) = γ j := fun γ j ↦ by
    rw [coe_primeMonomial, Nat.factorization_prod (fun i _ ↦ pow_ne_zero _ (hp i).ne_zero)]
    change (Finsupp.lapply (R := ℕ) (M := ℕ) (p j))
        (∑ i ∈ Finset.univ, ((p i) ^ (γ i)).factorization) = γ j
    rw [map_sum, Finset.sum_eq_single j]
    · simp [(hp j).factorization_self]
    · intro i _ hij; simp [(hp i).factorization, hp_inj.ne hij]
    · simp
  funext j; rw [← hval α j, ← hval β j, hαβ]

/-! ### 3. Finite-prime symbol, coefficient operator, and output Gram operator -/

/-- The finite-prime Dirichlet polynomial symbol $\varphi(s) = \sigma + \sum_{j=1}^d r_j p_j^{-s}$.
-/
noncomputable def finitePrimeSymbol {d : ℕ} (p : Fin d → ℕ) (σ : ℝ) (r : Fin d → ℝ) (s : ℂ) : ℂ :=
  (σ : ℂ) + ∑ j : Fin d, (r j : ℂ) * (p j : ℂ) ^ (-s)

/-- Unfolding lemma for `finitePrimeSymbol`. -/
theorem finitePrimeSymbol_def {d : ℕ} (p : Fin d → ℕ) (σ : ℝ) (r : Fin d → ℝ) (s : ℂ) :
    finitePrimeSymbol p σ r s = (σ : ℂ) + ∑ j : Fin d, (r j : ℂ) * (p j : ℂ) ^ (-s) := rfl
private lemma one_half_lt_sigma_sub_sum_rpow {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ j, Nat.Prime (p j)) {σ : ℝ} (hσ : 1 / 2 < σ) {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) {s : ℂ} (hs : 0 < s.re) :
    1 / 2 < σ - ∑ j, r j * ((p j : ℝ) ^ (-s.re)) := by
  have hp_lt : ∀ j, ((p j : ℝ) ^ (-s.re)) < 1 := fun j ↦
    Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr (hp j).one_lt) (by linarith)
  by_cases hall : ∀ j, r j = 0
  · simpa [hall] using hσ
  · push Not at hall; rcases hall with ⟨j₀, hj₀⟩
    have hj₀_pos : 0 < r j₀ := lt_of_le_of_ne (hr0 j₀) (Ne.symm hj₀)
    linarith [Finset.sum_lt_sum (fun j _ ↦ mul_le_of_le_one_right (hr0 j) (hp_lt j).le)
      ⟨j₀, Finset.mem_univ j₀, (mul_lt_iff_lt_one_right hj₀_pos).mpr (hp_lt j₀)⟩]

/-- Under $\sigma > 1/2$, $r_j \ge 0$, and $\sum_j r_j \le \sigma - 1/2$, `finitePrimeSymbol p σ r`
maps $\{s \in \mathbb{C} : \mathrm{Re}\,s > 0\}$ into $\mathbb{C}_{1/2}$. -/
theorem mapsTo_finitePrimeSymbol_re_pos {d : ℕ} {p : Fin d → ℕ} (hp : ∀ j, Nat.Prime (p j))
    {σ : ℝ} (hσ : 1 / 2 < σ) {r : Fin d → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    Set.MapsTo (finitePrimeSymbol p σ r) {s : ℂ | 0 < s.re} halfPlaneOneHalf := by
  intro s hs; rw [mem_halfPlaneOneHalf_iff, finitePrimeSymbol, add_re, ofReal_re, re_sum]
  have hlow : -∑ j, r j * ((p j : ℝ) ^ (-s.re)) ≤ ∑ j, ((r j : ℂ) * (p j : ℂ) ^ (-s)).re := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [re_ofReal_mul]
    have hnorm : ‖(p j : ℂ) ^ (-s)‖ = ((p j : ℝ) ^ (-s.re)) := by
      rw [show (p j : ℂ) = (((p j : ℕ) : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (hp j).pos) (-s), neg_re]
    linarith [mul_le_mul_of_nonneg_left (hnorm ▸ neg_le_of_abs_le (abs_re_le_norm _)) (hr0 j)]
  linarith [one_half_lt_sigma_sub_sum_rpow hp hσ hr0 hr hs]

/-- Under $\sigma > 1/2$, $r_j \ge 0$, and $\sum_j r_j \le \sigma - 1/2$, `finitePrimeSymbol p σ r`
maps $\mathbb{C}_{1/2}$ into $\mathbb{C}_{1/2}$. -/
theorem mapsTo_finitePrimeSymbol_halfPlaneOneHalf {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ j, Nat.Prime (p j)) {σ : ℝ} (hσ : 1 / 2 < σ) {r : Fin d → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    Set.MapsTo (finitePrimeSymbol p σ r) halfPlaneOneHalf halfPlaneOneHalf := fun _ hs ↦
  mapsTo_finitePrimeSymbol_re_pos hp hσ hr0 hr
    (show (0 : ℝ) < _ by linarith [mem_halfPlaneOneHalf_iff.mp hs])
private lemma logMul_iterate_one (m n : ℕ) :
    (LSeries.logMul^[m] (1 : ℕ → ℂ)) n = (Complex.log n) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ']
private lemma lseries_logMul_term_pnat (m : ℕ) (s : ℂ) (n : ℕ+) :
    (-1 : ℂ) ^ m * LSeries.term (LSeries.logMul^[m] 1) s (n : ℕ) =
      (-Complex.log (n : ℕ)) ^ m * (n : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero n.ne_zero, logMul_iterate_one, div_eq_mul_inv, ← cpow_neg,
    ← mul_assoc, ← mul_pow, neg_one_mul]
private lemma summable_log_pow_mul_cpow_neg (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ+ ↦ (-Complex.log (n : ℕ)) ^ m * (n : ℂ) ^ (-s)) := by
  have habs : LSeries.abscissaOfAbsConv (LSeries.logMul^[m] (1 : ℕ → ℂ)) < s.re := by
    rw [LSeries.abscissaOfAbsConv_logPowMul, LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs
  have hL := (LSeriesSummable_of_abscissaOfAbsConv_lt_re habs).mul_left ((-1 : ℂ) ^ m)
  let g : ℕ+ → ℂ := fun n ↦ (-1 : ℂ) ^ m * LSeries.term (LSeries.logMul^[m] 1) s (n : ℕ)
  have hg : Summable g := pnatSuccEquiv.summable_iff.mp ((summable_nat_add_iff 1).mpr hL)
  exact hg.congr fun n ↦ lseries_logMul_term_pnat m s n

/-- Dirichlet series representation $\zeta^{(m)}(s) = \sum_{n=1}^\infty (-\log n)^m n^{-s}$ on
$\mathrm{Re}\,s > 1$. -/
theorem iteratedDeriv_riemannZeta_eq_tsum (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv m riemannZeta s = ∑' n : ℕ+, (-Complex.log (n : ℕ)) ^ m * (n : ℂ) ^ (-s) := by
  have heq : riemannZeta =ᶠ[𝓝 s] LSeries 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < s.re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs
  have habs_m : LSeries.abscissaOfAbsConv (LSeries.logMul^[m] (1 : ℕ → ℂ)) < s.re := by
    rwa [LSeries.abscissaOfAbsConv_logPowMul]
  have hL := (LSeriesSummable_of_abscissaOfAbsConv_lt_re habs_m).mul_left ((-1 : ℂ) ^ m)
  rw [heq.iteratedDeriv_eq, LSeries_iteratedDeriv m habs, LSeries, ← tsum_mul_left,
    hL.tsum_eq_zero_add]; simp only [LSeries.term_zero, mul_zero, zero_add]
  let h : ℕ+ → ℂ := fun n ↦ (-Complex.log (n : ℕ)) ^ m * (n : ℂ) ^ (-s)
  rw [← pnatSuccEquiv.tsum_eq h]
  exact tsum_congr fun k ↦ lseries_logMul_term_pnat m s (pnatSuccEquiv k)

/-- Kernel sequence representing the $\alpha$-th row of $T_{\sigma, \boldsymbol{r}}$. -/
noncomputable def coeffKernelTerm {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (α : Fin d → ℕ) (n : ℕ+) : ℂ :=
  (n : ℂ) ^ (-(σ : ℂ)) * (((-Real.log (n : ℕ)) ^ multiDeg α * multiPow r α /
    (multiFact α : ℝ) : ℝ) : ℂ)
private lemma coeffKernelTerm_eq_ofReal {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (α : Fin d → ℕ)
    (n : ℕ+) : coeffKernelTerm σ r α n = ((((n : ℕ) : ℝ) ^ (-σ) *
      ((-Real.log (n : ℕ)) ^ multiDeg α * multiPow r α / (multiFact α : ℝ)) : ℝ) : ℂ) := by
  rw [coeffKernelTerm, show (n : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
    ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg _), ofReal_mul]
private lemma conj_coeffKernelTerm {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (α : Fin d → ℕ) (n : ℕ+) :
    conj (coeffKernelTerm σ r α n) = coeffKernelTerm σ r α n := by
  rw [coeffKernelTerm_eq_ofReal, conj_ofReal]

/-- The $\alpha$-th row of $T_{\sigma, \boldsymbol{r}}$ as an element of $\ell^2(\mathbb{N}^+)$. -/
noncomputable def coeffKernelLp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (α : Fin d → ℕ) : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  ⟨coeffKernelTerm σ r α, by
    refine memℓp_gen ?_; have h2σ : 1 < (2 * (σ : ℂ)).re := by simp; linarith
    have hsum := (summable_log_pow_mul_cpow_neg (2 * multiDeg α) h2σ).norm
    set C : ℝ := (multiPow r α / (multiFact α : ℝ)) ^ 2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hsum.mul_left C)
    rw [show ‖coeffKernelTerm σ r α n‖ ^ (2 : ℝ≥0∞).toReal =
        ‖coeffKernelTerm σ r α n‖ ^ 2 by norm_cast,
      coeffKernelTerm_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, norm_pow,
      norm_neg, ← natCast_log, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast n.pos)), norm_pnat_cpow_neg]
    have hrpow : (((n : ℕ) : ℝ) ^ (-σ)) ^ 2 = ((n : ℕ) : ℝ) ^ (-(2 * (σ : ℂ)).re) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; simp; ring_nf
    have hpow : ((-Real.log (n : ℕ)) ^ multiDeg α) ^ 2 = (Real.log (n : ℕ)) ^ (2 * multiDeg α) := by
      rw [← pow_mul, mul_comm (multiDeg α) 2, pow_mul, neg_sq, ← pow_mul]
    exact le_of_eq <| by
      rw [show (((n : ℕ) : ℝ) ^ (-σ) *
          ((-Real.log (n : ℕ)) ^ multiDeg α * multiPow r α / (multiFact α : ℝ))) ^ 2 =
          C * (((-Real.log (n : ℕ)) ^ multiDeg α) ^ 2 * (((n : ℕ) : ℝ) ^ (-σ)) ^ 2) by
          dsimp [C]; ring, hpow, hrpow]⟩
@[simp] private lemma coeffKernelLp_apply {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (α : Fin d → ℕ) (n : ℕ+) : (coeffKernelLp σ r hσ α) n = coeffKernelTerm σ r α n := rfl

/-- Absolute summability of the series defining $(T_{\sigma, \boldsymbol{r}} a)_\alpha$. -/
theorem summable_coeffOp_term {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) (α : Fin d → ℕ) :
    Summable (fun n : ℕ+ ↦ a n * (n : ℂ) ^ (-(σ : ℂ)) *
      (((-Real.log (n : ℕ)) ^ multiDeg α * multiPow r α / (multiFact α : ℝ) : ℝ) : ℂ)) :=
  (lp.summable_inner (𝕜 := ℂ) (coeffKernelLp σ r hσ α) a).congr fun n ↦ by
    simp only [RCLike.inner_apply, coeffKernelLp_apply, conj_coeffKernelTerm]
    simp only [coeffKernelTerm]; ring
private lemma inner_coeffKernelLp_right {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (α : Fin d → ℕ) (a : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    ⟪coeffKernelLp σ r hσ α, a⟫_ℂ = ∑' n : ℕ+, a n * (n : ℂ) ^ (-(σ : ℂ)) *
      (((-Real.log (n : ℕ)) ^ multiDeg α * multiPow r α / (multiFact α : ℝ) : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
  simp only [RCLike.inner_apply, coeffKernelLp_apply, conj_coeffKernelTerm]
  simp only [coeffKernelTerm]; ring
private lemma inner_coeffKernelLp_self {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (α β : Fin d → ℕ) : ⟪coeffKernelLp σ r hσ α, coeffKernelLp σ r hσ β⟫_ℂ =
      ((multiPow r (α + β) / ((multiFact α : ℝ) * (multiFact β : ℝ)) : ℝ) : ℂ) *
        iteratedDeriv (multiDeg α + multiDeg β) riemannZeta (2 * (σ : ℂ)) := by
  have h2σ : 1 < (2 * (σ : ℂ)).re := by simp; linarith
  rw [lp.inner_eq_tsum, iteratedDeriv_riemannZeta_eq_tsum (multiDeg α + multiDeg β) h2σ,
    ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  simp only [RCLike.inner_apply, coeffKernelLp_apply, conj_coeffKernelTerm]
  rw [coeffKernelTerm, coeffKernelTerm, multiPow_add]
  have hcpow : (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(σ : ℂ)) = (n : ℂ) ^ (-(2 * (σ : ℂ))) := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr n.ne_zero)]; congr 1; ring
  push_cast
  calc (n : ℂ) ^ (-(σ : ℂ)) * ((-Complex.log (n : ℕ)) ^ multiDeg β * (multiPow r β : ℂ) /
          (multiFact β : ℂ)) * ((n : ℂ) ^ (-(σ : ℂ)) *
          ((-Complex.log (n : ℕ)) ^ multiDeg α * (multiPow r α : ℂ) / (multiFact α : ℂ)))
      = ((multiPow r α : ℂ) * (multiPow r β : ℂ) / ((multiFact α : ℂ) * (multiFact β : ℂ))) *
          (((-Complex.log (n : ℕ)) ^ multiDeg α * (-Complex.log (n : ℕ)) ^ multiDeg β) *
            ((n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(σ : ℂ)))) := by ring
    _ = ((multiPow r α : ℂ) * (multiPow r β : ℂ) / ((multiFact α : ℂ) * (multiFact β : ℂ))) *
          ((-Complex.log (n : ℕ)) ^ (multiDeg α + multiDeg β) *
            (n : ℂ) ^ (-(2 * (σ : ℂ)))) := by rw [← pow_add, hcpow]
private lemma iteratedDeriv_inv_sub_one (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    iteratedDeriv m (fun w : ℂ ↦ (w - 1)⁻¹) z =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) / (z - 1) ^ (m + 1) := by
  induction m generalizing z with
  | zero => simp [div_eq_inv_mul]
  | succ m ih =>
    rw [iteratedDeriv_succ]; have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hd : HasDerivAt (fun y : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((y - 1) ^ (m + 1))⁻¹)
        ((-1 : ℂ) ^ m * (m.factorial : ℂ) *
          (-(((m + 1 : ℕ) : ℂ) * (z - 1) ^ (m + 1 - 1) * 1) / ((z - 1) ^ (m + 1)) ^ 2)) z :=
      ((((hasDerivAt_id z).sub_const (1 : ℂ)).pow (m + 1)).inv
        (pow_ne_zero _ hsub)).const_mul ((-1 : ℂ) ^ m * (m.factorial : ℂ))
    have heq : iteratedDeriv m (fun w : ℂ ↦ (w - 1)⁻¹) =ᶠ[𝓝 z]
        fun y : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * ((y - 1) ^ (m + 1))⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw; simp [ih hw, div_eq_mul_inv]
    rw [heq.deriv_eq, hd.deriv, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast; field_simp [hsub]; ring
private lemma hasSum_multiDeg_fiberwise {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {d : ℕ} {f : (Fin d → ℕ) → E} {S : E} (hf : HasSum f S) :
    HasSum (fun m : ℕ ↦ ∑ α ∈ multiDegFinset d m, f α) S := by
  refine (hf.tsum_fiberwise multiDeg).congr_fun fun m ↦ ?_
  rw [show multiDeg ⁻¹' {m} = (multiDegFinset d m : Set (Fin d → ℕ)) by
    ext α; simp [mem_multiDegFinset_iff], Finset.tsum_subtype']
private lemma summable_multiPow_div_multiFact {d : ℕ} {x : Fin d → ℝ} (hx : ∀ j, 0 ≤ x j) :
    (Summable fun α : Fin d → ℕ ↦ multiPow x α / (multiFact α : ℝ)) ∧
      (∑' α : Fin d → ℕ, multiPow x α / (multiFact α : ℝ)) = Real.exp (∑ j, x j) := by
  have hlayer : ∀ m : ℕ, ∑ α ∈ multiDegFinset d m, multiPow x α / (multiFact α : ℝ) =
      (∑ j, x j) ^ m / (m.factorial : ℝ) := fun m ↦ by
    have hpow := sum_multiDeg_eq_pow x m
    change (∑ j, x j) ^ m = ∑ α ∈ multiDegFinset d m, _ at hpow
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [eq_div_iff hfm, hpow, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
  have hnn : ∀ α : Fin d → ℕ, 0 ≤ multiPow x α / (multiFact α : ℝ) := fun α ↦
    div_nonneg (multiPow_nonneg hx α) (Nat.cast_nonneg _)
  have hsum : Summable (fun α : Fin d → ℕ ↦ multiPow x α / (multiFact α : ℝ)) := by
    refine summable_of_sum_le hnn (c := Real.exp (∑ j, x j)) fun F ↦ ?_
    let M : ℕ := F.sup multiDeg
    have hsub : F ⊆ (Finset.range (M + 1)).biUnion (multiDegFinset d) := fun α hα ↦
      Finset.mem_biUnion.mpr ⟨multiDeg α,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hα)), mem_multiDegFinset_iff.mpr rfl⟩
    calc ∑ α ∈ F, multiPow x α / (multiFact α : ℝ)
        ≤ ∑ m ∈ Finset.range (M + 1), ∑ α ∈ multiDegFinset d m,
            multiPow x α / (multiFact α : ℝ) := by
          rw [← Finset.sum_biUnion (fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
            hij ((mem_multiDegFinset_iff.mp hi).symm.trans (mem_multiDegFinset_iff.mp hj)))]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun α _ _ ↦ hnn α
      _ = ∑ m ∈ Finset.range (M + 1), (∑ j, x j) ^ m / (m.factorial : ℝ) :=
          Finset.sum_congr rfl fun m _ ↦ hlayer m
      _ ≤ Real.exp (∑ j, x j) :=
          Real.sum_le_exp_of_nonneg (Finset.sum_nonneg fun j _ ↦ hx j) (M + 1)
  have hexp : HasSum (fun m : ℕ ↦ (∑ j, x j) ^ m / (m.factorial : ℝ)) (Real.exp (∑ j, x j)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (∑ j, x j)
  exact ⟨hsum, (hasSum_multiDeg_fiberwise hsum.hasSum).unique (hexp.congr_fun hlayer)⟩

private lemma exists_coeffOp_bound {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : lp (fun _ : ℕ+ ↦ ℂ) 2) (F : Finset (Fin d → ℕ)),
      ∑ α ∈ F, ‖⟪coeffKernelLp σ r hσ α, a⟫_ℂ‖ ^ 2 ≤ C ^ 2 * ‖a‖ ^ 2 := by
  have hδ : 0 < σ - 1 / 2 := sub_pos.mpr hσ
  set δ : ℝ := σ - 1 / 2
  let ρ : Fin d → ℝ := fun j ↦ r j / δ
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j ↦ div_nonneg (hr0 j) hδ.le
  have hρ_sum : ∑ j, ρ j ≤ 1 := by
    rw [show (∑ j, ρ j) = (∑ j, r j) / δ by simp [ρ, Finset.sum_div]]; exact (div_le_one hδ).mpr hr
  have hr_eq : r = δ • ρ := by ext j; simp [ρ, mul_div_cancel₀ _ hδ.ne']
  set c : ℂ := 1 + (δ : ℂ)
  have hc_re : 1 < c.re := by simp [c]; linarith
  have hc_ne : c ≠ 1 := fun h ↦ by
    have h1 : ((δ : ℂ)).re = 0 := by rw [show (δ : ℂ) = 0 by linear_combination h, zero_re]
    simp at h1; linarith
  obtain ⟨M₀, hM₀_ub⟩ := (isCompact_sphere c δ).bddAbove_image
    differentiable_riemannZeta₀.continuous.norm.continuousOn
  set Mδ : ℝ := max M₀ 0
  have hMδ_nn : 0 ≤ Mδ := le_max_right _ _
  have hMδ_sphere : ∀ z ∈ Metric.sphere c δ, ‖riemannZeta₀ z‖ ≤ Mδ :=
    fun z hz ↦ (hM₀_ub ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  set B : ℝ := 1 / δ + Mδ
  have hB_nn : 0 ≤ B := by positivity
  let K : (Fin d → ℕ) → ℕ+ → ℝ := fun α n ↦
    ((n : ℕ) : ℝ) ^ (-σ) * ((Real.log (n : ℕ)) ^ multiDeg α * multiPow r α / (multiFact α : ℝ))
  have hK_nn : ∀ α n, 0 ≤ K α n := fun α n ↦ mul_nonneg (by positivity) (div_nonneg
    (mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast n.pos)) _) (multiPow_nonneg hr0 α))
    (Nat.cast_nonneg _))
  have hK_norm : ∀ α n, ‖(coeffKernelLp σ r hσ α) n‖ = K α n := fun α n ↦ by
    rw [coeffKernelLp_apply, coeffKernelTerm_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast n.pos)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), abs_of_nonneg (multiPow_nonneg hr0 α),
      abs_of_nonneg (Nat.cast_nonneg _)]
  have hcol_le : ∀ (F : Finset (Fin d → ℕ)) (n : ℕ+),
      ∑ α ∈ F, K α n * ((n : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := fun F n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hlog_nn : 0 ≤ Real.log (n : ℕ) := Real.log_nonneg (by exact_mod_cast n.pos)
    let x : Fin d → ℝ := fun j ↦ Real.log (n : ℕ) * r j
    have hx0 : ∀ j, 0 ≤ x j := fun j ↦ mul_nonneg hlog_nn (hr0 j)
    have hsum_x : ∑ α ∈ F, K α n * ((n : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
        ((n : ℕ) : ℝ) ^ (-δ) * ∑ α ∈ F, multiPow x α / (multiFact α : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hrp : ((n : ℕ) : ℝ) ^ (-σ) * ((n : ℕ) : ℝ) ^ (1 / 2 : ℝ) = ((n : ℕ) : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp [δ]; ring
      have hmx : multiPow x α = (Real.log (n : ℕ)) ^ multiDeg α * multiPow r α :=
        multiPow_smul (Real.log (n : ℕ)) r α
      dsimp only [K]; rw [hmx]
      linear_combination ((Real.log (n : ℕ)) ^ multiDeg α * multiPow r α / (multiFact α : ℝ)) * hrp
    obtain ⟨hx_sum, hx_tsum⟩ := summable_multiPow_div_multiFact hx0
    have hle_exp : ∑ α ∈ F, multiPow x α / (multiFact α : ℝ) ≤ ((n : ℕ) : ℝ) ^ δ := calc
      ∑ α ∈ F, multiPow x α / (multiFact α : ℝ) ≤ ∑' α, multiPow x α / (multiFact α : ℝ) :=
          hx_sum.sum_le_tsum F (fun α _ ↦ div_nonneg (multiPow_nonneg hx0 α) (Nat.cast_nonneg _))
      _ = Real.exp (Real.log (n : ℕ) * ∑ j, r j) := by rw [hx_tsum, Finset.mul_sum]
      _ ≤ Real.exp (Real.log (n : ℕ) * δ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hlog_nn)
      _ = ((n : ℕ) : ℝ) ^ δ := (Real.rpow_def_of_pos hn_pos δ).symm
    rw [hsum_x]
    exact (mul_le_mul_of_nonneg_left hle_exp (by positivity)).trans_eq
      (by rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero])
  have hrow : ∀ α : Fin d → ℕ, (Summable fun n : ℕ+ ↦ K α n * ((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∑' n : ℕ+, K α n * ((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ B := fun α ↦ by
    set m := multiDeg α
    have hterm_eq : ∀ n : ℕ+, K α n * ((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
        (multiPow r α / (multiFact α : ℝ)) * ‖(-Complex.log (n : ℕ)) ^ m * (n : ℂ) ^ (-c)‖ :=
      fun n ↦ by
        rw [norm_mul, norm_pow, norm_neg, ← natCast_log, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast n.pos)), norm_pnat_cpow_neg]
        have hrp : ((n : ℕ) : ℝ) ^ (-σ) * ((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
            ((n : ℕ) : ℝ) ^ (-c.re) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr n.pos)]; congr 1; simp [c, δ]; ring
        dsimp only [K, m]
        linear_combination ((Real.log (n : ℕ)) ^ m * (multiPow r α / (multiFact α : ℝ))) * hrp
    refine ⟨((summable_log_pow_mul_cpow_neg m hc_re).norm.mul_left _).congr
      fun n ↦ (hterm_eq n).symm, ?_⟩
    have hnorm_tsum : ∑' n : ℕ+, ‖(-Complex.log (n : ℕ)) ^ m * (n : ℂ) ^ (-c)‖ =
        ‖iteratedDeriv m riemannZeta c‖ := by
      have hreal : ∀ n : ℕ+, (-1 : ℂ) ^ m * ((-Complex.log (n : ℕ)) ^ m * (n : ℂ) ^ (-c)) =
          ((‖(-Complex.log (n : ℕ)) ^ m * (n : ℂ) ^ (-c)‖ : ℝ) : ℂ) := fun n ↦ by
        rw [norm_mul, norm_pow, norm_neg, ← natCast_log, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast n.pos)), norm_pnat_cpow_neg,
          show c.re = 1 + δ by simp [c], show -c = ((-(1 + δ) : ℝ) : ℂ) by simp [c],
          show (n : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast, ← ofReal_cpow (Nat.cast_nonneg _),
          ← mul_assoc, ← mul_pow]; push_cast; ring
      have h1 : ((∑' n : ℕ+, ‖(-Complex.log (n : ℕ)) ^ m * (n : ℂ) ^ (-c)‖ : ℝ) : ℂ) =
          (-1 : ℂ) ^ m * iteratedDeriv m riemannZeta c := by
        rw [iteratedDeriv_riemannZeta_eq_tsum m hc_re, ← tsum_mul_left, ofReal_tsum]
        exact tsum_congr fun n ↦ (hreal n).symm
      have h2 := congrArg norm h1
      rwa [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
        norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h2
    have hzeta_le : ‖iteratedDeriv m riemannZeta c‖ ≤ ((m.factorial : ℝ) / δ ^ m) * B := by
      have heq_z : riemannZeta =ᶠ[𝓝 c] ((fun z : ℂ ↦ (z - 1)⁻¹) + riemannZeta₀) := by
        filter_upwards [isOpen_ne.mem_nhds hc_ne] with z hz; exact riemannZeta_eq_inv_sub_add hz
      have hf_cont : ContDiffAt ℂ m (fun z : ℂ ↦ (z - 1)⁻¹) c :=
        (DifferentiableOn.analyticAt (fun z (hz : z ∈ {w : ℂ | w ≠ 1}) ↦
          (((differentiableAt_id (𝕜 := ℂ)).sub_const (1 : ℂ)).inv
            (sub_ne_zero.mpr hz)).differentiableWithinAt)
          (isOpen_ne.mem_nhds hc_ne)).contDiffAt.of_le le_top
      rw [heq_z.iteratedDeriv_eq, iteratedDeriv_add hf_cont
          (differentiable_riemannZeta₀.analyticAt c |>.contDiffAt.of_le le_top),
        iteratedDeriv_inv_sub_one m hc_ne, show c - 1 = (δ : ℂ) by simp [c]]
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hδ
        differentiable_riemannZeta₀.diffContOnCl hMδ_sphere
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have h1 : (m.factorial : ℝ) / δ ^ (m + 1) + (m.factorial : ℝ) * Mδ / δ ^ m =
          ((m.factorial : ℝ) / δ ^ m) * B := by dsimp [B]; rw [pow_succ]; field_simp [hδ.ne']
      linarith
    have hw_le : ((m.factorial : ℝ) / (multiFact α : ℝ)) * multiPow ρ α ≤ 1 := by
      have hpow := sum_multiDeg_eq_pow ρ m
      change (∑ j, ρ j) ^ m = ∑ β ∈ multiDegFinset d m, _ at hpow
      exact ((Finset.single_le_sum (fun β _ ↦ mul_nonneg (by positivity) (multiPow_nonneg hρ0 β))
        (mem_multiDegFinset_iff.mpr rfl)).trans_eq hpow.symm).trans
        (pow_le_one₀ (Finset.sum_nonneg fun j _ ↦ hρ0 j) hρ_sum)
    simp_rw [hterm_eq, tsum_mul_left, hnorm_tsum]
    have hcoeff_nn : 0 ≤ multiPow r α / (multiFact α : ℝ) :=
      div_nonneg (multiPow_nonneg hr0 α) (Nat.cast_nonneg _)
    calc (multiPow r α / (multiFact α : ℝ)) * ‖iteratedDeriv m riemannZeta c‖
        ≤ (multiPow r α / (multiFact α : ℝ)) * (((m.factorial : ℝ) / δ ^ m) * B) :=
          mul_le_mul_of_nonneg_left hzeta_le hcoeff_nn
      _ = (((m.factorial : ℝ) / (multiFact α : ℝ)) * multiPow ρ α) * B := by
          rw [hr_eq, multiPow_smul]; dsimp [m]
          field_simp [hδ.ne', (Nat.cast_ne_zero.mpr (multiFact_pos α).ne' : (multiFact α : ℝ) ≠ 0)]
      _ ≤ B := (mul_le_mul_of_nonneg_right hw_le hB_nn).trans_eq (one_mul B)
  refine ⟨Real.sqrt B, Real.sqrt_nonneg B, fun a F ↦ ?_⟩
  rw [Real.sq_sqrt hB_nn]
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have ha_sum : Summable (fun n : ℕ+ ↦ ‖a n‖ ^ 2) := by
    simpa [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num] using (lp.memℓp a).summable h2
  have ha_tsum : (∑' n : ℕ+, ‖a n‖ ^ 2) = ‖a‖ ^ 2 := by
    simpa [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num] using (lp.norm_rpow_eq_tsum h2 a).symm
  let g₂ : (Fin d → ℕ) → ℕ+ → ℝ := fun α n ↦ K α n * ((n : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ‖a n‖ ^ 2
  have hg₂_sum : ∀ α, Summable (g₂ α) := fun α ↦ Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (hK_nn α n) (by positivity)) (sq_nonneg _))
    (fun n ↦ mul_le_of_le_one_left (sq_nonneg _) (by simpa using hcol_le {α} n)) ha_sum
  have hpt : ∀ α : Fin d → ℕ, ‖⟪coeffKernelLp σ r hσ α, a⟫_ℂ‖ ^ 2 ≤ B * ∑' n : ℕ+, g₂ α n :=
    fun α ↦ by
      let g₁ : ℕ+ → ℝ := fun n ↦ K α n * ((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
      have hg₁_nn : ∀ n, 0 ≤ g₁ n := fun n ↦ mul_nonneg (hK_nn α n) (by positivity)
      have hg₂_nn : ∀ n, 0 ≤ g₂ α n := fun n ↦
        mul_nonneg (mul_nonneg (hK_nn α n) (by positivity)) (sq_nonneg _)
      have hin_sum := (lp.summable_inner (𝕜 := ℂ) (coeffKernelLp σ r hσ α) a).norm
      have hka_eq : ∀ n, ‖⟪(coeffKernelLp σ r hσ α) n, a n⟫_ℂ‖ = K α n * ‖a n‖ := fun n ↦ by
        simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm (‖a n‖), hK_norm]
      have hka_sum : Summable (fun n : ℕ+ ↦ K α n * ‖a n‖) := hin_sum.congr hka_eq
      have hle_in : ‖⟪coeffKernelLp σ r hσ α, a⟫_ℂ‖ ≤ ∑' n : ℕ+, K α n * ‖a n‖ := by
        rw [lp.inner_eq_tsum]; exact (norm_tsum_le_tsum_norm hin_sum).trans_eq (tsum_congr hka_eq)
      set P : ℝ := (∑' n, g₁ n) * (∑' n, g₂ α n)
      have hP_nn : 0 ≤ P := mul_nonneg (tsum_nonneg hg₁_nn) (tsum_nonneg hg₂_nn)
      have htsum_cs : (∑' n : ℕ+, K α n * ‖a n‖) ≤ Real.sqrt P :=
        hka_sum.tsum_le_of_sum_le fun S ↦ by
          have hsplit : ∀ n, K α n * ‖a n‖ = Real.sqrt (g₁ n) * Real.sqrt (g₂ α n) := fun n ↦ by
            rw [← Real.sqrt_mul (hg₁_nn n)]
            have h1 : ((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 1 := by
              rw [← Real.rpow_add (Nat.cast_pos.mpr n.pos), neg_add_cancel, Real.rpow_zero]
            have hp : g₁ n * g₂ α n = (K α n * ‖a n‖) ^ 2 := by
              dsimp [g₁, g₂]; linear_combination (K α n) ^ 2 * ‖a n‖ ^ 2 * h1
            rw [hp, Real.sqrt_sq (mul_nonneg (hK_nn α n) (norm_nonneg _))]
          have hsq_le : (∑ n ∈ S, K α n * ‖a n‖) ^ 2 ≤ P := by
            simp_rw [hsplit]
            refine (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans (mul_le_mul ?_ ?_
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg hg₁_nn))
            · simpa [Real.sq_sqrt (hg₁_nn _)] using (hrow α).1.sum_le_tsum S fun n _ ↦ hg₁_nn n
            · simpa [Real.sq_sqrt (hg₂_nn _)] using (hg₂_sum α).sum_le_tsum S fun n _ ↦ hg₂_nn n
          rw [← Real.sq_sqrt hP_nn, sq, sq] at hsq_le
          exact nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg P) hsq_le
      exact ((pow_le_pow_left₀ (norm_nonneg _) (hle_in.trans htsum_cs) 2).trans_eq
        (Real.sq_sqrt hP_nn)).trans (mul_le_mul_of_nonneg_right (hrow α).2 (tsum_nonneg hg₂_nn))
  calc ∑ α ∈ F, ‖⟪coeffKernelLp σ r hσ α, a⟫_ℂ‖ ^ 2
      ≤ ∑ α ∈ F, B * ∑' n : ℕ+, g₂ α n := Finset.sum_le_sum fun α _ ↦ hpt α
    _ = B * ∑' n : ℕ+, (∑ α ∈ F, K α n * ((n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * ‖a n‖ ^ 2 := by
        rw [← Finset.mul_sum, ← (hasSum_sum fun α (_ : α ∈ F) ↦ (hg₂_sum α).hasSum).tsum_eq]
        congr 1; exact tsum_congr fun n ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ B * ∑' n : ℕ+, ‖a n‖ ^ 2 := mul_le_mul_of_nonneg_left
        (Summable.tsum_le_tsum (fun n ↦ mul_le_of_le_one_left (sq_nonneg _) (hcol_le F n))
          ((hasSum_sum fun α (_ : α ∈ F) ↦ (hg₂_sum α).hasSum).summable.congr
            fun _ ↦ (Finset.sum_mul _ _ _).symm) ha_sum) hB_nn
    _ = B * ‖a‖ ^ 2 := by rw [ha_tsum]

/-- Algebraic linear map underlying `coeffOp`. -/
noncomputable def coeffOpLinearMap {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 where
  toFun a := ⟨fun α ↦ ⟪coeffKernelLp σ r hσ α, a⟫_ℂ, by
    obtain ⟨C, _, hC⟩ := exists_coeffOp_bound σ r hσ hr0 hr
    exact memℓp_gen' (C := C ^ 2 * ‖a‖ ^ 2) fun F ↦ by simpa using hC a F⟩
  map_add' := by intro a₁ a₂; ext α; exact inner_add_right _ _ _
  map_smul' := by intro c a; ext α; exact inner_smul_right _ _ _

/-- The bounded finite-prime coefficient operator $T_{\sigma, \boldsymbol{r}} :
\ell^2(\mathbb{N}^+) \to \ell^2(\mathbb{N}^d)$ for $\sigma > 1/2$, $r_j \ge 0$, and
$\sum_j r_j \le \sigma - 1/2$. -/
noncomputable def coeffOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  LinearMap.mkContinuousOfExistsBound (coeffOpLinearMap σ r hσ hr0 hr) (by
    obtain ⟨C, hC0, hC⟩ := exists_coeffOp_bound σ r hσ hr0 hr
    refine ⟨C, fun a ↦ lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hC0 (norm_nonneg a)) ?_⟩
    intro F; rw [show (C * ‖a‖) ^ (2 : ℝ≥0∞).toReal = C ^ 2 * ‖a‖ ^ 2 by
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]]
    simpa [coeffOpLinearMap] using hC a F)

/-- Explicit series formula for $(T_{\sigma, \boldsymbol{r}} a)_\alpha$. -/
@[simp, grind =] theorem coeffOp_apply {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (a : lp (fun _ : ℕ+ ↦ ℂ) 2)
    (α : Fin d → ℕ) : (coeffOp σ r hσ hr0 hr a) α = ∑' n : ℕ+, a n * (n : ℂ) ^ (-(σ : ℂ)) *
      (((-Real.log (n : ℕ)) ^ multiDeg α * multiPow r α / (multiFact α : ℝ) : ℝ) : ℂ) := by
  change ⟪coeffKernelLp σ r hσ α, a⟫_ℂ = _; exact inner_coeffKernelLp_right σ r hσ α a
attribute [irreducible] coeffOp

private lemma tsum_multiExp_complex {d : ℕ} (z : Fin d → ℂ) :
    (∑' α : Fin d → ℕ, ∏ j, z j ^ α j / ((α j).factorial : ℂ)) = Complex.exp (∑ j, z j) := by
  let g : (Fin d → ℕ) → ℂ := fun α ↦ ∏ j, z j ^ α j / ((α j).factorial : ℂ)
  have hg_norm : ∀ α, ‖g α‖ = multiPow (fun j ↦ ‖z j‖) α / (multiFact α : ℝ) := fun α ↦ by
    dsimp only [g, multiPow, multiFact]
    rw [Finset.prod_div_distrib, norm_div, norm_prod, ← Nat.cast_prod, Complex.norm_natCast]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ norm_pow _ _
  have hsum : Summable g := Summable.of_norm <|
    (summable_multiPow_div_multiFact fun j ↦ norm_nonneg (z j)).1.congr fun α ↦ (hg_norm α).symm
  have hexp : HasSum (fun m : ℕ ↦ (∑ j, z j) ^ m / (m.factorial : ℂ)) (Complex.exp (∑ j, z j)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (∑ j, z j)
  refine (hasSum_multiDeg_fiberwise hsum.hasSum).unique (hexp.congr_fun fun m ↦ ?_)
  have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ z m, ← multiDegFinset_eq_piAntidiag,
    Finset.sum_div]
  refine (Finset.sum_congr rfl fun α hα ↦ ?_).symm
  rw [cast_multinomial_univ_eq (R := ℂ) α, mem_multiDegFinset_iff.mp hα]
  dsimp only [g]; rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← multiFact_def]
  field_simp [hfm, (Nat.cast_ne_zero.mpr (multiFact_pos α).ne' : (multiFact α : ℂ) ≠ 0)]
private lemma primeMonomial_cpow_neg {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, Nat.Prime (p j))
    (α : Fin d → ℕ) (s : ℂ) :
    (primeMonomial p hp α : ℂ) ^ (-s) = ∏ j, ((p j : ℂ) ^ (-s)) ^ (α j) := by
  have hpos_prod : (0 : ℝ) < (primeMonomial p hp α : ℕ) := Nat.cast_pos.mpr (Subtype.prop _)
  rw [show (primeMonomial p hp α : ℂ) = (((primeMonomial p hp α : ℕ) : ℝ) : ℂ) by norm_cast,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos_prod.ne'), ← ofReal_log hpos_prod.le,
    coe_primeMonomial, Nat.cast_prod]; simp only [Nat.cast_pow]
  rw [Real.log_prod (fun j _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp j).ne_zero))]
  have hsum_log : (∑ j : Fin d, (Real.log ((p j : ℝ) ^ (α j)) : ℂ)) * (-s) =
      ∑ j : Fin d, (α j : ℕ) * (Complex.log (p j : ℂ) * (-s)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.log_pow, ofReal_mul, ofReal_natCast, natCast_log, mul_assoc]
  rw [ofReal_sum, hsum_log, Complex.exp_sum]; exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Complex.exp_nat_mul, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (hp j).ne_zero)]
private noncomputable def primeExtendLp {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    (b : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  ⟨Function.extend (primeMonomial p hp) b 0, by
    have hinj := primeMonomial_injective hp hp_inj; refine memℓp_gen ?_
    rw [← hinj.summable_iff fun n hn ↦ by simp [Function.extend_apply' _ _ _ hn]]
    exact ((lp.memℓp b).summable (by simp)).congr fun α ↦ by
      simp [Function.comp_apply, hinj.extend_apply]⟩
@[simp] private lemma primeExtendLp_apply {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    (b : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (n : ℕ+) :
    (primeExtendLp p hp hp_inj b) n = Function.extend (primeMonomial p hp) b 0 n := rfl
private noncomputable def primeExtendIsometry {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 where
  toFun := primeExtendLp p hp hp_inj
  map_add' b₁ b₂ := by
    have hinj := primeMonomial_injective hp hp_inj; ext n
    simp only [primeExtendLp_apply, lp.coeFn_add]
    by_cases hn : ∃ α, primeMonomial p hp α = n
    · rcases hn with ⟨α, rfl⟩; rw [hinj.extend_apply]; simp [hinj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hn]; simp [Function.extend_apply' _ _ _ hn]
  map_smul' c b := by
    have hinj := primeMonomial_injective hp hp_inj; ext n
    simp only [primeExtendLp_apply, lp.coeFn_smul, RingHom.id_apply]
    by_cases hn : ∃ α, primeMonomial p hp α = n
    · rcases hn with ⟨α, rfl⟩; rw [hinj.extend_apply]; simp [hinj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hn]; simp [Function.extend_apply' _ _ _ hn]
  norm_map' b := by
    have hinj := primeMonomial_injective hp hp_inj
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    refine Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only; rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2, ← hinj.tsum_eq]
    · exact tsum_congr fun α ↦ by simp [hinj.extend_apply]
    · intro n hn; rw [Set.mem_range]; by_contra hnot; apply hn
      simp [Function.extend_apply' _ _ _ hnot]
private noncomputable def primeSpaceEmbedding {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →ₗᵢ[ℂ] HardyDirichletSpace :=
  dirichletCoeffEquiv.symm.toLinearIsometry.comp (primeExtendIsometry p hp hp_inj)
private lemma primeSpaceEmbedding_apply {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p)
    (b : lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2) (s : halfPlaneOneHalf) :
    primeSpaceEmbedding p hp hp_inj b s =
      ∑' α : Fin d → ℕ, b α * (primeMonomial p hp α : ℂ) ^ (-s.1) := by
  have hinj := primeMonomial_injective hp hp_inj
  change (dirichletCoeffEquiv.symm (primeExtendLp p hp hp_inj b)) s = _
  rw [dirichletCoeffEquiv_symm_apply, dirichletSeriesEval_def, ← hinj.tsum_eq]
  · exact tsum_congr fun α ↦ by simp [hinj.extend_apply]
  · intro n hn; rw [Set.mem_range]; by_contra hnot; apply hn
    simp [Function.extend_apply' _ _ _ hnot]
private lemma primeSpaceEmbedding_coeffOp_apply {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2)
    (f : HardyDirichletSpace) (s : halfPlaneOneHalf) :
    primeSpaceEmbedding p hp hp_inj (coeffOp σ r hσ hr0 hr (dirichletCoeffEquiv f)) s =
      f ⟨finitePrimeSymbol p σ r s.1,
        mapsTo_finitePrimeSymbol_halfPlaneOneHalf hp hσ hr0 hr s.2⟩ := by
  set a := dirichletCoeffEquiv f
  rw [primeSpaceEmbedding_apply, ← dirichletSeriesEval_dirichletCoeffEquiv f]
  let F : ℕ+ → (Fin d → ℕ) → ℂ := fun n α ↦ a n * (n : ℂ) ^ (-(σ : ℂ)) *
    (((-Real.log (n : ℕ)) ^ multiDeg α * multiPow r α / (multiFact α : ℝ) : ℝ) : ℂ) *
    (primeMonomial p hp α : ℂ) ^ (-s.1)
  have hF_prod : ∀ n α, F n α = a n * (n : ℂ) ^ (-(σ : ℂ)) *
      ∏ j : Fin d, ((-(Real.log (n : ℕ) : ℂ)) * (r j : ℂ) * (p j : ℂ) ^ (-s.1)) ^ α j /
        ((α j).factorial : ℂ) := fun n α ↦ by
    dsimp only [F]; rw [primeMonomial_cpow_neg, Finset.prod_div_distrib, ← Nat.cast_prod,
      ← multiFact_def, multiPow_def]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← multiDeg_def]
    push_cast; ring
  have hF_norm_sum : Summable (Function.uncurry fun n α ↦ ‖F n α‖) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry fun n α ↦ ‖F n α‖)
      (fun _ ↦ norm_nonneg _)).mpr ?_
    have hs_re : 0 < s.1.re := by linarith [mem_halfPlaneOneHalf_iff.mp s.2]
    set σ₁ : ℝ := σ - ∑ j, r j * ((p j : ℝ) ^ (-s.1.re))
    have hσ₁ : 1 / 2 < σ₁ := one_half_lt_sigma_sub_sum_rpow hp hσ hr0 hr hs_re
    have hrow : ∀ n : ℕ+, (Summable fun α ↦ ‖F n α‖) ∧
        (∑' α, ‖F n α‖) = ‖a n‖ * ((n : ℕ) : ℝ) ^ (-σ₁) := fun n ↦ by
      let x : Fin d → ℝ := fun j ↦ Real.log (n : ℕ) * r j * ((p j : ℝ) ^ (-s.1.re))
      have hlog_nn : 0 ≤ Real.log (n : ℕ) := Real.log_nonneg (by exact_mod_cast n.pos)
      have hx0 : ∀ j, 0 ≤ x j := fun j ↦
        mul_nonneg (mul_nonneg hlog_nn (hr0 j)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hn_eq : ∀ α, ‖F n α‖ = (‖a n‖ * ((n : ℕ) : ℝ) ^ (-σ)) *
          (multiPow x α / (multiFact α : ℝ)) := fun α ↦ by
        rw [hF_prod, norm_mul, norm_mul, norm_pnat_cpow_neg, ofReal_re]; congr 1
        rw [Finset.prod_div_distrib, norm_div, norm_prod, ← Nat.cast_prod, ← multiFact_def,
          Complex.norm_natCast]; congr 1; simp only [multiPow, x]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hlog_nn, Complex.norm_real, Real.norm_of_nonneg (hr0 j),
          show (p j : ℂ) = (((p j : ℕ) : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (hp j).pos), neg_re]
      obtain ⟨hx_sum, hx_tsum⟩ := summable_multiPow_div_multiFact hx0
      refine ⟨(hx_sum.mul_left _).congr fun α ↦ (hn_eq α).symm, ?_⟩
      simp_rw [hn_eq, tsum_mul_left, hx_tsum]
      have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
      have hexp_rpow : Real.exp (∑ j, x j) =
          ((n : ℕ) : ℝ) ^ (∑ j, r j * ((p j : ℝ) ^ (-s.1.re))) := by
        rw [Real.rpow_def_of_pos hn_pos, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [x]; ring
      rw [hexp_rpow, mul_assoc, ← Real.rpow_add hn_pos]; congr 2; dsimp [σ₁]; ring
    exact ⟨fun n ↦ (hrow n).1,
      (summable_norm_mul_pnat_rpow_neg a hσ₁).congr fun n ↦ (hrow n).2.symm⟩
  have hF_sum : Summable (Function.uncurry F) := Summable.of_norm hF_norm_sum
  calc ∑' α : Fin d → ℕ, (coeffOp σ r hσ hr0 hr a) α * (primeMonomial p hp α : ℂ) ^ (-s.1)
      = ∑' α : Fin d → ℕ, ∑' n : ℕ+, F n α :=
          tsum_congr fun α ↦ by rw [coeffOp_apply, ← tsum_mul_right]
    _ = ∑' n : ℕ+, ∑' α : Fin d → ℕ, F n α :=
          hF_sum.tsum_comm' (fun n ↦ hF_sum.prod_factor n) (fun α ↦ hF_sum.prod_symm.prod_factor α)
    _ = dirichletSeriesEval a (finitePrimeSymbol p σ r s.1) := by
          rw [dirichletSeriesEval_def]; refine tsum_congr fun n ↦ ?_
          simp_rw [hF_prod n, tsum_mul_left]; rw [tsum_multiExp_complex, mul_assoc]; congr 1
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
          rw [cpow_def_of_ne_zero hn_ne, cpow_def_of_ne_zero hn_ne, ← Complex.exp_add]
          congr 1; rw [← natCast_log, finitePrimeSymbol]
          have hsum_eq : ∑ j : Fin d, -(Real.log (n : ℕ) : ℂ) * (r j : ℂ) * (p j : ℂ) ^ (-s.1) =
              -(Real.log (n : ℕ) : ℂ) * ∑ j : Fin d, (r j : ℂ) * (p j : ℂ) ^ (-s.1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum_eq]; ring

/-- Every admissible finite-prime symbol induces a bounded composition operator on $\mathcal{H}^2$.
-/
theorem inducesDirichletCompositionOp_finitePrimeSymbol {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    InducesDirichletCompositionOp (finitePrimeSymbol p σ r) where
  mapsTo := mapsTo_finitePrimeSymbol_halfPlaneOneHalf hp hσ hr0 hr
  comp_mem f := ⟨primeSpaceEmbedding p hp hp_inj (coeffOp σ r hσ hr0 hr (dirichletCoeffEquiv f)),
    primeSpaceEmbedding_coeffOp_apply p hp hp_inj σ r hσ hr0 hr f⟩

/-- The bounded composition operator $C_\varphi : \mathcal{H}^2 \to \mathcal{H}^2$ induced by
`finitePrimeSymbol p σ r`. -/
noncomputable def finitePrimeCompositionOp {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    HardyDirichletSpace →L[ℂ] HardyDirichletSpace :=
  dirichletCompositionOp (finitePrimeSymbol p σ r)
    (inducesDirichletCompositionOp_finitePrimeSymbol p hp hp_inj σ r hσ hr0 hr)
private lemma finitePrimeCompositionOp_eq_primeSpaceEmbedding {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (f : HardyDirichletSpace) :
    finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr f =
      primeSpaceEmbedding p hp hp_inj (coeffOp σ r hσ hr0 hr (dirichletCoeffEquiv f)) :=
  DFunLike.ext _ _ fun s ↦ by
    rw [finitePrimeCompositionOp, dirichletCompositionOp_apply, primeSpaceEmbedding_coeffOp_apply]
private lemma norm_finitePrimeCompositionOp_apply_eq {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (f : HardyDirichletSpace) :
    ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr f‖ =
      ‖coeffOp σ r hσ hr0 hr (dirichletCoeffEquiv f)‖ := by
  rw [finitePrimeCompositionOp_eq_primeSpaceEmbedding, LinearIsometry.norm_map]

/-- Coefficient realization of the operator norm: $\|C_\varphi\|_{\mathcal{H}^2 \to \mathcal{H}^2}
= \|T_{\sigma, \boldsymbol{r}}\|_{\ell^2(\mathbb{N}^+) \to \ell^2(\mathbb{N}^d)}$ for distinct
primes $p_1, \dots, p_d$. -/
theorem norm_finitePrimeCompositionOp_eq_norm_coeffOp {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr‖ = ‖coeffOp σ r hσ hr0 hr‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      rw [norm_finitePrimeCompositionOp_apply_eq, ← dirichletCoeffEquiv.norm_map f]
      exact ContinuousLinearMap.le_opNorm _ _)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_)
  have h := ContinuousLinearMap.le_opNorm
    (finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr) (dirichletCoeffEquiv.symm a)
  rwa [norm_finitePrimeCompositionOp_apply_eq, dirichletCoeffEquiv.apply_symm_apply,
    dirichletCoeffEquiv.symm.norm_map] at h

/-- The positive output Gram operator $A_{\sigma, \boldsymbol{r}} =
T_{\sigma, \boldsymbol{r}} T_{\sigma, \boldsymbol{r}}^*$ on $\ell^2(\mathbb{N}^d)$. -/
noncomputable def outputGramOp {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 →L[ℂ] lp (fun _ : (Fin d → ℕ) ↦ ℂ) 2 :=
  (coeffOp σ r hσ hr0 hr).comp (coeffOp σ r hσ hr0 hr).adjoint
/-- Unfolding lemma for `outputGramOp`. -/
theorem outputGramOp_def {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) : outputGramOp σ r hσ hr0 hr =
      (coeffOp σ r hσ hr0 hr).comp (coeffOp σ r hσ hr0 hr).adjoint := rfl
/-- By the $C^*$-identity, $\|A_{\sigma, \boldsymbol{r}}\| = \|T_{\sigma, \boldsymbol{r}}\|^2$. -/
theorem norm_outputGramOp_eq_sq {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) :
    ‖outputGramOp σ r hσ hr0 hr‖ = ‖coeffOp σ r hσ hr0 hr‖ ^ 2 := by
  rw [outputGramOp_def]; set T := coeffOp σ r hσ hr0 hr
  calc ‖T.comp T.adjoint‖
      = ‖(T.adjoint).adjoint.comp T.adjoint‖ := by rw [ContinuousLinearMap.adjoint_adjoint]
    _ = ‖T.adjoint‖ * ‖T.adjoint‖ := ContinuousLinearMap.norm_adjoint_comp_self T.adjoint
    _ = ‖T‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
private lemma coeffOp_adjoint_single {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (β : Fin d → ℕ) :
    (coeffOp σ r hσ hr0 hr).adjoint (lp.single 2 β (1 : ℂ)) = coeffKernelLp σ r hσ β := by
  refine ext_inner_right ℂ fun a ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, coeffOp_apply,
    ← inner_coeffKernelLp_right σ r hσ β a]; simp [inner]

/-- Matrix entries of $A_{\sigma, \boldsymbol{r}}$ in the standard orthonormal basis of
$\ell^2(\mathbb{N}^d)$ in terms of derivatives of $\zeta$ at $2\sigma$. -/
theorem outputGramOp_matrix_entry {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (α β : Fin d → ℕ) :
    (outputGramOp σ r hσ hr0 hr (lp.single 2 β (1 : ℂ))) α =
      ((multiPow r (α + β) / ((multiFact α : ℝ) * (multiFact β : ℝ)) : ℝ) : ℂ) *
        iteratedDeriv (multiDeg α + multiDeg β) riemannZeta (2 * (σ : ℂ)) := by
  rw [outputGramOp_def, ContinuousLinearMap.comp_apply, coeffOp_adjoint_single, coeffOp_apply,
    ← inner_coeffKernelLp_right σ r hσ α (coeffKernelLp σ r hσ β), inner_coeffKernelLp_self]

/-- Inner-product form of the matrix entries of `outputGramOp` on standard basis vectors. -/
theorem inner_single_outputGramOp_single {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (α β : Fin d → ℕ) :
    ⟪lp.single 2 α (1 : ℂ), outputGramOp σ r hσ hr0 hr (lp.single 2 β (1 : ℂ))⟫_ℂ =
      ((multiPow r (α + β) / ((multiFact α : ℝ) * (multiFact β : ℝ)) : ℝ) : ℂ) *
        iteratedDeriv (multiDeg α + multiDeg β) riemannZeta (2 * (σ : ℂ)) := by
  rw [lp.inner_single_left, outputGramOp_matrix_entry]; simp [inner]

/-! ### 4. Brevig–Perfekt quadratic subordination for finite-prime symbols -/

/-- Algebraic factorization of $(T_{\sigma, \boldsymbol{r}} a)_\alpha$ of total degree $m$ into the
multinomial weight $\frac{m!}{\alpha!} \boldsymbol{\theta}^\alpha$ times the one-prime coefficient.
-/
theorem coeffOp_apply_eq_mul_onePrime {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (hR : 0 < ∑ j, r j)
    (a : lp (fun _ : ℕ+ ↦ ℂ) 2) {α : Fin d → ℕ} {m : ℕ} (hα : multiDeg α = m) :
    let R := ∑ j, r j
    let θ : Fin d → ℝ := fun j ↦ r j / R
    (coeffOp σ r hσ hr0 hr a) α =
      (((m.factorial : ℝ) / (multiFact α : ℝ) * multiPow θ α : ℝ) : ℂ) *
        (coeffOp (d := 1) σ ![R] hσ (Fin.forall_fin_one.mpr hR.le) (by simpa using hr) a) ![m] := by
  intro R θ
  have hr_smul : r = R • θ := by ext j; dsimp [θ]; exact (mul_div_cancel₀ _ hR.ne').symm
  rw [coeffOp_apply, coeffOp_apply, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  rw [hα, show multiDeg (![m] : Fin 1 → ℕ) = m by simp [multiDeg],
    show multiFact (![m] : Fin 1 → ℕ) = m.factorial by simp [multiFact],
    show multiPow (![R] : Fin 1 → ℝ) ![m] = R ^ m by simp [multiPow], hr_smul, multiPow_smul, hα]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (multiFact_pos α).ne']
private lemma update_pred_props {d : ℕ} (θ : Fin d → ℝ) (α : Fin d → ℕ) (j : Fin d)
    (hj1 : 1 ≤ α j) : multiDeg (Function.update α j (α j - 1)) + 1 = multiDeg α ∧
      (multiFact α : ℝ) = (α j : ℝ) * (multiFact (Function.update α j (α j - 1)) : ℝ) ∧
      multiPow θ α = θ j * multiPow θ (Function.update α j (α j - 1)) := by
  set β := Function.update α j (α j - 1)
  have hne : ∀ i ∈ Finset.univ.erase j, β i = α i := fun i hi ↦
    Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)
    rw [← multiDeg_def] at h1 h2
    rw [Finset.sum_congr rfl hne, show β j = α j - 1 from Function.update_self j _ α] at h2
    have hsub : α j - 1 + 1 = α j := Nat.sub_add_cancel hj1; linarith
  · have h1 := Finset.mul_prod_erase Finset.univ (fun i ↦ (α i).factorial) (Finset.mem_univ j)
    have h2 := Finset.mul_prod_erase Finset.univ (fun i ↦ (β i).factorial) (Finset.mem_univ j)
    rw [← multiFact_def] at h1 h2
    have hfj : (α j).factorial = α j * (β j).factorial := by
      rw [show β j = α j - 1 from Function.update_self j _ α]
      conv_lhs => rw [← Nat.sub_add_cancel hj1, Nat.factorial_succ, Nat.sub_add_cancel hj1]
    rw [← h1, hfj, ← Finset.prod_congr rfl fun i hi ↦ congrArg Nat.factorial (hne i hi),
      mul_assoc, h2]; push_cast; rfl
  · have h1 := Finset.mul_prod_erase Finset.univ (fun i ↦ θ i ^ α i) (Finset.mem_univ j)
    have h2 := Finset.mul_prod_erase Finset.univ (fun i ↦ θ i ^ β i) (Finset.mem_univ j)
    rw [← multiPow_def] at h1 h2
    have hpj : θ j ^ α j = θ j * θ j ^ β j := by
      rw [show β j = α j - 1 from Function.update_self j _ α]
      conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
    rw [← h1, hpj, ← Finset.prod_congr rfl fun i hi ↦ congrArg (θ i ^ ·) (hne i hi), mul_assoc, h2]

/-- For every probability vector $\theta : \mathrm{Fin}\,d \to \mathbb{R}$ ($\theta_j \ge 0$,
$\sum_j \theta_j = 1$) and $m \ge 1$,
$\sum_{|\alpha| = m} (\frac{m!}{\alpha!} \boldsymbol{\theta}^\alpha)^2 \le \sum_j \theta_j^2$. -/
theorem sum_multiDegFinset_multinomial_sq_le {d : ℕ} {θ : Fin d → ℝ}
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∑ α ∈ multiDegFinset d m, (((m.factorial : ℝ) / (multiFact α : ℝ)) * multiPow θ α) ^ 2 ≤
      ∑ j, θ j ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  let W : (Fin d → ℕ) → ℝ := fun α ↦
    (((multiDeg α).factorial : ℝ) / (multiFact α : ℝ)) * multiPow θ α
  suffices h : ∑ α ∈ multiDegFinset d (k + 1), (W α) ^ 2 ≤ ∑ j, θ j ^ 2 by
    refine (le_of_eq (Finset.sum_congr rfl fun α hα ↦ ?_)).trans h
    dsimp only [W]; rw [mem_multiDegFinset_iff.mp hα]
  induction k with
  | zero =>
    have himg : multiDegFinset d 1 = Finset.univ.image (fun j : Fin d ↦ Pi.single j 1) := by
      ext α; simp only [mem_multiDegFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun h1 ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ multiDeg_single j 1⟩
      have hex : ∃ j, α j ≠ 0 := by by_contra! hall; simp [multiDeg, hall] at h1
      rcases hex with ⟨j, hj⟩; refine ⟨j, ?_⟩
      have hsum := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
      rw [← multiDeg_def, h1] at hsum; have hj1 : α j = 1 := by omega
      have hall0 := Finset.sum_eq_zero_iff.mp (by omega : ∑ i ∈ Finset.univ.erase j, α i = 0)
      ext i; rcases eq_or_ne i j with rfl | hij
      · simp [hj1]
      · rw [Pi.single_eq_of_ne hij, hall0 i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
    rw [Nat.zero_add, himg, Finset.sum_image]
    · refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hpow : multiPow θ (Pi.single j 1) = θ j := by
        rw [multiPow, Finset.prod_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
          (by simp)]; simp
      simp [W, multiDeg_single, multiFact_single, hpow]
    · intro j₁ _ j₂ _ h; by_contra hne; simpa [Pi.single_eq_of_ne hne] using congrFun h j₁
  | succ k ih =>
    let m₁ := k + 1
    let x : (Fin d → ℕ) → Fin d → ℝ := fun α j ↦
      if 1 ≤ α j then W (Function.update α j (α j - 1)) else 0
    have hrec : ∀ α ∈ multiDegFinset d (m₁ + 1), W α = ∑ j, θ j * x α j := fun α hα ↦ by
      have hdeg : multiDeg α = m₁ + 1 := mem_multiDegFinset_iff.mp hα
      have hcoord : ∀ j : Fin d, ((α j : ℝ) / ((m₁ + 1 : ℕ) : ℝ)) * W α = θ j * x α j := fun j ↦ by
        rcases Nat.eq_zero_or_pos (α j) with hj0 | hjpos
        · simp [x, hj0]
        · have hj1 : 1 ≤ α j := hjpos; simp only [x, ite_eq_left hj1]
          obtain ⟨hβ_deg, hα_fact, hα_pow⟩ := update_pred_props θ α j hj1
          dsimp only [W]; rw [hdeg, show multiDeg (Function.update α j (α j - 1)) = m₁ by omega,
            hα_fact, hα_pow, Nat.factorial_succ]; push_cast
          field_simp [(by positivity : ((m₁ + 1 : ℕ) : ℝ) ≠ 0), Nat.cast_ne_zero.mpr hjpos.ne',
            Nat.cast_ne_zero.mpr (multiFact_pos (Function.update α j (α j - 1))).ne']
      have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hcoord j
      rwa [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, ← multiDeg_def, hdeg,
        div_self (by positivity), one_mul] at hsum
    have hcs_pt : ∀ α ∈ multiDegFinset d (m₁ + 1), (W α) ^ 2 ≤ ∑ j, θ j * (x α j) ^ 2 :=
      fun α hα ↦ by
        rw [hrec α hα]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j ↦ Real.sqrt (θ j)) (fun j ↦ Real.sqrt (θ j) * x α j)
        have hlhs : (∑ j, Real.sqrt (θ j) * (Real.sqrt (θ j) * x α j)) = ∑ j, θ j * x α j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hθ0 j)]
        have hr1 : ∑ j, Real.sqrt (θ j) ^ 2 = 1 := by simpa [Real.sq_sqrt (hθ0 _)] using hθ1
        have hr2 : ∑ j, (Real.sqrt (θ j) * x α j) ^ 2 = ∑ j, θ j * (x α j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hθ0 j)]
        rwa [hlhs, hr1, one_mul, hr2] at hcs
    have hcol : ∀ j : Fin d, ∑ α ∈ multiDegFinset d (m₁ + 1), (x α j) ^ 2 =
        ∑ β ∈ multiDegFinset d m₁, (W β) ^ 2 := fun j ↦ by
      have hzero : ∑ α ∈ (multiDegFinset d (m₁ + 1)).filter (fun α ↦ ¬ 1 ≤ α j),
          (x α j) ^ 2 = 0 := Finset.sum_eq_zero fun α hα ↦ by simp [x, (Finset.mem_filter.mp hα).2]
      rw [← Finset.sum_filter_add_sum_filter_not (multiDegFinset d (m₁ + 1)) (fun α ↦ 1 ≤ α j),
        hzero, add_zero]
      refine Finset.sum_nbij' (fun α ↦ Function.update α j (α j - 1))
        (fun β ↦ Function.update β j (β j + 1)) ?_ ?_ ?_ ?_ ?_
      · intro α hα; rcases Finset.mem_filter.mp hα with ⟨hdeg, hj1⟩
        rw [mem_multiDegFinset_iff] at hdeg ⊢; have := (update_pred_props θ α j hj1).1; omega
      · intro β hβ; simp only [Finset.mem_filter, mem_multiDegFinset_iff] at hβ ⊢
        have hp := (update_pred_props θ (Function.update β j (β j + 1)) j (by simp)).1
        have hback : Function.update (Function.update β j (β j + 1)) j
            (Function.update β j (β j + 1) j - 1) = β := by
          ext i; rcases eq_or_ne i j with rfl | hij <;> simp [Function.update_of_ne, *]
        rw [hback, hβ] at hp; exact ⟨hp.symm, by simp⟩
      · intro α hα; have hj1 := (Finset.mem_filter.mp hα).2; ext i
        rcases eq_or_ne i j with rfl | hij <;> simp [Nat.sub_add_cancel, Function.update_of_ne, *]
      · intro β _; ext i; rcases eq_or_ne i j with rfl | hij <;> simp [Function.update_of_ne, *]
      · intro α hα; simp [x, ite_eq_left (Finset.mem_filter.mp hα).2]
    calc ∑ α ∈ multiDegFinset d (m₁ + 1), (W α) ^ 2
        ≤ ∑ α ∈ multiDegFinset d (m₁ + 1), ∑ j, θ j * (x α j) ^ 2 := Finset.sum_le_sum hcs_pt
      _ = ∑ j, θ j * ∑ β ∈ multiDegFinset d m₁, (W β) ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.mul_sum, hcol j]
      _ ≤ ∑ j, θ j * ∑ i, θ i ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ih (hθ0 j)
      _ = ∑ i, θ i ^ 2 := by rw [← Finset.sum_mul, hθ1, one_mul]
private def finOneNatEquiv : ℕ ≃ (Fin 1 → ℕ) :=
  ⟨fun m ↦ ![m], fun β ↦ β 0, fun _ ↦ rfl, fun β ↦ by ext i; fin_cases i; rfl⟩
@[simp] private lemma finOneNatEquiv_apply (m : ℕ) : finOneNatEquiv m = ![m] := rfl
private lemma coeffOp_zero_eq_eval {d : ℕ} (σ : ℝ) (r : Fin d → ℝ) (hσ : 1 / 2 < σ)
    (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (f : HardyDirichletSpace)
    (s₀ : halfPlaneOneHalf) (hs₀ : s₀.1 = (σ : ℂ)) :
    (coeffOp σ r hσ hr0 hr (dirichletCoeffEquiv f)) 0 = f s₀ := by
  rw [coeffOp_apply, ← dirichletSeriesEval_dirichletCoeffEquiv f s₀, hs₀, dirichletSeriesEval_def]
  exact tsum_congr fun _ ↦ by simp [multiDeg_zero, multiPow_zero, multiFact_zero]

/-- Pointwise quadratic subordination inequality on `HardyDirichletSpace`:
$\|C_\varphi f\|^2 \le (1 - Q)|f(\sigma)|^2 + Q \|C_{\sigma + R 2^{-s}} f\|^2$ for
$R = \sum_j r_j > 0$ and $Q = (\sum_j r_j^2) / R^2$. -/
theorem norm_finitePrimeCompositionOp_apply_sq_le {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2)
    (hR : 0 < ∑ j, r j) (f : HardyDirichletSpace) :
    let R := ∑ j, r j
    let Q := (∑ j, r j ^ 2) / R ^ 2
    ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr f‖ ^ 2 ≤
      (1 - Q) * ‖f ⟨(σ : ℂ), by simpa using hσ⟩‖ ^ 2 +
        Q * ‖finitePrimeCompositionOp ![2] (by simp [Nat.prime_two])
          (Function.injective_of_subsingleton _) σ ![R] hσ (Fin.forall_fin_one.mpr hR.le)
          (by simpa using hr) f‖ ^ 2 := by
  intro R Q
  rw [norm_finitePrimeCompositionOp_apply_eq, norm_finitePrimeCompositionOp_apply_eq]
  set s₀ : halfPlaneOneHalf := ⟨(σ : ℂ), by simpa using hσ⟩
  set a := dirichletCoeffEquiv f
  set T_d := coeffOp σ r hσ hr0 hr
  set T_1 := coeffOp (d := 1) σ ![R] hσ (Fin.forall_fin_one.mpr hR.le) (by simpa using hr)
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  have hnorm_d : ‖T_d a‖ ^ 2 = ∑' α : Fin d → ℕ, ‖(T_d a) α‖ ^ 2 := by
    simpa [h2eq] using lp.norm_rpow_eq_tsum h2 (T_d a)
  have hnorm_1 : ‖T_1 a‖ ^ 2 = ∑' m : ℕ, ‖(T_1 a) ![m]‖ ^ 2 := by
    have h' : ‖T_1 a‖ ^ 2 = ∑' β : Fin 1 → ℕ, ‖(T_1 a) β‖ ^ 2 := by
      simpa [h2eq] using lp.norm_rpow_eq_tsum h2 (T_1 a)
    rw [h', ← finOneNatEquiv.tsum_eq]; rfl
  have hsum_1 : Summable (fun m : ℕ ↦ ‖(T_1 a) ![m]‖ ^ 2) :=
    (finOneNatEquiv.summable_iff.mpr ((lp.memℓp (T_1 a)).summable h2)).congr fun _ ↦ by
      simp [Function.comp_apply]
  have hsum_d_all : Summable (fun α : Fin d → ℕ ↦ ‖(T_d a) α‖ ^ 2) := by
    simpa [h2eq] using (lp.memℓp (T_d a)).summable h2
  have hfib_d := hasSum_multiDeg_fiberwise hsum_d_all.hasSum
  have hnorm_d_layers : ‖T_d a‖ ^ 2 = (∑ α ∈ multiDegFinset d 0, ‖(T_d a) α‖ ^ 2) +
      ∑' m : ℕ, ∑ α ∈ multiDegFinset d (m + 1), ‖(T_d a) α‖ ^ 2 := by
    rw [hnorm_d, ← hfib_d.tsum_eq, hfib_d.summable.tsum_eq_zero_add]
  have hdeg0 : ∑ α ∈ multiDegFinset d 0, ‖(T_d a) α‖ ^ 2 = ‖f s₀‖ ^ 2 := by
    have h0set : multiDegFinset d 0 = {0} := by
      ext α; simp only [mem_multiDegFinset_iff, Finset.mem_singleton, multiDeg,
        Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
      exact ⟨fun h ↦ funext h, fun h j ↦ by rw [h]; rfl⟩
    rw [h0set, Finset.sum_singleton, coeffOp_zero_eq_eval σ r hσ hr0 hr f s₀ rfl]
  have hnorm_1_split : ‖T_1 a‖ ^ 2 = ‖f s₀‖ ^ 2 + ∑' m : ℕ, ‖(T_1 a) ![m + 1]‖ ^ 2 := by
    rw [hnorm_1, hsum_1.tsum_eq_zero_add, show (![0] : Fin 1 → ℕ) = 0 by ext i; fin_cases i; rfl,
      coeffOp_zero_eq_eval σ ![R] hσ _ _ f s₀ rfl]
  let θ : Fin d → ℝ := fun j ↦ r j / R
  have hθ0 : ∀ j, 0 ≤ θ j := fun j ↦ div_nonneg (hr0 j) hR.le
  have hθ1 : ∑ j, θ j = 1 := by simp only [θ, ← Finset.sum_div]; exact div_self hR.ne'
  have hQ_eq : ∑ j, θ j ^ 2 = Q := by simp only [θ, div_pow, ← Finset.sum_div, Q]
  have hlayer_le : ∀ m : ℕ, ∑ α ∈ multiDegFinset d (m + 1), ‖(T_d a) α‖ ^ 2 ≤
      Q * ‖(T_1 a) ![m + 1]‖ ^ 2 := fun m ↦ by
    have hrew : ∑ α ∈ multiDegFinset d (m + 1), ‖(T_d a) α‖ ^ 2 =
        (∑ α ∈ multiDegFinset d (m + 1),
          ((((m + 1).factorial : ℝ) / (multiFact α : ℝ)) * multiPow θ α) ^ 2) *
          ‖(T_1 a) ![m + 1]‖ ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hfac := coeffOp_apply_eq_mul_onePrime σ r hσ hr0 hr hR a (mem_multiDegFinset_iff.mp hα)
      change (T_d a) α = _ * (T_1 a) ![m + 1] at hfac
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hrew, ← hQ_eq]
    exact mul_le_mul_of_nonneg_right
      (sum_multiDegFinset_multinomial_sq_le hθ0 hθ1 (Nat.succ_pos m)) (sq_nonneg _)
  have htail_le : (∑' m : ℕ, ∑ α ∈ multiDegFinset d (m + 1), ‖(T_d a) α‖ ^ 2) ≤
      Q * ∑' m : ℕ, ‖(T_1 a) ![m + 1]‖ ^ 2 := by
    rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hlayer_le
      ((summable_nat_add_iff (f := fun m ↦ ∑ α ∈ multiDegFinset d m, ‖(T_d a) α‖ ^ 2) 1).mpr
        hfib_d.summable)
      (((summable_nat_add_iff (f := fun m ↦ ‖(T_1 a) ![m]‖ ^ 2) 1).mpr hsum_1).mul_left Q)
  have htail_eq : (∑' m : ℕ, ‖(T_1 a) ![m + 1]‖ ^ 2) = ‖T_1 a‖ ^ 2 - ‖f s₀‖ ^ 2 :=
    eq_sub_of_add_eq' hnorm_1_split.symm
  calc ‖T_d a‖ ^ 2 = ‖f s₀‖ ^ 2 + ∑' m : ℕ, ∑ α ∈ multiDegFinset d (m + 1), ‖(T_d a) α‖ ^ 2 := by
        rw [hnorm_d_layers, hdeg0]
    _ ≤ ‖f s₀‖ ^ 2 + Q * (‖T_1 a‖ ^ 2 - ‖f s₀‖ ^ 2) :=
        add_le_add_right (htail_eq ▸ htail_le) _
    _ = (1 - Q) * ‖f s₀‖ ^ 2 + Q * ‖T_1 a‖ ^ 2 := by ring

/-- Operator-norm quadratic subordination inequality on `HardyDirichletSpace`:
$\|C_\varphi\|^2 \le (1 - Q)\,\zeta(2\sigma) + Q\,\|C_{\sigma + R 2^{-s}}\|^2$ for
$R = \sum_j r_j > 0$ and $Q = (\sum_j r_j^2) / R^2$. -/
theorem norm_finitePrimeCompositionOp_sq_le {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hp_inj : Function.Injective p) (σ : ℝ) (r : Fin d → ℝ)
    (hσ : 1 / 2 < σ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∑ j, r j ≤ σ - 1 / 2) (hR : 0 < ∑ j, r j) :
    let R := ∑ j, r j
    let Q := (∑ j, r j ^ 2) / R ^ 2
    ‖finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr‖ ^ 2 ≤
      (1 - Q) * (riemannZeta (2 * (σ : ℂ))).re +
        Q * ‖finitePrimeCompositionOp ![2] (by simp [Nat.prime_two])
          (Function.injective_of_subsingleton _) σ ![R] hσ (Fin.forall_fin_one.mpr hR.le)
          (by simpa using hr)‖ ^ 2 := by
  intro R Q
  set C_φ := finitePrimeCompositionOp p hp hp_inj σ r hσ hr0 hr
  set C_ψ := finitePrimeCompositionOp ![2] (by simp [Nat.prime_two])
    (Function.injective_of_subsingleton _) σ ![R] hσ (Fin.forall_fin_one.mpr hR.le)
    (by simpa using hr)
  have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
  have h1Q_nn : 0 ≤ 1 - Q := sub_nonneg.mpr <| by
    dsimp [Q]; rw [div_le_one (by positivity), sq R, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ hr0 i) (Finset.mem_univ j)) (hr0 j)
  have hz_nn : 0 ≤ (riemannZeta (2 * (σ : ℂ))).re := by rw [← norm_evalKernelLp_sq hσ]; positivity
  set B : ℝ := (1 - Q) * (riemannZeta (2 * (σ : ℂ))).re + Q * ‖C_ψ‖ ^ 2
  have hB_nn : 0 ≤ B := by positivity
  have hop : ‖C_φ‖ ≤ Real.sqrt B := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B)
    fun f ↦ by
      set s₀ : halfPlaneOneHalf := ⟨(σ : ℂ), by simpa using hσ⟩
      have hpt : ‖C_φ f‖ ^ 2 ≤ (1 - Q) * ‖f s₀‖ ^ 2 + Q * ‖C_ψ f‖ ^ 2 :=
        norm_finitePrimeCompositionOp_apply_sq_le p hp hp_inj σ r hσ hr0 hr hR f
      have hev : ‖f s₀‖ ^ 2 ≤ (riemannZeta (2 * (σ : ℂ))).re * ‖f‖ ^ 2 := by
        simpa [s₀] using norm_eval_sq_le_zeta_mul_norm_sq f s₀
      have hψ : ‖C_ψ f‖ ^ 2 ≤ ‖C_ψ‖ ^ 2 * ‖f‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
      have hsq : ‖C_φ f‖ ^ 2 ≤ (Real.sqrt B * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hB_nn]
        exact (hpt.trans (add_le_add (mul_le_mul_of_nonneg_left hev h1Q_nn)
          (mul_le_mul_of_nonneg_left hψ hQ_nn))).trans_eq (by dsimp [B]; ring)
      rw [sq, sq] at hsq; exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hB_nn)

end Papers.arxiv_2608_26041
