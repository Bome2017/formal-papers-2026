module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk Mulder, "Analytic patch trees: branch
   interface inheritance and fractal dimension fields", arXiv:2606.06400 (v1),
   https://arxiv.org/abs/2606.06400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ConformalIFS.HausdorffDim
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Foliation by Fractal Curve Trees and Slice Dimension Fields

Formalization of Section 2 (`\label{prop:foliation}`, Theorem 2.3 "Foliation by fractal curve
trees", and `\label{rem:local_global_dim}`, Remark 2.4) together with the concrete sinusoidal
progression profile from Section 4.2 (`\eqref{eq:rho_nonuniform}`) of Henk Mulder, *Analytic patch
trees: branch interface inheritance and fractal dimension fields* (`arXiv:2606.06400v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `sliceContraction`, `sliceDim`, `sliceContraction_pos`, `sliceContraction_lt_one`,
  `one_lt_inv_sliceContraction`, `log_inv_sliceContraction_pos`, `sliceDim_nonneg`,
  `sliceDim_pos`, `sliceDim_eq_zero_of_one`, `sliceDim_le_one`: slice contraction factor
  $r(c) = \rho_0(c) A^L$ and slice Hausdorff dimension field
  $d_{\mathrm{slice}}(c) = \log N / \log(1 / r(c))$ (`\eqref{eq:dimension_spectrum}`).
- `contDiffOn_sliceDim`, `analyticOnNhd_sliceDim`: $C^n$-smoothness (including $C^\infty$ and
  $C^\omega$) and real-analyticity of $d_{\mathrm{slice}}$ whenever $\rho_0$ is $C^n$ or
  real-analytic and $r(c) \in (0, 1)$.
- `sliceBranchCurve`, `sliceCurveTree`, `contDiffOn_sliceBranchCurve`: smooth curve tree
  foliation along $s_2 \in [0, L]$ at each interface slice $s_1 = c$.
- `isHyperbolicIFSWith_slice`, `sliceAttractor`, `existsUnique_sliceAttractor`,
  `iUnion_image_sliceAttractor`, `tendsto_iterate_hutchinsonOp_slice`,
  `dist_iterate_hutchinsonOp_sliceAttractor_le`, `tendsto_iterate_hutchinsonOp_rootSegment`:
  hyperbolicity, unique nonempty compact Hutchinson attractor $\Lambda(c)$, self-similarity, and
  geometric convergence of Hutchinson iterates from any nonempty compact root curve segment.
- `dimH_hyperbolicAttractor_le`, `dimH_sliceAttractor_le`, `limitSet_eq_hyperbolicAttractor`:
  unconditional Moran upper bound $\dim_{\mathrm{H}}(\Lambda(c)) \le d_{\mathrm{slice}}(c)$ without
  separation assumptions, and identification of conformal limit sets with Hutchinson attractors.
- `thm_foliation_by_fractal_curve_trees`, `thm_foliation_by_fractal_curve_trees_attractor`:
  foliation by self-similar conformal curve trees, exact Moran Hausdorff dimension
  $\dim_{\mathrm{H}}(\Lambda(c)) = d_{\mathrm{slice}}(c)$, and smoothness and strict positivity
  of the slice-dimension field.
- `sliceDim_le_dimH_global_of_subset`, `rem_local_global_dim_strict_gap`: monotonicity lower bound
  and strict gap between local slice Hausdorff dimension and global patch-tree attractor
  dimension.
- `sinusoidalRho₀`, `sinusoidalRho₀_def`, `sinusoidalRho₀_zero`, `sinusoidalRho₀_half_W`,
  `sinusoidalSliceIFS`, `sinusoidalSliceIFS_def`,
  `isConformalIFS_sinusoidalSliceIFS`, `dimH_limitSet_sinusoidalSliceIFS`,
  `contDiffOn_sliceDim_sinusoidal`, `sliceDim_sinusoidal_mem_Ioc`,
  `sliceDim_sinusoidal_zero_lt_half_W`: non-degenerate sinusoidal progression witness from
  `\eqref{eq:rho_nonuniform}` satisfying the Open Set Condition on $[0, 1]$ with smoothly varying
  dimension field in $(0, 1]$.
- `counterexample_foliation_N_one`, `counterexample_foliation_transparent_no_osc`: sharp
  counterexamples demonstrating necessity of $N \ge 2$ for positivity $d_{\mathrm{slice}}(c) > 0$
  and necessity of the Open Set Condition / branch separation for exact dimension equality
  $\dim_{\mathrm{H}}(\Lambda(c)) = d_{\mathrm{slice}}(c)$.

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Section 2 (`\label{prop:foliation}`, `\eqref{eq:dimension_spectrum}`): `sliceContraction`,
    `sliceDim`, `contDiffOn_sliceDim`, `analyticOnNhd_sliceDim`, `sliceBranchCurve`,
    `sliceCurveTree`, `contDiffOn_sliceBranchCurve`, `sliceAttractor`,
    `dimH_sliceAttractor_le`, `limitSet_eq_hyperbolicAttractor`,
    `thm_foliation_by_fractal_curve_trees`, `thm_foliation_by_fractal_curve_trees_attractor`.
  - Section 2: `sliceDim_le_dimH_global_of_subset`,
    `rem_local_global_dim_strict_gap`.
  - Section 4.2 (`\eqref{eq:rho_nonuniform}`): `sinusoidalRho₀`, `sinusoidalSliceIFS`,
    `isConformalIFS_sinusoidalSliceIFS`, `dimH_limitSet_sinusoidalSliceIFS`,
    `contDiffOn_sliceDim_sinusoidal`, `sliceDim_sinusoidal_mem_Ioc`,
    `sliceDim_sinusoidal_zero_lt_half_W`.

## Formalization Notes

- In Theorem 2.3, two hypotheses required by the conclusions are
  omitted from the statement:
  1. **Branching multiplicity $N \ge 2$**: Section 2 defines surface patch trees with $N \ge 1$
     child branches at each tip interface (`\eqref{eq:patch_union}`), and Theorem 2.3(iii) states
     that $d_{\mathrm{slice}} : [0, W] \to \mathbb{R}_{>0}$ takes values in $\mathbb{R}_{>0}$.
     When $N = 1$, $r(c) = \rho_0(c) A^L \in (0, 1)$ still holds, but
     $d_{\mathrm{slice}}(c) = \log 1 / \log(1 / r(c)) = 0 \notin \mathbb{R}_{>0}$. See
     `counterexample_foliation_N_one`.
  2. **Open Set Condition / branch separation**: Theorem 2.3(ii) states that each slice attractor
     carries Hausdorff dimension $d_{\mathrm{slice}}(c) = \log N / \log(1 / r(c))$ without
     assuming a separation condition on the $N$ branch maps. Without branch separation (for
     instance under transparent interface transport $T^{(k)} = \mathrm{id}$ from Definition 3.1,
     where all $N \ge 2$ branches coincide), $d_{\mathrm{slice}}(c)$ is only an upper bound
     (`dimH_sliceAttractor_le`) and strict inequality $\dim_{\mathrm{H}}(\Lambda(c)) <
     d_{\mathrm{slice}}(c)$ occurs (e.g., $\dim_{\mathrm{H}}(\{0\}) = 0 < 1 = d_{\mathrm{slice}}(c)$
     for $N = 2$ and $S_0(x) = S_1(x) = \frac{1}{2} x$). See
     `counterexample_foliation_transparent_no_osc`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_06400

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

/-! ### Section 1: Slice Contraction Factor, Slice Dimension Field, and Regularity -/

section SliceDimensionField

/-- Slice contraction factor $r(c) = \rho_0(c)\,A^L$ along the longitudinal slice $s_1 = c$
determined by the base interface progression rate $\rho_0(c)$, longitudinal contraction factor
$A$, and patch depth $L$. -/
def sliceContraction (ρ₀ : ℝ → ℝ) (A L c : ℝ) : ℝ :=
  ρ₀ c * A ^ L

/-- Definitional unfolding of `sliceContraction`. -/
lemma sliceContraction_def (ρ₀ : ℝ → ℝ) (A L c : ℝ) :
    sliceContraction ρ₀ A L c = ρ₀ c * A ^ L :=
  rfl

/-- Pointwise evaluation of `sliceContraction`. -/
@[simp, grind =]
lemma sliceContraction_apply (ρ₀ : ℝ → ℝ) (A L c : ℝ) :
    sliceContraction ρ₀ A L c = ρ₀ c * A ^ L :=
  rfl

/-- Slice Hausdorff dimension field $d_{\mathrm{slice}}(c) = \log N / \log(1 / r(c))$ for an
$N$-branching slice with contraction factor $r(c) = \mathrm{sliceContraction}\,\rho_0\,A\,L\,c$. -/
def sliceDim (N : ℕ) (ρ₀ : ℝ → ℝ) (A L c : ℝ) : ℝ :=
  Real.log N / Real.log (1 / sliceContraction ρ₀ A L c)

/-- Definitional unfolding of `sliceDim`. -/
lemma sliceDim_def (N : ℕ) (ρ₀ : ℝ → ℝ) (A L c : ℝ) :
    sliceDim N ρ₀ A L c = Real.log N / Real.log (1 / sliceContraction ρ₀ A L c) :=
  rfl

/-- Pointwise evaluation of `sliceDim`. -/
@[simp, grind =]
lemma sliceDim_apply (N : ℕ) (ρ₀ : ℝ → ℝ) (A L c : ℝ) :
    sliceDim N ρ₀ A L c = Real.log N / Real.log (1 / sliceContraction ρ₀ A L c) :=
  rfl

/-- Positivity of `sliceContraction ρ₀ A L c` when `ρ₀ c > 0` and `A > 0`. -/
theorem sliceContraction_pos {ρ₀ : ℝ → ℝ} {A L c : ℝ} (hρ : 0 < ρ₀ c) (hA : 0 < A) :
    0 < sliceContraction ρ₀ A L c :=
  mul_pos hρ (Real.rpow_pos_of_pos hA L)

/-- Sub-unit bound `sliceContraction ρ₀ A L c < 1` when `ρ₀ c ≤ 1`, `A ∈ (0, 1)`, and `L > 0`. -/
theorem sliceContraction_lt_one {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    (hρ₁ : ρ₀ c ≤ 1) (hA : A ∈ Set.Ioo 0 1) (hL : 0 < L) :
    sliceContraction ρ₀ A L c < 1 := by
  rw [sliceContraction_apply]
  calc ρ₀ c * A ^ L ≤ 1 * A ^ L := mul_le_mul_of_nonneg_right hρ₁ (Real.rpow_nonneg hA.1.le L)
    _ = A ^ L := one_mul _
    _ < 1 := Real.rpow_lt_one hA.1.le hA.2 hL

/-- Reciprocal bound `1 < 1 / sliceContraction ρ₀ A L c` when
`0 < sliceContraction ρ₀ A L c < 1`. -/
theorem one_lt_inv_sliceContraction {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1) :
    1 < 1 / sliceContraction ρ₀ A L c :=
  one_lt_one_div hr₀ hr₁

/-- Positivity of `Real.log (1 / sliceContraction ρ₀ A L c)` when
`0 < sliceContraction ρ₀ A L c < 1`. -/
theorem log_inv_sliceContraction_pos {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1) :
    0 < Real.log (1 / sliceContraction ρ₀ A L c) :=
  Real.log_pos (one_lt_inv_sliceContraction hr₀ hr₁)

/-- For a single-branch slice (`N = 1`), `sliceDim 1 ρ₀ A L c = 0`. -/
theorem sliceDim_eq_zero_of_one (ρ₀ : ℝ → ℝ) (A L c : ℝ) :
    sliceDim 1 ρ₀ A L c = 0 := by
  simp [sliceDim_apply]

/-- Nonnegativity `0 ≤ sliceDim N ρ₀ A L c` for `0 < sliceContraction ρ₀ A L c < 1`. -/
theorem sliceDim_nonneg {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1) :
    0 ≤ sliceDim N ρ₀ A L c := by
  rw [sliceDim_apply]
  exact div_nonneg (Real.log_natCast_nonneg N) (log_inv_sliceContraction_pos hr₀ hr₁).le

/-- Strict positivity `0 < sliceDim N ρ₀ A L c` for `2 ≤ N` and
`0 < sliceContraction ρ₀ A L c < 1`. -/
theorem sliceDim_pos {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    (hN : 2 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1) :
    0 < sliceDim N ρ₀ A L c := by
  rw [sliceDim_apply]
  have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  exact div_pos (Real.log_pos h1N) (log_inv_sliceContraction_pos hr₀ hr₁)

/-- Unit upper bound `sliceDim N ρ₀ A L c ≤ 1` when `2 ≤ N` and
`0 < sliceContraction ρ₀ A L c ≤ 1 / N`. -/
theorem sliceDim_le_one {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    (hN : 2 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c)
    (hr_le : sliceContraction ρ₀ A L c ≤ 1 / (N : ℝ)) :
    sliceDim N ρ₀ A L c ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hr₁ : sliceContraction ρ₀ A L c < 1 :=
    hr_le.trans_lt (div_lt_one hN_pos |>.mpr h1N)
  have hN_le_inv : (N : ℝ) ≤ 1 / sliceContraction ρ₀ A L c := by
    rw [le_div_iff₀ hr₀]
    have := mul_le_mul_of_nonneg_left hr_le hN_pos.le
    rwa [mul_one_div_cancel hN_pos.ne'] at this
  rw [sliceDim_apply, div_le_one (log_inv_sliceContraction_pos hr₀ hr₁)]
  exact Real.log_le_log hN_pos hN_le_inv

/-- Fundamental Moran scaling identity `r(c) ^ d_slice(c) = N⁻¹` for `1 ≤ N` and
`0 < r(c) < 1`. -/
theorem rpow_sliceDim_eq_inv {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    (hN : 1 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1) :
    (sliceContraction ρ₀ A L c) ^ (sliceDim N ρ₀ A L c) = (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogr_ne : Real.log (sliceContraction ρ₀ A L c) ≠ 0 :=
    (Real.log_neg hr₀ hr₁).ne
  have hlog_inv : Real.log (1 / sliceContraction ρ₀ A L c) =
      -Real.log (sliceContraction ρ₀ A L c) := by
    rw [one_div, Real.log_inv]
  rw [sliceDim_apply, Real.rpow_def_of_pos hr₀, hlog_inv]
  have hexp : Real.log (sliceContraction ρ₀ A L c) *
      (Real.log N / -Real.log (sliceContraction ρ₀ A L c)) = -Real.log N := by
    field_simp [hlogr_ne]
  rw [hexp, Real.exp_neg, Real.exp_log hN_pos]

/-- Moran sum identity `∑' _ : Fin N, r(c) ^ d_slice(c) = 1` for `1 ≤ N` and `0 < r(c) < 1`. -/
theorem sum_rpow_sliceDim_eq_one {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    (hN : 1 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1) :
    ∑' _ : Fin N, (sliceContraction ρ₀ A L c) ^ (sliceDim N ρ₀ A L c) = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    rpow_sliceDim_eq_inv hN hr₀ hr₁, mul_inv_cancel₀ hN_ne]

/-- $C^n$-regularity of `sliceContraction ρ₀ A L` inherited from `ρ₀`. -/
theorem contDiffOn_sliceContraction {n : WithTop ℕ∞} {ρ₀ : ℝ → ℝ} {A L : ℝ} {s : Set ℝ}
    (hρ₀ : ContDiffOn ℝ n ρ₀ s) :
    ContDiffOn ℝ n (sliceContraction ρ₀ A L) s :=
  hρ₀.mul contDiffOn_const

/-- Real-analyticity of `sliceContraction ρ₀ A L` inherited from `ρ₀`. -/
theorem analyticOnNhd_sliceContraction {ρ₀ : ℝ → ℝ} {A L : ℝ} {s : Set ℝ}
    (hρ₀ : AnalyticOnNhd ℝ ρ₀ s) :
    AnalyticOnNhd ℝ (sliceContraction ρ₀ A L) s :=
  hρ₀.mul analyticOnNhd_const

/-- Smoothness (`ContDiffOn ℝ n`) of the slice-dimension field `sliceDim N ρ₀ A L` on `[0, W]`
whenever `ρ₀` is `ContDiffOn ℝ n` on `[0, W]` and `sliceContraction ρ₀ A L c ∈ (0, 1)` for all
`c ∈ [0, W]`. -/
theorem contDiffOn_sliceDim {n : WithTop ℕ∞} {N : ℕ} {ρ₀ : ℝ → ℝ} {A L W : ℝ}
    (hρ₀ : ContDiffOn ℝ n ρ₀ (Set.Icc 0 W))
    (hr : ∀ c ∈ Set.Icc 0 W, sliceContraction ρ₀ A L c ∈ Set.Ioo 0 1) :
    ContDiffOn ℝ n (sliceDim N ρ₀ A L) (Set.Icc 0 W) := by
  have hrc : ContDiffOn ℝ n (sliceContraction ρ₀ A L) (Set.Icc 0 W) :=
    contDiffOn_sliceContraction hρ₀
  have hinv : ContDiffOn ℝ n (fun c ↦ 1 / sliceContraction ρ₀ A L c) (Set.Icc 0 W) :=
    contDiffOn_const.div hrc fun c hc ↦ (hr c hc).1.ne'
  have hlog : ContDiffOn ℝ n (fun c ↦ Real.log (1 / sliceContraction ρ₀ A L c)) (Set.Icc 0 W) :=
    hinv.log fun c hc ↦
      (zero_lt_one.trans (one_lt_inv_sliceContraction (hr c hc).1 (hr c hc).2)).ne'
  exact contDiffOn_const.div hlog fun c hc ↦
    (log_inv_sliceContraction_pos (hr c hc).1 (hr c hc).2).ne'

/-- Real-analyticity (`AnalyticOnNhd ℝ`) of the slice-dimension field `sliceDim N ρ₀ A L` on
any set `s` where `ρ₀` is real-analytic and `sliceContraction ρ₀ A L c ∈ (0, 1)`. -/
theorem analyticOnNhd_sliceDim {N : ℕ} {ρ₀ : ℝ → ℝ} {A L : ℝ} {s : Set ℝ}
    (hρ₀ : AnalyticOnNhd ℝ ρ₀ s)
    (hr : ∀ c ∈ s, sliceContraction ρ₀ A L c ∈ Set.Ioo 0 1) :
    AnalyticOnNhd ℝ (sliceDim N ρ₀ A L) s := by
  have hrc : AnalyticOnNhd ℝ (sliceContraction ρ₀ A L) s :=
    analyticOnNhd_sliceContraction hρ₀
  have hinv : AnalyticOnNhd ℝ (fun c ↦ 1 / sliceContraction ρ₀ A L c) s :=
    analyticOnNhd_const.div hrc fun c hc ↦ (hr c hc).1.ne'
  have hlog : AnalyticOnNhd ℝ (fun c ↦ Real.log (1 / sliceContraction ρ₀ A L c)) s :=
    hinv.log fun c hc ↦ zero_lt_one.trans (one_lt_inv_sliceContraction (hr c hc).1 (hr c hc).2)
  exact analyticOnNhd_const.div hlog fun c hc ↦
    (log_inv_sliceContraction_pos (hr c hc).1 (hr c hc).2).ne'

end SliceDimensionField

/-! ### Section 2: Foliated Slice Curve Trees, Hyperbolic Slice IFS, and Moran Dimension -/

section SliceCurveTrees

/-- The `w`-branch curve segment along the slice `s₁ = c`, obtained by applying the finite-word
composition `Dynamics.wordMap (branchMap c) w` to the root curve `rootCurve c : ℝ → E`. -/
def sliceBranchCurve {N : ℕ} {E : Type*} (branchMap : ℝ → Fin N → E → E)
    (rootCurve : ℝ → ℝ → E) (c : ℝ) (w : Dynamics.Word (Fin N)) (s₂ : ℝ) : E :=
  Dynamics.wordMap (branchMap c) w (rootCurve c s₂)

/-- Definitional unfolding of `sliceBranchCurve`. -/
lemma sliceBranchCurve_def {N : ℕ} {E : Type*} (branchMap : ℝ → Fin N → E → E)
    (rootCurve : ℝ → ℝ → E) (c : ℝ) (w : Dynamics.Word (Fin N)) (s₂ : ℝ) :
    sliceBranchCurve branchMap rootCurve c w s₂ =
      Dynamics.wordMap (branchMap c) w (rootCurve c s₂) :=
  rfl

/-- Pointwise evaluation of `sliceBranchCurve`. -/
@[simp, grind =]
lemma sliceBranchCurve_apply {N : ℕ} {E : Type*} (branchMap : ℝ → Fin N → E → E)
    (rootCurve : ℝ → ℝ → E) (c : ℝ) (w : Dynamics.Word (Fin N)) (s₂ : ℝ) :
    sliceBranchCurve branchMap rootCurve c w s₂ =
      Dynamics.wordMap (branchMap c) w (rootCurve c s₂) :=
  rfl

/-- The geometric curve tree along the slice `s₁ = c`, defined as the union of all finite-word
branch curve segments `sliceBranchCurve branchMap rootCurve c w '' Set.Icc 0 L`. -/
def sliceCurveTree {N : ℕ} {E : Type*} (branchMap : ℝ → Fin N → E → E)
    (rootCurve : ℝ → ℝ → E) (c L : ℝ) : Set E :=
  ⋃ w : Dynamics.Word (Fin N), sliceBranchCurve branchMap rootCurve c w '' Set.Icc 0 L

/-- Definitional unfolding of `sliceCurveTree`. -/
lemma sliceCurveTree_def {N : ℕ} {E : Type*} (branchMap : ℝ → Fin N → E → E)
    (rootCurve : ℝ → ℝ → E) (c L : ℝ) :
    sliceCurveTree branchMap rootCurve c L =
      ⋃ w : Dynamics.Word (Fin N), sliceBranchCurve branchMap rootCurve c w '' Set.Icc 0 L :=
  rfl

/-- Set expansion of `sliceCurveTree`. -/
@[simp, grind =]
lemma sliceCurveTree_apply {N : ℕ} {E : Type*} (branchMap : ℝ → Fin N → E → E)
    (rootCurve : ℝ → ℝ → E) (c L : ℝ) :
    sliceCurveTree branchMap rootCurve c L =
      ⋃ w : Dynamics.Word (Fin N), sliceBranchCurve branchMap rootCurve c w '' Set.Icc 0 L :=
  rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of the finite-word composition `Dynamics.wordMap (branchMap c) w`
when each slice branch map `branchMap c k` is `ContDiff ℝ ⊤`. -/
theorem contDiff_wordMap_branch {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {branchMap : ℝ → Fin N → E → E} {c : ℝ}
    (hbranch : ∀ k : Fin N, ContDiff ℝ ⊤ (branchMap c k)) (w : Dynamics.Word (Fin N)) :
    ContDiff ℝ ⊤ (Dynamics.wordMap (branchMap c) w) := by
  induction w with
  | nil =>
    rw [Dynamics.wordMap_nil]
    exact contDiff_id
  | cons k u ih =>
    rw [Dynamics.wordMap_cons]
    exact (hbranch k).comp ih

/-- Smoothness (`ContDiffOn ℝ ⊤`) of every branch curve `sliceBranchCurve branchMap rootCurve c w`
along `s₂ ∈ [0, L]` when the branch maps and root curve are smooth. -/
theorem contDiffOn_sliceBranchCurve {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {branchMap : ℝ → Fin N → E → E} {rootCurve : ℝ → ℝ → E} {c L : ℝ}
    (hbranch : ∀ k : Fin N, ContDiff ℝ ⊤ (branchMap c k))
    (hroot : ContDiffOn ℝ ⊤ (rootCurve c) (Set.Icc 0 L))
    (w : Dynamics.Word (Fin N)) :
    ContDiffOn ℝ ⊤ (sliceBranchCurve branchMap rootCurve c w) (Set.Icc 0 L) :=
  (contDiff_wordMap_branch hbranch w).comp_contDiffOn hroot

/-- The nonempty compact root curve segment `rootCurve c '' Set.Icc 0 L` for `0 ≤ L` and
`ContinuousOn (rootCurve c) (Set.Icc 0 L)`. -/
def rootSegmentCompact {E : Type*} [TopologicalSpace E] (rootCurve : ℝ → ℝ → E) (c L : ℝ)
    (hL : 0 ≤ L) (hcont : ContinuousOn (rootCurve c) (Set.Icc 0 L)) :
    TopologicalSpace.NonemptyCompacts E where
  carrier := rootCurve c '' Set.Icc 0 L
  isCompact' := isCompact_Icc.image_of_continuousOn hcont
  nonempty' := (Set.nonempty_Icc.mpr hL).image (rootCurve c)

/-- Coercion of `rootSegmentCompact` to `Set E`. -/
@[simp, norm_cast]
lemma coe_rootSegmentCompact {E : Type*} [TopologicalSpace E] (rootCurve : ℝ → ℝ → E) (c L : ℝ)
    (hL : 0 ≤ L) (hcont : ContinuousOn (rootCurve c) (Set.Icc 0 L)) :
    (rootSegmentCompact rootCurve c L hL hcont : Set E) = rootCurve c '' Set.Icc 0 L :=
  rfl

end SliceCurveTrees

section SliceHyperbolicAttractor

variable {E : Type*} [NormedAddCommGroup E]

/-- When `0 < sliceContraction ρ₀ A L c < 1` and each slice branch map `branchMap c k` is
`sliceContraction ρ₀ A L c`-Lipschitz, the slice IFS satisfies `Dynamics.IsHyperbolicIFSWith`. -/
theorem isHyperbolicIFSWith_slice {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    {branchMap : ℝ → Fin N → E → E}
    (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y) :
    Dynamics.IsHyperbolicIFSWith ⟨sliceContraction ρ₀ A L c, hr₀.le⟩ (branchMap c) :=
  Dynamics.isHyperbolicIFSWith_of_dist_le hr₀.le hr₁ hlip

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unique nonempty compact Hutchinson attractor $\Lambda(c) \in \mathcal{K}(E)$ of the
contractive slice IFS `branchMap c` for `1 ≤ N`. -/
def sliceAttractor {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ} {branchMap : ℝ → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y) :
    TopologicalSpace.NonemptyCompacts E :=
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  (isHyperbolicIFSWith_slice hr₀ hr₁ hlip).attractor

/-- Definitional unfolding of `sliceAttractor`. -/
lemma sliceAttractor_def {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ} {branchMap : ℝ → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y) :
    sliceAttractor hN hr₀ hr₁ hlip =
      let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      (isHyperbolicIFSWith_slice hr₀ hr₁ hlip).attractor :=
  rfl

/-- Existence and uniqueness of the nonempty compact self-similar slice attractor
$\Lambda(c) \in \mathcal{K}(E)$ satisfying $\bigcup_{k} \mathrm{branchMap}(c, k)(\Lambda(c)) =
\Lambda(c)$. -/
theorem existsUnique_sliceAttractor {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    {branchMap : ℝ → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y) :
    ∃! Λ : TopologicalSpace.NonemptyCompacts E,
      (⋃ k : Fin N, branchMap c k '' (Λ : Set E)) = (Λ : Set E) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hhyp := isHyperbolicIFSWith_slice hr₀ hr₁ hlip
  refine ⟨sliceAttractor hN hr₀ hr₁ hlip, ?_, fun B hB ↦ ?_⟩
  · rw [sliceAttractor_def, hhyp.attractor_eq]
    exact Dynamics.iUnion_image_attractor hhyp.isHyperbolicIFS
  · rw [sliceAttractor_def, hhyp.attractor_eq]
    exact Dynamics.eq_attractor_of_iUnion_image_eq hhyp.isHyperbolicIFS hB

/-- Self-similarity identity $\bigcup_{k} \mathrm{branchMap}(c, k)(\Lambda(c)) = \Lambda(c)$ for
`sliceAttractor`. -/
theorem iUnion_image_sliceAttractor {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    {branchMap : ℝ → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y) :
    (⋃ k : Fin N, branchMap c k '' (sliceAttractor hN hr₀ hr₁ hlip : Set E)) =
      (sliceAttractor hN hr₀ hr₁ hlip : Set E) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hhyp := isHyperbolicIFSWith_slice hr₀ hr₁ hlip
  rw [sliceAttractor_def, hhyp.attractor_eq]
  exact Dynamics.iUnion_image_attractor hhyp.isHyperbolicIFS

/-- Convergence of Hutchinson iterates from any nonempty compact initial set `K₀` to
`sliceAttractor`. -/
theorem tendsto_iterate_hutchinsonOp_slice {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    {branchMap : ℝ → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y)
    (K₀ : TopologicalSpace.NonemptyCompacts E) :
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    Tendsto
      (fun m ↦ (Dynamics.hutchinsonOp (branchMap c)
        (isHyperbolicIFSWith_slice hr₀ hr₁ hlip).continuous)^[m] K₀)
      atTop (𝓝 (sliceAttractor hN hr₀ hr₁ hlip)) := by
  intro _
  have hhyp := isHyperbolicIFSWith_slice hr₀ hr₁ hlip
  rw [sliceAttractor_def, hhyp.attractor_eq]
  exact Dynamics.tendsto_iterate_hutchinsonOp hhyp.isHyperbolicIFS K₀

/-- Geometric convergence rate bound $d_{\mathrm{H}}(\mathcal{H}_c^{[m]}(K_0), \Lambda(c)) \le
r(c)^m d_{\mathrm{H}}(K_0, \Lambda(c))$ for Hutchinson iterates along slice `c`. -/
theorem dist_iterate_hutchinsonOp_sliceAttractor_le {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    {branchMap : ℝ → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y)
    (K₀ : TopologicalSpace.NonemptyCompacts E) (m : ℕ) :
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    dist
      ((Dynamics.hutchinsonOp (branchMap c)
        (isHyperbolicIFSWith_slice hr₀ hr₁ hlip).continuous)^[m] K₀)
      (sliceAttractor hN hr₀ hr₁ hlip) ≤
      (sliceContraction ρ₀ A L c) ^ m * dist K₀ (sliceAttractor hN hr₀ hr₁ hlip) := by
  intro _
  rw [sliceAttractor_def]
  exact Dynamics.dist_iterate_hutchinsonOp_attractor_le
    (isHyperbolicIFSWith_slice hr₀ hr₁ hlip) K₀ m

/-- Convergence of Hutchinson iterates starting from the compact root curve segment
`rootSegmentCompact rootCurve c L hL hcont` to `sliceAttractor`. -/
theorem tendsto_iterate_hutchinsonOp_rootSegment {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ}
    {branchMap : ℝ → Fin N → E → E} {rootCurve : ℝ → ℝ → E}
    (hN : 1 ≤ N) (hL : 0 ≤ L) (hcont : ContinuousOn (rootCurve c) (Set.Icc 0 L))
    (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y) :
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    Tendsto
      (fun m ↦ (Dynamics.hutchinsonOp (branchMap c)
        (isHyperbolicIFSWith_slice hr₀ hr₁ hlip).continuous)^[m]
        (rootSegmentCompact rootCurve c L hL hcont))
      atTop (𝓝 (sliceAttractor hN hr₀ hr₁ hlip)) :=
  tendsto_iterate_hutchinsonOp_slice hN hr₀ hr₁ hlip (rootSegmentCompact rootCurve c L hL hcont)

end SliceHyperbolicAttractor

section UnconditionalMoranUpperBound

variable {E : Type*} [NormedAddCommGroup E]

private lemma dist_wordMap_le_pow {ι : Type*} {S : ι → E → E} {r : ℝ} (hr₀ : 0 ≤ r)
    (hlip : ∀ k : ι, ∀ x y : E, dist (S k x) (S k y) ≤ r * dist x y)
    (w : Dynamics.Word ι) (x y : E) :
    dist (Dynamics.wordMap S w x) (Dynamics.wordMap S w y) ≤ r ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons k u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply, Function.comp_apply, List.length_cons,
      pow_succ']
    calc dist (S k (Dynamics.wordMap S u x)) (S k (Dynamics.wordMap S u y))
        ≤ r * dist (Dynamics.wordMap S u x) (Dynamics.wordMap S u y) := hlip k _ _
      _ ≤ r * (r ^ u.length * dist x y) := mul_le_mul_of_nonneg_left ih hr₀
      _ = r * r ^ u.length * dist x y := by ring

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma subset_iUnion_wordMap_attractor {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → E → E} {r : ℝ≥0} (hhyp : Dynamics.IsHyperbolicIFSWith r S) (n : ℕ) :
    (hhyp.attractor : Set E) ⊆
      ⋃ w : ↥(Dynamics.wordsOfLengthFinset ι n),
        Dynamics.wordMap S w.1 '' (hhyp.attractor : Set E) := by
  induction n with
  | zero =>
    intro x hx
    refine mem_iUnion.mpr ⟨⟨[], Dynamics.mem_wordsOfLengthFinset_iff.mpr rfl⟩, x, hx, ?_⟩
    simp
  | succ n ih =>
    intro x hx
    have hfix := Dynamics.iUnion_image_attractor hhyp.isHyperbolicIFS
    rw [← hhyp.attractor_eq] at hfix
    rw [← hfix, mem_iUnion] at hx
    rcases hx with ⟨k, y, hy, rfl⟩
    rcases mem_iUnion.mp (ih hy) with ⟨u, z, hz, rfl⟩
    have hu_len : u.1.length = n := Dynamics.mem_wordsOfLengthFinset_iff.mp u.2
    refine mem_iUnion.mpr
      ⟨⟨k :: u.1, Dynamics.mem_wordsOfLengthFinset_iff.mpr (by simp [hu_len])⟩, z, hz, ?_⟩
    simp

/-- **Unconditional Moran Upper Bound** (no Open Set Condition required): for any `1 ≤ N`,
`0 < r < 1`, and `r`-Lipschitz IFS `S : Fin N → E → E`, its Hutchinson attractor `Λ` satisfies
`dimH (Λ : Set E) ≤ ENNReal.ofReal (Real.log N / Real.log (1 / r))`. -/
theorem dimH_hyperbolicAttractor_le [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {S : Fin N → E → E} (hlip : ∀ k : Fin N, ∀ x y : E, dist (S k x) (S k y) ≤ r * dist x y) :
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    let hhyp := Dynamics.isHyperbolicIFSWith_of_dist_le hr₀.le hr₁ hlip
    dimH (hhyp.attractor : Set E) ≤ ENNReal.ofReal (Real.log N / Real.log (1 / r)) := by
  intro _ hhyp
  let Λ : TopologicalSpace.NonemptyCompacts E := hhyp.attractor
  let s₀ : ℝ := Real.log N / Real.log (1 / r)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hlog_inv : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr₀ hr₁)
  have hs₀ : 0 ≤ s₀ := div_nonneg (Real.log_natCast_nonneg N) hlog_inv.le
  have hr_pow : r ^ s₀ = (N : ℝ)⁻¹ := by
    have hlogr_ne : Real.log r ≠ 0 := (Real.log_neg hr₀ hr₁).ne
    have hinv_eq : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
    rw [show s₀ = Real.log N / Real.log (1 / r) from rfl, Real.rpow_def_of_pos hr₀, hinv_eq]
    have hexp : Real.log r * (Real.log N / -Real.log r) = -Real.log N := by
      field_simp [hlogr_ne]
    rw [hexp, Real.exp_neg, Real.exp_log hN_pos]
  let D : ℝ := Metric.diam (Λ : Set E)
  have hD : 0 ≤ D := Metric.diam_nonneg
  let d : ℝ≥0 := Real.toNNReal s₀
  have hd_coe : (d : ℝ) = s₀ := Real.coe_toNNReal s₀ hs₀
  let cov : ∀ n : ℕ, ↥(Dynamics.wordsOfLengthFinset (Fin N) n) → Set E :=
    fun _ w ↦ Dynamics.wordMap S w.1 '' (Λ : Set E)
  have heiam_le : ∀ (n : ℕ) (w : ↥(Dynamics.wordsOfLengthFinset (Fin N) n)),
      ediam (cov n w) ≤ ENNReal.ofReal (r ^ n * D) := fun n w ↦ by
    have hw_len : w.1.length = n := Dynamics.mem_wordsOfLengthFinset_iff.mp w.2
    refine Metric.ediam_le_of_forall_dist_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine (dist_wordMap_le_pow hr₀.le hlip w.1 x y).trans ?_
    rw [hw_len]
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem Λ.isCompact.isBounded hx hy) (pow_nonneg hr₀.le n)
  have htend0 : Tendsto (fun n : ℕ ↦ r ^ n * D) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).mul_const D
  have hrad0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (r ^ n * D)) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend0
  have hμH_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) (Λ : Set E)
    (fun n ↦ ENNReal.ofReal (r ^ n * D)) hrad0 cov
    (Eventually.of_forall heiam_le)
    (Eventually.of_forall fun n ↦ subset_iUnion_wordMap_attractor hhyp n)
  have hsum_le : ∀ n : ℕ,
      (∑' w : ↥(Dynamics.wordsOfLengthFinset (Fin N) n), ediam (cov n w) ^ (d : ℝ)) ≤
        ENNReal.ofReal (D ^ s₀) := fun n ↦ by
    rw [tsum_fintype, hd_coe]
    have hterm : ∀ w : ↥(Dynamics.wordsOfLengthFinset (Fin N) n),
        ediam (cov n w) ^ s₀ ≤ ENNReal.ofReal (((N : ℝ)⁻¹) ^ n * D ^ s₀) := fun w ↦ by
      calc ediam (cov n w) ^ s₀
          ≤ ENNReal.ofReal (r ^ n * D) ^ s₀ := ENNReal.rpow_le_rpow (heiam_le n w) hs₀
        _ = ENNReal.ofReal ((r ^ n * D) ^ s₀) :=
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hr₀.le n) hD) hs₀
        _ = ENNReal.ofReal ((r ^ n) ^ s₀ * D ^ s₀) := by
            rw [Real.mul_rpow (pow_nonneg hr₀.le n) hD]
        _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ n * D ^ s₀) := by
            congr 2
            rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr₀.le, mul_comm (n : ℝ) s₀,
              Real.rpow_mul hr₀.le, Real.rpow_natCast, hr_pow]
    calc (∑ w : ↥(Dynamics.wordsOfLengthFinset (Fin N) n), ediam (cov n w) ^ s₀)
        ≤ ∑ _w : ↥(Dynamics.wordsOfLengthFinset (Fin N) n),
            ENNReal.ofReal (((N : ℝ)⁻¹) ^ n * D ^ s₀) := Finset.sum_le_sum fun w _ ↦ hterm w
      _ = ((N ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((N : ℝ)⁻¹) ^ n * D ^ s₀) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            Dynamics.card_wordsOfLengthFinset, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((N : ℝ) ^ n * (((N : ℝ)⁻¹) ^ n * D ^ s₀)) := by
          rw [← ENNReal.ofReal_natCast, Nat.cast_pow,
            ← ENNReal.ofReal_mul (pow_nonneg hN_pos.le n)]
      _ = ENNReal.ofReal (D ^ s₀) := by
          congr 1
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN_ne, one_pow, one_mul]
  have hμH_lt : μH[(d : ℝ)] (Λ : Set E) ≠ ⊤ := by
    have hlim_le : liminf
        (fun n ↦ ∑' w : ↥(Dynamics.wordsOfLengthFinset (Fin N) n), ediam (cov n w) ^ (d : ℝ))
        atTop ≤ ENNReal.ofReal (D ^ s₀) :=
      liminf_le_of_frequently_le' (Eventually.of_forall hsum_le).frequently
    exact ((hμH_le.trans hlim_le).trans_lt ENNReal.ofReal_lt_top).ne
  calc dimH (Λ : Set E) ≤ (d : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top hμH_lt
    _ = ENNReal.ofReal s₀ := by rw [← ENNReal.ofReal_coe_nnreal, hd_coe]

/-- Unconditional Moran upper bound specialized to `sliceAttractor`. -/
theorem dimH_sliceAttractor_le [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} {ρ₀ : ℝ → ℝ} {A L c : ℝ} {branchMap : ℝ → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < sliceContraction ρ₀ A L c) (hr₁ : sliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y) :
    dimH (sliceAttractor hN hr₀ hr₁ hlip : Set E) ≤
      ENNReal.ofReal (sliceDim N ρ₀ A L c) := by
  simpa [sliceAttractor_def, sliceDim_apply] using
    dimH_hyperbolicAttractor_le hN hr₀ hr₁ hlip

/-- Identification of the conformal IFS limit set `hcifs.limitSet` with the unique nonempty
compact Hutchinson attractor `(hhyp.attractor : Set E)` over any finite nonempty index type. -/
theorem limitSet_eq_hyperbolicAttractor [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Finite ι] [Nonempty ι] {S : ι → E → E} {X V : Set E} {r : ℝ≥0}
    (hcifs : Dynamics.IsConformalIFS S X V) (hhyp : Dynamics.IsHyperbolicIFSWith r S) :
    hcifs.limitSet = (hhyp.attractor : Set E) := by
  classical
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  let K : TopologicalSpace.NonemptyCompacts E :=
    ⟨⟨hcifs.limitSet, isCompact_range hcifs.continuous_codingMap⟩, hcifs.limitSet_nonempty⟩
  have hK_eq : K = hhyp.isHyperbolicIFS.attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq hhyp.isHyperbolicIFS (B := K)
      hcifs.limitSet_eq_iUnion.symm
  rw [hhyp.attractor_eq]
  exact congr_arg SetLike.coe hK_eq

end UnconditionalMoranUpperBound

section MainFoliationTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Foliation by Fractal Curve Trees**: given `2 ≤ N`, `0 < W`, `0 < L`, `A ∈ (0, 1)`, smooth
base interface progression rate `ρ₀` with `r(c) = ρ₀(c) A^L ∈ (0, 1)` on `[0, W]`, and slice
branch maps `branchMap` forming a similarity conformal IFS on `(X c, V c)` with constant
derivative norm `r(c)` at every slice `c ∈ [0, W]`:
1. The parameter interval `[0, W]` is nonempty, `A ^ L ∈ (0, 1)`, and `ρ₀(c) > 0` on `[0, W]`.
2. Every slice `c ∈ [0, W]` has a compact nonempty self-similar attractor `Λ(c) = hcifs.limitSet`
   satisfying `⋃ k, branchMap c k '' Λ(c) = Λ(c)`.
3. Every slice carries exact Hausdorff dimension
   `dimH Λ(c) = ENNReal.ofReal (sliceDim N ρ₀ A L c)`.
4. The slice-dimension field `sliceDim N ρ₀ A L` is smooth (`ContDiffOn ℝ ⊤`) and strictly
   positive on `[0, W]`. -/
theorem thm_foliation_by_fractal_curve_trees
    {N : ℕ} (hN : 2 ≤ N) {W L A : ℝ} (hW : 0 < W) (hL : 0 < L) (hA : A ∈ Set.Ioo 0 1)
    {ρ₀ : ℝ → ℝ} (hρ₀ : ContDiffOn ℝ ⊤ ρ₀ (Set.Icc 0 W))
    (hr : ∀ c ∈ Set.Icc 0 W, sliceContraction ρ₀ A L c ∈ Set.Ioo 0 1)
    {branchMap : ℝ → Fin N → E → E} {X V : ℝ → Set E}
    (hcifs : ∀ c ∈ Set.Icc 0 W, Dynamics.IsConformalIFS (branchMap c) (X c) (V c))
    (hsim : ∀ c ∈ Set.Icc 0 W, ∀ (k : Fin N), ∀ x ∈ V c,
      ‖fderiv ℝ (branchMap c k) x‖ = sliceContraction ρ₀ A L c) :
    (Set.Icc 0 W).Nonempty ∧
    A ^ L ∈ Set.Ioo 0 1 ∧
    (∀ c ∈ Set.Icc 0 W, 0 < ρ₀ c) ∧
    (∀ (c : ℝ) (hc : c ∈ Set.Icc 0 W),
      IsCompact (hcifs c hc).limitSet ∧
      (hcifs c hc).limitSet.Nonempty ∧
      (⋃ k : Fin N, branchMap c k '' (hcifs c hc).limitSet) = (hcifs c hc).limitSet ∧
      dimH (hcifs c hc).limitSet = ENNReal.ofReal (sliceDim N ρ₀ A L c) ∧
      0 < sliceDim N ρ₀ A L c) ∧
    ContDiffOn ℝ ⊤ (sliceDim N ρ₀ A L) (Set.Icc 0 W) := by
  classical
  let _ : TopologicalSpace (Fin N) := ⊥
  have _ : DiscreteTopology (Fin N) := ⟨rfl⟩
  have h1N : 1 ≤ N := by omega
  have hAL_pos : 0 < A ^ L := Real.rpow_pos_of_pos hA.1 L
  refine ⟨Set.nonempty_Icc.mpr hW.le, ⟨hAL_pos, Real.rpow_lt_one hA.1.le hA.2 hL⟩,
    fun c hc ↦ pos_of_mul_pos_left (hr c hc).1 hAL_pos.le,
    fun c hc ↦ ?_, contDiffOn_sliceDim hρ₀ hr⟩
  have hrc := hr c hc
  have h := hcifs c hc
  refine ⟨isCompact_range h.continuous_codingMap, h.limitSet_nonempty,
    h.limitSet_eq_iUnion.symm, ?_, sliceDim_pos hN hrc.1 hrc.2⟩
  exact h.dimH_limitSet_eq_of_similarity_tsum_eq_one
    (c := fun _ : Fin N ↦ sliceContraction ρ₀ A L c)
    (hsim c hc)
    (sliceDim_nonneg hrc.1 hrc.2)
    (sum_rpow_sliceDim_eq_one h1N hrc.1 hrc.2)

/-- Combined foliation theorem with smooth curve branches and global Hutchinson attractors:
when the slice branch maps are additionally smooth and globally `r(c)`-Lipschitz and the root
curve `rootCurve c` is smooth on `[0, L]`, every branch curve is smooth on `[0, L]`, the
Hutchinson iterates from `rootSegmentCompact` converge to `sliceAttractor`, and `sliceAttractor`
agrees with the conformal limit set with exact dimension `ENNReal.ofReal (sliceDim N ρ₀ A L c)`. -/
theorem thm_foliation_by_fractal_curve_trees_attractor
    {N : ℕ} (hN : 2 ≤ N) {W L A : ℝ} (hW : 0 < W) (hL : 0 < L) (hA : A ∈ Set.Ioo 0 1)
    {ρ₀ : ℝ → ℝ} (hρ₀ : ContDiffOn ℝ ⊤ ρ₀ (Set.Icc 0 W))
    (hr : ∀ c ∈ Set.Icc 0 W, sliceContraction ρ₀ A L c ∈ Set.Ioo 0 1)
    {branchMap : ℝ → Fin N → E → E} {rootCurve : ℝ → ℝ → E} {X V : ℝ → Set E}
    (hbranch_smooth : ∀ c ∈ Set.Icc 0 W, ∀ k : Fin N, ContDiff ℝ ⊤ (branchMap c k))
    (hroot_smooth : ∀ c ∈ Set.Icc 0 W, ContDiffOn ℝ ⊤ (rootCurve c) (Set.Icc 0 L))
    (hlip : ∀ c ∈ Set.Icc 0 W, ∀ (k : Fin N), ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ sliceContraction ρ₀ A L c * dist x y)
    (hcifs : ∀ c ∈ Set.Icc 0 W, Dynamics.IsConformalIFS (branchMap c) (X c) (V c))
    (hsim : ∀ c ∈ Set.Icc 0 W, ∀ (k : Fin N), ∀ x ∈ V c,
      ‖fderiv ℝ (branchMap c k) x‖ = sliceContraction ρ₀ A L c) :
    (∀ (c : ℝ) (hc : c ∈ Set.Icc 0 W),
      (∀ w : Dynamics.Word (Fin N),
        ContDiffOn ℝ ⊤ (sliceBranchCurve branchMap rootCurve c w) (Set.Icc 0 L)) ∧
      (hcifs c hc).limitSet =
        (sliceAttractor (by omega : 1 ≤ N) (hr c hc).1 (hr c hc).2 (hlip c hc) : Set E) ∧
      dimH (sliceAttractor (by omega : 1 ≤ N) (hr c hc).1 (hr c hc).2 (hlip c hc) : Set E) =
        ENNReal.ofReal (sliceDim N ρ₀ A L c) ∧
      0 < sliceDim N ρ₀ A L c) ∧
    ContDiffOn ℝ ⊤ (sliceDim N ρ₀ A L) (Set.Icc 0 W) := by
  have hmain := thm_foliation_by_fractal_curve_trees hN hW hL hA hρ₀ hr hcifs hsim
  refine ⟨fun c hc ↦ ?_, hmain.2.2.2.2⟩
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hrc := hr c hc
  have hlim_eq : (hcifs c hc).limitSet =
      (sliceAttractor (by omega : 1 ≤ N) hrc.1 hrc.2 (hlip c hc) : Set E) := by
    rw [sliceAttractor_def]
    exact limitSet_eq_hyperbolicAttractor (hcifs c hc)
      (isHyperbolicIFSWith_slice hrc.1 hrc.2 (hlip c hc))
  rcases hmain.2.2.2.1 c hc with ⟨_, _, _, hdim, hpos⟩
  exact ⟨contDiffOn_sliceBranchCurve (hbranch_smooth c hc) (hroot_smooth c hc),
    hlim_eq, hlim_eq ▸ hdim, hpos⟩

end MainFoliationTheorem

/-! ### Section 3: Concrete Non-Degenerate Sinusoidal Foliation Witness -/

section SinusoidalWitness

/-- Sinusoidal base interface progression rate profile
$\rho_0(c) = \rho_{\min} + (\rho_{\max} - \rho_{\min}) \sin^2(\pi c / W)$. -/
def sinusoidalRho₀ (W ρ_min ρ_max c : ℝ) : ℝ :=
  ρ_min + (ρ_max - ρ_min) * (Real.sin (Real.pi * c / W)) ^ 2

/-- Definitional unfolding of `sinusoidalRho₀`. -/
lemma sinusoidalRho₀_def (W ρ_min ρ_max c : ℝ) :
    sinusoidalRho₀ W ρ_min ρ_max c =
      ρ_min + (ρ_max - ρ_min) * (Real.sin (Real.pi * c / W)) ^ 2 :=
  rfl

/-- Pointwise evaluation of `sinusoidalRho₀`. -/
@[simp, grind =]
lemma sinusoidalRho₀_apply (W ρ_min ρ_max c : ℝ) :
    sinusoidalRho₀ W ρ_min ρ_max c =
      ρ_min + (ρ_max - ρ_min) * (Real.sin (Real.pi * c / W)) ^ 2 :=
  rfl

/-- Concrete $N$-branch affine slice IFS driven by the sinusoidal progression profile
`sinusoidalRho₀ W ρ_min ρ_max`:
$S_{c, k}(x) = r(c)\,x + k \frac{1 - r(c)}{N - 1}$ for $k \in \mathrm{Fin}\,N$. -/
def sinusoidalSliceIFS (N : ℕ) (W A L ρ_min ρ_max : ℝ) (c : ℝ) (k : Fin N) (x : ℝ) : ℝ :=
  let r := sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c
  r * x + (k : ℝ) * ((1 - r) / (N - 1 : ℝ))

/-- Definitional unfolding of `sinusoidalSliceIFS`. -/
lemma sinusoidalSliceIFS_def (N : ℕ) (W A L ρ_min ρ_max : ℝ) (c : ℝ) (k : Fin N) (x : ℝ) :
    sinusoidalSliceIFS N W A L ρ_min ρ_max c k x =
      let r := sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c
      r * x + (k : ℝ) * ((1 - r) / (N - 1 : ℝ)) :=
  rfl

/-- Pointwise evaluation of `sinusoidalSliceIFS`. -/
@[simp, grind =]
lemma sinusoidalSliceIFS_apply (N : ℕ) (W A L ρ_min ρ_max : ℝ) (c : ℝ) (k : Fin N) (x : ℝ) :
    sinusoidalSliceIFS N W A L ρ_min ρ_max c k x =
      sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c * x +
        (k : ℝ) * ((1 - sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c) / (N - 1 : ℝ)) :=
  rfl

/-- At `c = 0`, `sinusoidalRho₀ W ρ_min ρ_max 0 = ρ_min`. -/
theorem sinusoidalRho₀_zero (W ρ_min ρ_max : ℝ) :
    sinusoidalRho₀ W ρ_min ρ_max 0 = ρ_min := by
  simp [sinusoidalRho₀_apply]

/-- At `c = W / 2` (with `W ≠ 0`), `sinusoidalRho₀ W ρ_min ρ_max (W / 2) = ρ_max`. -/
theorem sinusoidalRho₀_half_W {W : ℝ} (hW : W ≠ 0) (ρ_min ρ_max : ℝ) :
    sinusoidalRho₀ W ρ_min ρ_max (W / 2) = ρ_max := by
  rw [sinusoidalRho₀_apply]
  have harg : Real.pi * (W / 2) / W = Real.pi / 2 := by field_simp [hW]
  rw [harg, Real.sin_pi_div_two]
  ring

/-- Global interval enclosure `sinusoidalRho₀ W ρ_min ρ_max c ∈ [ρ_min, ρ_max]` when
`ρ_min < ρ_max`. -/
theorem sinusoidalRho₀_mem_Icc (W : ℝ) {ρ_min ρ_max : ℝ} (hρ_lt : ρ_min < ρ_max) (c : ℝ) :
    sinusoidalRho₀ W ρ_min ρ_max c ∈ Set.Icc ρ_min ρ_max := by
  have hdiff : 0 < ρ_max - ρ_min := sub_pos.mpr hρ_lt
  have hsq0 : 0 ≤ (Real.sin (Real.pi * c / W)) ^ 2 := sq_nonneg _
  have hsq1 : (Real.sin (Real.pi * c / W)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  rw [sinusoidalRho₀_apply, Set.mem_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Smoothness (`ContDiff ℝ ⊤`) of `sinusoidalRho₀ W ρ_min ρ_max`. -/
theorem contDiff_sinusoidalRho₀ (W ρ_min ρ_max : ℝ) :
    ContDiff ℝ ⊤ (sinusoidalRho₀ W ρ_min ρ_max) := by
  unfold sinusoidalRho₀
  exact contDiff_const.add
    (contDiff_const.mul (((contDiff_const.mul contDiff_id).div_const W).sin.pow 2))

/-- Real-analyticity (`AnalyticOnNhd ℝ`) of `sinusoidalRho₀ W ρ_min ρ_max` on `Set.univ`. -/
theorem analyticOnNhd_sinusoidalRho₀ (W ρ_min ρ_max : ℝ) :
    AnalyticOnNhd ℝ (sinusoidalRho₀ W ρ_min ρ_max) Set.univ := by
  unfold sinusoidalRho₀
  have harg : AnalyticOnNhd ℝ (fun c : ℝ ↦ Real.pi * c / W) Set.univ :=
    (analyticOnNhd_const.mul analyticOnNhd_id).div_const
  have hsin : AnalyticOnNhd ℝ (fun c : ℝ ↦ Real.sin (Real.pi * c / W)) Set.univ :=
    Real.analyticOnNhd_sin.comp harg (Set.mapsTo_univ _ _)
  exact analyticOnNhd_const.add (analyticOnNhd_const.mul (hsin.pow 2))

/-- Uniform contraction bounds `0 < r(c) ≤ 1 / N < 1` for the sinusoidal slice contraction
factor under `2 ≤ N`, `0 < L`, `A ∈ (0, 1)`, `0 < ρ_min < ρ_max`, and `ρ_max * A ^ L ≤ 1 / N`. -/
theorem sliceContraction_sinusoidal_bounds {N : ℕ} {W A L ρ_min ρ_max : ℝ}
    (hN : 2 ≤ N) (hA : A ∈ Set.Ioo 0 1) (hρ_min : 0 < ρ_min) (hρ_lt : ρ_min < ρ_max)
    (hmax : ρ_max * A ^ L ≤ 1 / (N : ℝ)) (c : ℝ) :
    0 < sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c ∧
      sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c ≤ 1 / (N : ℝ) ∧
      sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hρ_mem := sinusoidalRho₀_mem_Icc W hρ_lt c
  have hAL : 0 < A ^ L := Real.rpow_pos_of_pos hA.1 L
  have hr₀ : 0 < sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c :=
    sliceContraction_pos (hρ_min.trans_le hρ_mem.1) hA.1
  have hr_le : sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c ≤ 1 / (N : ℝ) := by
    rw [sliceContraction_apply]
    exact (mul_le_mul_of_nonneg_right hρ_mem.2 hAL.le).trans hmax
  exact ⟨hr₀, hr_le, hr_le.trans_lt ((div_lt_one hN_pos).mpr h1N)⟩

private lemma cone_pos_Icc_zero_one :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      c₀ * r ^ (Module.finrank ℝ ℝ) ≤
        (volume (ball x r ∩ interior (Set.Icc (0 : ℝ) 1))).toReal := by
  refine ⟨1 / 2, by norm_num, fun x hx r hr ↦ ?_⟩
  rw [Module.finrank_self, pow_one, interior_Icc]
  have hvol : ∀ a b : ℝ, Set.Ioo a b ⊆ ball x r ∩ Set.Ioo (0 : ℝ) 1 → b - a = r / 2 →
      (1 / 2 : ℝ) * r ≤ (volume (ball x r ∩ Set.Ioo (0 : ℝ) 1)).toReal := fun a b hs hba ↦ by
    have htr : (volume (Set.Ioo a b)).toReal ≤ (volume (ball x r ∩ Set.Ioo (0 : ℝ) 1)).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
        (measure_mono inter_subset_left)) (measure_mono hs)
    rw [Real.volume_Ioo, hba, ENNReal.toReal_ofReal (by linarith [hr.1])] at htr
    linarith
  rcases le_or_gt x (1 / 2) with hx_le | hx_gt
  · exact hvol x (x + r / 2) (fun y hy ↦ ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
      ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hr.2]⟩⟩) (by ring)
  · exact hvol (x - r / 2) x (fun y hy ↦ ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
      ⟨by linarith [hy.1, hr.2], by linarith [hx.2, hy.2]⟩⟩) (by ring)

/-- Derivative norm identity `‖fderiv ℝ (sinusoidalSliceIFS N W A L ρ_min ρ_max c k) x‖ = r(c)`
at every point `x : ℝ`. -/
theorem norm_fderiv_sinusoidalSliceIFS {N : ℕ} {W A L ρ_min ρ_max : ℝ}
    (hA : A ∈ Set.Ioo 0 1) (hρ_min : 0 < ρ_min) (hρ_lt : ρ_min < ρ_max)
    (c : ℝ) (k : Fin N) (x : ℝ) :
    ‖fderiv ℝ (sinusoidalSliceIFS N W A L ρ_min ρ_max c k) x‖ =
      sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c := by
  let r := sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c
  let b := (k : ℝ) * ((1 - r) / (N - 1 : ℝ))
  have hr₀ : 0 < r :=
    sliceContraction_pos (hρ_min.trans_le (sinusoidalRho₀_mem_Icc W hρ_lt c).1) hA.1
  have hSf : HasFDerivAt (sinusoidalSliceIFS N W A L ρ_min ρ_max c k)
      (r • ContinuousLinearMap.id ℝ ℝ) x :=
    (((hasFDerivAt_id x).const_smul r).add_const b).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [sinusoidalSliceIFS_apply, r, b])
  rw [hSf.fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hr₀.le]

/-- At every slice `c : ℝ` (in particular every `c ∈ [0, W]`), `sinusoidalSliceIFS` forms a
similarity conformal IFS on `X = [0, 1]` and `V = (-1/2, 3/2)`. -/
theorem isConformalIFS_sinusoidalSliceIFS {N : ℕ} {W A L ρ_min ρ_max : ℝ}
    (hN : 2 ≤ N) (hA : A ∈ Set.Ioo 0 1) (hρ_min : 0 < ρ_min) (hρ_lt : ρ_min < ρ_max)
    (hmax : ρ_max * A ^ L ≤ 1 / (N : ℝ)) (c : ℝ) :
    Dynamics.IsConformalIFS (sinusoidalSliceIFS N W A L ρ_min ρ_max c)
      (Set.Icc 0 1) (Set.Ioo (-1 / 2) (3 / 2)) := by
  obtain ⟨hr₀, hr_le, hr₁⟩ := sliceContraction_sinusoidal_bounds (W := W) hN hA hρ_min hρ_lt hmax c
  let r := sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c
  let S := sinusoidalSliceIFS N W A L ρ_min ρ_max c
  let b : Fin N → ℝ := fun k ↦ (k : ℝ) * ((1 - r) / (N - 1 : ℝ))
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hk_bounds : ∀ k : Fin N, 0 ≤ (k : ℝ) ∧ (k : ℝ) ≤ (N : ℝ) - 1 := fun k ↦ by
    refine ⟨Nat.cast_nonneg k.1, ?_⟩
    have hkN : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    linarith
  have hstep_ge : r ≤ (1 - r) / ((N : ℝ) - 1) := by
    rw [le_div_iff₀ hN1_pos]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left hr_le hN_pos.le
    rw [mul_one_div_cancel hN_pos.ne'] at hmul
    linarith
  have hb_nonneg : ∀ k : Fin N, 0 ≤ b k := fun k ↦
    mul_nonneg (hk_bounds k).1 (div_nonneg (sub_nonneg.mpr hr₁.le) hN1_pos.le)
  have hb_le : ∀ k : Fin N, b k ≤ 1 - r := fun k ↦ by
    calc (k : ℝ) * ((1 - r) / ((N : ℝ) - 1))
        ≤ ((N : ℝ) - 1) * ((1 - r) / ((N : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (hk_bounds k).2 (div_nonneg (sub_nonneg.mpr hr₁.le) hN1_pos.le)
      _ = 1 - r := mul_div_cancel₀ _ hN1_pos.ne'
  have hr_half : r ≤ 1 / 2 := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact hr_le.trans (one_div_le_one_div_of_le (by norm_num) h2N)
  let L_lin : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  have hSf : ∀ k : Fin N, ∀ x : ℝ, HasFDerivAt (S k) L_lin x := fun k x ↦
    (((hasFDerivAt_id x).const_smul r).add_const (b k)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [S, sinusoidalSliceIFS_apply, r, b])
  have hSe : ∀ k : Fin N, ∀ x : ℝ, fderiv ℝ (S k) x = L_lin := fun k x ↦ (hSf k x).fderiv
  have hWf : ∀ w : Dynamics.Word (Fin N), ∀ x : ℝ,
      HasFDerivAt (Dynamics.wordMap S w) ((r ^ w.length) • ContinuousLinearMap.id ℝ ℝ) x := by
    intro w
    induction w with
    | nil => intro x; simpa using hasFDerivAt_id x
    | cons k u ih =>
      intro x
      rw [Dynamics.wordMap_cons]
      exact (show L_lin.comp ((r ^ u.length) • ContinuousLinearMap.id ℝ ℝ) =
        (r ^ (k :: u).length) • ContinuousLinearMap.id ℝ ℝ by
          ext; simp [L_lin, pow_succ']; ring) ▸ (hSf k (Dynamics.wordMap S u x)).comp x (ih x)
  refine ⟨inferInstance, ⟨⟨0, by omega⟩⟩, isCompact_Icc, isConnected_Icc zero_le_one,
    ⟨1 / 2, by rw [interior_Icc]; norm_num⟩,
    fun k x hx ↦ ⟨by
      have := mul_nonneg hr₀.le hx.1
      have := hb_nonneg k
      change 0 ≤ r * x + b k
      linarith, by
      have : r * x ≤ r * 1 := mul_le_mul_of_nonneg_left hx.2 hr₀.le
      have := hb_le k
      change r * x + b k ≤ 1
      linarith⟩,
    fun k x hx ↦ by
      rw [interior_Icc] at hx ⊢
      refine ⟨by
        have := mul_pos hr₀ hx.1
        have := hb_nonneg k
        change 0 < r * x + b k
        linarith, by
        have : r * x < r * 1 := mul_lt_mul_of_pos_left hx.2 hr₀
        have := hb_le k
        change r * x + b k < 1
        linarith⟩,
    fun i j hij ↦ by
      dsimp only
      rw [interior_Icc, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      change r * y + b j = r * x + b i at hxy
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hij1 : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
          have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          linarith
        have hgap : r ≤ b j - b i := by
          have : b j - b i = ((j : ℝ) - (i : ℝ)) * ((1 - r) / ((N : ℝ) - 1)) := by dsimp [b]; ring
          rw [this]
          exact hstep_ge.trans (le_mul_of_one_le_left
            (div_nonneg (sub_nonneg.mpr hr₁.le) hN1_pos.le) hij1)
        have hrx : -r < r * (y - x) := by
          have : -1 < y - x := by linarith [hx.2, hy.1]
          nlinarith
        linarith
      · have hji1 : (1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by
          have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
          linarith
        have hgap : r ≤ b i - b j := by
          have : b i - b j = ((i : ℝ) - (j : ℝ)) * ((1 - r) / ((N : ℝ) - 1)) := by dsimp [b]; ring
          rw [this]
          exact hstep_ge.trans (le_mul_of_one_le_left
            (div_nonneg (sub_nonneg.mpr hr₁.le) hN1_pos.le) hji1)
        have hrx : -r < r * (x - y) := by
          have : -1 < x - y := by linarith [hy.2, hx.1]
          nlinarith
        linarith,
    cone_pos_Icc_zero_one,
    isOpen_Ioo, isBounded_Ioo _ _, isConnected_Ioo (by norm_num),
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun k x hx ↦ ⟨by
      have := hb_nonneg k
      change -1 / 2 < r * x + b k
      nlinarith [hx.1], by
      have := hb_le k
      change r * x + b k < 3 / 2
      nlinarith [hx.2]⟩,
    fun k ↦ by
      convert isOpen_Ioo (a := r * (-1 / 2) + b k) (b := r * (3 / 2) + b k) using 1
      ext y
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_,
        fun hy ↦ ⟨(y - b k) / r, ⟨?_, ?_⟩, ?_⟩⟩
      · have hy_eq : y = r * x + b k := hxy.symm
        rw [hy_eq]
        exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      · rw [lt_div_iff₀ hr₀]; linarith [hy.1]
      · rw [div_lt_iff₀ hr₀]; linarith [hy.2]
      · change r * ((y - b k) / r) + b k = y
        rw [mul_div_cancel₀ _ hr₀.ne', sub_add_cancel],
    fun k x _ y _ hxy ↦ by
      change r * x + b k = r * y + b k at hxy
      exact mul_left_cancel₀ hr₀.ne' (add_right_cancel hxy),
    fun k ↦ (contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hSf k x).differentiableAt, by
      change Continuous (fun x ↦ fderiv ℝ (S k) x)
      simpa [hSe] using continuous_const⟩).contDiffOn,
    ⟨1, zero_lt_one, fun k ↦ ⟨0, fun x _ y _ ↦ by
      change edist (fderiv ℝ (S k) x) (fderiv ℝ (S k) y) ≤ _
      simp [hSe]⟩⟩,
    fun k x _ ↦ ⟨L_lin, hSf k x, r, hr₀.ne', LinearIsometry.id, rfl⟩,
    ⟨(r + 1) / 2, ⟨by linarith, by linarith⟩, fun k x _ ↦ by
      change ‖fderiv ℝ (S k) x‖ < (r + 1) / 2
      rw [hSe]
      simp only [L_lin, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      rw [abs_of_pos (show 0 < r from hr₀)]
      linarith⟩,
    ⟨1, le_rfl, fun w x _ y _ ↦ by rw [(hWf w y).fderiv, (hWf w x).fderiv, one_mul]⟩⟩

/-- Global hyperbolicity of `sinusoidalSliceIFS N W A L ρ_min ρ_max c` with contraction factor
`sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c`. -/
theorem isHyperbolicIFSWith_sinusoidalSliceIFS {N : ℕ} {W A L ρ_min ρ_max : ℝ}
    (hN : 2 ≤ N) (hA : A ∈ Set.Ioo 0 1) (hρ_min : 0 < ρ_min) (hρ_lt : ρ_min < ρ_max)
    (hmax : ρ_max * A ^ L ≤ 1 / (N : ℝ)) (c : ℝ) :
    Dynamics.IsHyperbolicIFSWith
      ⟨sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c,
        (sliceContraction_sinusoidal_bounds hN hA hρ_min hρ_lt hmax c).1.le⟩
      (sinusoidalSliceIFS N W A L ρ_min ρ_max c) := by
  obtain ⟨hr₀, _, hr₁⟩ := sliceContraction_sinusoidal_bounds hN hA hρ_min hρ_lt hmax c
  refine isHyperbolicIFSWith_slice hr₀ hr₁ fun k x y ↦ ?_
  simp only [sinusoidalSliceIFS_apply, Real.dist_eq]
  have hsub :
      (sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c * x +
        (k : ℝ) * ((1 - sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c) / (N - 1 : ℝ))) -
      (sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c * y +
        (k : ℝ) * ((1 - sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c) / (N - 1 : ℝ))) =
      sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c * (x - y) := by ring
  rw [hsub, abs_mul, abs_of_pos hr₀]

/-- Exact Hausdorff dimension of the sinusoidal slice limit set at every `c : ℝ`:
`dimH (isConformalIFS_sinusoidalSliceIFS ... c).limitSet = ENNReal.ofReal (sliceDim N ... c)`. -/
theorem dimH_limitSet_sinusoidalSliceIFS {N : ℕ} {W A L ρ_min ρ_max : ℝ}
    (hN : 2 ≤ N) (hA : A ∈ Set.Ioo 0 1) (hρ_min : 0 < ρ_min) (hρ_lt : ρ_min < ρ_max)
    (hmax : ρ_max * A ^ L ≤ 1 / (N : ℝ)) (c : ℝ) :
    dimH (isConformalIFS_sinusoidalSliceIFS (W := W) hN hA hρ_min hρ_lt hmax c).limitSet =
      ENNReal.ofReal (sliceDim N (sinusoidalRho₀ W ρ_min ρ_max) A L c) := by
  have h1N : 1 ≤ N := by omega
  obtain ⟨hr₀, _, hr₁⟩ := sliceContraction_sinusoidal_bounds hN hA hρ_min hρ_lt hmax c
  exact (isConformalIFS_sinusoidalSliceIFS (W := W) hN hA hρ_min hρ_lt hmax c)
    |>.dimH_limitSet_eq_of_similarity_tsum_eq_one
      (c := fun _ : Fin N ↦ sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L c)
      (fun k x _ ↦ norm_fderiv_sinusoidalSliceIFS hA hρ_min hρ_lt c k x)
      (sliceDim_nonneg hr₀ hr₁)
      (sum_rpow_sliceDim_eq_one h1N hr₀ hr₁)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of the sinusoidal slice-dimension field on `[0, W]`. -/
theorem contDiffOn_sliceDim_sinusoidal {N : ℕ} {W A L ρ_min ρ_max : ℝ}
    (hN : 2 ≤ N) (hA : A ∈ Set.Ioo 0 1) (hρ_min : 0 < ρ_min) (hρ_lt : ρ_min < ρ_max)
    (hmax : ρ_max * A ^ L ≤ 1 / (N : ℝ)) :
    ContDiffOn ℝ ⊤ (sliceDim N (sinusoidalRho₀ W ρ_min ρ_max) A L) (Set.Icc 0 W) :=
  contDiffOn_sliceDim (contDiff_sinusoidalRho₀ W ρ_min ρ_max).contDiffOn fun c _ ↦ by
    obtain ⟨hr₀, _, hr₁⟩ := sliceContraction_sinusoidal_bounds hN hA hρ_min hρ_lt hmax c
    exact ⟨hr₀, hr₁⟩

/-- Strict positivity and unit upper bound `0 < sliceDim N (sinusoidalRho₀ W ρ_min ρ_max) A L c ≤ 1`
for all `c ∈ [0, W]`. -/
theorem sliceDim_sinusoidal_mem_Ioc {N : ℕ} {W A L ρ_min ρ_max : ℝ}
    (hN : 2 ≤ N) (hA : A ∈ Set.Ioo 0 1) (hρ_min : 0 < ρ_min) (hρ_lt : ρ_min < ρ_max)
    (hmax : ρ_max * A ^ L ≤ 1 / (N : ℝ)) (c : ℝ) :
    0 < sliceDim N (sinusoidalRho₀ W ρ_min ρ_max) A L c ∧
      sliceDim N (sinusoidalRho₀ W ρ_min ρ_max) A L c ≤ 1 := by
  obtain ⟨hr₀, hr_le, hr₁⟩ := sliceContraction_sinusoidal_bounds hN hA hρ_min hρ_lt hmax c
  exact ⟨sliceDim_pos hN hr₀ hr₁, sliceDim_le_one hN hr₀ hr_le⟩

/-- Non-constancy of the sinusoidal slice-dimension field: when `0 < W` and `ρ_min < ρ_max`,
the dimension strictly increases from the boundary `c = 0` to the midpoint `c = W / 2`. -/
theorem sliceDim_sinusoidal_zero_lt_half_W {N : ℕ} {W A L ρ_min ρ_max : ℝ}
    (hN : 2 ≤ N) (hW : 0 < W) (hA : A ∈ Set.Ioo 0 1) (hρ_min : 0 < ρ_min) (hρ_lt : ρ_min < ρ_max)
    (hmax : ρ_max * A ^ L ≤ 1 / (N : ℝ)) :
    sliceDim N (sinusoidalRho₀ W ρ_min ρ_max) A L 0 <
      sliceDim N (sinusoidalRho₀ W ρ_min ρ_max) A L (W / 2) := by
  have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log N := Real.log_pos h1N
  obtain ⟨hr0_pos, _, hr0_lt1⟩ := sliceContraction_sinusoidal_bounds hN hA hρ_min hρ_lt hmax 0
  obtain ⟨hrW_pos, _, hrW_lt1⟩ :=
    sliceContraction_sinusoidal_bounds hN hA hρ_min hρ_lt hmax (W / 2)
  have hr_lt : sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L 0 <
      sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L (W / 2) := by
    rw [sliceContraction_apply, sliceContraction_apply, sinusoidalRho₀_zero,
      sinusoidalRho₀_half_W hW.ne']
    exact mul_lt_mul_of_pos_right hρ_lt (Real.rpow_pos_of_pos hA.1 L)
  have hinv_lt : 1 / sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L (W / 2) <
      1 / sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L 0 :=
    one_div_lt_one_div_of_lt hr0_pos hr_lt
  have hlog_lt : Real.log (1 / sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L (W / 2)) <
      Real.log (1 / sliceContraction (sinusoidalRho₀ W ρ_min ρ_max) A L 0) :=
    Real.log_lt_log (one_pos.trans (one_lt_inv_sliceContraction hrW_pos hrW_lt1)) hinv_lt
  rw [sliceDim_apply, sliceDim_apply]
  exact div_lt_div_of_pos_left hlogN
    (log_inv_sliceContraction_pos hrW_pos hrW_lt1) hlog_lt

end SinusoidalWitness

/-! ### Section 4: Local vs. Global Hausdorff Dimension (Remark 2.4) -/

section LocalVsGlobalDimension

/-- Monotonicity lower bound: if a global patch-tree attractor `Λ_global` contains each slice
set `Λ c` for `c ∈ [0, W]` and `dimH (Λ c) = ENNReal.ofReal (sliceDim N ρ₀ A L c)`, then
`ENNReal.ofReal (sliceDim N ρ₀ A L c) ≤ dimH Λ_global` for all `c ∈ [0, W]`, and hence
`⨆ c ∈ Set.Icc 0 W, ENNReal.ofReal (sliceDim N ρ₀ A L c) ≤ dimH Λ_global`. -/
theorem sliceDim_le_dimH_global_of_subset {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} {ρ₀ : ℝ → ℝ} {A L W : ℝ} {Λ : ℝ → Set E} {Λ_global : Set E}
    (hsub : ∀ c ∈ Set.Icc 0 W, Λ c ⊆ Λ_global)
    (hdim : ∀ c ∈ Set.Icc 0 W, dimH (Λ c) = ENNReal.ofReal (sliceDim N ρ₀ A L c)) :
    (∀ c ∈ Set.Icc 0 W, ENNReal.ofReal (sliceDim N ρ₀ A L c) ≤ dimH Λ_global) ∧
      (⨆ c ∈ Set.Icc 0 W, ENNReal.ofReal (sliceDim N ρ₀ A L c)) ≤ dimH Λ_global := by
  have hpt : ∀ c ∈ Set.Icc 0 W, ENNReal.ofReal (sliceDim N ρ₀ A L c) ≤ dimH Λ_global :=
    fun c hc ↦ (hdim c hc) ▸ dimH_mono (hsub c hc)
  exact ⟨hpt, iSup₂_le hpt⟩

/-- Strict gap between local slice Hausdorff dimension and global patch-tree attractor dimension:
in a product foliation over `c ∈ [0, W]` (`W > 0`) with `N = 2` and uniform slice contraction
`1 / 4`, every slice `{c} ×ˢ Λ₀` has `dimH ({c} ×ˢ Λ₀) = ENNReal.ofReal (1 / 2)`, whereas the
global foliated attractor `Set.Icc 0 W ×ˢ Λ₀` has `1 ≤ dimH (Set.Icc 0 W ×ˢ Λ₀)` and thus
strictly larger Hausdorff dimension than every slice. -/
theorem rem_local_global_dim_strict_gap {W : ℝ} (hW : 0 < W) :
    ∃ (Λ₀ : Set ℝ), Λ₀.Nonempty ∧ IsCompact Λ₀ ∧
      (∀ c ∈ Set.Icc (0 : ℝ) W,
        dimH (({c} : Set ℝ) ×ˢ Λ₀) = ENNReal.ofReal (1 / 2) ∧
        dimH (({c} : Set ℝ) ×ˢ Λ₀) < dimH (Set.Icc (0 : ℝ) W ×ˢ Λ₀)) ∧
      (1 : ℝ≥0∞) ≤ dimH (Set.Icc (0 : ℝ) W ×ˢ Λ₀) := by
  let hcifs := isConformalIFS_sinusoidalSliceIFS (N := 2) (W := 1) (A := 1 / 2) (L := 1)
    (ρ_min := 1 / 2) (ρ_max := 3 / 4) (by norm_num) ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) 0
  let Λ₀ : Set ℝ := hcifs.limitSet
  have hΛ₀_ne : Λ₀.Nonempty := hcifs.limitSet_nonempty
  have hΛ₀_comp : IsCompact Λ₀ := isCompact_range hcifs.continuous_codingMap
  have hdim_Λ₀ : dimH Λ₀ = ENNReal.ofReal (1 / 2) := by
    have hd := dimH_limitSet_sinusoidalSliceIFS (N := 2) (W := 1) (A := 1 / 2) (L := 1)
      (ρ_min := 1 / 2) (ρ_max := 3 / 4) (by norm_num) ⟨by norm_num, by norm_num⟩
      (by norm_num) (by norm_num) (by norm_num) 0
    have hval : sliceDim 2 (sinusoidalRho₀ 1 (1 / 2) (3 / 4)) (1 / 2) 1 0 = 1 / 2 := by
      rw [sliceDim_apply, sliceContraction_apply, sinusoidalRho₀_zero]
      have h4 : (1 / ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 : ℝ))) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [h4, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat]
      field_simp [hlog2]
    rwa [hval] at hd
  have hdim_Icc : dimH (Set.Icc (0 : ℝ) W) = 1 := by
    have hint : (interior (Set.Icc (0 : ℝ) W)).Nonempty :=
      ⟨W / 2, by rw [interior_Icc]; exact ⟨half_pos hW, half_lt_self hW⟩⟩
    simpa [Module.finrank_self] using Real.dimH_of_nonempty_interior hint
  have hfst_im : Prod.fst '' (Set.Icc (0 : ℝ) W ×ˢ Λ₀) = Set.Icc (0 : ℝ) W := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩; exact ha
    · obtain ⟨y, hy⟩ := hΛ₀_ne
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hfst_lip : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Prod.dist_eq]
  have hglob_ge1 : (1 : ℝ≥0∞) ≤ dimH (Set.Icc (0 : ℝ) W ×ˢ Λ₀) := by
    calc (1 : ℝ≥0∞) = dimH (Set.Icc (0 : ℝ) W) := hdim_Icc.symm
      _ = dimH (Prod.fst '' (Set.Icc (0 : ℝ) W ×ˢ Λ₀)) := by rw [hfst_im]
      _ ≤ dimH (Set.Icc (0 : ℝ) W ×ˢ Λ₀) := hfst_lip.dimH_image_le _
  refine ⟨Λ₀, hΛ₀_ne, hΛ₀_comp, fun c _ ↦ ?_, hglob_ge1⟩
  have hiso : Isometry (fun y : ℝ ↦ (c, y)) := fun y₁ y₂ ↦ by simp [Prod.edist_eq]
  have him : (fun y : ℝ ↦ (c, y)) '' Λ₀ = ({c} : Set ℝ) ×ˢ Λ₀ := by
    ext ⟨u, v⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, h⟩; cases h; exact ⟨rfl, hy⟩
    · rintro ⟨rfl, hv⟩; exact ⟨v, hv, rfl⟩
  have hslice_dim : dimH (({c} : Set ℝ) ×ˢ Λ₀) = ENNReal.ofReal (1 / 2) := by
    rw [← him, hiso.dimH_image, hdim_Λ₀]
  have hlt1 : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact ⟨hslice_dim, hslice_dim.trans_lt (hlt1.trans_le hglob_ge1)⟩

end LocalVsGlobalDimension

/-! ### Section 5: Sharp Counterexamples for Foliation Dimension and Positivity -/

section Counterexamples

/-- **Counterexample for $N = 1$**: when $N = 1$, $W = 1$, $L = 1$, $A = 1 / 2$, and
$\rho_0(c) = 1$, every slice contraction factor satisfies $r(c) = 1 / 2 \in (0, 1)$ and every
standing assumption holds, yet $d_{\mathrm{slice}}(c) = \log 1 / \log 2 = 0$, so
$d_{\mathrm{slice}}(c)$ is not strictly positive. -/
theorem counterexample_foliation_N_one :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let A : ℝ := 1 / 2
    let L : ℝ := 1
    let W : ℝ := 1
    (0 < W ∧ 0 < L ∧ A ∈ Set.Ioo 0 1 ∧ ContDiffOn ℝ ⊤ ρ₀ (Set.Icc 0 W)) ∧
    (∀ c ∈ Set.Icc 0 W, sliceContraction ρ₀ A L c ∈ Set.Ioo 0 1) ∧
    (∀ c ∈ Set.Icc 0 W, sliceDim 1 ρ₀ A L c = 0 ∧ ¬ 0 < sliceDim 1 ρ₀ A L c) := by
  intro ρ₀ A L W
  refine ⟨⟨zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩, contDiffOn_const⟩, ?_, ?_⟩
  · intro c _
    rw [sliceContraction_apply]
    norm_num [ρ₀, A, L]
  · intro c _
    rw [sliceDim_eq_zero_of_one]
    exact ⟨rfl, lt_irrefl 0⟩

/-- **Counterexample without the Open Set Condition (transparent branch transport)**: for
$N = 2$, $W = 1$, $A = 1 / 2$, $L = 1$, and $\rho_0(c) = 1$, under transparent branch transport
$S_0(x) = S_1(x) = \frac{1}{2} x$, each branch is a contracting similarity with ratio
$r(c) = 1 / 2 \in (0, 1)$, $S$ is hyperbolic with unique nonempty compact Hutchinson attractor
$\{0\}$, the Open Set Condition fails (`¬ Dynamics.SatisfiesOSC S`), and
$\dim_{\mathrm{H}}(\{0\}) = 0 \neq 1 = d_{\mathrm{slice}}(c)$. -/
theorem counterexample_foliation_transparent_no_osc :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let A : ℝ := 1 / 2
    let L : ℝ := 1
    let W : ℝ := 1
    let S : Fin 2 → ℝ → ℝ := fun _ x ↦ (1 / 2) * x
    ∃ (hhyp : Dynamics.IsHyperbolicIFSWith (1 / 2) S),
      (∀ c ∈ Set.Icc 0 W,
        sliceContraction ρ₀ A L c = 1 / 2 ∧
        sliceContraction ρ₀ A L c ∈ Set.Ioo 0 1 ∧
        (∀ k : Fin 2, Dynamics.IsContractingSimilarity (sliceContraction ρ₀ A L c) (S k))) ∧
      ¬ Dynamics.SatisfiesOSC S ∧
      hhyp.attractor = ({0} : TopologicalSpace.NonemptyCompacts ℝ) ∧
      (∀ c ∈ Set.Icc 0 W,
        sliceDim 2 ρ₀ A L c = 1 ∧
        dimH (hhyp.attractor : Set ℝ) = 0 ∧
        dimH (hhyp.attractor : Set ℝ) ≠ ENNReal.ofReal (sliceDim 2 ρ₀ A L c)) := by
  intro ρ₀ A L W S
  have hsim0 : ∀ k : Fin 2, Dynamics.IsContractingSimilarity (1 / 2) (S k) := fun k ↦ by
    refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
    simp only [S, Real.dist_eq]
    have hsub : (1 / 2 : ℝ) * x - (1 / 2 : ℝ) * y = (1 / 2) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num)]
  have hhyp : Dynamics.IsHyperbolicIFSWith (1 / 2) S := by
    refine ⟨by norm_num, fun k ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [(hsim0 k).dist_eq x y]
    push_cast
    exact le_rfl
  have hno_osc : ¬ Dynamics.SatisfiesOSC S := by
    rintro ⟨U, _, _, ⟨u, hu⟩, _, hdisj⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact Set.disjoint_left.mp (hdisj h01) ⟨u, hu, rfl⟩ ⟨u, hu, rfl⟩
  have hattr : hhyp.attractor = ({0} : TopologicalSpace.NonemptyCompacts ℝ) := by
    symm
    rw [hhyp.attractor_eq]
    refine Dynamics.eq_attractor_of_iUnion_image_eq hhyp.isHyperbolicIFS
      (B := ({0} : TopologicalSpace.NonemptyCompacts ℝ)) ?_
    ext x
    simp [S]
  have hrc : ∀ c ∈ Set.Icc 0 W, sliceContraction ρ₀ A L c = 1 / 2 := fun c _ ↦ by
    rw [sliceContraction_apply]
    norm_num [ρ₀, A, L]
  refine ⟨hhyp, fun c hc ↦ ?_, hno_osc, hattr, fun c hc ↦ ?_⟩
  · rw [hrc c hc]
    exact ⟨rfl, ⟨by norm_num, by norm_num⟩, hsim0⟩
  · have hdim_val : sliceDim 2 ρ₀ A L c = 1 := by
      rw [sliceDim_apply, hrc c hc]
      have h2 : (1 / (1 / 2 : ℝ)) = (2 : ℝ) := by norm_num
      rw [h2, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne']
    have hdim_zero : dimH (hhyp.attractor : Set ℝ) = 0 := by
      rw [hattr]
      exact dimH_singleton (0 : ℝ)
    refine ⟨hdim_val, hdim_zero, ?_⟩
    rw [hdim_val, hdim_zero, ENNReal.ofReal_one]
    exact zero_ne_one

end Counterexamples

end Papers.arxiv_2606_06400
