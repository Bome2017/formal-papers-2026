module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Jaewook J. Suh, Edward Duc Hien
   Nguyen, Bicheng Ying, Shiqian Ma, "Toward a Systematic Understanding and Interactive Search
   of Lyapunov-Style Proofs in Optimization", arXiv:2606.26077,
   https://arxiv.org/abs/2606.26077. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.BregmanMirror.RelativeSmooth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2606_26077.Theory

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Bregman Composite Optimization (`arXiv:2606.26077`): BPGM, BGD, BPPM, and BPPM Tightness

Formalization under standard Lean axioms of the Bregman composite minimization analyses and `BPPM`
tightness construction from `arXiv:2606.26077` (Yoon, Suh, Nguyen, Ying, and Ma).

## Main declarations
Convexity gaps (`bregmanConvGap`, `bpgm_isRelSmoothOn_iff_convexOn_aux`), PEP Gram-trace matrices
(`bpgmConvMat`, `trace_gram_mul_bpgmConvMat`, `bpgm_full_pep_certificate_trace`), BPGM/BGD/BPPM
Lyapunov convergence (`bpgm_lyapunov`, `bgd_lyapunov`, `bppm_lyapunov`,
`bppm_lyapunov_legendreProx`), and arbitrary-dimension BPPM tightness (`bppm_tightness`).

## Source correspondence
- `sections/appendix_background.tex`: `bpgm_isRelSmoothOn_iff_convexOn_aux`, `bpgmPCols`,
  `bpgm_full_pep_certificate_trace`.
- `sections/5_new_lyapunov_analyses.tex`: `bpgmSubprobObj`, `bpgm_subdiff_of_isMinOn`,
  `bpgmLyapunov`, `bpgm_difference_identity`, `bpgm_full_pep_certificate`,
  `bpgm_lyapunov_of_optimality`, `bpgm_lyapunov`, `bgd_*`, `bppm_*`.
- `sections/appendix_bppm_tightness.tex`: `smoothedAbs`, `tightHTilde`, `tightH1D`, `tightG`,
  `tightH`, `tightTraj`, `bppm_tightness`.

## Formalization Notes
None.
-/
@[expose] public section
open Filter Matrix Set Topology PaperLib PaperLib.Optimization.FirstOrder
open TauCeti (subdifferential)
open VariationalAnalysis (InGamma0 IsEssentiallySmooth IsEssentiallyStrictlyConvex IsLegendre
  IsSupercoercive)
open scoped InnerProductSpace

namespace Papers.arxiv_2606_26077

/-! ### Section 1: Convexity Gaps, Relative Smoothness, and BPGM PEP Formulation -/

section GapsAndPEP

/-- Convexity gap $\mathcal{C}_q(x, y) := q(y) - q(x) + \langle q'(y), x - y \rangle$. -/
def bregmanConvGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E → ℝ) (q' : E → E) (x y : E) : ℝ := q y - q x + ⟪q' y, x - y⟫_ℝ
theorem bregmanConvGap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E → ℝ) (q' : E → E) (x y : E) :
    bregmanConvGap q q' x y = q y - q x + ⟪q' y, x - y⟫_ℝ := rfl
@[simp, grind =] theorem bregmanConvGap_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q : E → ℝ) (q' : E → E) (x y : E) :
    bregmanConvGap q q' x y = q y - q x + ⟪q' y, x - y⟫_ℝ := rfl
theorem bregmanConvGap_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E → ℝ) (q' : E → E) (x : E) : bregmanConvGap q q' x x = 0 := by simp
/-- If `q` is convex on `s`, `x, y ∈ s`, and `q` has gradient `q' y` at `y`, then
`bregmanConvGap q q' x y ≤ 0`. -/
theorem bregmanConvGap_le_zero_of_convexOn_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} {q : E → ℝ} {q' : E → E} {x y : E}
    (hq : ConvexOn ℝ s q) (hx : x ∈ s) (hy : y ∈ s) (hgrad : HasGradientAt q (q' y) y) :
    bregmanConvGap q q' x y ≤ 0 := by
  have hconv := (hq.comp_affineMap (AffineMap.lineMap (k := ℝ) y x)).subset
    (fun _ ht ↦ hq.1.lineMap_mem hy hx ht) (convex_Icc 0 1)
  have hd : HasFDerivAt q (InnerProductSpace.toDual ℝ E (q' y))
      (AffineMap.lineMap (k := ℝ) y x 0) := by
    simpa only [AffineMap.lineMap_apply_zero] using hgrad.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ q (AffineMap.lineMap (k := ℝ) y x t))
      ⟪q' y, x - y⟫_ℝ 0 := by
    have h1 := hd.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
    rwa [InnerProductSpace.toDual_apply_apply] at h1
  have hsl := hconv.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
  simp only [slope_def_field, Function.comp_apply, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, sub_zero, div_one] at hsl
  rw [bregmanConvGap_def]; linarith
/-- Subgradient form of nonpositivity for `bregmanConvGap`. -/
theorem bregmanConvGap_le_zero_of_mem_subdifferential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → EReal} {x y ξ : E}
    (hξ : ξ ∈ subdifferential (innerₗ E) g y) (hx : g x ≠ ⊤) (g' : E → E) (hg' : g' y = ξ) :
    bregmanConvGap (fun z ↦ (g z).toReal) g' x y ≤ 0 := by
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hξ hx
  simp only [innerₗ_apply_apply] at hle; rw [bregmanConvGap_def, hg', real_inner_comm]; linarith
/-- At a differentiability point `y`, the convexity gap of `h` equals `-erealBregmanDiv h x y`. -/
theorem bregmanConvGap_h_eq_neg_erealBregmanDiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → EReal} {x y : E}
    (hy : DifferentiableAt ℝ (fun z ↦ (h z).toReal) y) :
    bregmanConvGap (fun z ↦ (h z).toReal) (gradient (fun z ↦ (h z).toReal)) x y =
      -Optimization.erealBregmanDiv h x y := by
  rw [bregmanConvGap_def, Optimization.erealBregmanDiv_eq_inner hy x]; ring
/-- Relative $L$-smoothness of $f$ with respect to $h$ on $C$ is equivalent to convexity of
$h - \frac{1}{L} f$ on $C$ for $L > 0$. -/
theorem bpgm_isRelSmoothOn_iff_convexOn_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h f : E → EReal} {L : ℝ} (hL : 0 < L)
    (hC_conv : Convex ℝ (interior {z : E | h z ≠ ⊤}))
    (hh_diff : ∀ x ∈ interior {z : E | h z ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (h z).toReal) x)
    (hf_diff : ∀ x ∈ interior {z : E | h z ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (f z).toReal) x) :
    Optimization.IsRelSmoothOn (fun z ↦ (h z).toReal) (interior {z : E | h z ≠ ⊤}) L
        (fun z ↦ (f z).toReal) ↔
      ConvexOn ℝ (interior {z : E | h z ≠ ⊤}) (fun z ↦ (h z).toReal - (1 / L) * (f z).toReal) := by
  rw [Optimization.isRelSmoothOn_iff_convexOn_sub hC_conv hh_diff hf_diff]
  constructor <;> intro hconv
  · convert hconv.smul (inv_nonneg.mpr hL.le) using 2 with z; simp; field_simp [hL.ne']
  · convert hconv.smul hL.le using 2 with z; simp; field_simp [hL.ne']
/-- Symmetric PEP convexity-gap matrix $\mathrm{Sym}(\xi_j^q (x_i - x_j)^\transpose)$. -/
noncomputable def bpgmConvMat {m : ℕ} (qVec xVecᵢ xVecⱼ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  symMatrix (Matrix.vecMulVec qVec (xVecᵢ - xVecⱼ))
theorem bpgmConvMat_def {m : ℕ} (qVec xVecᵢ xVecⱼ : Fin m → ℝ) :
    bpgmConvMat qVec xVecᵢ xVecⱼ = symMatrix (Matrix.vecMulVec qVec (xVecᵢ - xVecⱼ)) := rfl
theorem isSymm_bpgmConvMat {m : ℕ} (qVec xVecᵢ xVecⱼ : Fin m → ℝ) :
    (bpgmConvMat qVec xVecᵢ xVecⱼ).IsSymm := isSymm_symMatrix _
theorem trace_gram_mul_bpgmConvMat {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (P : Fin m → E) (qVec xVecᵢ xVecⱼ : Fin m → ℝ) :
    (Matrix.gram ℝ P * bpgmConvMat qVec xVecᵢ xVecⱼ).trace =
      ⟪evalCols P qVec, evalCols P xVecᵢ - evalCols P xVecⱼ⟫_ℝ := by
  rw [bpgmConvMat_def, trace_gram_mul_symMatrix_vecMulVec, evalCols_sub]
/-- Column matrix `[x₀, …, x_N, x_ref, ∇f(x₀), …, ∇f(x_N), ∇h(x₀), …, ∇h(x_N)]`. -/
def bpgmPCols {E : Type*} (N : ℕ) (x : Fin (N + 2) → E) (gf gh : Fin (N + 1) → E) :
    Fin (3 * N + 4) → E := fun i ↦
  if h1 : i.1 < N + 2 then x ⟨i.1, h1⟩ else if h2 : i.1 < 2 * N + 3 then
    gf ⟨i.1 - (N + 2), by omega⟩ else gh ⟨i.1 - (2 * N + 3), by have := i.isLt; omega⟩
/-- Point coordinate basis vector `e_i` (`i = 0, …, N + 1`). -/
def bpgmXVec (N : ℕ) (i : Fin (N + 2)) : Fin (3 * N + 4) → ℝ := Pi.single ⟨i.1, by omega⟩ 1
/-- Smooth gradient coordinate vector $\xi_i^f$ (`i = 0, …, N`). -/
def bpgmGradFVec (N : ℕ) (i : Fin (N + 1)) : Fin (3 * N + 4) → ℝ :=
  Pi.single ⟨N + 2 + i.1, by omega⟩ 1
/-- Bregman kernel gradient coordinate vector $\xi_i^h$ (`i = 0, …, N`). -/
def bpgmGradHVec (N : ℕ) (i : Fin (N + 1)) : Fin (3 * N + 4) → ℝ :=
  Pi.single ⟨2 * N + 3 + i.1, by omega⟩ 1
/-- Auxiliary gradient coordinate vector $\xi_i^r = \xi_i^h - \frac{1}{L} \xi_i^f$. -/
noncomputable def bpgmGradRVec (N : ℕ) (L : ℝ) (i : Fin (N + 1)) : Fin (3 * N + 4) → ℝ :=
  bpgmGradHVec N i - (1 / L) • bpgmGradFVec N i
/-- Nonsmooth subgradient coordinate vector $\xi_{i+1}^g = -\xi_i^f - L (\xi_{i+1}^h - \xi_i^h)$. -/
noncomputable def bpgmSubgGVec (N : ℕ) (L : ℝ) (i : Fin N) : Fin (3 * N + 4) → ℝ :=
  -bpgmGradFVec N i.castSucc - L • (bpgmGradHVec N i.succ - bpgmGradHVec N i.castSucc)
theorem evalCols_bpgmXVec {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (x : Fin (N + 2) → E) (gf gh : Fin (N + 1) → E) (i : Fin (N + 2)) :
    evalCols (bpgmPCols N x gf gh) (bpgmXVec N i) = x i := by
  rw [bpgmXVec, evalCols_single, bpgmPCols]; simp
theorem evalCols_bpgmGradFVec {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (x : Fin (N + 2) → E) (gf gh : Fin (N + 1) → E) (i : Fin (N + 1)) :
    evalCols (bpgmPCols N x gf gh) (bpgmGradFVec N i) = gf i := by
  have hi := i.isLt; rw [bpgmGradFVec, evalCols_single, bpgmPCols]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true (by omega))]; congr 1; ext; simp
theorem evalCols_bpgmGradHVec {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (x : Fin (N + 2) → E) (gf gh : Fin (N + 1) → E) (i : Fin (N + 1)) :
    evalCols (bpgmPCols N x gf gh) (bpgmGradHVec N i) = gh i := by
  have hi := i.isLt; rw [bpgmGradHVec, evalCols_single, bpgmPCols]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]; congr 1; ext; simp
theorem evalCols_bpgmGradRVec {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ) (L : ℝ)
    (x : Fin (N + 2) → E) (gf gh : Fin (N + 1) → E) (i : Fin (N + 1)) :
    evalCols (bpgmPCols N x gf gh) (bpgmGradRVec N L i) = gh i - (1 / L) • gf i := by
  rw [bpgmGradRVec, evalCols_sub, evalCols_smul, evalCols_bpgmGradHVec, evalCols_bpgmGradFVec]
theorem evalCols_bpgmSubgGVec {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ) (L : ℝ)
    (x : Fin (N + 2) → E) (gf gh : Fin (N + 1) → E) (i : Fin N) :
    evalCols (bpgmPCols N x gf gh) (bpgmSubgGVec N L i) =
      -gf i.castSucc - L • (gh i.succ - gh i.castSucc) := by
  rw [bpgmSubgGVec, evalCols_sub, evalCols_neg, evalCols_smul, evalCols_sub, evalCols_bpgmGradFVec,
    evalCols_bpgmGradHVec, evalCols_bpgmGradHVec]

end GapsAndPEP

/-! ### Section 2: BPGM Subproblem Optimality, Lyapunov Descent, and PEP Certificate -/

section BPGMTheory

/-- Objective minimized at step `k` of `BPGM`:
$y \mapsto g(y) + \langle \nabla f(x_k), y - x_k \rangle + L D_h(y, x_k)$. -/
noncomputable def bpgmSubprobObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h g f : E → EReal) (L : ℝ) (x_k y : E) : EReal :=
  g y + ((⟪gradient (fun z ↦ (f z).toReal) x_k, y - x_k⟫_ℝ +
    L * Optimization.erealBregmanDiv h y x_k : ℝ) : EReal)
theorem bpgmSubprobObj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h g f : E → EReal) (L : ℝ) (x_k y : E) :
    bpgmSubprobObj h g f L x_k y = g y + ((⟪gradient (fun z ↦ (f z).toReal) x_k, y - x_k⟫_ℝ +
      L * Optimization.erealBregmanDiv h y x_k : ℝ) : EReal) := rfl
private lemma hasGradientAt_add' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun w ↦ f₁ w + f₂ w) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt]; convert h₁.hasFDerivAt.add h₂.hasFDerivAt using 1; ext v; simp
private lemma hasGradientAt_sub_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h f : E → ℝ} {gh gf x : E} (c : ℝ)
    (hh : HasGradientAt h gh x) (hf : HasGradientAt f gf x) :
    HasGradientAt (fun z ↦ h z - c * f z) (gh - c • gf) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hh.hasFDerivAt.sub (hf.hasFDerivAt.const_mul c) using 1; ext v; simp
private lemma coe_mul_ne_top_of_ne {c : ℝ} {a : EReal} (ht : a ≠ ⊤) (hb : a ≠ ⊥) :
    (c : EReal) * a ≠ ⊤ := by
  induction a with
  | bot => exact absurd rfl hb | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact absurd rfl ht
private lemma mem_subdifferential_smul_pos_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {c : ℝ} (hc : 0 < c) {x g : E} :
    g ∈ subdifferential (innerₗ E) (fun z ↦ (c : EReal) * f z) x ↔
      c⁻¹ • g ∈ subdifferential (innerₗ E) f x := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  cases hfx : f x with
  | bot => simp [EReal.coe_mul_bot_of_pos hc] | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe rx =>
    simp only [← EReal.coe_mul, ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top,
      true_and]
    refine forall_congr' fun x' ↦ ?_; cases hfx' : f x' with
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_add, ← EReal.coe_add]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _)),
        fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _))⟩
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff, innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right]
      have hne : c ≠ 0 := hc.ne'
      exact ⟨fun h ↦ by
          have := mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le; field_simp at this ⊢; linarith,
        fun h ↦ by have := mul_le_mul_of_nonneg_left h hc.le; field_simp at this ⊢; linarith⟩
private lemma isMinOn_univ_of_isMinOn_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → EReal} (hψ : InGamma0 ψ) {U : Set E} (hU : IsOpen U) {xp : E} (hxp : xp ∈ U)
    (hxp_fin : ψ xp ≠ ⊤) (hmin : IsMinOn ψ U xp) : IsMinOn ψ univ xp := by
  intro z _; rcases eq_or_ne (ψ z) ⊤ with htop | hz_fin
  · dsimp only [Set.mem_ofPred_eq]; rw [htop]; exact le_top
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU xp hxp
    let d := ‖z - xp‖ + 1; have hd : 0 < d := by positivity
    let t := min 1 (r / (2 * d)); have ht : 0 < t := lt_min zero_lt_one (by positivity)
    have hyU : (1 - t) • xp + t • z ∈ U := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show (1 - t) • xp + t • z - xp = t • (z - xp) by module,
        norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _) (by positivity)).trans_lt
        (by rw [show r / (2 * d) * d = r / 2 by field_simp [hd.ne']]; exact half_lt_self hr)
    have hle := (hmin hyU).trans (TauCeti.le_coe_of_convex_epigraph hψ.convex_epigraph hxp_fin
      hz_fin (sub_nonneg.mpr (min_le_left _ _)) ht.le (sub_add_cancel 1 t))
    rw [← EReal.coe_toReal hxp_fin (hψ.ne_bot xp), EReal.coe_le_coe_iff, EReal.toReal_coe] at hle
    dsimp only [Set.mem_ofPred_eq]
    rw [← EReal.coe_toReal hxp_fin (hψ.ne_bot xp), ← EReal.coe_toReal hz_fin (hψ.ne_bot z),
      EReal.coe_le_coe_iff]; nlinarith
/-- Any selected minimizer $x_{k+1} \in C$ of the `BPGM` subproblem over $C$ lies in
$\mathrm{dom}\,g$ and satisfies
$-\bigl(\nabla f(x_k) + L(\nabla h(x_{k+1}) - \nabla h(x_k))\bigr) \in \partial g(x_{k+1})$. -/
theorem bpgm_subdiff_of_isMinOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h g f : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hg : InGamma0 g) (hg_dom : ({z : E | g z ≠ ⊤} ∩ interior {z : E | h z ≠ ⊤}).Nonempty)
    {L : ℝ} (hL : 0 < L) {x_k x_k1 : E} (hxk : x_k ∈ interior {z : E | h z ≠ ⊤})
    (hxk1 : x_k1 ∈ interior {z : E | h z ≠ ⊤})
    (hmin : IsMinOn (bpgmSubprobObj h g f L x_k) (interior {z : E | h z ≠ ⊤}) x_k1) :
    g x_k1 ≠ ⊤ ∧ -(gradient (fun z ↦ (f z).toReal) x_k +
      L • (gradient (fun z ↦ (h z).toReal) x_k1 - gradient (fun z ↦ (h z).toReal) x_k)) ∈
        subdifferential (innerₗ E) g x_k1 := by
  let C := interior {z : E | h z ≠ ⊤}
  let gf_k := gradient (fun z ↦ (f z).toReal) x_k; let gh_k := gradient (fun z ↦ (h z).toReal) x_k
  let t : E := gh_k - (1 / L) • gf_k; let lam : ℝ := 1 / L; have hlam : 0 < lam := by positivity
  let ψ : E → EReal := fun z ↦ ((lam : EReal) * g z + h z) + ((innerₗ E z (-t) + 0 : ℝ) : EReal)
  have hlamg := hg.smul_pos hlam; obtain ⟨x₀, hx₀g, hx₀h⟩ := hg_dom
  have hx₀_lamg : (lam : EReal) * g x₀ ≠ ⊤ := coe_mul_ne_top_of_ne hx₀g (hg.ne_bot x₀)
  have hψ_g0 : InGamma0 ψ :=
    (hlamg.add_of_exists_ne_top hh ⟨x₀, hx₀_lamg, interior_subset hx₀h⟩).add_affine (-t) 0
  let c : ℝ := ⟪gh_k, x_k⟫_ℝ - lam * ⟪gf_k, x_k⟫_ℝ - (h x_k).toReal
  have hdh_k := Optimization.differentiableAt_toReal_of_isLegendre hh hleg x_k hxk
  have hrel : ∀ z ∈ C, (lam : EReal) * bpgmSubprobObj h g f L x_k z = ψ z + (c : EReal) := by
    intro z hz; have hzh : h z ≠ ⊤ := interior_subset hz
    have hr : lam * (⟪gf_k, z - x_k⟫_ℝ + L * Optimization.erealBregmanDiv h z x_k) =
        (h z).toReal - ⟪t, z⟫_ℝ + c := by
      rw [Optimization.erealBregmanDiv_eq_inner hdh_k z]
      simp only [lam, t, gh_k, gf_k, inner_sub_left, inner_sub_right, real_inner_smul_left, c]
      field_simp [hL.ne']; ring
    rcases eq_or_ne (g z) ⊤ with hgt | hgf
    · simp only [bpgmSubprobObj, hgt, ψ]; rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.coe_mul_top_of_pos hlam, EReal.top_add_of_ne_bot (hh.ne_bot z),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · simp only [bpgmSubprobObj, ψ, innerₗ_apply_apply, inner_neg_right, add_zero, c]
      rw [← EReal.coe_toReal hgf (hg.ne_bot z), ← EReal.coe_toReal hzh (hh.ne_bot z),
        ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_eq_coe_iff, real_inner_comm t z]; linarith
  have hmin_ψ : IsMinOn ψ C x_k1 := fun z hz ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hmin hz) (EReal.coe_nonneg.mpr hlam.le)
    rw [hrel x_k1 hxk1, hrel z hz] at h1
    exact (EReal.addLECancellable_coe c).add_le_add_iff_right.mp h1
  have hψ_fin : ψ x_k1 ≠ ⊤ := ne_top_of_le_ne_top
    (EReal.add_ne_top (EReal.add_ne_top hx₀_lamg (interior_subset hx₀h)) (EReal.coe_ne_top _))
    (hmin_ψ hx₀h)
  have ht_sub : t ∈ subdifferential (innerₗ E) ((fun z ↦ (lam : EReal) * g z) + h) x_k1 := by
    have h0 : (0 : E) ∈ subdifferential (innerₗ E) (fun z ↦
        ((fun w ↦ (lam : EReal) * g w) + h) z + ((innerₗ E z (-t) + 0 : ℝ) : EReal)) x_k1 := by
      rw [TauCeti.mem_subdifferential_iff]; refine ⟨hψ_g0.ne_bot x_k1, hψ_fin, fun z ↦ ?_⟩
      have hz := isMinOn_univ_of_isMinOn_open hψ_g0 isOpen_interior hxk1 hψ_fin hmin_ψ (mem_univ z)
      change ((fun w ↦ (lam : EReal) * g w) + h) x_k1 + ((innerₗ E x_k1 (-t) + 0 : ℝ) : EReal) ≤
        ((fun w ↦ (lam : EReal) * g w) + h) z + ((innerₗ E z (-t) + 0 : ℝ) : EReal) at hz
      simpa only [map_zero, EReal.coe_zero, add_zero] using hz
    simpa only [sub_neg_eq_add, zero_add] using
      (TauCeti.mem_subdifferential_add_affine_iff (innerₗ E) (-t) 0).mp h0
  have hqual : ∃ z₀ : E, (lam : EReal) * g z₀ ≠ ⊤ ∧ h z₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, h w ≤ (M : EReal) := by
    refine ⟨x₀, hx₀_lamg, interior_subset hx₀h, (h x₀).toReal + 1, ?_⟩
    have hc := ((TauCeti.convexOn_toReal hh.convex_epigraph hh.ne_bot).continuousOn_interior
      ).continuousAt (isOpen_interior.mem_nhds hx₀h)
    filter_upwards [isOpen_interior.mem_nhds hx₀h,
      hc.eventually (gt_mem_nhds (lt_add_one (h x₀).toReal))] with w hw_i hw_lt
    rw [← EReal.coe_toReal (interior_subset hw_i) (hh.ne_bot w), EReal.coe_le_coe_iff]
    exact hw_lt.le
  rw [TauCeti.subdifferential_innerₗ_add_eq hlamg.convex_epigraph hh.convex_epigraph
    hlamg.ne_bot hh.ne_bot hqual x_k1] at ht_sub
  obtain ⟨p, hp, q, hq, hpq⟩ := ht_sub
  have hp_g : L • (t - gradient (fun z ↦ (h z).toReal) x_k1) ∈
      subdifferential (innerₗ E) g x_k1 := by
    have hpe : p = t - gradient (fun z ↦ (h z).toReal) x_k1 := by
      rw [← hpq,
        (Optimization.mem_subdifferential_iff_eq_gradient_of_isLegendre hh hleg hxk1).mp hq,
        add_sub_cancel_right]
    simpa only [lam, one_div, inv_inv] using (mem_subdifferential_smul_pos_iff hlam).mp (hpe ▸ hp)
  have hvec : L • (t - gradient (fun z ↦ (h z).toReal) x_k1) =
      -(gf_k + L • (gradient (fun z ↦ (h z).toReal) x_k1 - gh_k)) := by
    simp only [t, smul_sub, smul_smul, mul_one_div_cancel hL.ne', one_smul]; abel
  rw [hvec] at hp_g; exact ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hp_g, hp_g⟩
/-- Shifted Lyapunov potential $\widetilde{V}_k = \frac{k}{N}(F(x_k) - F(x_\star)) +
\frac{L}{N} D_h(x_\star, x_k)$ for `BPGM`. -/
noncomputable def bpgmLyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h g f : E → EReal) (L : ℝ) (N : ℕ) (x : ℕ → E) (x_ref : E) (k : ℕ) : ℝ :=
  ((k : ℝ) / (N : ℝ)) * (((f (x k)).toReal + (g (x k)).toReal) -
    ((f x_ref).toReal + (g x_ref).toReal)) +
    (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x k)
theorem bpgmLyapunov_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h g f : E → EReal) (L : ℝ) (N : ℕ) (x : ℕ → E) (x_ref : E) (k : ℕ) :
    bpgmLyapunov h g f L N x x_ref k =
      ((k : ℝ) / (N : ℝ)) * (((f (x k)).toReal + (g (x k)).toReal) -
        ((f x_ref).toReal + (g x_ref).toReal)) +
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x k) := rfl
@[simp] theorem bpgmLyapunov_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h g f : E → EReal) (L : ℝ) (N : ℕ) (x : ℕ → E) (x_ref : E) :
    bpgmLyapunov h g f L N x x_ref 0 =
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) := by simp [bpgmLyapunov_def]
/-- Exact BPGM Lyapunov step difference identity for $k = 0, \dots, N - 1$. -/
theorem bpgm_difference_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h g f : E → EReal} {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (x : ℕ → E) (x_ref : E) (k : ℕ)
    (hdh_k : DifferentiableAt ℝ (fun z ↦ (h z).toReal) (x k))
    (hdh_k1 : DifferentiableAt ℝ (fun z ↦ (h z).toReal) (x (k + 1)))
    (hdf_k : DifferentiableAt ℝ (fun z ↦ (f z).toReal) (x k))
    (hdf_k1 : DifferentiableAt ℝ (fun z ↦ (f z).toReal) (x (k + 1))) :
    let f_r : E → ℝ := fun z ↦ (f z).toReal; let g_r : E → ℝ := fun z ↦ (g z).toReal
    let h_r : E → ℝ := fun z ↦ (h z).toReal; let r_r : E → ℝ := fun z ↦ h_r z - (1 / L) * f_r z
    let ξ_k1 : E := -(gradient f_r (x k) + L • (gradient h_r (x (k + 1)) - gradient h_r (x k)))
    bpgmLyapunov h g f L N x x_ref k - bpgmLyapunov h g f L N x x_ref (k + 1) =
      -((k : ℝ) / (N : ℝ)) * bregmanConvGap f_r (gradient f_r) (x k) (x (k + 1)) -
      (1 / (N : ℝ)) * bregmanConvGap f_r (gradient f_r) x_ref (x k) -
      ((k : ℝ) / (N : ℝ)) * bregmanConvGap g_r (fun _ ↦ ξ_k1) (x k) (x (k + 1)) -
      (1 / (N : ℝ)) * bregmanConvGap g_r (fun _ ↦ ξ_k1) x_ref (x (k + 1)) -
      (L * (k : ℝ) / (N : ℝ)) * bregmanConvGap r_r (gradient r_r) (x k) (x (k + 1)) -
      (L * ((k : ℝ) + 1) / (N : ℝ)) * bregmanConvGap r_r (gradient r_r) (x (k + 1)) (x k) := by
  intro f_r g_r h_r r_r ξ_k1
  have hgr_k :=
    (hasGradientAt_sub_const_mul (1 / L) hdh_k.hasGradientAt hdf_k.hasGradientAt).gradient
  have hgr_k1 :=
    (hasGradientAt_sub_const_mul (1 / L) hdh_k1.hasGradientAt hdf_k1.hasGradientAt).gradient
  rw [bpgmLyapunov_def, bpgmLyapunov_def, Optimization.erealBregmanDiv_eq_inner hdh_k x_ref,
    Optimization.erealBregmanDiv_eq_inner hdh_k1 x_ref, bregmanConvGap_def, bregmanConvGap_def,
    bregmanConvGap_def, bregmanConvGap_def, bregmanConvGap_def, bregmanConvGap_def, hgr_k, hgr_k1]
  have hsp : ∀ v : E, ⟪v, x_ref - x k⟫_ℝ + ⟪v, x k - x (k + 1)⟫_ℝ = ⟪v, x_ref - x (k + 1)⟫_ℝ :=
    fun v ↦ by rw [← inner_add_right, sub_add_sub_cancel]
  simp only [ξ_k1, r_r, inner_neg_left, inner_add_left, inner_sub_left, real_inner_smul_left,
    show x (k + 1) - x k = -(x k - x (k + 1)) by abel, inner_neg_right]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  push_cast; field_simp [hL, hN0]; rw [← hsp (gradient f_r (x k)), ← hsp (gradient h_r (x k))]; ring
/-- Initial step (`k = 0`) specialization of `bpgm_difference_identity`. -/
theorem bpgm_difference_identity_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h g f : E → EReal} {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (x : ℕ → E) (x_ref : E)
    (hdh_0 : DifferentiableAt ℝ (fun z ↦ (h z).toReal) (x 0))
    (hdh_1 : DifferentiableAt ℝ (fun z ↦ (h z).toReal) (x 1))
    (hdf_0 : DifferentiableAt ℝ (fun z ↦ (f z).toReal) (x 0))
    (hdf_1 : DifferentiableAt ℝ (fun z ↦ (f z).toReal) (x 1)) :
    let f_r : E → ℝ := fun z ↦ (f z).toReal; let g_r : E → ℝ := fun z ↦ (g z).toReal
    let h_r : E → ℝ := fun z ↦ (h z).toReal; let r_r : E → ℝ := fun z ↦ h_r z - (1 / L) * f_r z
    let ξ_1 : E := -(gradient f_r (x 0) + L • (gradient h_r (x 1) - gradient h_r (x 0)))
    bpgmLyapunov h g f L N x x_ref 0 - bpgmLyapunov h g f L N x x_ref 1 =
      -(1 / (N : ℝ)) * bregmanConvGap f_r (gradient f_r) x_ref (x 0) -
      (1 / (N : ℝ)) * bregmanConvGap g_r (fun _ ↦ ξ_1) x_ref (x 1) -
      (L / (N : ℝ)) * bregmanConvGap r_r (gradient r_r) (x 1) (x 0) := by
  simpa using bpgm_difference_identity (g := g) hL hN x x_ref 0 hdh_0 hdh_1 hdf_0 hdf_1
private lemma sum_range_eq_Ico_one {N : ℕ} (hN : 1 ≤ N) (φ : ℕ → ℝ) (h0 : φ 0 = 0) :
    ∑ i ∈ Finset.range N, φ i = ∑ i ∈ Finset.Ico 1 N, φ i := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN, h0, zero_add]
/-- Full BPGM PEP certificate decomposing $F(x_N) - F(x_\star) - \frac{L}{N} D_h(x_\star, x_0)$
into the weighted sum of active convexity gaps. -/
theorem bpgm_full_pep_certificate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h g f : E → EReal} {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (x : ℕ → E) (x_ref : E) (hdh : ∀ k ≤ N, DifferentiableAt ℝ (fun z ↦ (h z).toReal) (x k))
    (hdf : ∀ k ≤ N, DifferentiableAt ℝ (fun z ↦ (f z).toReal) (x k)) :
    let f_r : E → ℝ := fun z ↦ (f z).toReal; let g_r : E → ℝ := fun z ↦ (g z).toReal
    let h_r : E → ℝ := fun z ↦ (h z).toReal; let r_r : E → ℝ := fun z ↦ h_r z - (1 / L) * f_r z
    let ξ : ℕ → E := fun j ↦
      -(gradient f_r (x (j - 1)) + L • (gradient h_r (x j) - gradient h_r (x (j - 1))))
    (f_r (x N) + g_r (x N)) - (f_r x_ref + g_r x_ref) -
        (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) =
      (∑ i ∈ Finset.Ico 1 N, ((i : ℝ) / (N : ℝ)) *
          bregmanConvGap f_r (gradient f_r) (x i) (x (i + 1))) +
      (∑ i ∈ Finset.range N, (1 / (N : ℝ)) * bregmanConvGap f_r (gradient f_r) x_ref (x i)) +
      (∑ i ∈ Finset.Ico 1 N, ((i : ℝ) / (N : ℝ)) *
          bregmanConvGap g_r (fun _ ↦ ξ (i + 1)) (x i) (x (i + 1))) +
      (∑ i ∈ Finset.Ico 1 (N + 1), (1 / (N : ℝ)) *
          bregmanConvGap g_r (fun _ ↦ ξ i) x_ref (x i)) +
      (∑ i ∈ Finset.Ico 1 N, (L * (i : ℝ) / (N : ℝ)) *
          bregmanConvGap r_r (gradient r_r) (x i) (x (i + 1))) +
      (∑ i ∈ Finset.Ico 1 (N + 1), (L * (i : ℝ) / (N : ℝ)) *
          bregmanConvGap r_r (gradient r_r) (x i) (x (i - 1))) +
      (L / (N : ℝ)) * bregmanConvGap h_r (gradient h_r) x_ref (x N) := by
  intro f_r g_r h_r r_r ξ; have hN0 : N ≠ 0 := by omega
  have htele := (Finset.sum_range_sub' (bpgmLyapunov h g f L N x x_ref) N).symm
  have hpt : ∀ k ∈ Finset.range N, bpgmLyapunov h g f L N x x_ref k -
      bpgmLyapunov h g f L N x x_ref (k + 1) =
      -((k : ℝ) / (N : ℝ) * bregmanConvGap f_r (gradient f_r) (x k) (x (k + 1))) -
      1 / (N : ℝ) * bregmanConvGap f_r (gradient f_r) x_ref (x k) -
      (k : ℝ) / (N : ℝ) * bregmanConvGap g_r (fun _ ↦ ξ (k + 1)) (x k) (x (k + 1)) -
      1 / (N : ℝ) * bregmanConvGap g_r (fun _ ↦ ξ (k + 1)) x_ref (x (k + 1)) -
      L * (k : ℝ) / (N : ℝ) * bregmanConvGap r_r (gradient r_r) (x k) (x (k + 1)) -
      L * ((k : ℝ) + 1) / (N : ℝ) * bregmanConvGap r_r (gradient r_r) (x (k + 1)) (x k) :=
    fun k hk ↦ by
      have hkN := Finset.mem_range.mp hk
      simpa only [ξ, Nat.add_sub_cancel, neg_mul] using bpgm_difference_identity (g := g) (N := N)
        hL hN0 x x_ref k (hdh k hkN.le) (hdh (k + 1) hkN) (hdf k hkN.le) (hdf (k + 1) hkN)
  rw [Finset.sum_congr rfl hpt] at htele
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at htele
  rw [sum_range_eq_Ico_one hN (fun i ↦ (i : ℝ) / (N : ℝ) * bregmanConvGap f_r (gradient f_r)
        (x i) (x (i + 1))) (by simp),
    sum_range_eq_Ico_one hN (fun i ↦ (i : ℝ) / (N : ℝ) * bregmanConvGap g_r (fun _ ↦ ξ (i + 1))
        (x i) (x (i + 1))) (by simp),
    sum_range_eq_Ico_one hN (fun i ↦ L * (i : ℝ) / (N : ℝ) * bregmanConvGap r_r (gradient r_r)
        (x i) (x (i + 1))) (by simp)] at htele
  have hs_g : (∑ i ∈ Finset.range N, (1 / (N : ℝ)) * bregmanConvGap g_r (fun _ ↦ ξ (i + 1))
      x_ref (x (i + 1))) = ∑ i ∈ Finset.Ico 1 (N + 1), (1 / (N : ℝ)) *
      bregmanConvGap g_r (fun _ ↦ ξ i) x_ref (x i) :=
    (Finset.range_eq_Ico N).symm ▸ Finset.sum_Ico_add' (f := fun i : ℕ ↦ (1 / (N : ℝ)) *
      bregmanConvGap g_r (fun _ ↦ ξ i) x_ref (x i)) 0 N 1
  have hs_r : (∑ i ∈ Finset.range N, (L * ((i : ℝ) + 1) / (N : ℝ)) *
      bregmanConvGap r_r (gradient r_r) (x (i + 1)) (x i)) = ∑ i ∈ Finset.Ico 1 (N + 1),
      (L * (i : ℝ) / (N : ℝ)) * bregmanConvGap r_r (gradient r_r) (x i) (x (i - 1)) := by
    rw [Finset.range_eq_Ico]; exact (Finset.sum_congr rfl fun i _ ↦ by simp).trans
      (Finset.sum_Ico_add' (f := fun i : ℕ ↦ (L * (i : ℝ) / (N : ℝ)) *
        bregmanConvGap r_r (gradient r_r) (x i) (x (i - 1))) 0 N 1)
  have hVN : bpgmLyapunov h g f L N x x_ref N = ((f_r (x N) + g_r (x N)) -
      (f_r x_ref + g_r x_ref)) + (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x N) := by
    rw [bpgmLyapunov_def, div_self (Nat.cast_ne_zero.mpr hN0), one_mul]
  have hdivN : (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x N) =
      -((L / (N : ℝ)) * bregmanConvGap h_r (gradient h_r) x_ref (x N)) := by
    have hg := bregmanConvGap_h_eq_neg_erealBregmanDiv (h := h) (x := x_ref) (hdh N le_rfl)
    change bregmanConvGap h_r (gradient h_r) x_ref (x N) =
      -Optimization.erealBregmanDiv h x_ref (x N) at hg; rw [hg]; ring
  rw [hs_g, hs_r, bpgmLyapunov_zero, hVN, hdivN] at htele; linarith
/-- Gram-matrix trace reformulation of the full BPGM PEP certificate using `Matrix.gram ℝ`,
`bpgmPCols`, and `bpgmConvMat`. -/
theorem bpgm_full_pep_certificate_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h g f : E → EReal} {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (x : ℕ → E) (x_ref : E) (hdh : ∀ k ≤ N, DifferentiableAt ℝ (fun z ↦ (h z).toReal) (x k))
    (hdf : ∀ k ≤ N, DifferentiableAt ℝ (fun z ↦ (f z).toReal) (x k)) :
    let f_r : E → ℝ := fun z ↦ (f z).toReal; let g_r : E → ℝ := fun z ↦ (g z).toReal
    let h_r : E → ℝ := fun z ↦ (h z).toReal; let r_r : E → ℝ := fun z ↦ h_r z - (1 / L) * f_r z
    let xFin : Fin (N + 2) → E := fun i ↦ if i.1 ≤ N then x i.1 else x_ref
    let gfFin : Fin (N + 1) → E := fun i ↦ gradient f_r (x i.1)
    let ghFin : Fin (N + 1) → E := fun i ↦ gradient h_r (x i.1)
    let P := bpgmPCols N xFin gfFin ghFin; let G := Matrix.gram ℝ P
    let xV : ℕ → Fin (3 * N + 4) → ℝ := fun k ↦
      if hk : k ≤ N then bpgmXVec N ⟨k, by omega⟩ else bpgmXVec N ⟨N + 1, by omega⟩
    let gfV : ℕ → Fin (3 * N + 4) → ℝ := fun k ↦ bpgmGradFVec N ⟨min k N, by omega⟩
    let ghV : ℕ → Fin (3 * N + 4) → ℝ := fun k ↦ bpgmGradHVec N ⟨min k N, by omega⟩
    let grV : ℕ → Fin (3 * N + 4) → ℝ := fun k ↦ bpgmGradRVec N L ⟨min k N, by omega⟩
    let ggV : ℕ → Fin (3 * N + 4) → ℝ := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ N then bpgmSubgGVec N L ⟨k - 1, by omega⟩ else 0
    (f_r (x N) + g_r (x N)) - (f_r x_ref + g_r x_ref) - (L / (N : ℝ)) *
        (h_r x_ref - h_r (x 0) - (G * bpgmConvMat (ghV 0) (xV (N + 1)) (xV 0)).trace) =
      (∑ i ∈ Finset.Ico 1 N, ((i : ℝ) / (N : ℝ)) * (f_r (x (i + 1)) - f_r (x i) +
          (G * bpgmConvMat (gfV (i + 1)) (xV i) (xV (i + 1))).trace)) +
      (∑ i ∈ Finset.range N, (1 / (N : ℝ)) * (f_r (x i) - f_r x_ref +
          (G * bpgmConvMat (gfV i) (xV (N + 1)) (xV i)).trace)) +
      (∑ i ∈ Finset.Ico 1 N, ((i : ℝ) / (N : ℝ)) * (g_r (x (i + 1)) - g_r (x i) +
          (G * bpgmConvMat (ggV (i + 1)) (xV i) (xV (i + 1))).trace)) +
      (∑ i ∈ Finset.Ico 1 (N + 1), (1 / (N : ℝ)) * (g_r (x i) - g_r x_ref +
          (G * bpgmConvMat (ggV i) (xV (N + 1)) (xV i)).trace)) +
      (∑ i ∈ Finset.Ico 1 N, (L * (i : ℝ) / (N : ℝ)) * (r_r (x (i + 1)) - r_r (x i) +
          (G * bpgmConvMat (grV (i + 1)) (xV i) (xV (i + 1))).trace)) +
      (∑ i ∈ Finset.Ico 1 (N + 1), (L * (i : ℝ) / (N : ℝ)) * (r_r (x (i - 1)) - r_r (x i) +
          (G * bpgmConvMat (grV (i - 1)) (xV i) (xV (i - 1))).trace)) +
      (L / (N : ℝ)) *
        (h_r (x N) - h_r x_ref + (G * bpgmConvMat (ghV N) (xV (N + 1)) (xV N)).trace) := by
  intro f_r g_r h_r r_r xFin gfFin ghFin P G xV gfV ghV grV ggV
  have hxV : ∀ k ≤ N, evalCols P (xV k) = x k := fun k hk ↦ by
    simp only [xV, dite_eq_left hk, P, evalCols_bpgmXVec, xFin, ite_eq_left hk]
  have hxR : evalCols P (xV (N + 1)) = x_ref := by
    simp only [xV, dite_eq_right (show ¬ N + 1 ≤ N by omega), P, evalCols_bpgmXVec, xFin,
      ite_eq_right (show ¬ N + 1 ≤ N by omega)]
  have hgfV : ∀ k ≤ N, evalCols P (gfV k) = gradient f_r (x k) := fun k hk ↦ by
    simp only [gfV, P, evalCols_bpgmGradFVec, gfFin, min_eq_left hk]
  have hghV : ∀ k ≤ N, evalCols P (ghV k) = gradient h_r (x k) := fun k hk ↦ by
    simp only [ghV, P, evalCols_bpgmGradHVec, ghFin, min_eq_left hk]
  have hgrV : ∀ k ≤ N, evalCols P (grV k) = gradient r_r (x k) := fun k hk ↦ by
    simp only [grV, P, evalCols_bpgmGradRVec, gfFin, ghFin, min_eq_left hk]
    exact (hasGradientAt_sub_const_mul (1 / L) (hdh k hk).hasGradientAt
      (hdf k hk).hasGradientAt).gradient.symm
  have hggV : ∀ j, 1 ≤ j → j ≤ N → evalCols P (ggV j) =
      -(gradient f_r (x (j - 1)) + L • (gradient h_r (x j) - gradient h_r (x (j - 1)))) :=
    fun j hj1 hjN ↦ by
      simp only [ggV, dite_eq_left (⟨hj1, hjN⟩ : 1 ≤ j ∧ j ≤ N), P, evalCols_bpgmSubgGVec,
        gfFin, ghFin, Fin.val_castSucc, Fin.val_succ, show j - 1 + 1 = j by omega]; module
  rw [show h_r x_ref - h_r (x 0) - (G * bpgmConvMat (ghV 0) (xV (N + 1)) (xV 0)).trace =
      Optimization.erealBregmanDiv h x_ref (x 0) by
    rw [Optimization.erealBregmanDiv_eq_inner (hdh 0 (Nat.zero_le N)) x_ref,
      trace_gram_mul_bpgmConvMat, hghV 0 (Nat.zero_le N), hxR, hxV 0 (Nat.zero_le N)],
    show (G * bpgmConvMat (ghV N) (xV (N + 1)) (xV N)).trace = ⟪gradient h_r (x N), x_ref - x N⟫_ℝ
      by rw [trace_gram_mul_bpgmConvMat, hghV N le_rfl, hxR, hxV N le_rfl]]
  refine (bpgm_full_pep_certificate (g := g) hL hN x x_ref hdh hdf).trans ?_
  simp only [bregmanConvGap_def]; refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·)
    (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_) rfl <;>
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    try (have hN' := (Finset.mem_Ico.mp hi).2)
    try (have hN' := Finset.mem_range.mp hi)
    simp only [G, trace_gram_mul_bpgmConvMat]
    first
    | rw [hgfV (i + 1) hN', hxV i hN'.le, hxV (i + 1) hN']
      | rw [hgfV i hN'.le, hxR, hxV i hN'.le]
      | rw [hggV (i + 1) (by omega) hN', hxV i hN'.le, hxV (i + 1) hN', Nat.add_sub_cancel]
      | (obtain ⟨hi1, _⟩ := Finset.mem_Ico.mp hi; rw [hggV i hi1 (by omega), hxR, hxV i (by omega)])
      | rw [hgrV (i + 1) hN', hxV i hN'.le, hxV (i + 1) hN']
      | rw [hgrV (i - 1) (by omega), hxV i (by omega), hxV (i - 1) (by omega)]
/-- Convergence rate and monotone Lyapunov descent for `BPGM` in first-order optimality form. -/
theorem bpgm_lyapunov_of_optimality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h g f : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hg : InGamma0 g) (hf_bot : ∀ z : E, f z ≠ ⊥)
    (hf_conv : ConvexOn ℝ {z : E | f z ≠ ⊤} (fun z ↦ (f z).toReal))
    (hf_dom : interior {z : E | h z ≠ ⊤} ⊆ {z : E | f z ≠ ⊤})
    (hf_diff : ∀ z ∈ interior {w : E | h w ≠ ⊤}, DifferentiableAt ℝ (fun w ↦ (f w).toReal) z)
    {L : ℝ} (hL : 0 < L) (hr_conv : ConvexOn ℝ (interior {z : E | h z ≠ ⊤})
      (fun z ↦ (h z).toReal - (1 / L) * (f z).toReal))
    {N : ℕ} (hN : 1 ≤ N) (x : ℕ → E) (x_ref : E) (hx0 : x 0 ∈ interior {z : E | h z ≠ ⊤})
    (hstep : ∀ k < N, x (k + 1) ∈ interior {z : E | h z ≠ ⊤} ∧
      -(gradient (fun z ↦ (f z).toReal) (x k) + L • (gradient (fun z ↦ (h z).toReal) (x (k + 1)) -
        gradient (fun z ↦ (h z).toReal) (x k))) ∈ subdifferential (innerₗ E) g (x (k + 1)))
    (hx_ref_f : f x_ref ≠ ⊤) (hx_ref_g : g x_ref ≠ ⊤) (hx_ref_h : h x_ref ≠ ⊤) :
    (∀ k < N, bpgmLyapunov h g f L N x x_ref (k + 1) ≤ bpgmLyapunov h g f L N x x_ref k) ∧
    (∀ i j, i ≤ j → j ≤ N →
      bpgmLyapunov h g f L N x x_ref j ≤ bpgmLyapunov h g f L N x x_ref i) ∧
    bpgmLyapunov h g f L N x x_ref 0 =
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) ∧
    f (x N) + g (x N) ≤ (f x_ref + g x_ref) +
      (((L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) : ℝ) : EReal) ∧
    ((f (x N)).toReal + (g (x N)).toReal) - ((f x_ref).toReal + (g x_ref).toReal) ≤
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) := by
  let f_r : E → ℝ := fun z ↦ (f z).toReal; let g_r : E → ℝ := fun z ↦ (g z).toReal
  let h_r : E → ℝ := fun z ↦ (h z).toReal; let r_r : E → ℝ := fun z ↦ h_r z - (1 / L) * f_r z
  have hx_mem : ∀ k ≤ N, x k ∈ interior {z : E | h z ≠ ⊤} := fun k hk ↦ by
    cases k with | zero => exact hx0 | succ m => exact (hstep m hk).1
  have hdh : ∀ k ≤ N, DifferentiableAt ℝ h_r (x k) := fun k hk ↦
    Optimization.differentiableAt_toReal_of_isLegendre hh hleg (x k) (hx_mem k hk)
  have hdf : ∀ k ≤ N, DifferentiableAt ℝ f_r (x k) := fun k hk ↦ hf_diff (x k) (hx_mem k hk)
  have hp : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 0 → 0 ≤ -(a * b) :=
    fun ha hb ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha hb)
  have hstep_le : ∀ k < N, bpgmLyapunov h g f L N x x_ref (k + 1) ≤
      bpgmLyapunov h g f L N x x_ref k := fun k hk ↦ by
    have hgr : ∀ j (hj : j ≤ N), HasGradientAt r_r (gradient r_r (x j)) (x j) := fun j hj ↦
      (hasGradientAt_sub_const_mul (1 / L) (hdh j hj).hasGradientAt
        (hdf j hj).hasGradientAt).differentiableAt.hasGradientAt
    have hf0 := bregmanConvGap_le_zero_of_convexOn_hasGradientAt hf_conv hx_ref_f
      (hf_dom (hx_mem k hk.le)) (hdf k hk.le).hasGradientAt
    have hg0 := bregmanConvGap_le_zero_of_mem_subdifferential (hstep k hk).2 hx_ref_g
      (fun _ ↦ -(gradient f_r (x k) + L • (gradient h_r (x (k + 1)) - gradient h_r (x k)))) rfl
    have hr0 := bregmanConvGap_le_zero_of_convexOn_hasGradientAt hr_conv
      (hx_mem (k + 1) hk) (hx_mem k hk.le) (hgr k hk.le)
    cases k with
    | zero =>
      have h0 := bpgm_difference_identity_zero (g := g) (N := N) hL.ne' (by omega) x x_ref
        (hdh 0 (Nat.zero_le N)) (hdh 1 hN) (hdf 0 (Nat.zero_le N)) (hdf 1 hN)
      dsimp only [f_r, g_r, h_r, r_r] at *; simp only [zero_add, neg_mul] at h0 hg0 hr0 ⊢
      rw [← sub_nonneg, h0]; linarith [hp (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) hf0,
        hp (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) hg0,
        hp (by positivity : (0 : ℝ) ≤ L / (N : ℝ)) hr0]
    | succ m =>
      have hid := bpgm_difference_identity (g := g) (N := N) hL.ne' (by omega) x x_ref (m + 1)
        (hdh (m + 1) hk.le) (hdh (m + 2) hk) (hdf (m + 1) hk.le) (hdf (m + 2) hk)
      have hfs := bregmanConvGap_le_zero_of_convexOn_hasGradientAt hf_conv
        (hf_dom (hx_mem (m + 1) hk.le)) (hf_dom (hx_mem (m + 2) hk)) (hdf (m + 2) hk).hasGradientAt
      have hgs := bregmanConvGap_le_zero_of_mem_subdifferential (hstep (m + 1) hk).2
        (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (hstep m (by omega)).2)
        (fun _ ↦ -(gradient f_r (x (m + 1)) + L • (gradient h_r (x (m + 2)) -
          gradient h_r (x (m + 1))))) rfl
      have hrs := bregmanConvGap_le_zero_of_convexOn_hasGradientAt hr_conv
        (hx_mem (m + 1) hk.le) (hx_mem (m + 2) hk) (hgr (m + 2) hk)
      dsimp only [f_r, g_r, h_r, r_r] at *
      simp only [show m + 1 + 1 = m + 2 by omega, neg_mul] at hg0 hr0 hid hgs ⊢
      rw [← sub_nonneg, hid]
      linarith [hp (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ)) hfs,
        hp (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) hf0,
        hp (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ)) hgs,
        hp (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) hg0,
        hp (by positivity : (0 : ℝ) ≤ L * ((m + 1 : ℕ) : ℝ) / (N : ℝ)) hrs,
        hp (by positivity : (0 : ℝ) ≤ L * (((m + 1 : ℕ) : ℝ) + 1) / (N : ℝ)) hr0]
  have hmono : ∀ i j, i ≤ j → j ≤ N →
      bpgmLyapunov h g f L N x x_ref j ≤ bpgmLyapunov h g f L N x x_ref i := fun i j hij hj ↦ by
    induction hij with
    | refl => exact le_rfl | @step m _ ih => exact (hstep_le m (by omega)).trans (ih (by omega))
  have hVN := hmono 0 N (Nat.zero_le N) le_rfl
  rw [bpgmLyapunov_def, div_self (Nat.cast_ne_zero.mpr (by omega)), one_mul] at hVN
  have hnn : 0 ≤ (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x N) :=
    mul_nonneg (by positivity)
      (Optimization.erealBregmanDiv_nonneg_of_isLegendre hh hleg hx_ref_h (hx_mem N le_rfl))
  have hreal : ((f (x N)).toReal + (g (x N)).toReal) - ((f x_ref).toReal + (g x_ref).toReal) ≤
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) :=
    by linarith [bpgmLyapunov_zero h g f L N x x_ref]
  have hgN_top : g (x N) ≠ ⊤ := by
    have hsub := (hstep (N - 1) (Nat.sub_lt hN zero_lt_one)).2
    rw [Nat.sub_add_cancel hN] at hsub
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hsub
  have hereal : f (x N) + g (x N) ≤ (f x_ref + g x_ref) +
      (((L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) : ℝ) : EReal) := by
    rw [← EReal.coe_toReal (hf_dom (hx_mem N le_rfl)) (hf_bot (x N)),
      ← EReal.coe_toReal hgN_top (hg.ne_bot (x N)), ← EReal.coe_toReal hx_ref_f (hf_bot x_ref),
      ← EReal.coe_toReal hx_ref_g (hg.ne_bot x_ref), ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  exact ⟨hstep_le, hmono, bpgmLyapunov_zero h g f L N x x_ref, hereal, hreal⟩
/-- Convergence rate and monotone Lyapunov descent for `BPGM` under subproblem minimizer
selection over $C = \mathrm{int}(\mathrm{dom}\,h)$. -/
theorem bpgm_lyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h g f : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hg : InGamma0 g) (hg_dom : ({z : E | g z ≠ ⊤} ∩ interior {z : E | h z ≠ ⊤}).Nonempty)
    (hf_bot : ∀ z : E, f z ≠ ⊥) (hf_conv : ConvexOn ℝ {z : E | f z ≠ ⊤} (fun z ↦ (f z).toReal))
    (hf_dom : interior {z : E | h z ≠ ⊤} ⊆ {z : E | f z ≠ ⊤})
    (hf_diff : ∀ z ∈ interior {w : E | h w ≠ ⊤}, DifferentiableAt ℝ (fun w ↦ (f w).toReal) z)
    {L : ℝ} (hL : 0 < L) (hr_conv : ConvexOn ℝ (interior {z : E | h z ≠ ⊤})
      (fun z ↦ (h z).toReal - (1 / L) * (f z).toReal))
    {N : ℕ} (hN : 1 ≤ N) (x : ℕ → E) (x_ref : E) (hx0 : x 0 ∈ interior {z : E | h z ≠ ⊤})
    (hmin : ∀ k < N, x (k + 1) ∈ interior {z : E | h z ≠ ⊤} ∧
      IsMinOn (bpgmSubprobObj h g f L (x k)) (interior {z : E | h z ≠ ⊤}) (x (k + 1)))
    (hx_ref_f : f x_ref ≠ ⊤) (hx_ref_g : g x_ref ≠ ⊤) (hx_ref_h : h x_ref ≠ ⊤) :
    (∀ k < N, bpgmLyapunov h g f L N x x_ref (k + 1) ≤ bpgmLyapunov h g f L N x x_ref k) ∧
    (∀ i j, i ≤ j → j ≤ N →
      bpgmLyapunov h g f L N x x_ref j ≤ bpgmLyapunov h g f L N x x_ref i) ∧
    bpgmLyapunov h g f L N x x_ref 0 =
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) ∧
    f (x N) + g (x N) ≤ (f x_ref + g x_ref) +
      (((L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) : ℝ) : EReal) ∧
    ((f (x N)).toReal + (g (x N)).toReal) - ((f x_ref).toReal + (g x_ref).toReal) ≤
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) := by
  have hx_mem : ∀ k ≤ N, x k ∈ interior {z : E | h z ≠ ⊤} := fun k hk ↦ by
    cases k with | zero => exact hx0 | succ m => exact (hmin m hk).1
  exact bpgm_lyapunov_of_optimality hh hleg hg hf_bot hf_conv hf_dom hf_diff hL hr_conv hN x
    x_ref hx0 (fun k hk ↦ ⟨(hmin k hk).1, (bpgm_subdiff_of_isMinOn hh hleg hg hg_dom hL
      (hx_mem k hk.le) (hmin k hk).1 (hmin k hk).2).2⟩) hx_ref_f hx_ref_g hx_ref_h
end BPGMTheory
/-! ### Section 3: Specializations to BGD and BPPM -/
section BGDAndBPPM
/-- Subproblem objective for `BGD`:
$y \mapsto \langle \nabla f(x_k), y - x_k \rangle + L D_h(y, x_k)$. -/
noncomputable def bgdSubprobObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h f : E → EReal) (L : ℝ) (x_k y : E) : ℝ :=
  ⟪gradient (fun z ↦ (f z).toReal) x_k, y - x_k⟫_ℝ + L * Optimization.erealBregmanDiv h y x_k
/-- Shifted Lyapunov potential $\widetilde{V}_k = \frac{k}{N}(f(x_k) - f(x_\star)) +
\frac{L}{N} D_h(x_\star, x_k)$ for `BGD`. -/
noncomputable def bgdLyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h f : E → EReal) (L : ℝ) (N : ℕ) (x : ℕ → E) (x_ref : E) (k : ℕ) : ℝ :=
  ((k : ℝ) / (N : ℝ)) * ((f (x k)).toReal - (f x_ref).toReal) +
    (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x k)
/-- Equivalence between `BGD` subproblem minimization on $C$ and the mirror gradient relation
$\nabla f(x_k) + L(\nabla h(x_{k+1}) - \nabla h(x_k)) = 0$. -/
theorem bgd_step_iff_grad_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h f : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    {L : ℝ} (hL : 0 < L) {x_k x_k1 : E} (hxk : x_k ∈ interior {z : E | h z ≠ ⊤})
    (hxk1 : x_k1 ∈ interior {z : E | h z ≠ ⊤}) :
    IsMinOn (bgdSubprobObj h f L x_k) (interior {z : E | h z ≠ ⊤}) x_k1 ↔
      gradient (fun z ↦ (f z).toReal) x_k +
        L • (gradient (fun z ↦ (h z).toReal) x_k1 - gradient (fun z ↦ (h z).toReal) x_k) = 0 := by
  constructor
  · intro hmin
    have hs := (bpgm_subdiff_of_isMinOn hh hleg VariationalAnalysis.inGamma0_const_zero
      ⟨x_k, EReal.zero_ne_top, hxk⟩ hL hxk hxk1 (fun y hy ↦ by
        simp only [bpgmSubprobObj, zero_add, EReal.coe_le_coe_iff]; exact hmin hy)).2
    rwa [VariationalAnalysis.subdifferential_const_zero, mem_singleton_iff, neg_eq_zero] at hs
  · intro hg y hy
    have h3 := Optimization.erealBregmanDiv_three_point
      (Optimization.differentiableAt_toReal_of_isLegendre hh hleg x_k1 hxk1)
      (Optimization.differentiableAt_toReal_of_isLegendre hh hleg x_k hxk) y
    have hnn := Optimization.erealBregmanDiv_nonneg_of_isLegendre hh hleg (interior_subset hy) hxk1
    have hg' := eq_neg_of_add_eq_zero_left hg
    simp only [bgdSubprobObj, Set.mem_ofPred_eq]
    rw [show y - x_k = (y - x_k1) + (x_k1 - x_k) by abel, inner_add_right, hg']
    simp only [inner_neg_left, real_inner_smul_left, h3]; nlinarith
/-- Monotone Lyapunov descent and $O(L / N)$ convergence rate for `BGD` (minimizer form). -/
theorem bgd_lyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h f : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hf_bot : ∀ z : E, f z ≠ ⊥) (hf_conv : ConvexOn ℝ {z : E | f z ≠ ⊤} (fun z ↦ (f z).toReal))
    (hf_dom : interior {z : E | h z ≠ ⊤} ⊆ {z : E | f z ≠ ⊤})
    (hf_diff : ∀ z ∈ interior {w : E | h w ≠ ⊤}, DifferentiableAt ℝ (fun w ↦ (f w).toReal) z)
    {L : ℝ} (hL : 0 < L) (hr_conv : ConvexOn ℝ (interior {z : E | h z ≠ ⊤})
      (fun z ↦ (h z).toReal - (1 / L) * (f z).toReal))
    {N : ℕ} (hN : 1 ≤ N) (x : ℕ → E) (x_ref : E) (hx0 : x 0 ∈ interior {z : E | h z ≠ ⊤})
    (hmin : ∀ k < N, x (k + 1) ∈ interior {z : E | h z ≠ ⊤} ∧
      IsMinOn (bgdSubprobObj h f L (x k)) (interior {z : E | h z ≠ ⊤}) (x (k + 1)))
    (hx_ref_f : f x_ref ≠ ⊤) (hx_ref_h : h x_ref ≠ ⊤) :
    (∀ k < N, bgdLyapunov h f L N x x_ref (k + 1) ≤ bgdLyapunov h f L N x x_ref k) ∧
    (∀ i j, i ≤ j → j ≤ N → bgdLyapunov h f L N x x_ref j ≤ bgdLyapunov h f L N x x_ref i) ∧
    f (x N) ≤ f x_ref + (((L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) : ℝ) : EReal) ∧
    (f (x N)).toReal - (f x_ref).toReal ≤
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) := by
  have hV : ∀ k, bpgmLyapunov h (fun _ ↦ (0 : EReal)) f L N x x_ref k =
      bgdLyapunov h f L N x x_ref k := fun k ↦ by simp [bpgmLyapunov_def, bgdLyapunov]
  have hr := bpgm_lyapunov hh hleg VariationalAnalysis.inGamma0_const_zero
    ⟨x 0, EReal.zero_ne_top, hx0⟩ hf_bot hf_conv hf_dom hf_diff hL hr_conv hN x x_ref hx0
    (fun k hk ↦ ⟨(hmin k hk).1, fun y hy ↦ by
      simp only [bpgmSubprobObj_def, zero_add, EReal.coe_le_coe_iff]; exact (hmin k hk).2 hy⟩)
    hx_ref_f EReal.zero_ne_top hx_ref_h
  exact ⟨fun k hk ↦ by simpa only [hV] using hr.1 k hk,
    fun i j hij hj ↦ by simpa only [hV] using hr.2.1 i j hij hj,
    by simpa only [add_zero] using hr.2.2.2.1,
    by simpa only [EReal.toReal_zero, add_zero] using hr.2.2.2.2⟩
/-- Monotone Lyapunov descent and $O(L / N)$ convergence rate for `BGD` (gradient equality form). -/
theorem bgd_lyapunov_of_grad_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h f : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hf_bot : ∀ z : E, f z ≠ ⊥) (hf_conv : ConvexOn ℝ {z : E | f z ≠ ⊤} (fun z ↦ (f z).toReal))
    (hf_dom : interior {z : E | h z ≠ ⊤} ⊆ {z : E | f z ≠ ⊤})
    (hf_diff : ∀ z ∈ interior {w : E | h w ≠ ⊤}, DifferentiableAt ℝ (fun w ↦ (f w).toReal) z)
    {L : ℝ} (hL : 0 < L) (hr_conv : ConvexOn ℝ (interior {z : E | h z ≠ ⊤})
      (fun z ↦ (h z).toReal - (1 / L) * (f z).toReal))
    {N : ℕ} (hN : 1 ≤ N) (x : ℕ → E) (x_ref : E) (hx0 : x 0 ∈ interior {z : E | h z ≠ ⊤})
    (hstep : ∀ k < N, x (k + 1) ∈ interior {z : E | h z ≠ ⊤} ∧
      gradient (fun z ↦ (f z).toReal) (x k) + L • (gradient (fun z ↦ (h z).toReal) (x (k + 1)) -
        gradient (fun z ↦ (h z).toReal) (x k)) = 0)
    (hx_ref_f : f x_ref ≠ ⊤) (hx_ref_h : h x_ref ≠ ⊤) :
    (∀ k < N, bgdLyapunov h f L N x x_ref (k + 1) ≤ bgdLyapunov h f L N x x_ref k) ∧
    (∀ i j, i ≤ j → j ≤ N → bgdLyapunov h f L N x x_ref j ≤ bgdLyapunov h f L N x x_ref i) ∧
    f (x N) ≤ f x_ref + (((L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) : ℝ) : EReal) ∧
    (f (x N)).toReal - (f x_ref).toReal ≤
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) := by
  have hx_mem : ∀ k ≤ N, x k ∈ interior {z : E | h z ≠ ⊤} := fun k hk ↦ by
    cases k with | zero => exact hx0 | succ m => exact (hstep m hk).1
  exact bgd_lyapunov hh hleg hf_bot hf_conv hf_dom hf_diff hL hr_conv hN x x_ref hx0
    (fun k hk ↦ ⟨(hstep k hk).1, (bgd_step_iff_grad_eq hh hleg hL (hx_mem k hk.le)
      (hstep k hk).1).mpr (hstep k hk).2⟩) hx_ref_f hx_ref_h
/-- Subproblem objective for `BPPM`: $y \mapsto g(y) + L D_h(y, x_k)$. -/
noncomputable def bppmSubprobObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h g : E → EReal) (L : ℝ) (x_k y : E) : EReal :=
  g y + ((L * Optimization.erealBregmanDiv h y x_k : ℝ) : EReal)
/-- Shifted Lyapunov potential $\widetilde{V}_k = \frac{k}{N}(g(x_k) - g(x_\star)) +
\frac{L}{N} D_h(x_\star, x_k)$ for `BPPM`. -/
noncomputable def bppmLyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h g : E → EReal) (L : ℝ) (N : ℕ) (x : ℕ → E) (x_ref : E) (k : ℕ) : ℝ :=
  ((k : ℝ) / (N : ℝ)) * ((g (x k)).toReal - (g x_ref).toReal) +
    (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x k)
private lemma bppm_f_zero_setup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → EReal} (hh : InGamma0 h) (L : ℝ) :
    ConvexOn ℝ (Set.ofPred fun _ : E ↦ (0 : EReal) ≠ ⊤) (fun _ ↦ ((0 : EReal)).toReal) ∧
    (∀ z : E, gradient (fun _ : E ↦ ((0 : EReal)).toReal) z = 0) ∧
    ConvexOn ℝ (interior {z : E | h z ≠ ⊤})
      (fun z ↦ (h z).toReal - (1 / L) * ((0 : EReal)).toReal) := by
  refine ⟨?_, fun _ ↦ by simp, ?_⟩
  · rw [eq_univ_of_forall (s := Set.ofPred fun _ : E ↦ (0 : EReal) ≠ ⊤) fun _ ↦ EReal.zero_ne_top]
    simpa only [EReal.toReal_zero] using convexOn_const (0 : ℝ) convex_univ
  · have hD := TauCeti.convex_setOf_ne_top hh.convex_epigraph
    simpa only [EReal.toReal_zero, mul_zero, sub_zero] using
      (TauCeti.convexOn_toReal hh.convex_epigraph hh.ne_bot).subset interior_subset hD.interior
/-- Monotone Lyapunov descent and $O(L / N)$ convergence rate for `BPPM` (minimizer form). -/
theorem bppm_lyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h g : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hg : InGamma0 g) (hg_dom : ({z : E | g z ≠ ⊤} ∩ interior {z : E | h z ≠ ⊤}).Nonempty)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (x : ℕ → E) (x_ref : E)
    (hx0 : x 0 ∈ interior {z : E | h z ≠ ⊤})
    (hmin : ∀ k < N, x (k + 1) ∈ interior {z : E | h z ≠ ⊤} ∧
      IsMinOn (bppmSubprobObj h g L (x k)) (interior {z : E | h z ≠ ⊤}) (x (k + 1)))
    (hx_ref_g : g x_ref ≠ ⊤) (hx_ref_h : h x_ref ≠ ⊤) :
    (∀ k < N, bppmLyapunov h g L N x x_ref (k + 1) ≤ bppmLyapunov h g L N x x_ref k) ∧
    (∀ i j, i ≤ j → j ≤ N → bppmLyapunov h g L N x x_ref j ≤ bppmLyapunov h g L N x x_ref i) ∧
    g (x N) ≤ g x_ref + (((L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) : ℝ) : EReal) ∧
    (g (x N)).toReal - (g x_ref).toReal ≤
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) := by
  have hV : ∀ k, bpgmLyapunov h g (fun _ ↦ (0 : EReal)) L N x x_ref k =
      bppmLyapunov h g L N x x_ref k := fun k ↦ by simp [bpgmLyapunov_def, bppmLyapunov]
  obtain ⟨hfc, hg0, hrc⟩ := bppm_f_zero_setup hh L
  have hr := bpgm_lyapunov (f := fun _ ↦ (0 : EReal)) hh hleg hg hg_dom (fun _ ↦ EReal.zero_ne_bot)
    hfc (fun _ _ ↦ EReal.zero_ne_top) (fun _ _ ↦ differentiableAt_const _) hL hrc hN x x_ref hx0
    (fun k hk ↦ ⟨(hmin k hk).1, fun y hy ↦ by
      simpa only [bpgmSubprobObj_def, bppmSubprobObj, hg0, inner_zero_left, zero_add] using
        (hmin k hk).2 hy⟩) EReal.zero_ne_top hx_ref_g hx_ref_h
  exact ⟨fun k hk ↦ by simpa only [hV] using hr.1 k hk,
    fun i j hij hj ↦ by simpa only [hV] using hr.2.1 i j hij hj,
    by simpa only [zero_add] using hr.2.2.2.1,
    by simpa only [EReal.toReal_zero, zero_add] using hr.2.2.2.2⟩
/-- Monotone Lyapunov descent and $O(L / N)$ convergence rate for `BPPM` (optimality form). -/
theorem bppm_lyapunov_of_optimality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h g : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hg : InGamma0 g) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (x : ℕ → E) (x_ref : E)
    (hx0 : x 0 ∈ interior {z : E | h z ≠ ⊤})
    (hstep : ∀ k < N, x (k + 1) ∈ interior {z : E | h z ≠ ⊤} ∧
      -(L • (gradient (fun z ↦ (h z).toReal) (x (k + 1)) -
          gradient (fun z ↦ (h z).toReal) (x k))) ∈ subdifferential (innerₗ E) g (x (k + 1)))
    (hx_ref_g : g x_ref ≠ ⊤) (hx_ref_h : h x_ref ≠ ⊤) :
    (∀ k < N, bppmLyapunov h g L N x x_ref (k + 1) ≤ bppmLyapunov h g L N x x_ref k) ∧
    (∀ i j, i ≤ j → j ≤ N → bppmLyapunov h g L N x x_ref j ≤ bppmLyapunov h g L N x x_ref i) ∧
    g (x N) ≤ g x_ref + (((L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) : ℝ) : EReal) ∧
    (g (x N)).toReal - (g x_ref).toReal ≤
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref (x 0) := by
  have hV : ∀ k, bpgmLyapunov h g (fun _ ↦ (0 : EReal)) L N x x_ref k =
      bppmLyapunov h g L N x x_ref k := fun k ↦ by simp [bpgmLyapunov_def, bppmLyapunov]
  obtain ⟨hfc, hg0, hrc⟩ := bppm_f_zero_setup hh L
  have hr := bpgm_lyapunov_of_optimality (f := fun _ ↦ (0 : EReal)) hh hleg hg
    (fun _ ↦ EReal.zero_ne_bot) hfc (fun _ _ ↦ EReal.zero_ne_top)
    (fun _ _ ↦ differentiableAt_const _) hL hrc hN x x_ref hx0
    (fun k hk ↦ ⟨(hstep k hk).1, by simpa only [hg0, zero_add] using (hstep k hk).2⟩)
    EReal.zero_ne_top hx_ref_g hx_ref_h
  exact ⟨fun k hk ↦ by simpa only [hV] using hr.1 k hk,
    fun i j hij hj ↦ by simpa only [hV] using hr.2.1 i j hij hj,
    by simpa only [zero_add] using hr.2.2.2.1,
    by simpa only [EReal.toReal_zero, zero_add] using hr.2.2.2.2⟩
/-- Canonical `BPPM` iterate sequence generated by `Optimization.legendreProx h g (1 / L)`. -/
noncomputable def bppmIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h g : E → EReal) (L : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => Optimization.legendreProx h g (1 / L) (bppmIter h g L x₀ k)
theorem bppmIter_mem_interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h g : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hsup : IsSupercoercive h) (hg : InGamma0 g)
    (hg_dom : ({z : E | g z ≠ ⊤} ∩ interior {z : E | h z ≠ ⊤}).Nonempty)
    {L : ℝ} (hL : 0 < L) {x₀ : E} (hx₀ : x₀ ∈ interior {z : E | h z ≠ ⊤}) (k : ℕ) :
    bppmIter h g L x₀ k ∈ interior {z : E | h z ≠ ⊤} := by
  induction k with
  | zero => exact hx₀
  | succ _ ih =>
      exact Optimization.legendreProx_mem_interior hh hleg hsup hg hg_dom ih (by positivity)
theorem bppmIter_isMinOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h g : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hsup : IsSupercoercive h) (hg : InGamma0 g)
    (hg_dom : ({z : E | g z ≠ ⊤} ∩ interior {z : E | h z ≠ ⊤}).Nonempty)
    {L : ℝ} (hL : 0 < L) {x₀ : E} (hx₀ : x₀ ∈ interior {z : E | h z ≠ ⊤}) (k : ℕ) :
    IsMinOn (bppmSubprobObj h g L (bppmIter h g L x₀ k)) (interior {z : E | h z ≠ ⊤})
      (bppmIter h g L x₀ (k + 1)) := by
  have hm := Optimization.isMinOn_legendreProx hh hleg hsup hg hg_dom
    (bppmIter_mem_interior hh hleg hsup hg hg_dom hL hx₀ k) (by positivity : 0 < 1 / L)
  rw [show ((1 / L)⁻¹ : ℝ) = L by simp] at hm; intro _ hy; exact hm (interior_subset hy)
/-- `BPPM` convergence rate and Lyapunov monotonicity along `Optimization.legendreProx`. -/
theorem bppm_lyapunov_legendreProx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h g : E → EReal} (hh : InGamma0 h) (hleg : IsLegendre h)
    (hsup : IsSupercoercive h) (hg : InGamma0 g)
    (hg_dom : ({z : E | g z ≠ ⊤} ∩ interior {z : E | h z ≠ ⊤}).Nonempty)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {x₀ x_ref : E}
    (hx₀ : x₀ ∈ interior {z : E | h z ≠ ⊤}) (hx_ref_g : g x_ref ≠ ⊤) (hx_ref_h : h x_ref ≠ ⊤) :
    (∀ k < N, bppmLyapunov h g L N (bppmIter h g L x₀) x_ref (k + 1) ≤
      bppmLyapunov h g L N (bppmIter h g L x₀) x_ref k) ∧
    (∀ i j, i ≤ j → j ≤ N → bppmLyapunov h g L N (bppmIter h g L x₀) x_ref j ≤
      bppmLyapunov h g L N (bppmIter h g L x₀) x_ref i) ∧
    g (bppmIter h g L x₀ N) ≤ g x_ref +
      (((L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref x₀ : ℝ) : EReal) ∧
    (g (bppmIter h g L x₀ N)).toReal - (g x_ref).toReal ≤
      (L / (N : ℝ)) * Optimization.erealBregmanDiv h x_ref x₀ :=
  bppm_lyapunov hh hleg hg hg_dom hL hN (bppmIter h g L x₀) x_ref hx₀
    (fun k _ ↦ ⟨bppmIter_mem_interior hh hleg hsup hg hg_dom hL hx₀ (k + 1),
      bppmIter_isMinOn hh hleg hsup hg hg_dom hL hx₀ k⟩) hx_ref_g hx_ref_h
end BGDAndBPPM

/-! ### Section 4: Tightness of the BPPM Rate -/

section BPPMTightness

/-- Smoothed absolute value $s_\delta(x)$. -/
noncomputable def smoothedAbs (δ x : ℝ) : ℝ :=
  if |x| ≤ δ then x ^ 2 / (2 * δ) + δ / 2 else |x|
/-- Derivative of `smoothedAbs δ` at `x`. -/
noncomputable def smoothedAbsDeriv (δ x : ℝ) : ℝ :=
  if |x| ≤ δ then x / δ else if 0 < x then 1 else -1
private lemma smoothedAbsDeriv_eq_max_min {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothedAbsDeriv δ x = max (-1 : ℝ) (min 1 (x / δ)) := by
  rw [smoothedAbsDeriv]; split_ifs with h1 h2
  · obtain ⟨ha, hb⟩ := abs_le.mp h1
    rw [min_eq_right ((div_le_iff₀ hδ).mpr (by linarith)),
      max_eq_right ((le_div_iff₀ hδ).mpr (by linarith))]
  · rw [abs_le] at h1; push Not at h1
    rw [min_eq_left ((one_le_div hδ).mpr (h1 (by linarith)).le), max_eq_right (by norm_num)]
  · rw [abs_le] at h1; push Not at h1
    have : x < -δ := by by_contra hc; exact absurd (h1 (by linarith)) (by linarith)
    rw [min_eq_right ((div_le_one hδ).mpr (by linarith)),
      max_eq_left ((div_le_iff₀ hδ).mpr (by linarith))]
private lemma smoothedAbs_eq_neg {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ -δ) : smoothedAbs δ x = -x := by
  rw [smoothedAbs]; split_ifs with h
  · rw [abs_le] at h; rw [show x = -δ by linarith]; field_simp [hδ.ne']; ring
  · exact abs_of_neg (by linarith)
private lemma smoothedAbs_eq_pos {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : smoothedAbs δ x = x := by
  rw [smoothedAbs]; split_ifs with h
  · rw [abs_le] at h; rw [show x = δ by linarith]; field_simp [hδ.ne']; ring
  · exact abs_of_pos (by linarith)
private lemma smoothedAbsDeriv_eq_neg {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ -δ) :
    smoothedAbsDeriv δ x = -1 := by
  rw [smoothedAbsDeriv_eq_max_min hδ, min_eq_right ((div_le_one hδ).mpr (by linarith)),
    max_eq_left ((div_le_iff₀ hδ).mpr (by linarith))]
private lemma smoothedAbsDeriv_eq_pos {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    smoothedAbsDeriv δ x = 1 := by
  rw [smoothedAbsDeriv_eq_max_min hδ, min_eq_left ((one_le_div hδ).mpr hx),
    max_eq_right (by norm_num)]
private lemma monotone_smoothedAbsDeriv {δ : ℝ} (hδ : 0 < δ) : Monotone (smoothedAbsDeriv δ) :=
  fun _ _ hxy ↦ by
    simp only [smoothedAbsDeriv_eq_max_min hδ]
    exact max_le_max_left (-1) (min_le_min_left 1 (div_le_div_of_nonneg_right hxy hδ.le))
private lemma hasDerivAt_smoothedAbs {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothedAbs δ) (smoothedAbsDeriv δ x) x := by
  have hq0 : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * δ) + δ / 2) (t / δ) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).div_const (2 * δ)).add_const (δ / 2) using 1
    push_cast; field_simp [hδ.ne']
  have glue : ∀ {f : ℝ → ℝ} {a d : ℝ}, HasDerivWithinAt f d (Iic a) a →
      HasDerivWithinAt f d (Ici a) a → HasDerivAt f d a := fun hL hR ↦
    hasDerivWithinAt_univ.mp ((hL.union hR).congr_set (by rw [Iic_union_Ici]))
  rcases lt_trichotomy x (-δ) with hlt | hx_neg | hgt_neg
  · rw [smoothedAbsDeriv_eq_neg hδ hlt.le]
    exact (hasDerivAt_neg x).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hlt)
      fun _ ht ↦ smoothedAbs_eq_neg hδ (Set.mem_Iio.mp ht).le)
  · rw [hx_neg, smoothedAbsDeriv_eq_neg hδ le_rfl]
    refine glue ((hasDerivAt_neg (-δ)).hasDerivWithinAt.congr_of_mem
      (fun _ ht ↦ smoothedAbs_eq_neg hδ ht) self_mem_Iic) ?_
    rw [← hasDerivWithinAt_inter (Iio_mem_nhds (neg_lt_zero.mpr hδ))]
    have hq : HasDerivWithinAt (fun u ↦ u ^ 2 / (2 * δ) + δ / 2) (-1) (Ici (-δ) ∩ Iio 0) (-δ) := by
      convert (hq0 (-δ)).hasDerivWithinAt (s := Ici (-δ) ∩ Iio 0) using 1; field_simp [hδ.ne']
    exact hq.congr_of_mem (fun t ht ↦ by
      rw [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio] at ht
      rw [smoothedAbs, ite_eq_left (abs_le.mpr ⟨ht.1, by linarith⟩)])
      ⟨self_mem_Ici, neg_lt_zero.mpr hδ⟩
  · rcases lt_trichotomy x δ with hlt_pos | hx_pos | hgt_pos
    · rw [smoothedAbsDeriv, ite_eq_left (abs_le.mpr ⟨hgt_neg.le, hlt_pos.le⟩)]
      exact (hq0 x).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds hgt_neg hlt_pos) fun _ ⟨h1, h2⟩ ↦ by
          rw [smoothedAbs, ite_eq_left (abs_le.mpr ⟨h1.le, h2.le⟩)])
    · rw [hx_pos, smoothedAbsDeriv_eq_pos hδ le_rfl]
      refine glue ?_ ((hasDerivAt_id δ).hasDerivWithinAt.congr_of_mem
        (fun _ ht ↦ smoothedAbs_eq_pos hδ ht) self_mem_Ici)
      rw [← hasDerivWithinAt_inter (Ioi_mem_nhds hδ)]
      have hq : HasDerivWithinAt (fun u ↦ u ^ 2 / (2 * δ) + δ / 2) 1 (Iic δ ∩ Ioi 0) δ := by
        convert (hq0 δ).hasDerivWithinAt (s := Iic δ ∩ Ioi 0) using 1; field_simp [hδ.ne']
      exact hq.congr_of_mem (fun t ht ↦ by
        rw [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi] at ht
        rw [smoothedAbs, ite_eq_left (abs_le.mpr ⟨by linarith, ht.1⟩)]) ⟨self_mem_Iic, hδ⟩
    · rw [smoothedAbsDeriv_eq_pos hδ hgt_pos.le]
      exact (hasDerivAt_id x).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioi_mem_nhds hgt_pos) fun _ ht ↦ smoothedAbs_eq_pos hδ (Set.mem_Ioi.mp ht).le)
/-- Auxiliary $C^1$ convex kernel $\widetilde{h}_\delta(x) = \frac{N}{2}(s_\delta(x+1) +
s_\delta(x-1) - 2) + s_\delta(x)$. -/
noncomputable def tightHTilde (N : ℕ) (δ x : ℝ) : ℝ :=
  (N : ℝ) / 2 * smoothedAbs δ (x + 1) + smoothedAbs δ x + (N : ℝ) / 2 * smoothedAbs δ (x - 1) - N
/-- Derivative $\widetilde{h}_\delta'(x)$ of `tightHTilde`. -/
noncomputable def tightHTildeDeriv (N : ℕ) (δ x : ℝ) : ℝ :=
  (N : ℝ) / 2 * smoothedAbsDeriv δ (x + 1) + smoothedAbsDeriv δ x +
    (N : ℝ) / 2 * smoothedAbsDeriv δ (x - 1)
private lemma hasDerivAt_tightHTilde (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (x : ℝ) :
    HasDerivAt (tightHTilde N δ) (tightHTildeDeriv N δ x) x := by
  have h1 := ((hasDerivAt_smoothedAbs hδ0 (x + 1)).comp x
    ((hasDerivAt_id x).add_const 1)).const_mul ((N : ℝ) / 2)
  have h2 := ((hasDerivAt_smoothedAbs hδ0 (x - 1)).comp x
    ((hasDerivAt_id x).sub_const 1)).const_mul ((N : ℝ) / 2)
  convert ((h1.add (hasDerivAt_smoothedAbs hδ0 x)).add h2).sub_const (N : ℝ) using 1
  · ext t; simp [tightHTilde]
  · simp [tightHTildeDeriv]
private lemma monotone_tightHTildeDeriv (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) :
    Monotone (tightHTildeDeriv N δ) := fun x y hxy ↦ by
  have hm := monotone_smoothedAbsDeriv hδ0
  have h1 := mul_le_mul_of_nonneg_left (hm (show x + 1 ≤ y + 1 by linarith))
    (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
  have h3 := mul_le_mul_of_nonneg_left (hm (show x - 1 ≤ y - 1 by linarith))
    (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
  have h2 := hm hxy; simp only [tightHTildeDeriv]; linarith
/-- 1D strongly convex kernel $h_\delta(x) = \frac{1}{L}(\widetilde{h}_\delta(x) +
\frac{\delta}{2} x^2)$. -/
noncomputable def tightH1D (N : ℕ) (L δ x : ℝ) : ℝ :=
  (1 / L) * (tightHTilde N δ x + (δ / 2) * x ^ 2)
/-- Derivative of `tightH1D N L δ`. -/
noncomputable def tightH1DDeriv (N : ℕ) (L δ x : ℝ) : ℝ :=
  (1 / L) * (tightHTildeDeriv N δ x + δ * x)
private lemma hasDerivAt_tightH1D (N : ℕ) (L : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (x : ℝ) :
    HasDerivAt (tightH1D N L δ) (tightH1DDeriv N L δ x) x := by
  have hq : HasDerivAt (fun u : ℝ ↦ (δ / 2) * u ^ 2) (δ * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (δ / 2) using 1; push_cast; ring
  exact ((hasDerivAt_tightHTilde N hδ0 x).add hq).const_mul (1 / L)
private lemma tightH1DDeriv_affine_branch (N : ℕ) {L δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {x : ℝ} (hx1 : -1 - δ ≤ x) (hx2 : x ≤ -1 + δ) :
    tightH1DDeriv N L δ x = (1 / L) * (-(N + 2 : ℝ) / 2 + (N : ℝ) / (2 * δ) * (x + 1) + δ * x) := by
  have habs : |x + 1| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [tightH1DDeriv, tightHTildeDeriv, smoothedAbsDeriv_eq_neg hδ0 (by linarith : x ≤ -δ),
    smoothedAbsDeriv_eq_neg hδ0 (by linarith : x - 1 ≤ -δ), smoothedAbsDeriv, ite_eq_left habs]
  congr 1; field_simp [hδ0.ne']; ring
/-- $d$-dimensional proximable objective
$\widehat{g}(z) = |z_0| + \frac{1}{2} \sum_{j \ne 0} z_j^2$. -/
noncomputable def tightG (d : ℕ) (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |z ⟨0, hd⟩| + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (z j) ^ 2
theorem tightG_def (d : ℕ) (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    tightG d hd z = |z ⟨0, hd⟩| + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (z j) ^ 2 := rfl
/-- $d$-dimensional Legendre kernel
$\widehat{h}(z) = h_\delta(z_0) + \frac{1}{2L}\sum_{j \ne 0} z_j^2$. -/
noncomputable def tightH (N d : ℕ) (hd : 1 ≤ d) (L δ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  tightH1D N L δ (z ⟨0, hd⟩) + (1 / (2 * L)) * ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (z j) ^ 2
/-- Gradient vector field of `tightH N d hd L δ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def tightHGrad (N d : ℕ) (hd : 1 ≤ d) (L δ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / L) • z +
    EuclideanSpace.single ⟨0, hd⟩ (tightH1DDeriv N L δ (z ⟨0, hd⟩) - (1 / L) * z ⟨0, hd⟩)
private lemma sum_erase_sq_eq (d : ℕ) (i₀ : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ Finset.univ.erase i₀, (z j) ^ 2 = ‖z‖ ^ 2 - (z i₀) ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = ∑ j : Fin d, (z j) ^ 2 := EuclideanSpace.real_norm_sq_eq z
  linarith [Finset.add_sum_erase Finset.univ (fun j ↦ (z j) ^ 2) (Finset.mem_univ i₀)]
private lemma hasGradientAt_coord_comp {d : ℕ} (i₀ : Fin d) {φ : ℝ → ℝ} {dφ : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hφ : HasDerivAt φ dφ (z i₀)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) ↦ φ (w i₀))
      (EuclideanSpace.single i₀ dφ) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hφ.hasFDerivAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt).congr_fderiv ?_
  ext v; simp [EuclideanSpace.inner_single_left, mul_comm]
private lemma hasGradientAt_tightH (N d : ℕ) (hd : 1 ≤ d) {L δ : ℝ} (hδ0 : 0 < δ)
    (z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (tightH N d hd L δ) (tightHGrad N d hd L δ z) z := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [show tightH N d hd L δ = fun w ↦
      (tightH1D N L δ (w i₀) - (1 / (2 * L)) * (w i₀) ^ 2) + (1 / (2 * L)) * ‖w‖ ^ 2 by
    ext w; rw [tightH, sum_erase_sq_eq d i₀ w]; ring]
  have h1 : HasDerivAt (fun t : ℝ ↦ tightH1D N L δ t - (1 / (2 * L)) * t ^ 2)
      (tightH1DDeriv N L δ (z i₀) - (1 / L) * (z i₀)) (z i₀) := by
    have hsq : HasDerivAt (fun t : ℝ ↦ (1 / (2 * L)) * t ^ 2) ((1 / L) * (z i₀)) (z i₀) := by
      convert (hasDerivAt_pow 2 (z i₀)).const_mul (1 / (2 * L)) using 1; push_cast; ring
    exact (hasDerivAt_tightH1D N L hδ0 (z i₀)).sub hsq
  have h2 : HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / (2 * L)) * ‖w‖ ^ 2)
      ((1 / L) • z) z := by
    convert TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin d)) (1 / L) 0 z
      using 1; ext w; ring
  rw [show tightHGrad N d hd L δ z =
    EuclideanSpace.single i₀ (tightH1DDeriv N L δ (z i₀) - (1 / L) * z i₀) + (1 / L) • z by
    simp [tightHGrad, i₀, add_comm]]
  exact hasGradientAt_add' (hasGradientAt_coord_comp i₀ h1) h2
private lemma strongConvexOn_tightH (N d : ℕ) (hd : 1 ≤ d) {L δ : ℝ} (hL : 0 < L)
    (hδ0 : 0 < δ) : StrongConvexOn univ (min (δ / L) (1 / L)) (tightH N d hd L δ) := by
  let i₀ : Fin d := ⟨0, hd⟩; let m : ℝ := min (δ / L) (1 / L)
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_tightH N d hd hδ0 z)]
  intro z _ w _
  have hdiff : tightHGrad N d hd L δ w - tightHGrad N d hd L δ z = (1 / L) • (w - z) +
      EuclideanSpace.single i₀ ((tightH1DDeriv N L δ (w i₀) -
        tightH1DDeriv N L δ (z i₀)) - (1 / L) * (w i₀ - z i₀)) := by
    simp only [tightHGrad, i₀]; ext j
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs <;> ring
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_left, conj_trivial]
  have h1d : (δ / L) * (w i₀ - z i₀) ^ 2 ≤
      (tightH1DDeriv N L δ (w i₀) - tightH1DDeriv N L δ (z i₀)) * (w i₀ - z i₀) := by
    have hm := monotone_tightHTildeDeriv N hδ0
    rw [show tightH1DDeriv N L δ (w i₀) - tightH1DDeriv N L δ (z i₀) = (1 / L) *
        (tightHTildeDeriv N δ (w i₀) - tightHTildeDeriv N δ (z i₀)) + (δ / L) * (w i₀ - z i₀) by
      simp only [tightH1DDeriv]; ring]
    rcases le_total (z i₀) (w i₀) with hzw | hwz
    · nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / L) (sub_nonneg.mpr (hm hzw)),
        sub_nonneg.mpr hzw]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 / L)
        (sub_nonpos.mpr (hm hwz)), sub_nonpos.mpr hwz]
  have htail : 0 ≤ ‖w - z‖ ^ 2 - (w i₀ - z i₀) ^ 2 := by
    rw [show w i₀ - z i₀ = (w - z) i₀ from rfl, ← sum_erase_sq_eq d i₀ (w - z)]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (δ / L) (1 / L)) (sq_nonneg (w i₀ - z i₀))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (δ / L) (1 / L)) htail
  change m * ‖w - z‖ ^ 2 ≤ _; rw [show (w - z) i₀ = w i₀ - z i₀ from rfl]; linarith
private lemma inGamma0_of_convexOn_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ) :
    InGamma0 (fun z ↦ (φ z : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous, ?_⟩
  intro ⟨x, _⟩ hx ⟨y, _⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_le_coe_iff]
    at hx hy ⊢
  have hc := hconv.2 (mem_univ x) (mem_univ y) ha hb hab; simp only [smul_eq_mul] at hc; nlinarith
private lemma inGamma0_tightH (N d : ℕ) (hd : 1 ≤ d) {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 < δ) :
    InGamma0 (fun z ↦ (tightH N d hd L δ z : EReal)) :=
  inGamma0_of_convexOn_continuous (strongConvexOn_zero.mp ((strongConvexOn_tightH N d hd hL
    hδ0).mono (lt_min (by positivity) (by positivity)).le)) (continuous_iff_continuousAt.mpr
      fun z ↦ (hasGradientAt_tightH N d hd (L := L) hδ0 z).continuousAt)
private lemma isLegendre_tightH (N d : ℕ) (hd : 1 ≤ d) {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 < δ) :
    IsLegendre (fun z ↦ (tightH N d hd L δ z : EReal)) := by
  let ω : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ (tightH N d hd L δ z : EReal)
  have hω := inGamma0_tightH N d hd hL hδ0
  have hm : 0 < min (δ / L) (1 / L) := lt_min (by positivity) (by positivity)
  refine ⟨⟨?_, fun x g₁ hg₁ g₂ hg₂ ↦ ?_⟩, ?_⟩
  · rw [eq_univ_of_forall (s := {z | ω z ≠ ⊤}) (fun _ ↦ EReal.coe_ne_top _), interior_univ]
    exact ⟨0, mem_univ 0⟩
  · have hdom : ∀ᶠ z in 𝓝 x, ω z ≠ ⊤ := Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
    have hd' := (hasGradientAt_tightH N d hd (L := L) hδ0 x).differentiableAt
    exact (TauCeti.gradient_toReal_eq_of_mem_subdifferential hg₁ hdom hd').symm.trans
      (TauCeti.gradient_toReal_eq_of_mem_subdifferential hg₂ hdom hd')
  · rw [hω.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential,
      hω.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn]
    intro s hs _; exact ((strongConvexOn_tightH N d hd hL hδ0).strictConvexOn hm).subset
      (subset_univ s) hs
private lemma isSupercoercive_tightH (N d : ℕ) (hd : 1 ≤ d) {L δ : ℝ} (hL : 0 < L)
    (hδ0 : 0 < δ) : IsSupercoercive (fun z ↦ (tightH N d hd L δ z : EReal)) := by
  let m : ℝ := min (δ / L) (1 / L); have hm : 0 < m := lt_min (by positivity) (by positivity)
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_tightH N d hd hδ0 z)).mp (strongConvexOn_tightH N d hd hL hδ0)
  let g0 := tightHGrad N d hd L δ 0; let c0 := tightH N d hd L δ 0
  intro M; refine ⟨max ((2 / m) * (M + ‖g0‖ + |c0|)) 1, fun z hz ↦ ?_⟩
  have h1 : 1 ≤ ‖z‖ := (le_max_right _ 1).trans hz
  have h2 : (2 / m) * (M + ‖g0‖ + |c0|) ≤ ‖z‖ := (le_max_left _ 1).trans hz
  have htz := htan 0 (mem_univ 0) z (mem_univ z); rw [sub_zero] at htz
  have hcs : -‖g0‖ * ‖z‖ ≤ ⟪g0, z⟫_ℝ := by linarith [(abs_le.mp (abs_real_inner_le_norm g0 z)).1]
  have hc0 : -|c0| ≤ c0 := neg_abs_le c0
  have hbd : M + ‖g0‖ + |c0| ≤ (m / 2) * ‖z‖ := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ m / 2)
    rwa [← mul_assoc, show (m / 2) * (2 / m) = 1 by field_simp [hm.ne'], one_mul] at this
  have h3 : (M + ‖g0‖ + |c0|) * ‖z‖ ≤ (m / 2) * ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h4 : |c0| ≤ |c0| * ‖z‖ := by nlinarith [abs_nonneg c0]
  have hq : M * ‖z‖ ≤ tightH N d hd L δ z := by dsimp only [c0, g0] at *; linarith
  simpa only [EReal.coe_le_coe_iff] using hq
private lemma convexOn_tightG (d : ℕ) (hd : 1 ≤ d) : ConvexOn ℝ univ (tightG d hd) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [tightG, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have habs : |a * x ⟨0, hd⟩ + b * y ⟨0, hd⟩| ≤ a * |x ⟨0, hd⟩| + b * |y ⟨0, hd⟩| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hsum : ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (a * x j + b * y j) ^ 2 ≤
      a * ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (x j) ^ 2 +
        b * ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (y j) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : a = 1 - b := by linarith
    nlinarith [mul_nonneg ha hb, sq_nonneg (x j - y j),
      show a * (x j) ^ 2 + b * (y j) ^ 2 - (a * x j + b * y j) ^ 2 = a * b * (x j - y j) ^ 2 by
        subst h1; ring]
  linarith
private lemma continuous_tightG (d : ℕ) (hd : 1 ≤ d) : Continuous (tightG d hd) := by
  rw [show tightG d hd = fun z ↦ |z ⟨0, hd⟩| + (1 / 2 : ℝ) * (‖z‖ ^ 2 - (z ⟨0, hd⟩) ^ 2) by
    ext z; rw [tightG, sum_erase_sq_eq d ⟨0, hd⟩ z]]
  have hp : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hd⟩ : Fin d)).continuous; fun_prop
/-- The lifted $d$-dimensional proximable objective `tightG d hd` belongs to $\Gamma_0$. -/
theorem inGamma0_tightG (d : ℕ) (hd : 1 ≤ d) : InGamma0 (fun z ↦ (tightG d hd z : EReal)) :=
  inGamma0_of_convexOn_continuous (convexOn_tightG d hd) (continuous_tightG d hd)
private lemma isMinOn_tightG_zero (d : ℕ) (hd : 1 ≤ d) : IsMinOn (tightG d hd) univ 0 :=
  fun z _ ↦ by
    change tightG d hd 0 ≤ tightG d hd z; rw [show tightG d hd 0 = 0 by simp [tightG], tightG]
    exact add_nonneg (abs_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
private lemma eq_zero_of_isMinOn_tightG (d : ℕ) (hd : 1 ≤ d) {y : EuclideanSpace ℝ (Fin d)}
    (hy : IsMinOn (tightG d hd) univ y) : y = 0 := by
  have hy0 : tightG d hd y ≤ 0 :=
    (show tightG d hd 0 = 0 by simp [tightG]) ▸ (hy (mem_univ 0) : tightG d hd y ≤ tightG d hd 0)
  have h1 : 0 ≤ |y ⟨0, hd⟩| := abs_nonneg _
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (y j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [tightG] at hy0; have hy_0 : y ⟨0, hd⟩ = 0 := abs_eq_zero.mp (by linarith)
  have hy_tail : ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (y j) ^ 2 = 0 := by linarith
  ext j; by_cases hj : j = ⟨0, hd⟩
  · subst hj; exact hy_0
  · exact sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i))
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).trans hy_tail.le) (sq_nonneg _))
/-- Explicit 1D BPPM trajectory coordinate $x_k = -1 - \delta + \frac{2\delta}{N + 2\delta^2} k$. -/
noncomputable def tightX1D (N : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  -1 - δ + (2 * δ / ((N : ℝ) + 2 * δ ^ 2)) * (k : ℝ)
/-- Explicit $d$-dimensional BPPM trajectory $z_k = (x_k, 0, \dots, 0)$. -/
noncomputable def tightTraj (N d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ (tightX1D N δ k)
private lemma tightX1D_mem_Icc (N : ℕ) (hN : 1 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) {k : ℕ} (hk : k ≤ N) :
    -1 - δ ≤ tightX1D N δ k ∧ tightX1D N δ k ≤ -1 + δ := by
  have hden : 0 < (N : ℝ) + 2 * δ ^ 2 := by positivity
  have hk_le : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
  have hstep_nn : 0 ≤ (2 * δ / ((N : ℝ) + 2 * δ ^ 2)) * (k : ℝ) := by positivity
  have hstep_le : (2 * δ / ((N : ℝ) + 2 * δ ^ 2)) * (k : ℝ) ≤ 2 * δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith [sq_pos_of_pos hδ0]
  simp only [tightX1D]; exact ⟨by linarith, by linarith⟩
private lemma tightH1DDeriv_tightX1D {N : ℕ} (hN : 1 ≤ N) {L δ : ℝ} (hL : L ≠ 0) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) {k : ℕ} (hk : k ≤ N) :
    L * tightH1DDeriv N L δ (tightX1D N δ k) = -((N : ℝ) + 1 - (k : ℝ)) - δ * (1 + δ) := by
  obtain ⟨h1, h2⟩ := tightX1D_mem_Icc N hN hδ0 hk
  rw [tightH1DDeriv_affine_branch N hδ0 hδ1 h1 h2]
  have hden : (N : ℝ) + 2 * δ ^ 2 ≠ 0 := by positivity
  simp only [tightX1D]; field_simp [hL, hδ0.ne', hden]; ring
private lemma gradient_tightH_single (N d : ℕ) (hd : 1 ≤ d) {L δ : ℝ} (hδ0 : 0 < δ) (t : ℝ) :
    gradient (tightH N d hd L δ) (EuclideanSpace.single ⟨0, hd⟩ t) =
      EuclideanSpace.single ⟨0, hd⟩ (tightH1DDeriv N L δ t) := by
  rw [(hasGradientAt_tightH N d hd hδ0 (EuclideanSpace.single ⟨0, hd⟩ t)).gradient]
  ext j; by_cases hj : j = ⟨0, hd⟩ <;> simp [tightHGrad, hj]
private lemma tightTraj_step_isMinOn {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) {L δ : ℝ}
    (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {k : ℕ} (hk : k < N) :
    IsMinOn (fun z ↦ tightG d hd z + L * bregmanDivergence (tightH N d hd L δ) z
        (tightTraj N d hd δ k)) univ (tightTraj N d hd δ (k + 1)) ∧
      ∀ y, IsMinOn (fun z ↦ tightG d hd z + L * bregmanDivergence (tightH N d hd L δ) z
        (tightTraj N d hd δ k)) univ y → y = tightTraj N d hd δ (k + 1) := by
  let h := tightH N d hd L δ; let xk := tightTraj N d hd δ k
  let xk1 := tightTraj N d hd δ (k + 1); let m : ℝ := min (δ / L) (1 / L)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have hdk := (hasGradientAt_tightH N d hd (L := L) hδ0 xk).differentiableAt
  have hdk1 := (hasGradientAt_tightH N d hd (L := L) hδ0 xk1).differentiableAt
  have hbd : ∀ y, (m / 2) * ‖y - xk1‖ ^ 2 ≤ bregmanDivergence h y xk1 := fun y ↦ by
    have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hasGradientAt_tightH N d hd (L := L) hδ0 z)).mp
      (strongConvexOn_tightH N d hd hL hδ0)
    change _ ≤ Optimization.erealBregmanDiv (fun z ↦ (h z : EReal)) y xk1
    rw [Optimization.erealBregmanDiv_eq_inner hdk1 y]; simp only [EReal.toReal_coe]
    rw [show (fun z ↦ h z) = h from rfl, (hasGradientAt_tightH N d hd (L := L) hδ0 xk1).gradient]
    linarith [htan xk1 (mem_univ _) y (mem_univ _)]
  have hgrad : L • (gradient h xk1 - gradient h xk) = EuclideanSpace.single ⟨0, hd⟩ 1 := by
    have h1 := tightH1DDeriv_tightX1D hN hL.ne' hδ0 hδ1 hk.le
    have h2 := tightH1DDeriv_tightX1D hN hL.ne' hδ0 hδ1 hk
    dsimp only [h, xk, xk1, tightTraj]
    rw [gradient_tightH_single N d hd hδ0, gradient_tightH_single N d hd hδ0]
    ext j; by_cases hj : j = ⟨0, hd⟩
    · subst hj; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul]; rw [mul_sub, h2, h1]; push_cast; ring
    · simp [hj]
  have hdiff : ∀ y, (tightG d hd y + L * bregmanDivergence h y xk) -
      (tightG d hd xk1 + L * bregmanDivergence h xk1 xk) =
      (|y ⟨0, hd⟩| + y ⟨0, hd⟩) + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (y j) ^ 2 +
        L * bregmanDivergence h y xk1 := fun y ↦ by
    have h3 : bregmanDivergence h y xk - bregmanDivergence h xk1 xk =
        bregmanDivergence h y xk1 + ⟪gradient h xk1 - gradient h xk, y - xk1⟫_ℝ := by
      change Optimization.erealBregmanDiv (fun z ↦ (h z : EReal)) y xk -
          Optimization.erealBregmanDiv (fun z ↦ (h z : EReal)) xk1 xk =
        Optimization.erealBregmanDiv (fun z ↦ (h z : EReal)) y xk1 + _
      rw [Optimization.erealBregmanDiv_eq_inner hdk y,
        Optimization.erealBregmanDiv_eq_inner hdk xk1,
        Optimization.erealBregmanDiv_eq_inner hdk1 y]; simp only [EReal.toReal_coe]
      rw [show (fun z ↦ h z) = h from rfl]; simp only [inner_sub_left, inner_sub_right]; ring
    have hin : L * ⟪gradient h xk1 - gradient h xk, y - xk1⟫_ℝ =
        y ⟨0, hd⟩ - tightX1D N δ (k + 1) := by
      rw [← real_inner_smul_left, hgrad, EuclideanSpace.inner_single_left, conj_trivial]
      simp [xk1, tightTraj]
    have hx1 : tightX1D N δ (k + 1) < 0 := by linarith [(tightX1D_mem_Icc N hN hδ0 hk).2]
    have ht0 : ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (xk1 j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [xk1, tightTraj, (Finset.mem_erase.mp hj).1]
    have hgx1 : tightG d hd xk1 = -tightX1D N δ (k + 1) := by
      rw [tightG, ht0, mul_zero, add_zero]; simp [xk1, tightTraj, abs_of_neg hx1]
    have hmul := congr_arg (L * ·) h3
    rw [mul_sub, mul_add, hin] at hmul; rw [tightG, hgx1]; linarith
  have htail : ∀ y : EuclideanSpace ℝ (Fin d),
      0 ≤ (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (y j) ^ 2 :=
    fun _ ↦ mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨fun y _ ↦ ?_, fun y hy ↦ ?_⟩
  · have := hdiff y; have := neg_le_abs (y ⟨0, hd⟩); have := htail y
    have := mul_nonneg hL.le ((mul_nonneg (by positivity : 0 ≤ m / 2)
      (sq_nonneg ‖y - xk1‖)).trans (hbd y))
    change tightG d hd xk1 + L * bregmanDivergence h xk1 xk ≤ _; linarith
  · have hle : tightG d hd y + L * bregmanDivergence h y xk ≤
        tightG d hd xk1 + L * bregmanDivergence h xk1 xk := hy (mem_univ xk1)
    have h0 := hdiff y; have := neg_le_abs (y ⟨0, hd⟩); have := htail y
    have hsq : ‖y - xk1‖ ^ 2 ≤ 0 := (mul_le_mul_iff_of_pos_left (by positivity :
      0 < L * (m / 2))).mp (by nlinarith [hbd y])
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
private lemma tightG_tightTraj_N_sub_zero {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : tightG d hd (tightTraj N d hd δ N) - tightG d hd 0 =
      1 + δ - (2 * δ * (N : ℝ)) / ((N : ℝ) + 2 * δ ^ 2) := by
  have hxN : tightX1D N δ N < 0 := by linarith [(tightX1D_mem_Icc N hN hδ0 le_rfl).2]
  have ht0 : ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (tightTraj N d hd δ N j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [tightTraj, (Finset.mem_erase.mp hj).1]
  rw [show tightG d hd 0 = 0 by simp [tightG], sub_zero, tightG, ht0, mul_zero, add_zero,
    show tightTraj N d hd δ N ⟨0, hd⟩ = tightX1D N δ N by simp [tightTraj],
    abs_of_neg hxN, tightX1D]; ring
private lemma bregmanDivergence_tightH_zero_init {N d : ℕ} (hd : 1 ≤ d) {L δ : ℝ}
    (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    bregmanDivergence (tightH N d hd L δ) 0 (tightTraj N d hd δ 0) =
      (1 / L) * ((N : ℝ) + δ + δ ^ 2 + δ ^ 3 / 2) := by
  have hx0 : tightX1D N δ 0 = -1 - δ := by simp [tightX1D]
  have ht0 : tightHTilde N δ 0 = δ / 2 := by
    rw [tightHTilde, zero_add, zero_sub, smoothedAbs_eq_pos hδ0 (by linarith : (1 : ℝ) ≥ δ),
      smoothedAbs_eq_neg hδ0 (by linarith : (-1 : ℝ) ≤ -δ), smoothedAbs,
      ite_eq_left (by simpa using hδ0.le)]; ring
  have htx0 : tightHTilde N δ (-1 - δ) = 1 + ((N : ℝ) + 1) * δ := by
    rw [tightHTilde, show (-1 - δ) + 1 = -δ by ring, smoothedAbs_eq_neg hδ0 le_rfl,
      smoothedAbs_eq_neg hδ0 (by linarith : -1 - δ ≤ -δ),
      smoothedAbs_eq_neg hδ0 (by linarith : -1 - δ - 1 ≤ -δ)]; ring
  have hdx0 : tightHTildeDeriv N δ (-1 - δ) = -((N : ℝ) + 1) := by
    rw [tightHTildeDeriv, smoothedAbsDeriv_eq_neg hδ0 (by linarith : (-1 - δ) + 1 ≤ -δ),
      smoothedAbsDeriv_eq_neg hδ0 (by linarith : -1 - δ ≤ -δ),
      smoothedAbsDeriv_eq_neg hδ0 (by linarith : (-1 - δ) - 1 ≤ -δ)]; ring
  have hda := (@hasGradientAt_tightH N d hd L δ hδ0 (tightTraj N d hd δ 0)).differentiableAt
  change Optimization.erealBregmanDiv (fun z ↦ (tightH N d hd L δ z : EReal)) 0
      (tightTraj N d hd δ 0) = _
  rw [Optimization.erealBregmanDiv_eq_inner hda 0]; simp only [EReal.toReal_coe]
  rw [show (fun z ↦ tightH N d hd L δ z) = tightH N d hd L δ from rfl,
    show tightH N d hd L δ 0 = (1 / L) * (δ / 2) by simp [tightH, tightH1D, ht0],
    show tightH N d hd L δ (tightTraj N d hd δ 0) = (1 / L) * (1 + ((N : ℝ) + 1) * δ +
      (δ / 2) * (-1 - δ) ^ 2) by simp [tightH, tightH1D, tightTraj, hx0, htx0],
    tightTraj, gradient_tightH_single N d hd hδ0, hx0, tightH1DDeriv, hdx0, zero_sub,
    inner_neg_right, EuclideanSpace.inner_single_left, conj_trivial, PiLp.single_apply,
    ite_eq_left rfl]; field_simp [hL.ne']; ring
/-- Tightness of the $O(L / N)$ `BPPM` convergence bound in arbitrary finite dimension $d \ge 1$. -/
theorem bppm_tightness {ε L : ℝ} {N d : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hN : 1 ≤ N)
    (hL : 0 < L) (hd : 1 ≤ d) :
    ∃ (g h : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ x_star : EuclideanSpace ℝ (Fin d))
      (x : ℕ → EuclideanSpace ℝ (Fin d)),
      InGamma0 (fun z ↦ (g z : EReal)) ∧ ConvexOn ℝ univ g ∧ Continuous g ∧
      InGamma0 (fun z ↦ (h z : EReal)) ∧ IsLegendre (fun z ↦ (h z : EReal)) ∧
      IsSupercoercive (fun z ↦ (h z : EReal)) ∧ (∀ z, DifferentiableAt ℝ h z) ∧
      (IsMinOn g univ x_star ∧ ∀ y, IsMinOn g univ y → y = x_star) ∧ x 0 = x₀ ∧
      (∀ k < N, IsMinOn (fun z ↦ g z + L * bregmanDivergence h z (x k)) univ (x (k + 1)) ∧
        ∀ y, IsMinOn (fun z ↦ g z + L * bregmanDivergence h z (x k)) univ y → y = x (k + 1)) ∧
      0 < bregmanDivergence h x_star x₀ ∧
      (1 - ε) * (L / (N : ℝ)) * bregmanDivergence h x_star x₀ ≤ g (x N) - g x_star ∧
      g (x N) - g x_star ≤ (L / (N : ℝ)) * bregmanDivergence h x_star x₀ := by
  let R : ℝ → ℝ := fun t ↦ (N : ℝ) * (1 + t - (2 * t * (N : ℝ)) / ((N : ℝ) + 2 * t ^ 2)) /
    ((N : ℝ) + t + t ^ 2 + t ^ 3 / 2)
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hR_cont : ContinuousAt R 0 := ContinuousAt.div (ContinuousAt.mul continuousAt_const
    ((continuousAt_const.add continuousAt_id).sub (ContinuousAt.div (by fun_prop) (by fun_prop)
      (by simp [hN_ne])))) (by fun_prop) (by simp [hN_ne])
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hR_cont.tendsto.eventually
    (Ioi_mem_nhds (by rw [show R 0 = 1 by simp [R, hN_ne]]; linarith : 1 - ε < R 0)))
  let δ : ℝ := min (1 / 4 : ℝ) (r / 2); have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hr_pos)
  have hδ1 : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hR_lt : 1 - ε < R δ := hr <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  let g := tightG d hd; let h := tightH N d hd L δ; let x := tightTraj N d hd δ
  let hE : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ (h z : EReal)
  let gE : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ (g z : EReal)
  have hh_g0 := inGamma0_tightH N d hd hL hδ0; have hleg := isLegendre_tightH N d hd hL hδ0
  have hg_g0 := inGamma0_tightG d hd
  have hC : interior {z : EuclideanSpace ℝ (Fin d) | hE z ≠ ⊤} = univ := by
    rw [eq_univ_of_forall (s := {z | hE z ≠ ⊤}) (fun _ ↦ EReal.coe_ne_top _), interior_univ]
  have hmin : ∀ k < N, IsMinOn (fun z ↦ g z + L * bregmanDivergence h z (x k)) univ (x (k + 1)) ∧
      ∀ y, IsMinOn (fun z ↦ g z + L * bregmanDivergence h z (x k)) univ y → y = x (k + 1) :=
    fun _ hk ↦ tightTraj_step_isMinOn hN hd hL hδ0 hδ1 hk
  have hup := (bppm_lyapunov hh_g0 hleg hg_g0 ⟨0, EReal.coe_ne_top _, by rw [hC]; exact mem_univ 0⟩
    hL hN x 0 (by rw [hC]; exact mem_univ _) (fun k hk ↦ ⟨by rw [hC]; exact mem_univ _, fun z _ ↦ by
      have hm : g (x (k + 1)) + L * Optimization.erealBregmanDiv hE (x (k + 1)) (x k) ≤
          g z + L * Optimization.erealBregmanDiv hE z (x k) := (hmin k hk).1 (mem_univ z)
      dsimp only [bppmSubprobObj, Set.mem_ofPred_eq, gE]
      simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hm⟩)
    (EReal.coe_ne_top _) (EReal.coe_ne_top _)).2.2.2
  simp only [EReal.toReal_coe] at hup
  change g (x N) - g 0 ≤ (L / (N : ℝ)) * bregmanDivergence h 0 (x 0) at hup
  have hd_pos : 0 < bregmanDivergence h 0 (x 0) := by
    change 0 < bregmanDivergence (tightH N d hd L δ) 0 (tightTraj N d hd δ 0)
    rw [bregmanDivergence_tightH_zero_init hd hL hδ0 hδ1]; positivity
  have hlow : (1 - ε) * (L / (N : ℝ)) * bregmanDivergence h 0 (x 0) ≤ g (x N) - g 0 := by
    change (1 - ε) * (L / (N : ℝ)) *
        bregmanDivergence (tightH N d hd L δ) 0 (tightTraj N d hd δ 0) ≤
      tightG d hd (tightTraj N d hd δ N) - tightG d hd 0
    rw [tightG_tightTraj_N_sub_zero hN hd hδ0 hδ1, bregmanDivergence_tightH_zero_init hd hL hδ0 hδ1]
    have hmul := (lt_div_iff₀ (by positivity : 0 < (N : ℝ) + δ + δ ^ 2 + δ ^ 3 / 2)).mp hR_lt
    have hdiv : (1 - ε) * (L / (N : ℝ)) * ((1 / L) * ((N : ℝ) + δ + δ ^ 2 + δ ^ 3 / 2)) =
        (1 - ε) * ((N : ℝ) + δ + δ ^ 2 + δ ^ 3 / 2) / (N : ℝ) := by field_simp [hL.ne', hN_ne]
    rw [hdiv, div_le_iff₀ (Nat.cast_pos.mpr hN)]; linarith
  exact ⟨g, h, x 0, 0, x, hg_g0, convexOn_tightG d hd, continuous_tightG d hd, hh_g0, hleg,
    isSupercoercive_tightH N d hd hL hδ0,
    fun z ↦ (@hasGradientAt_tightH N d hd L δ hδ0 z).differentiableAt,
    ⟨isMinOn_tightG_zero d hd, fun _ hy ↦ eq_zero_of_isMinOn_tightG d hd hy⟩, rfl, hmin, hd_pos,
    hlow, hup⟩
end BPPMTightness
end Papers.arxiv_2606_26077
