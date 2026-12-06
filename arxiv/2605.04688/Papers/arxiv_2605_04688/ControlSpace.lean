module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_04688.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Control Space, Basis Constants, Pointwise Bounds, and Gram Matrix

The finite-dimensional stream-function control space $L^2(0, T; \mathbb{R}^N)$, admissible ball
$\mathcal{U}_{\mathrm{ad}}^{R_u}$, basis constants $B^{(j)}$, pointwise $W^{j,\infty}$ estimates,
symmetric positive-definite $L^2(\Omega)$ Gram matrix $M$, and $L^2$ control penalty.

## Main declarations

* `Papers.arxiv_2605_04688.ControlSpace`, `Papers.arxiv_2605_04688.admissibleControls`:
  control Hilbert space $L^2(0, T; \mathbb{R}^N)$ and admissible closed ball of radius $R_u$.
* `Papers.arxiv_2605_04688.streamFun`, `Papers.arxiv_2605_04688.wInfNorm`,
  `Papers.arxiv_2605_04688.basisConst`: finite-dimensional stream-function ansatz and basis
  constants $B^{(j)} = \max_k \|h_k\|_{W^{j,\infty}(\Omega)}$.
* `Papers.arxiv_2605_04688.norm_iteratedFDeriv_streamFun_le`,
  `Papers.arxiv_2605_04688.norm_gradient_streamFun_le`,
  `Papers.arxiv_2605_04688.norm_fderiv_gradient_streamFun_le`: pointwise $W^{j,\infty}$ bounds
  with sharp factor $\sqrt{N}\,B^{(j)}\,|u(t)|$.
* `Papers.arxiv_2605_04688.gramMatrix`, `Papers.arxiv_2605_04688.gramMatrix_isSymm`,
  `Papers.arxiv_2605_04688.integral_sq_streamFun_eq_gram`,
  `Papers.arxiv_2605_04688.gramMatrix_posDef`: symmetric positive-definite Gram matrix and
  exact $L^2(\Omega)$ norm identity.
* `Papers.arxiv_2605_04688.controlPenalty`, `Papers.arxiv_2605_04688.controlPenalty_eq_gram`:
  quadratic $L^2$ control penalty and its Gram-matrix representation.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 3.1 (Eq. (3.4) (`eq:basis_constants`)–Eq. (3.8) (`eq:gram_identity`)): `basisConst`,
    `admissibleControls`, `norm_iteratedFDeriv_streamFun_le`, `gramMatrix`,
    `integral_sq_streamFun_eq_gram`, `gramMatrix_posDef`, `controlPenalty`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

section ControlAndGram

/-- The control Hilbert space $L^2(0, T; \mathbb{R}^N)$ equipped with the canonical Euclidean norm
on $\mathbb{R}^N$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev ControlSpace (N : ℕ) (T : ℝ) :=
  Lp (EuclideanSpace ℝ (Fin N)) 2 (volume.restrict (Icc (0 : ℝ) T))

/-- The admissible control set $\mathcal{U}_{\mathrm{ad}}^{R_u}$: the closed ball of radius $R_u$
in $L^2(0, T; \mathbb{R}^N)$. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleControls (N : ℕ) (T R_u : ℝ) : Set (ControlSpace N T) :=
  Metric.closedBall 0 R_u

/-- Definitional unfolding of `admissibleControls`. -/
lemma admissibleControls_def (N : ℕ) (T R_u : ℝ) :
    admissibleControls N T R_u = Metric.closedBall 0 R_u := by
  rw [admissibleControls]

@[simp]
lemma mem_admissibleControls_iff {N : ℕ} {T R_u : ℝ} {u : ControlSpace N T} :
    u ∈ admissibleControls N T R_u ↔ ‖u‖ ≤ R_u := by
  simp [admissibleControls_def, Metric.mem_closedBall, dist_zero_right]

/-- The finite-dimensional stream function $\psi(t, x) = \sum_{k=1}^N u_k(t) h_k(x)$. -/
@[nolint defsWithUnderscore]
def streamFun {N : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin N, u t k * h k x

/-- Definitional unfolding of `streamFun`. -/
lemma streamFun_def {N : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    streamFun h u t x = ∑ k : Fin N, u t k * h k x := by
  rw [streamFun]

@[simp]
lemma streamFun_apply {N : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    streamFun h u t x = ∑ k : Fin N, u t k * h k x :=
  streamFun_def h u t x

/-- Spatial $W^{j,\infty}(\Omega)$ norm
$\max_{0 \le m \le j} \sup_{x \in \overline{\Omega}} \|D^m f(x)\|_{\mathrm{op}}$. -/
@[nolint defsWithUnderscore]
noncomputable def wInfNorm (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ) : ℝ :=
  (((Finset.range (j + 1)).sup fun m ↦
    Real.toNNReal (sSup ((fun x ↦ ‖iteratedFDeriv ℝ m f x‖) '' closure Ω)) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `wInfNorm`. -/
lemma wInfNorm_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ) :
    wInfNorm Ω f j =
      (((Finset.range (j + 1)).sup fun m ↦
        Real.toNNReal (sSup ((fun x ↦ ‖iteratedFDeriv ℝ m f x‖) '' closure Ω)) : ℝ≥0) : ℝ) := by
  rw [wInfNorm]

/-- Nonnegativity of `wInfNorm`. -/
lemma wInfNorm_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ) : 0 ≤ wInfNorm Ω f j := by
  rw [wInfNorm_def]
  exact NNReal.coe_nonneg _

/-- The basis constant $B^{(j)} := \max_{1 \le k \le N} \|h_k\|_{W^{j,\infty}(\Omega)}$. -/
@[nolint defsWithUnderscore]
noncomputable def basisConst (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin N)).sup fun k ↦
    Real.toNNReal (wInfNorm Ω (h k) j) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `basisConst`. -/
lemma basisConst_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ) :
    basisConst Ω h j =
      (((Finset.univ : Finset (Fin N)).sup fun k ↦
        Real.toNNReal (wInfNorm Ω (h k) j) : ℝ≥0) : ℝ) := by
  rw [basisConst]

/-- Nonnegativity of `basisConst`. -/
lemma basisConst_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ) : 0 ≤ basisConst Ω h j := by
  rw [basisConst_def]
  exact NNReal.coe_nonneg _

/-- Each smooth basis function has its $m$-th derivative on $\overline{\Omega}$ bounded by
`basisConst Ω h j` for all $m \le j$. -/
theorem norm_iteratedFDeriv_basis_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    {j m : ℕ} (hm : m ≤ j) (k : Fin N) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ‖iteratedFDeriv ℝ m (h k) x‖ ≤ basisConst Ω h j := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hcont_m : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ m (h k) y‖) (closure Ω) := by
    have hcd : ContDiffOn ℝ m (h k) W := (hb'.2.2.1 k).of_le (by simp)
    exact ((hcd.continuousOn_iteratedFDerivWithin (le_refl _) hb'.1.uniqueDiffOn).mono hb'.2.1
      |>.congr (fun y hy ↦ by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hb'.1.uniqueDiffOn
          (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hy))).of_le (by simp))
          (hb'.2.1 hy)])).norm
  have hbdd : BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ m (h k) y‖) '' closure Ω) :=
    (hΩ.isBounded.isCompact_closure.image_of_continuousOn hcont_m).bddAbove
  have h1 : ‖iteratedFDeriv ℝ m (h k) x‖ ≤
      sSup ((fun y ↦ ‖iteratedFDeriv ℝ m (h k) y‖) '' closure Ω) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  have h2 : Real.toNNReal (sSup ((fun y ↦ ‖iteratedFDeriv ℝ m (h k) y‖) '' closure Ω)) ≤
      (Finset.range (j + 1)).sup fun r ↦
        Real.toNNReal (sSup ((fun y ↦ ‖iteratedFDeriv ℝ r (h k) y‖) '' closure Ω)) :=
    Finset.le_sup (f := fun r ↦
      Real.toNNReal (sSup ((fun y ↦ ‖iteratedFDeriv ℝ r (h k) y‖) '' closure Ω)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have h3 : ‖iteratedFDeriv ℝ m (h k) x‖ ≤ wInfNorm Ω (h k) j := by
    rw [wInfNorm_def]
    calc ‖iteratedFDeriv ℝ m (h k) x‖
      _ ≤ (Real.toNNReal (sSup ((fun y ↦ ‖iteratedFDeriv ℝ m (h k) y‖) '' closure Ω)) : ℝ) := by
        rw [Real.coe_toNNReal _ ((norm_nonneg _).trans h1)]; exact h1
      _ ≤ _ := by exact_mod_cast h2
  have h4 : Real.toNNReal (wInfNorm Ω (h k) j) ≤
      (Finset.univ : Finset (Fin N)).sup fun l ↦ Real.toNNReal (wInfNorm Ω (h l) j) :=
    Finset.le_sup (f := fun l ↦ Real.toNNReal (wInfNorm Ω (h l) j)) (Finset.mem_univ k)
  rw [basisConst_def]
  calc ‖iteratedFDeriv ℝ m (h k) x‖
    _ ≤ (Real.toNNReal (wInfNorm Ω (h k) j) : ℝ) := by
      rw [Real.coe_toNNReal _ (wInfNorm_nonneg _ _ _)]; exact h3
    _ ≤ _ := by exact_mod_cast h4

/-- Cauchy–Schwarz bound $\sum_{k=1}^N |v_k| \le \sqrt{N}\,|v|$ on `EuclideanSpace ℝ (Fin N)`. -/
theorem sum_abs_le_sqrt_mul_norm {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ∑ k : Fin N, |v k| ≤ Real.sqrt N * ‖v‖ := by
  have hsq : (∑ k : Fin N, |v k|) ^ 2 ≤ (N : ℝ) * ‖v‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ |v k|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hnorm : ∑ k : Fin N, (v k) ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm] at hcs
    exact hcs
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg v)] at hsqrt
  exact hsqrt

/-- Pointwise spatial $W^{j,\infty}$ bound (`eq:pt_bound`):
$\|D^m \psi(t, x)\|_{\mathrm{op}} \le \sqrt{N}\,B^{(j)}\,|u(t)|$ for all $m \le j$ and
$x \in \overline{\Omega}$. -/
theorem norm_iteratedFDeriv_streamFun_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {j m : ℕ} (hm : m ≤ j)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ‖iteratedFDeriv ℝ m (fun y ↦ ∑ k : Fin N, v k * h k y) x‖ ≤
      Real.sqrt N * basisConst Ω h j * ‖v‖ := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hsmooth : ∀ k : Fin N, ContDiffAt ℝ m (fun y ↦ v k * h k y) x := fun k ↦
    contDiffAt_const.mul (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).of_le (by simp))
  have hsum : iteratedFDeriv ℝ m (fun y ↦ ∑ k : Fin N, v k * h k y) x =
      ∑ k : Fin N, v k • iteratedFDeriv ℝ m (h k) x := by
    rw [iteratedFDeriv_fun_sum_apply (fun k _ ↦ hsmooth k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := v k)
      (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).of_le (by simp))
  rw [hsum]
  calc ‖∑ k : Fin N, v k • iteratedFDeriv ℝ m (h k) x‖
    _ ≤ ∑ k : Fin N, ‖v k • iteratedFDeriv ℝ m (h k) x‖ := norm_sum_le _ _
    _ = ∑ k : Fin N, |v k| * ‖iteratedFDeriv ℝ m (h k) x‖ := by
      refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k : Fin N, |v k| * basisConst Ω h j :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_basis_le hΩ hb hm k hx) (abs_nonneg _)
    _ = (∑ k : Fin N, |v k|) * basisConst Ω h j := (Finset.sum_mul ..).symm
    _ ≤ (Real.sqrt N * ‖v‖) * basisConst Ω h j :=
      mul_le_mul_of_nonneg_right (sum_abs_le_sqrt_mul_norm v) (basisConst_nonneg Ω h j)
    _ = Real.sqrt N * basisConst Ω h j * ‖v‖ := by ring

/-- Pointwise gradient bound for a linear combination of basis functions:
$\|\nabla \psi(x)\| \le \sqrt{N}\,B^{(1)}\,|v|$ for $x \in \overline{\Omega}$. -/
theorem norm_gradient_streamFun_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ‖gradient (fun y ↦ ∑ k : Fin N, v k * h k y) x‖ ≤
      Real.sqrt N * basisConst Ω h 1 * ‖v‖ := by
  have hgrad_norm : ‖gradient (fun y ↦ ∑ k : Fin N, v k * h k y) x‖ =
      ‖iteratedFDeriv ℝ 1 (fun y ↦ ∑ k : Fin N, v k * h k y) x‖ := by
    rw [norm_iteratedFDeriv_one]
    exact LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ _).symm _
  rw [hgrad_norm]
  exact norm_iteratedFDeriv_streamFun_le hΩ hb v le_rfl hx

/-- Pointwise Hessian operator-norm bound for a linear combination of basis functions:
$\|D(\nabla \psi)(x)\|_{\mathrm{op}} \le \sqrt{N}\,B^{(2)}\,|v|$ for $x \in \overline{\Omega}$. -/
theorem norm_fderiv_gradient_streamFun_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ‖fderiv ℝ (gradient (fun y ↦ ∑ k : Fin N, v k * h k y)) x‖ ≤
      Real.sqrt N * basisConst Ω h 2 * ‖v‖ := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∑ k : Fin N, v k * h k y
  have hψ : ContDiffAt ℝ 2 ψ x :=
    ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul
      (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).of_le (by simp))
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdual : fderiv ℝ (gradient ψ) x =
      ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ ψ) x) :=
    ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hfd_diff.hasFDerivAt).fderiv
  have hnorm_two : ‖fderiv ℝ (fderiv ℝ ψ) x‖ = ‖iteratedFDeriv ℝ 2 ψ x‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ ψ) (x := x),
      norm_iteratedFDeriv_fderiv]
  have hnorm_eq : ‖fderiv ℝ (gradient ψ) x‖ = ‖iteratedFDeriv ℝ 2 ψ x‖ := by
    rw [hdual, ← hnorm_two]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      rw [ContinuousLinearMap.comp_apply]
      change ‖(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fderiv ℝ ψ) x w)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact (fderiv ℝ (fderiv ℝ ψ) x).le_opNorm w
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      have h1 := (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ ψ) x)).le_opNorm w
      rw [ContinuousLinearMap.comp_apply] at h1
      change ‖(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fderiv ℝ ψ) x w)‖ ≤ _ at h1
      rwa [LinearIsometryEquiv.norm_map] at h1
  rw [hnorm_eq]
  exact norm_iteratedFDeriv_streamFun_le hΩ hb v le_rfl hx

/-- The $L^2(\Omega)$ Gram matrix $M_{k\ell} = \int_\Omega h_k(x) h_\ell(x)\,dx$ (`eq:gram`). -/
@[nolint defsWithUnderscore]
noncomputable def gramMatrix (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k l ↦ ∫ x in Ω, h k x * h l x

/-- Definitional unfolding of `gramMatrix`. -/
lemma gramMatrix_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) :
    gramMatrix Ω h = Matrix.of fun k l ↦ ∫ x in Ω, h k x * h l x := by
  rw [gramMatrix]

@[simp]
lemma gramMatrix_apply (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (k l : Fin N) :
    gramMatrix Ω h k l = ∫ x in Ω, h k x * h l x := by
  rw [gramMatrix_def, Matrix.of_apply]

/-- Symmetry of the Gram matrix $M^\top = M$. -/
theorem gramMatrix_isSymm (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) : (gramMatrix Ω h).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, gramMatrix_apply, mul_comm]

/-- Hermitian property of the real symmetric Gram matrix. -/
theorem gramMatrix_isHermitian (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) : (gramMatrix Ω h).IsHermitian :=
  gramMatrix_isSymm Ω h

/-- Gram identity (`eq:gram_identity`):
$\int_\Omega \bigl(\sum_{k=1}^N v_k h_k(x)\bigr)^2\,dx = v^\top M v$. -/
theorem integral_sq_streamFun_eq_gram {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) :
    (∫ x in Ω, (∑ k : Fin N, v k * h k x) ^ 2) =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) v⟫_ℝ := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hint : ∀ k l : Fin N, IntegrableOn (fun x ↦ h k x * h l x) Ω := fun k l ↦ by
    have hcont : ContinuousOn (fun x ↦ h k x * h l x) (closure Ω) :=
      ((hb'.2.2.1 k).continuousOn.mono hb'.2.1).mul ((hb'.2.2.1 l).continuousOn.mono hb'.2.1)
    exact (hcont.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hexpand : ∀ x, (∑ k : Fin N, v k * h k x) ^ 2 =
      ∑ k : Fin N, ∑ l : Fin N, (v k * v l) * (h k x * h l x) := fun x ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ (hint k l).const_mul (v k * v l)]
  have hinner : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) v⟫_ℝ =
      ∑ k : Fin N, ∑ l : Fin N, (v k * v l) * gramMatrix Ω h k l := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hinner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (hint k l).const_mul (v k * v l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, gramMatrix_apply]

/-- Positive definiteness of the Gram matrix $M$ under linear independence of $\{h_k\}$ on
$\Omega$. -/
theorem gramMatrix_posDef {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    (gramMatrix Ω h).PosDef := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨gramMatrix_isHermitian Ω h, fun v hv ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
  have hu_ne : u ≠ 0 := by
    intro h0; apply hv; ext k; exact congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w k) h0
  have hdot : star v ⬝ᵥ (gramMatrix Ω h).mulVec v =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) u⟫_ℝ := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [u]
  rw [hdot, ← integral_sq_streamFun_eq_gram hΩ hb u]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (∑ k : Fin N, u k * h k x) ^ 2
  have hf_cont : ContinuousOn f (closure Ω) :=
    ((ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hb'.2.2.1 k)).continuousOn.mono hb'.2.1).pow 2
  have hf_int : IntegrableOn f Ω :=
    (hf_cont.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hex : ∃ x₀ ∈ Ω, 0 < f x₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x ∈ Ω, ∑ k : Fin N, u k * h k x = 0 := fun x hx ↦
      sq_eq_zero_iff.mp (le_antisymm (hall x hx) (sq_nonneg _))
    have hc : (fun k ↦ u k) = 0 := hb'.2.2.2.2 (fun k ↦ u k) hzero
    apply hu_ne
    ext k
    exact congrFun hc k
  obtain ⟨x₀, hx₀, hfx₀⟩ := hex
  have hcont_at : ContinuousAt f x₀ :=
    (hf_cont.mono subset_closure).continuousAt (hΩ.isOpen.mem_nhds hx₀)
  have hnhds : {x | x ∈ Ω ∧ f x₀ / 2 < f x} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hΩ.isOpen.mem_nhds hx₀)
      (hcont_at.eventually (lt_mem_nhds (half_lt_self hfx₀)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hball_sub : Metric.ball x₀ δ ⊆ Ω := fun x hx ↦ (hδ_sub hx).1
  have hball_pos : 0 < (volume (Metric.ball x₀ δ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ_pos).ne'
      (Metric.isBounded_ball.measure_lt_top.ne)
  have hge_ball : (f x₀ / 2) * (volume (Metric.ball x₀ δ)).toReal ≤
      ∫ x in Metric.ball x₀ δ, f x := by
    calc (f x₀ / 2) * (volume (Metric.ball x₀ δ)).toReal
      _ = ∫ _ in Metric.ball x₀ δ, (f x₀ / 2) := by
        rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Metric.ball x₀ δ, f x :=
        setIntegral_mono_on (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
          (hf_int.mono_set hball_sub) measurableSet_ball fun x hx ↦ (hδ_sub hx).2.le
  have hmono : ∫ x in Metric.ball x₀ δ, f x ≤ ∫ x in Ω, f x :=
    setIntegral_mono_set hf_int (Eventually.of_forall fun x ↦ sq_nonneg _)
      (Eventually.of_forall hball_sub)
  exact lt_of_lt_of_le (mul_pos (half_pos hfx₀) hball_pos) (hge_ball.trans hmono)

/-- The continuous $L^2$-penalty term
$\frac{\lambda}{2} \int_0^T \|\psi(t, \cdot)\|_{L^2(\Omega)}^2\,dt$. -/
@[nolint defsWithUnderscore]
noncomputable def controlPenalty (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (lam T : ℝ) (u : ControlSpace N T) : ℝ :=
  (lam / 2) * ∫ t in (0 : ℝ)..T, ∫ x in Ω, (streamFun h u t x) ^ 2

/-- Definitional unfolding of `controlPenalty`. -/
lemma controlPenalty_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (lam T : ℝ) (u : ControlSpace N T) :
    controlPenalty Ω h lam T u =
      (lam / 2) * ∫ t in (0 : ℝ)..T, ∫ x in Ω, (streamFun h u t x) ^ 2 := by
  rw [controlPenalty]

/-- Equivalent Gram-matrix representation of `controlPenalty`:
$\frac{\lambda}{2} \int_0^T u(t)^\top M u(t)\,dt$. -/
theorem controlPenalty_eq_gram {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (lam T : ℝ) (u : ControlSpace N T) :
    controlPenalty Ω h lam T u =
      (lam / 2) * ∫ t in (0 : ℝ)..T,
        ⟪u t, Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t)⟫_ℝ := by
  rw [controlPenalty_def]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ integral_sq_streamFun_eq_gram hΩ hb (u t)

end ControlAndGram

end Papers.arxiv_2605_04688
