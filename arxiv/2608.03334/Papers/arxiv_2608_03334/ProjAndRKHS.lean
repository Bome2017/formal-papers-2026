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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Hartmann–Ross Projection Formulas and Harmonic RKHS on $\mathcal{M}^\perp$

Formalizes Lemma 2.3, Lemma 2.4, and Remark 3.3 of Sudip Ranjan Bhuia, *Nearly invariant subspaces
and weighted dual truncated Toeplitz operators* (`arXiv:2608.03334`).

## Main declarations

* `Papers.arxiv_2608_03334.proj_eq_hittIsometry_comp_adjoint`,
  `Papers.arxiv_2608_03334.diskFunction_adjoint_hittIsometry_apply`,
  `Papers.arxiv_2608_03334.coe_weightedDTTO_apply_of_mem_hardyMultiplierAlgebra`:
  Hartmann–Ross projection formulas $P_{\mathcal{M}} = V V^*$ and
  $P_{\mathcal{M}^\perp} = I - V V^*$, reproducing-kernel realization of $V^* f$, and the
  bounded-$h$ decomposition of $D_\varphi^{\mathcal{M}}$.
* `Papers.arxiv_2608_03334.coanalyticExt`, `Papers.arxiv_2608_03334.harmonicExt`,
  `Papers.arxiv_2608_03334.harmonicExt_injective`, `Papers.arxiv_2608_03334.coanalyticKernel`,
  `Papers.arxiv_2608_03334.defectKernel`, `Papers.arxiv_2608_03334.diskFunction_defectKernel`,
  `Papers.arxiv_2608_03334.complementKernel`, `Papers.arxiv_2608_03334.inner_complementKernel`,
  `Papers.arxiv_2608_03334.harmonicExt_complementKernel`: harmonic RKHS structure and explicit
  reproducing kernel on $\mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$.

## Source correspondence

- `main.tex` (`arXiv:2608.03334v1`):
  - Lemma 2.3 (`\label{lem:proj}`, lines 323–427) and Remark 3.3 (lines 714–732):
    `proj_eq_hittIsometry_comp_adjoint`, `diskFunction_adjoint_hittIsometry_apply`,
    `coe_weightedDTTO_apply_of_mem_hardyMultiplierAlgebra`.
  - Lemma 2.4 (`\label{lem:RKHS}`, lines 450–652):
    `coanalyticExt`, `harmonicExt`, `harmonicExt_injective`, `coanalyticKernel`, `defectKernel`,
    `diskFunction_defectKernel`, `complementKernel`, `inner_complementKernel`,
    `harmonicExt_complementKernel`.
-/

namespace Papers.arxiv_2608_03334

open MeasureTheory Complex Filter Topology Metric
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

private lemma inner_proj_reproducingKernel {M : Submodule ℂ TauCeti.HardySpace}
    [CompleteSpace M] (w : Metric.ball (0 : ℂ) 1) (f : M) :
    ⟪M.orthogonalProjectionOnto (TauCeti.HardySpace.reproducingKernel w), f⟫_ℂ =
      (f : TauCeti.HardySpace).diskFunction w := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact TauCeti.HardySpace.inner_reproducingKernel w (f : TauCeti.HardySpace)

/-! ### Hartmann–Ross projection formulas and bounded-multiplier decomposition -/

/-- **Hartmann–Ross projection identity:** $P_{\mathcal{M}} = V V^*$ and
$P_{\mathcal{M}^\perp} = I - V V^*$, where $V : K \to L^2(\mathbb{T})$ is the isometric
multiplier $k \mapsto h k$. -/
theorem proj_eq_hittIsometry_comp_adjoint {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace K] [CompleteSpace M]
    (hmul : IsIsometricMultiplier h K M) :
    (ambientSubspace M).starProjection =
        hittIsometryCLM hmul ∘L ContinuousLinearMap.adjoint (hittIsometryCLM hmul) ∧
      (ambientSubspace M)ᗮ.starProjection =
        1 - hittIsometryCLM hmul ∘L ContinuousLinearMap.adjoint (hittIsometryCLM hmul) := by
  have h1 := (hittIsometryCLM_comp_adjoint hmul).symm
  exact ⟨h1, by rw [Submodule.starProjection_orthogonal', h1]⟩

/-- **Reproducing-kernel formula for $V^*$:** for $f \in L^2(\mathbb{T})$ and
$\lambda \in \mathbb{D}$, $(V^* f)(\lambda) = \langle f, h k_\lambda^u \rangle_{L^2} =
\int_{\mathbb{T}} \bar{h}\, f\, \overline{k_\lambda^u}\, dm$. -/
theorem diskFunction_adjoint_hittIsometry_apply {h : TauCeti.HardySpace} {u : LinfT}
    {M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (f : L2T) (w : Metric.ball (0 : ℂ) 1) :
    ((ContinuousLinearMap.adjoint (hittIsometryCLM hmul) f :
        HardyModelSpace.hardyModelSpace u) : TauCeti.HardySpace).diskFunction w =
        ⟪hittIsometry hmul (HardyModelSpace.modelReproducingKernel u w), f⟫_ℂ ∧
      ((ContinuousLinearMap.adjoint (hittIsometryCLM hmul) f :
          HardyModelSpace.hardyModelSpace u) : TauCeti.HardySpace).diskFunction w =
        ∫ t, starRingEnd ℂ ((h : L2T) t) * f t *
          starRingEnd ℂ
            (((HardyModelSpace.modelReproducingKernel u w : TauCeti.HardySpace) : L2T) t)
          ∂haarT := by
  have h1 :
      ((ContinuousLinearMap.adjoint (hittIsometryCLM hmul) f :
          HardyModelSpace.hardyModelSpace u) : TauCeti.HardySpace).diskFunction w =
        ⟪hittIsometry hmul (HardyModelSpace.modelReproducingKernel u w), f⟫_ℂ := by
    rw [← HardyModelSpace.inner_modelReproducingKernel u w,
      ContinuousLinearMap.adjoint_inner_right, hittIsometryCLM_apply]
  refine ⟨h1, ?_⟩
  rw [h1, MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hittIsometry_ae hmul (HardyModelSpace.modelReproducingKernel u w)] with t ht
  rw [ht, RCLike.inner_apply', map_mul]; ring

/-- When $h \in H^\infty(\mathbb{T})$ is bounded, the weighted dual truncated Toeplitz operator
decomposes in $L^2(\mathbb{T})$ via $P_+ = P_{\mathbb{T},+}$ as
$D_\varphi^{\mathcal{M}} f = \varphi f - h P_+(\bar{h}\varphi f) +
h u P_+(\bar{u}\bar{h}\varphi f)$. -/
theorem coe_weightedDTTO_apply_of_mem_hardyMultiplierAlgebra
    {h : TauCeti.HardySpace} {u : LinfT} {M : Submodule ℂ TauCeti.HardySpace}
    [CompleteSpace M] (hu : TauCeti.IsInnerMultiplier u)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    {hInf : TauCeti.hardyMultiplierAlgebra}
    (hh : (h : L2T) =ᵐ[haarT] (hInf : LinfT)) (φ : LinfT) (f : ↥(ambientSubspace M)ᗮ) :
    (weightedDTTO M φ f : L2T) =
      Lp.multiplicationOperator φ (f : L2T) -
        Lp.multiplicationOperator (hInf : LinfT)
          (TauCeti.hardySubmodule.starProjection
            (Lp.multiplicationOperator (star (hInf : LinfT) * φ) (f : L2T))) +
        Lp.multiplicationOperator ((hInf : LinfT) * u)
          (TauCeti.hardySubmodule.starProjection
            (Lp.multiplicationOperator (star u * star (hInf : LinfT) * φ) (f : L2T))) := by
  let h0 : LinfT := hInf; let g : L2T := Lp.multiplicationOperator φ (f : L2T)
  let k := ContinuousLinearMap.adjoint (hittIsometryCLM hmul) g
  have hV_mul (m : HardyModelSpace.hardyModelSpace u) :
      hittIsometry hmul m = Lp.multiplicationOperator h0 ((m : TauCeti.HardySpace) : L2T) := by
    apply Lp.ext
    filter_upwards [hittIsometry_ae hmul m, hh,
      Lp.multiplicationOperator_ae h0 ((m : TauCeti.HardySpace) : L2T)]
      with t h1 h2 h3; rw [h1, h2, h3, smul_eq_mul]
  let y : TauCeti.HardySpace :=
    TauCeti.hardySubmodule.orthogonalProjectionOnto (Lp.multiplicationOperator (star h0) g)
  have hk_eq : k = (HardyModelSpace.hardyModelSpace u).orthogonalProjectionOnto y := by
    refine ext_inner_left ℂ fun m ↦ ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change ⟪m, ContinuousLinearMap.adjoint (hittIsometryCLM hmul) g⟫_ℂ =
      ⟪(m.1 : L2T), Lp.multiplicationOperator (star h0) g⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, hittIsometryCLM_apply, hV_mul m,
      ← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_right]
  have hk_coe :
      (k : TauCeti.HardySpace) = y - TauCeti.toeplitz u (TauCeti.toeplitz (star u) y) := by
    have h1 := congrArg Subtype.val hk_eq
    change (k : TauCeti.HardySpace) = (HardyModelSpace.hardyModelSpace u).starProjection y at h1
    rwa [HardyModelSpace.starProjection_hardyModelSpace_of_isInnerMultiplier hu,
      sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1
  have hstaru_orth :
      TauCeti.hardySubmodule.starProjection
          (Lp.multiplicationOperator (star u)
            ((y : L2T) - Lp.multiplicationOperator (star h0) g)) = 0 := by
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
    intro x hx
    rw [← Lp.adjoint_multiplicationOperator (E := ℂ) (μ := haarT) u,
      ContinuousLinearMap.adjoint_inner_right,
      ← TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
        hu.mem_hardyMultiplierAlgebra ⟨x, hx⟩]
    have hy_orth := Submodule.sub_starProjection_mem_orthogonal
      (K := TauCeti.hardySubmodule) (Lp.multiplicationOperator (star h0) g)
    rw [← neg_mem_iff, neg_sub] at hy_orth
    exact (Submodule.mem_orthogonal TauCeti.hardySubmodule _).mp hy_orth _
      (TauCeti.toeplitz u ⟨x, hx⟩).2
  have htoe_staru :
      ((TauCeti.toeplitz (star u) y : TauCeti.HardySpace) : L2T) =
        TauCeti.hardySubmodule.starProjection (Lp.multiplicationOperator (star u * star h0) g) := by
    rw [TauCeti.coe_toeplitz_apply, ← Lp.multiplicationOperator_apply,
      show Lp.multiplicationOperator (star u) (y : L2T) =
          Lp.multiplicationOperator (star u) ((y : L2T) - Lp.multiplicationOperator (star h0) g) +
            Lp.multiplicationOperator (star u * star h0) g from by
        rw [map_sub, ← ContinuousLinearMap.comp_apply (Lp.multiplicationOperator (star u)),
          Lp.multiplicationOperator_comp_multiplicationOperator, sub_add_cancel],
      map_add, hstaru_orth, zero_add]
  have hVk : hittIsometry hmul k =
      Lp.multiplicationOperator h0 (TauCeti.hardySubmodule.starProjection
          (Lp.multiplicationOperator (star h0 * φ) (f : L2T))) -
      Lp.multiplicationOperator (h0 * u) (TauCeti.hardySubmodule.starProjection
        (Lp.multiplicationOperator (star u * star h0 * φ) (f : L2T))) := by
    rw [hV_mul k, show ((k : TauCeti.HardySpace) : L2T) =
        (y : L2T) - ((TauCeti.toeplitz u (TauCeti.toeplitz (star u) y) :
          TauCeti.HardySpace) : L2T) from congrArg Subtype.val hk_coe,
      TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hu.mem_hardyMultiplierAlgebra,
      htoe_staru, map_sub, ← ContinuousLinearMap.comp_apply (Lp.multiplicationOperator h0),
      Lp.multiplicationOperator_comp_multiplicationOperator]
    dsimp only [y]; rw [← Submodule.starProjection_apply]
    simp only [g, ← ContinuousLinearMap.comp_apply (Lp.multiplicationOperator (star h0)),
      ← ContinuousLinearMap.comp_apply (Lp.multiplicationOperator (star u * star h0)),
      Lp.multiplicationOperator_comp_multiplicationOperator]
  rw [coe_weightedDTTO_apply]; change (ambientSubspace M)ᗮ.starProjection g = _
  rw [Submodule.starProjection_orthogonal', sub_apply, one_apply_eq_self,
    ← hittIsometryCLM_adjoint_apply hmul g, hVk]; abel

/-! ### Harmonic RKHS on $\mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$ -/

/-- Conjugate-analytic extension $f_-^\#(\lambda) = \sum_{n \ge 1} \widehat{f_-}(-n) \bar\lambda^n$
of a function $f_- \in H^2_-$ to the open unit disk $\mathbb{D}$. -/
noncomputable def coanalyticExt (f : ↥TauCeti.hardySubmoduleᗮ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, fourierCoeff (f : L2T) (-(n : ℤ) - 1) * (starRingEnd ℂ w) ^ (n + 1)

/-- Definitional formula for `coanalyticExt`. -/
theorem coanalyticExt_def (f : ↥TauCeti.hardySubmoduleᗮ) (w : ℂ) :
    coanalyticExt f w =
      ∑' n : ℕ, fourierCoeff (f : L2T) (-(n : ℤ) - 1) * (starRingEnd ℂ w) ^ (n + 1) := by rfl

/-- `coanalyticExt` expressed via `TauCeti.hardyFlip`:
$f_-^\#(w) = \bar{w} \, F_{U f_-}(\bar{w})$. -/
theorem coanalyticExt_eq_mul_diskFunction_hardyFlip (f : ↥TauCeti.hardySubmoduleᗮ) (w : ℂ) :
    coanalyticExt f w =
      starRingEnd ℂ w * (TauCeti.hardyFlip f).diskFunction (starRingEnd ℂ w) := by
  rw [coanalyticExt_def, TauCeti.HardySpace.diskFunction_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← TauCeti.hardyBasis_repr, TauCeti.hardyBasis_repr_hardyFlip, TauCeti.negativeHardyBasis_repr,
    pow_succ']; ring

/-- Pointwise bound $|f_-^\#(w)| \le \|f_-\|_2 \frac{|w|}{\sqrt{1 - |w|^2}}$ for $|w| < 1$. -/
theorem norm_coanalyticExt_le (f : ↥TauCeti.hardySubmoduleᗮ) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖coanalyticExt f w‖ ≤ ‖f‖ * (‖w‖ / Real.sqrt (1 - ‖w‖ ^ 2)) := by
  rw [coanalyticExt_eq_mul_diskFunction_hardyFlip, norm_mul, Complex.norm_conj]
  have hle := (TauCeti.hardyFlip f).norm_diskFunction_le (by rwa [Complex.norm_conj])
  rw [Complex.norm_conj, TauCeti.hardyFlip.norm_map] at hle
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg w)).trans_eq (by ring)

/-- Harmonic extension $f(\lambda) = f_+(\lambda) + f_-^\#(\lambda)$ of an element
$f = f_+ + f_- \in \mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$ to the open unit disk
$\mathbb{D}$. -/
noncomputable def harmonicExt (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (f : ↥(ambientSubspace M)ᗮ) (w : ℂ) : ℂ :=
  ((ambientSubspaceEquiv (analyticDefectSpace M)).symm
    ((ambientSubspace (analyticDefectSpace M)).orthogonalProjectionOnto
      ((ambientSubspace M)ᗮ.starProjection (f : L2T))) : TauCeti.HardySpace).diskFunction w +
    coanalyticExt (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
      ((ambientSubspace M)ᗮ.starProjection (f : L2T))) w

/-- Definitional formula for `harmonicExt`. -/
theorem harmonicExt_def (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (f : ↥(ambientSubspace M)ᗮ) (w : ℂ) :
    harmonicExt M f w =
      ((ambientSubspaceEquiv (analyticDefectSpace M)).symm
        ((ambientSubspace (analyticDefectSpace M)).orthogonalProjectionOnto
          ((ambientSubspace M)ᗮ.starProjection (f : L2T))) :
        TauCeti.HardySpace).diskFunction w +
        coanalyticExt (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
          ((ambientSubspace M)ᗮ.starProjection (f : L2T))) w := by rfl

private lemma harmonicExt_eq_add_parts (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (f : ↥(ambientSubspace M)ᗮ) (w : ℂ) :
    harmonicExt M f w =
      ((ambientSubspaceEquiv (analyticDefectSpace M)).symm
        ((ambientSubspace (analyticDefectSpace M)).orthogonalProjectionOnto (f : L2T)) :
        TauCeti.HardySpace).diskFunction w +
      coanalyticExt (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto (f : L2T)) w := by
  rw [harmonicExt_def, Submodule.starProjection_eq_self_iff.mpr f.2]

private lemma coe_orthogonalProjection_orthogonal_add (M : Submodule ℂ TauCeti.HardySpace)
    [CompleteSpace M] (f : ↥(ambientSubspace M)ᗮ) :
    (f : L2T) =
      (((ambientSubspaceEquiv (analyticDefectSpace M)).symm
          ((ambientSubspace (analyticDefectSpace M)).orthogonalProjectionOnto (f : L2T)) :
          TauCeti.HardySpace) : L2T) +
        (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto (f : L2T) : L2T) := by
  have h1 := congrArg (· (f : L2T)) (starProjection_ambientSubspace_orthogonal_eq_add M)
  rw [add_apply, Submodule.starProjection_eq_self_iff.mpr f.2] at h1
  rwa [coe_ambientSubspaceEquiv_symm]

/-- **Injectivity of the harmonic realization:** if `harmonicExt M f` vanishes on
$\mathbb{D}$, then $f = 0$. -/
theorem harmonicExt_injective (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    {f : ↥(ambientSubspace M)ᗮ}
    (hf : ∀ w ∈ Metric.ball (0 : ℂ) 1, harmonicExt M f w = 0) : f = 0 := by
  let fN : TauCeti.HardySpace := ((ambientSubspaceEquiv (analyticDefectSpace M)).symm
    ((ambientSubspace (analyticDefectSpace M)).orthogonalProjectionOnto (f : L2T))).1
  let fminus := TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto (f : L2T)
  have hf_eq (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      fN.diskFunction w + coanalyticExt fminus w = 0 := by
    simpa only [fN, fminus, ← harmonicExt_eq_add_parts] using hf w hw
  let g₂Coeff : ℕ → ℂ := fun n ↦ starRingEnd ℂ (fourierCoeff (fminus : L2T) (-(n : ℤ) - 1))
  have hg₂_mem : Memℓp g₂Coeff 2 := memℓp_gen (((lp.memℓp
    (TauCeti.hardyBasis.repr (TauCeti.hardyFlip fminus))).summable (by norm_num)).congr fun n ↦ by
      simp [g₂Coeff, TauCeti.hardyBasis_repr_hardyFlip, TauCeti.negativeHardyBasis_repr])
  let g₂ : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨g₂Coeff, hg₂_mem⟩
  let G : ℂ → ℂ := (TauCeti.hardyShift g₂).diskFunction
  have hG_star (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      starRingEnd ℂ (G w) = coanalyticExt fminus w := by
    rw [show G w = (TauCeti.hardyShift g₂).diskFunction w from rfl,
      TauCeti.diskFunction_hardyShift g₂ (mem_ball_zero_iff.mp hw),
      TauCeti.HardySpace.diskFunction_def, coanalyticExt_def]
    have hcoeff (n : ℕ) : fourierCoeff (g₂ : L2T) (n : ℤ) = g₂Coeff n := by
      rw [← TauCeti.hardyBasis_repr]; simp [g₂]
    have htsum : starRingEnd ℂ (∑' n : ℕ, fourierCoeff (g₂ : L2T) (n : ℤ) * w ^ n) =
        ∑' n : ℕ, starRingEnd ℂ (fourierCoeff (g₂ : L2T) (n : ℤ) * w ^ n) := by
      have hhs : HasSum (fun n : ℕ ↦ fourierCoeff (g₂ : L2T) (n : ℤ) * w ^ n)
          (∑' n : ℕ, fourierCoeff (g₂ : L2T) (n : ℤ) * w ^ n) :=
        ((g₂.summable_norm_fourierCoeff_mul_pow (mem_ball_zero_iff.mp hw)).of_norm).hasSum
      exact (hhs.map (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.conjCLE.continuous).tsum_eq.symm
    rw [map_mul, htsum, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [map_mul, map_pow, hcoeff]; simp only [g₂Coeff, starRingEnd_self_apply, pow_succ']; ring
  have hFG (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      fN.diskFunction w = -starRingEnd ℂ (G w) := by
    rw [hG_star w hw]; exact eq_neg_of_add_eq_zero_left (hf_eq w hw)
  have hderiv_zero : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv fN.diskFunction w = 0 := fun w hw ↦ by
    have hF_fd := ((fN.differentiableOn_diskFunction w hw).differentiableAt
      (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt.complexToReal_fderiv
    have hG_fd := (-Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp w
      (((TauCeti.hardyShift g₂).differentiableOn_diskFunction w hw).differentiableAt
        (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt.complexToReal_fderiv
    have hfderiv := hF_fd.unique (hG_fd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hFG))
    have h1 : deriv fN.diskFunction w = -starRingEnd ℂ (deriv G w) := by
      simpa [Complex.conjCLE_apply] using DFunLike.congr_fun hfderiv (1 : ℂ)
    have hI : deriv fN.diskFunction w * Complex.I = starRingEnd ℂ (deriv G w) * Complex.I := by
      simpa [Complex.conjCLE_apply] using DFunLike.congr_fun hfderiv Complex.I
    exact (mul_eq_zero.mp (show 2 * deriv fN.diskFunction w = 0 by
      linear_combination h1 + mul_right_cancel₀ Complex.I_ne_zero hI)).resolve_left (by norm_num)
  have hfN0 : fN.diskFunction 0 = 0 := by
    have h0 := hf_eq 0 (Metric.mem_ball_self zero_lt_one)
    rwa [coanalyticExt_eq_mul_diskFunction_hardyFlip, map_zero, zero_mul, add_zero] at h0
  have hfN_zero : fN = 0 := (TauCeti.HardySpace.eqOn_diskFunction_zero_iff fN).mp fun w hw ↦
    (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected
      fN.differentiableOn_diskFunction hderiv_zero hw (Metric.mem_ball_self zero_lt_one)).trans hfN0
  have hG_zero : TauCeti.hardyShift g₂ = 0 := by
    rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]; intro w hw
    have hw_conj := hFG w hw; rw [hfN_zero, TauCeti.HardySpace.diskFunction_zero] at hw_conj
    exact (map_eq_zero_iff _ (RingHom.injective _)).mp (neg_eq_zero.mp hw_conj.symm)
  have hfminus_zero : fminus = 0 := by
    have hg₂_zero : g₂ = 0 := by
      rw [← norm_eq_zero, ← TauCeti.norm_hardyShift_apply g₂, hG_zero, norm_zero]
    apply TauCeti.hardyFlip.injective; apply TauCeti.hardyBasis.repr.injective; ext n
    have hn := congrArg (fun x : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr x n) hg₂_zero
    simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, g₂,
      LinearIsometryEquiv.apply_symm_apply, g₂Coeff] at hn
    rw [map_zero, map_zero, lp.coeFn_zero, Pi.zero_apply,
      TauCeti.hardyBasis_repr_hardyFlip, TauCeti.negativeHardyBasis_repr]
    exact (map_eq_zero_iff _ (RingHom.injective _)).mp hn
  apply Subtype.ext; rw [coe_orthogonalProjection_orthogonal_add M f]
  change (fN : L2T) + (fminus : L2T) = 0
  rw [hfN_zero, hfminus_zero, Submodule.coe_zero, Submodule.coe_zero, add_zero]

/-- Reproducing kernel $k_\lambda^-(z) = \sum_{n \ge 1} \lambda^n \bar{z}^n$ on the co-analytic
space $H^2_-$, given via `TauCeti.hardyFlip` as $U^*(\lambda k_{\bar\lambda})$. -/
noncomputable def coanalyticKernel (w : Metric.ball (0 : ℂ) 1) : ↥TauCeti.hardySubmoduleᗮ :=
  TauCeti.hardyFlip.symm ((w : ℂ) • TauCeti.HardySpace.reproducingKernel
    ⟨starRingEnd ℂ (w : ℂ), mem_ball_zero_iff.mpr
      (by simpa only [Complex.norm_conj] using mem_ball_zero_iff.mp w.2)⟩)

/-- Definitional formula for `coanalyticKernel`. -/
theorem coanalyticKernel_def (w : Metric.ball (0 : ℂ) 1) :
    coanalyticKernel w = TauCeti.hardyFlip.symm
      ((w : ℂ) • TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (w : ℂ), mem_ball_zero_iff.mpr
        (by simpa only [Complex.norm_conj] using mem_ball_zero_iff.mp w.2)⟩) := by rfl

/-- Reproducing identity $\langle k_\lambda^-, f_- \rangle_{\mathbb{C}} =
f_-^\#(\lambda)$ for $f_- \in H^2_-$. -/
theorem inner_coanalyticKernel (w : Metric.ball (0 : ℂ) 1) (f : ↥TauCeti.hardySubmoduleᗮ) :
    ⟪coanalyticKernel w, f⟫_ℂ = coanalyticExt f w := by
  rw [coanalyticKernel_def, ← TauCeti.hardyFlip.inner_map_map,
    TauCeti.hardyFlip.apply_symm_apply, inner_smul_left,
    TauCeti.HardySpace.inner_reproducingKernel, coanalyticExt_eq_mul_diskFunction_hardyFlip]

/-- Explicit closed form $k_w^-(z) = \frac{w \bar{z}}{1 - w \bar{z}}$ for $|z| < 1$. -/
theorem coanalyticExt_coanalyticKernel (w : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    coanalyticExt (coanalyticKernel w) z =
      (w : ℂ) * starRingEnd ℂ z / (1 - (w : ℂ) * starRingEnd ℂ z) := by
  rw [coanalyticExt_eq_mul_diskFunction_hardyFlip, coanalyticKernel_def,
    TauCeti.hardyFlip.apply_symm_apply, TauCeti.HardySpace.diskFunction_smul,
    TauCeti.HardySpace.diskFunction_reproducingKernel _ (by rwa [Complex.norm_conj])]
  change starRingEnd ℂ z * ((w : ℂ) * (1 - starRingEnd ℂ (starRingEnd ℂ (w : ℂ)) *
    starRingEnd ℂ z)⁻¹) = _
  rw [starRingEnd_self_apply]; ring

/-- Reproducing kernel $R_\lambda^{\mathcal{N}} = P_{\mathcal{N}} k_\lambda$ for the analytic
defect space $\mathcal{N} = H^2 \ominus \mathcal{M}$. -/
noncomputable def defectKernel (M : Submodule ℂ TauCeti.HardySpace) (w : Metric.ball (0 : ℂ) 1) :
    ↥(analyticDefectSpace M) :=
  (analyticDefectSpace M).orthogonalProjectionOnto (TauCeti.HardySpace.reproducingKernel w)

/-- Definitional formula for `defectKernel`. -/
theorem defectKernel_def (M : Submodule ℂ TauCeti.HardySpace) (w : Metric.ball (0 : ℂ) 1) :
    defectKernel M w =
      (analyticDefectSpace M).orthogonalProjectionOnto
        (TauCeti.HardySpace.reproducingKernel w) := by
  rfl

/-- Reproducing identity $\langle R_\lambda^{\mathcal{N}}, f_+ \rangle_{\mathbb{C}} =
f_+(\lambda)$ for $f_+ \in \mathcal{N}$. -/
theorem inner_defectKernel (M : Submodule ℂ TauCeti.HardySpace) (w : Metric.ball (0 : ℂ) 1)
    (f : ↥(analyticDefectSpace M)) :
    ⟪defectKernel M w, f⟫_ℂ = (f : TauCeti.HardySpace).diskFunction w := by
  rw [defectKernel_def, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact TauCeti.HardySpace.inner_reproducingKernel w (f : TauCeti.HardySpace)

private lemma diskFunction_hittUnitary_apply {h : TauCeti.HardySpace}
    {K M : Submodule ℂ TauCeti.HardySpace} (hmul : IsIsometricMultiplier h K M)
    (k : K) {w : ℂ} (hw : ‖w‖ < 1) :
    ((hittUnitary hmul k : M) : TauCeti.HardySpace).diskFunction w =
      h.diskFunction w * (k : TauCeti.HardySpace).diskFunction w := by
  have hfc (n : ℕ) :
      fourierCoeff (((hittUnitary hmul k : M).1 : TauCeti.HardySpace) : L2T) (n : ℤ) =
        ∑ j ∈ Finset.range (n + 1),
          fourierCoeff (h : L2T) (j : ℤ) * fourierCoeff (k.1 : L2T) ((n - j : ℕ) : ℤ) := by
    have hparse := MeasureTheory.MemLp.hasSum_fourierCoeff_mul
      (Lp.memLp (h : L2T)) (Lp.memLp (k.1 : L2T)) (n : ℤ)
    rw [fourierCoeff_congr_ae (hittUnitary_ae hmul k),
      show (fun t ↦ (h : L2T) t * (k.1 : L2T) t) = (⇑(h : L2T) * ⇑(k.1 : L2T)) from rfl,
      ← hparse.tsum_eq,
      tsum_eq_sum (s := (Finset.range (n + 1)).image Int.ofNat) fun m hm ↦ by
        by_contra hne; rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
        have hm0 : 0 ≤ m := by
          by_contra hlt; exact h1 (TauCeti.HardySpace.fourierCoeff_eq_zero h (by omega))
        have hmn : m ≤ (n : ℤ) := by
          by_contra hgt; exact h2 (TauCeti.HardySpace.fourierCoeff_eq_zero k.1 (by omega))
        lift m to ℕ using hm0
        exact hm (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩),
      Finset.sum_image (fun _ _ _ _ heq ↦ Int.ofNat.inj heq)]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Int.ofNat_eq_natCast, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [TauCeti.HardySpace.diskFunction_def, TauCeti.HardySpace.diskFunction_def,
    TauCeti.HardySpace.diskFunction_def, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (h.summable_norm_fourierCoeff_mul_pow hw) (k.1.summable_norm_fourierCoeff_mul_pow hw)]
  refine tsum_congr fun n ↦ ?_
  rw [hfc n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [show w ^ n = w ^ j * w ^ (n - j) from by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]; ring

/-- Explicit formula for the analytic defect kernel:
$R_\lambda^{\mathcal{N}}(z) = \frac{1}{1 - \bar{\lambda} z} -
\overline{h(\lambda)} h(z) \frac{1 - \overline{u(\lambda)} u(z)}{1 - \bar{\lambda} z}$. -/
theorem diskFunction_defectKernel {h : TauCeti.HardySpace} {u : LinfT}
    {M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (hu : TauCeti.IsInnerMultiplier u) (w : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (defectKernel M w : TauCeti.HardySpace).diskFunction z =
      (1 - starRingEnd ℂ (w : ℂ) * z)⁻¹ -
        starRingEnd ℂ (h.diskFunction w) * h.diskFunction z *
          ((1 - starRingEnd ℂ ((TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction w) *
            (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction z) /
            (1 - starRingEnd ℂ (w : ℂ) * z)) := by
  have : CompleteSpace M := (hittUnitary hmul).toIsometryEquiv.completeSpace_iff.mp inferInstance
  have hsplit : (defectKernel M w : TauCeti.HardySpace) =
      TauCeti.HardySpace.reproducingKernel w -
        M.starProjection (TauCeti.HardySpace.reproducingKernel w) := by
    change Mᗮ.starProjection (TauCeti.HardySpace.reproducingKernel w) = _
    rw [Submodule.starProjection_orthogonal_val]
  let k : HardyModelSpace.hardyModelSpace u :=
    (hittUnitary hmul).symm (M.orthogonalProjectionOnto (TauCeti.HardySpace.reproducingKernel w))
  have hk_eq : k =
      starRingEnd ℂ (h.diskFunction w) • HardyModelSpace.modelReproducingKernel u w := by
    refine ext_inner_right ℂ fun k' ↦ ?_
    rw [← (hittUnitary hmul).inner_map_map, (hittUnitary hmul).apply_symm_apply,
      inner_proj_reproducingKernel w (hittUnitary hmul k'),
      diskFunction_hittUnitary_apply hmul k' (mem_ball_zero_iff.mp w.2), inner_smul_left,
      starRingEnd_self_apply, HardyModelSpace.inner_modelReproducingKernel]
  have hproj_eq :
      M.starProjection (TauCeti.HardySpace.reproducingKernel w) =
        starRingEnd ℂ (h.diskFunction w) •
          ((hittUnitary hmul (HardyModelSpace.modelReproducingKernel u w) : M) :
            TauCeti.HardySpace) := by
    have hV := congrArg (fun x ↦ ((hittUnitary hmul x : M) : TauCeti.HardySpace)) hk_eq
    dsimp only [k] at hV; rw [(hittUnitary hmul).apply_symm_apply] at hV
    simpa only [Submodule.starProjection_apply, map_smul, Submodule.coe_smul] using hV
  rw [hsplit, TauCeti.HardySpace.diskFunction_sub _ _ hz, hproj_eq,
    TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_reproducingKernel w hz,
    diskFunction_hittUnitary_apply hmul (HardyModelSpace.modelReproducingKernel u w) hz,
    HardyModelSpace.diskFunction_modelReproducingKernel_of_isInnerMultiplier hu w hz]; ring

/-- Reproducing kernel $K_\lambda^{\mathcal{M}^\perp} = R_\lambda^{\mathcal{N}} + k_\lambda^-$
of $\mathcal{M}^\perp = \mathcal{N} \oplus H^2_-$. -/
noncomputable def complementKernel (M : Submodule ℂ TauCeti.HardySpace)
    (w : Metric.ball (0 : ℂ) 1) : ↥(ambientSubspace M)ᗮ :=
  ⟨((defectKernel M w : TauCeti.HardySpace) : L2T) + (coanalyticKernel w : L2T),
    (ambientSubspace M)ᗮ.add_mem
      (ambientSubspace_analyticDefectSpace_le_orthogonal M
        ⟨defectKernel M w, (defectKernel M w).2, rfl⟩)
      (hardySubmodule_orthogonal_le_ambientSubspace_orthogonal M (coanalyticKernel w).2)⟩

/-- Definitional formula for `complementKernel`. -/
theorem complementKernel_def (M : Submodule ℂ TauCeti.HardySpace)
    (w : Metric.ball (0 : ℂ) 1) :
    (complementKernel M w : L2T) =
      ((defectKernel M w : TauCeti.HardySpace) : L2T) + (coanalyticKernel w : L2T) := by rfl

private lemma hardy_inner_orth (x : TauCeti.HardySpace) (y : ↥TauCeti.hardySubmoduleᗮ) :
    ⟪(x : L2T), (y : L2T)⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal TauCeti.hardySubmodule _).mp y.2 (x : L2T) x.2

/-- Reproducing identity $\langle K_\lambda^{\mathcal{M}^\perp}, f \rangle_{\mathbb{C}} =
f(\lambda)$ for $f \in \mathcal{M}^\perp$. -/
theorem inner_complementKernel (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (w : Metric.ball (0 : ℂ) 1) (f : ↥(ambientSubspace M)ᗮ) :
    ⟪complementKernel M w, f⟫_ℂ = harmonicExt M f w := by
  let fN := (ambientSubspaceEquiv (analyticDefectSpace M)).symm
    ((ambientSubspace (analyticDefectSpace M)).orthogonalProjectionOnto (f : L2T))
  let fminus := TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto (f : L2T)
  have h1 : ⟪complementKernel M w, f⟫_ℂ =
      ⟪((defectKernel M w : TauCeti.HardySpace) : L2T) + (coanalyticKernel w : L2T),
        ((fN : TauCeti.HardySpace) : L2T) + (fminus : L2T)⟫_ℂ := by
    change ⟪(complementKernel M w : L2T), (f : L2T)⟫_ℂ = _
    rw [complementKernel_def, coe_orthogonalProjection_orthogonal_add M f]
  rw [h1, inner_add_left, inner_add_right, inner_add_right,
    hardy_inner_orth (defectKernel M w).1 fminus,
    inner_eq_zero_symm.mpr (hardy_inner_orth fN.1 (coanalyticKernel w)), add_zero, zero_add]
  change ⟪defectKernel M w, fN⟫_ℂ + ⟪coanalyticKernel w, fminus⟫_ℂ = _
  rw [inner_defectKernel, inner_coanalyticKernel, ← harmonicExt_eq_add_parts]

/-- Explicit harmonic formula for the reproducing kernel of $\mathcal{M}^\perp$:
$K_w^{\mathcal{M}^\perp}(z) = \left(\frac{1}{1 - \bar{w} z} - \overline{h(w)} h(z)
\frac{1 - \overline{u(w)} u(z)}{1 - \bar{w} z}\right) + \frac{w \bar{z}}{1 - w \bar{z}}$. -/
theorem harmonicExt_complementKernel {h : TauCeti.HardySpace} {u : LinfT}
    {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (hu : TauCeti.IsInnerMultiplier u) (w : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    harmonicExt M (complementKernel M w) z =
      ((1 - starRingEnd ℂ (w : ℂ) * z)⁻¹ -
        starRingEnd ℂ (h.diskFunction w) * h.diskFunction z *
          ((1 - starRingEnd ℂ ((TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction w) *
            (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction z) /
            (1 - starRingEnd ℂ (w : ℂ) * z))) +
        (w : ℂ) * starRingEnd ℂ z / (1 - (w : ℂ) * starRingEnd ℂ z) := by
  have hpartN :
      (ambientSubspace (analyticDefectSpace M)).orthogonalProjectionOnto
        (complementKernel M w : L2T) =
        ambientSubspaceEquiv (analyticDefectSpace M) (defectKernel M w) := by
    have h0 : (ambientSubspace (analyticDefectSpace M)).orthogonalProjectionOnto
        (coanalyticKernel w : L2T) = 0 :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr
        ((Submodule.mem_orthogonal _ _).mpr fun _ hx ↦ by
          obtain ⟨n, _, rfl⟩ := mem_ambientSubspace_iff.mp hx; exact hardy_inner_orth n _)
    rw [complementKernel_def, map_add, h0, add_zero]
    exact Subtype.ext (by
      rw [← Submodule.starProjection_apply,
        ← coe_ambientSubspaceEquiv (analyticDefectSpace M) (defectKernel M w),
        Submodule.starProjection_eq_self_iff.mpr
          (ambientSubspaceEquiv (analyticDefectSpace M) (defectKernel M w)).2])
  have hpartMinus :
      TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto (complementKernel M w : L2T) =
        coanalyticKernel w := by
    have h0 : TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
        ((defectKernel M w : TauCeti.HardySpace) : L2T) = 0 :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr
        ((Submodule.mem_orthogonal _ _).mpr fun y hy ↦
          inner_eq_zero_symm.mpr (hardy_inner_orth (defectKernel M w).1 ⟨y, hy⟩))
    rw [complementKernel_def, map_add, h0, zero_add]
    exact Subtype.ext (by
      rw [← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.mpr
        (coanalyticKernel w).2])
  rw [harmonicExt_eq_add_parts, hpartN,
    (ambientSubspaceEquiv (analyticDefectSpace M)).symm_apply_apply, hpartMinus,
    diskFunction_defectKernel hmul hu w hz, coanalyticExt_coanalyticKernel w hz]

end

end Papers.arxiv_2608_03334
