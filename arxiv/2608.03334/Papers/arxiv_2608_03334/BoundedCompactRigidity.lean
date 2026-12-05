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
public import PaperLib.Analysis.InnerProductSpace.HilbertConjugation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundedness, Compactness, Rigidity, and Complex Symmetry for Weighted DTTOs

Formalization of Sections 3.1, 3.2, and 3.3 of Sudip Ranjan Bhuia, *Nearly invariant subspaces
and weighted dual truncated Toeplitz operators* (`arXiv:2608.03334`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03334.norm_weightedDTTO` — norm equality
  $\|D_\varphi^{\mathcal{M}}\| = \|\varphi\|_\infty$ (Theorem 3.4).
* `Papers.arxiv_2608_03334.isCompactOperator_toeplitz_iff`,
  `Papers.arxiv_2608_03334.isCompactOperator_dualToeplitz_iff`, and
  `Papers.arxiv_2608_03334.isCompactOperator_weightedDTTO_iff` — compactness characterization
  $D_\varphi^{\mathcal{M}}$ compact $\iff \varphi = 0$ a.e. (Theorem 3.5).
* `Papers.arxiv_2608_03334.IsInnerHardy`, `Papers.arxiv_2608_03334.rigidityUnitary`,
  `Papers.arxiv_2608_03334.rigidity_unitary_iff_isInner`, and
  `Papers.arxiv_2608_03334.rigidity_intertwining` — unitary equivalence between
  $D_\varphi^{\mathcal{M}}$ and the classical DTTO $D_\varphi$ holds via multiplication by $h$
  if and only if $h$ is inner (Theorem 3.6).
* `Papers.arxiv_2608_03334.twistWeight`, `Papers.arxiv_2608_03334.ae_norm_twistWeight_eq_one`,
  `Papers.arxiv_2608_03334.twistedConjugation`,
  `Papers.arxiv_2608_03334.twistedConjugation_mapsTo_ambientSubspace`,
  `Papers.arxiv_2608_03334.twistedConjugation_mapsTo_orthogonal`,
  `Papers.arxiv_2608_03334.complementConjugation`,
  `Papers.arxiv_2608_03334.weightedDTTO_isSymmetric`, and
  `Papers.arxiv_2608_03334.weightedDTTO_isComplexSymmetric` — complex symmetry of
  $D_\varphi^{\mathcal{M}}$ with respect to the twisted conjugation
  $J_{\mathcal{M}} f = u \bar{z} (h / \bar{h}) \bar{f}$ (Definition 3.8, Remark 3.9,
  Lemma 3.10, Theorem 3.11).
-/

namespace Papers.arxiv_2608_03334

open MeasureTheory Complex Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

/-! ### Section 3.1: Boundedness and compactness -/

private noncomputable def negativeInclusion (M : Submodule ℂ TauCeti.HardySpace) :
    ↥TauCeti.hardySubmoduleᗮ →L[ℂ] ↥(ambientSubspace M)ᗮ :=
  (LinearIsometry.mk
    (Submodule.inclusion (hardySubmodule_orthogonal_le_ambientSubspace_orthogonal M))
    fun _ ↦ rfl).toContinuousLinearMap

private lemma norm_negativeInclusion_le (M : Submodule ℂ TauCeti.HardySpace) :
    ‖negativeInclusion M‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    rfl

private noncomputable def negativeProjection (M : Submodule ℂ TauCeti.HardySpace) :
    ↥(ambientSubspace M)ᗮ →L[ℂ] ↥TauCeti.hardySubmoduleᗮ :=
  TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ∘L (ambientSubspace M)ᗮ.subtypeL

private lemma norm_negativeProjection_le (M : Submodule ℂ TauCeti.HardySpace) :
    ‖negativeProjection M‖ ≤ 1 := by
  calc ‖negativeProjection M‖
      ≤ ‖TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto‖ *
          ‖(ambientSubspace M)ᗮ.subtypeL‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := by
        gcongr
        · exact TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto_norm_le
        · exact (ambientSubspace M)ᗮ.norm_subtypeL_le
    _ = 1 := mul_one 1

private lemma dualToeplitz_eq_comp_weightedDTTO (M : Submodule ℂ TauCeti.HardySpace)
    [CompleteSpace M] (φ : LinfT) :
    dualToeplitz φ =
      negativeProjection M ∘L weightedDTTO M φ ∘L negativeInclusion M := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  have hsub := hardySubmodule_orthogonal_le_ambientSubspace_orthogonal M
  let f' : ↥(ambientSubspace M)ᗮ := negativeInclusion M f
  let g' : ↥(ambientSubspace M)ᗮ := ⟨(g : L2T), hsub g.2⟩
  rw [dualToeplitz_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, negativeProjection,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hrhs : ⟪g', weightedDTTO M φ f'⟫_ℂ =
      ⟪(g' : L2T), Lp.multiplicationOperator φ (f' : L2T)⟫_ℂ := by
    rw [weightedDTTO_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hrhs.symm

/-- **Theorem 3.4** (`thm:boundedness`): for any $\varphi \in L^\infty(\mathbb{T})$, the
weighted dual truncated Toeplitz operator $D_\varphi^{\mathcal{M}}$ is bounded on
$\mathcal{M}^\perp$ with operator norm $\|D_\varphi^{\mathcal{M}}\| = \|\varphi\|_\infty$. -/
@[simp]
theorem norm_weightedDTTO (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M] (φ : LinfT) :
    ‖weightedDTTO M φ‖ = ‖φ‖ := by
  have hle : ‖weightedDTTO M φ‖ ≤ ‖φ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f ↦ ?_
    rw [weightedDTTO_apply]
    calc ‖(ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator φ (f : L2T))‖
        ≤ ‖Lp.multiplicationOperator φ (f : L2T)‖ :=
          Submodule.norm_orthogonalProjectionOnto_apply_le _ _
      _ ≤ ‖φ‖ * ‖(f : L2T)‖ := Lp.norm_multiplicationOperator_apply_le φ (f : L2T)
      _ = ‖φ‖ * ‖f‖ := rfl
  have hge : ‖φ‖ ≤ ‖weightedDTTO M φ‖ := by
    rw [← norm_dualToeplitz φ, dualToeplitz_eq_comp_weightedDTTO M φ]
    calc ‖negativeProjection M ∘L (weightedDTTO M φ ∘L negativeInclusion M)‖
        ≤ ‖negativeProjection M‖ * ‖weightedDTTO M φ ∘L negativeInclusion M‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖negativeProjection M‖ * (‖weightedDTTO M φ‖ * ‖negativeInclusion M‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖weightedDTTO M φ‖ * 1) := by
          gcongr
          · exact norm_negativeProjection_le M
          · exact norm_negativeInclusion_le M
      _ = ‖weightedDTTO M φ‖ := by ring
  exact le_antisymm hle hge

private lemma adjoint_hardyShift_toeplitz_hardyShift (φ : LinfT) (g : TauCeti.HardySpace) :
    ContinuousLinearMap.adjoint TauCeti.hardyShift (TauCeti.toeplitz φ (TauCeti.hardyShift g)) =
      TauCeti.toeplitz φ g := by
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, TauCeti.inner_toeplitz_apply,
    TauCeti.inner_toeplitz_apply, TauCeti.coe_hardyShift_apply, TauCeti.coe_hardyShift_apply]
  have hcomm : φ • (fourierLp (T := 1) ∞ 1 • (g : L2T)) =
      fourierLp (T := 1) ∞ 1 • (φ • (g : L2T)) := by
    have h := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (g : L2T))
      (Lp.commute_multiplicationOperator (E := ℂ) φ (fourierLp (T := 1) ∞ 1)).eq
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      Lp.multiplicationOperator_apply] using h
  rw [hcomm, ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply]
  exact (LinearIsometry.mk
    (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1)).toLinearMap
    (Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
      (TauCeti.ae_norm_fourierLp_eq_one ∞ 1))).inner_map_map _ _

private lemma adjoint_hardyShift_pow_toeplitz_hardyShift_pow (φ : LinfT)
    (n : ℕ) (f : TauCeti.HardySpace) :
    ((ContinuousLinearMap.adjoint TauCeti.hardyShift) ^ n)
        (TauCeti.toeplitz φ ((TauCeti.hardyShift ^ n) f)) =
      TauCeti.toeplitz φ f := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
      adjoint_hardyShift_toeplitz_hardyShift, ih]

private lemma inner_hardyShift_pow_right (n : ℕ) (g f : TauCeti.HardySpace) :
    ⟪g, (TauCeti.hardyShift ^ n) f⟫_ℂ =
      ⟪((ContinuousLinearMap.adjoint TauCeti.hardyShift) ^ n) g, f⟫_ℂ := by
  induction n generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, ih,
      pow_succ, mul_apply_eq_comp]

private lemma norm_adjoint_hardyShift_pow_apply_le (n : ℕ) (x : TauCeti.HardySpace) :
    ‖((ContinuousLinearMap.adjoint TauCeti.hardyShift) ^ n) x‖ ≤ ‖x‖ := by
  have h1 : ‖ContinuousLinearMap.adjoint TauCeti.hardyShift‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul, TauCeti.norm_hardyShift_apply]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h1).trans ih)

/-- A Hardy Toeplitz operator $T_\varphi$ is compact if and only if $\varphi = 0$ a.e. -/
theorem isCompactOperator_toeplitz_iff (φ : LinfT) :
    IsCompactOperator (TauCeti.toeplitz φ) ↔ φ = 0 := by
  constructor
  · intro hK
    apply TauCeti.toeplitz_injective
    rw [map_zero]
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [zero_apply]
    let u : ℕ → TauCeti.HardySpace := fun n ↦ (TauCeti.hardyShift ^ n) f
    have hu : ∀ n : ℕ, ‖u n‖ ≤ ‖f‖ := fun n ↦ by
      have hiso : Isometry (TauCeti.hardyShift ^ n) := by
        rw [TauCeti.hardyShift_pow]
        exact TauCeti.isometry_toeplitz_fourierLp_natCast n
      have hn : ‖u n‖ = ‖f‖ := by
        simpa [u, dist_zero_right] using hiso.dist_eq f 0
      exact hn.le
    obtain ⟨y, ψ, hψ, hlim⟩ := hK.exists_subseq_tendsto hu
    have hy0 : y = 0 := by
      apply TauCeti.hardyBasis.repr.injective
      rw [map_zero]
      ext m
      rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
      have hlim1 : Tendsto (fun k ↦ ⟪TauCeti.hardyBasis m, TauCeti.toeplitz φ (u (ψ k))⟫_ℂ)
          atTop (𝓝 ⟪TauCeti.hardyBasis m, y⟫_ℂ) :=
        ((continuous_inner.comp (continuous_const.prodMk continuous_id)).tendsto y).comp hlim
      let g : TauCeti.HardySpace := TauCeti.toeplitz (star φ) (TauCeti.hardyBasis m)
      have hlim2 : Tendsto (fun k ↦ ⟪TauCeti.hardyBasis m, TauCeti.toeplitz φ (u (ψ k))⟫_ℂ)
          atTop (𝓝 0) := by
        have hrew (k : ℕ) : ⟪TauCeti.hardyBasis m, TauCeti.toeplitz φ (u (ψ k))⟫_ℂ =
            ⟪((ContinuousLinearMap.adjoint TauCeti.hardyShift) ^ ψ k) g, f⟫_ℂ :=
          calc ⟪TauCeti.hardyBasis m, TauCeti.toeplitz φ ((TauCeti.hardyShift ^ ψ k) f)⟫_ℂ
              = ⟪ContinuousLinearMap.adjoint (TauCeti.toeplitz φ) (TauCeti.hardyBasis m),
                  (TauCeti.hardyShift ^ ψ k) f⟫_ℂ :=
                (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
            _ = ⟪g, (TauCeti.hardyShift ^ ψ k) f⟫_ℂ := by
                rw [TauCeti.adjoint_toeplitz]
            _ = ⟪((ContinuousLinearMap.adjoint TauCeti.hardyShift) ^ ψ k) g, f⟫_ℂ :=
                inner_hardyShift_pow_right (ψ k) g f
        simp_rw [hrew]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_inner_le_norm _ _) ?_
        have hg := (HardyModelSpace.tendsto_norm_adjoint_hardyShift_pow_apply g).comp
          hψ.tendsto_atTop
        simpa using hg.mul_const ‖f‖
      exact tendsto_nhds_unique hlim1 hlim2
    rw [hy0] at hlim
    have hnorm0 : Tendsto (fun k ↦ ‖TauCeti.toeplitz φ (u (ψ k))‖) atTop (𝓝 0) := by
      simpa only [ContinuousLinearMap.coe_coe, norm_zero] using hlim.norm
    have hle0 : ‖TauCeti.toeplitz φ f‖ ≤ 0 := by
      refine ge_of_tendsto hnorm0 (Eventually.of_forall fun k ↦ ?_)
      have hid := adjoint_hardyShift_pow_toeplitz_hardyShift_pow φ (ψ k) f
      rw [← hid]
      exact norm_adjoint_hardyShift_pow_apply_le (ψ k) _
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  · rintro rfl
    rw [map_zero]
    convert (isCompactOperator_zero :
      IsCompactOperator (0 : TauCeti.HardySpace → TauCeti.HardySpace))

/-- A classical dual Toeplitz operator $S_\varphi$ is compact on $H^2_-$ if and only if
$\varphi = 0$ a.e. -/
theorem isCompactOperator_dualToeplitz_iff (φ : LinfT) :
    IsCompactOperator (dualToeplitz φ) ↔ φ = 0 := by
  constructor
  · intro hK
    have hT : IsCompactOperator (TauCeti.toeplitz (symbolFlip φ)) := by
      rw [← hardyFlip_conj_dualToeplitz φ]
      exact (hK.comp_clm
        TauCeti.hardyFlip.symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
        TauCeti.hardyFlip.toContinuousLinearEquiv.toContinuousLinearMap
    exact (symbolFlip_eq_zero_iff φ).mp ((isCompactOperator_toeplitz_iff (symbolFlip φ)).mp hT)
  · rintro rfl
    have h0 : dualToeplitz 0 = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      simp [dualToeplitz_apply, Lp.multiplicationOperator_zero]
    rw [h0]
    convert (isCompactOperator_zero :
      IsCompactOperator (0 : ↥TauCeti.hardySubmoduleᗮ → ↥TauCeti.hardySubmoduleᗮ))

/-- **Theorem 3.5** (`thm:compactness`): the weighted dual truncated Toeplitz operator
$D_\varphi^{\mathcal{M}}$ is compact on $\mathcal{M}^\perp$ if and only if $\varphi = 0$ a.e. -/
theorem isCompactOperator_weightedDTTO_iff (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (φ : LinfT) :
    IsCompactOperator (weightedDTTO M φ) ↔ φ = 0 := by
  constructor
  · intro hK
    have hS : IsCompactOperator (dualToeplitz φ) := by
      rw [dualToeplitz_eq_comp_weightedDTTO M φ]
      exact (hK.comp_clm (negativeInclusion M)).clm_comp (negativeProjection M)
    exact (isCompactOperator_dualToeplitz_iff φ).mp hS
  · rintro rfl
    rw [weightedDTTO_zero]
    convert (isCompactOperator_zero :
      IsCompactOperator (0 : ↥(ambientSubspace M)ᗮ → ↥(ambientSubspace M)ᗮ))

/-! ### Section 3.2: Unitary equivalence and rigidity -/

/-- A Hardy function $h \in H^2(\mathbb{T})$ is *inner* if it agrees almost everywhere on
$\mathbb{T}$ with an inner multiplier in $H^\infty(\mathbb{T})$. -/
def IsInnerHardy (h : TauCeti.HardySpace) : Prop :=
  ∃ hInf : LinfT, TauCeti.IsInnerMultiplier hInf ∧ (h : L2T) =ᵐ[haarT] hInf

/-- Definitional formula for `IsInnerHardy`. -/
theorem isInnerHardy_def (h : TauCeti.HardySpace) :
    IsInnerHardy h =
      (∃ hInf : LinfT, TauCeti.IsInnerMultiplier hInf ∧ (h : L2T) =ᵐ[haarT] hInf) := by
  rfl

/-- Unfolding characterization of `IsInnerHardy`. -/
@[simp]
theorem isInnerHardy_iff {h : TauCeti.HardySpace} :
    IsInnerHardy h ↔
      ∃ hInf : LinfT, TauCeti.IsInnerMultiplier hInf ∧ (h : L2T) =ᵐ[haarT] hInf :=
  Iff.rfl

private lemma star_mul_self_of_ae_norm_eq_one {u : LinfT} (hu : ∀ᵐ t ∂haarT, ‖u t‖ = 1) :
    star u * u = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (star u) u, Lp.coeFn_star u, hu,
    Lp.coeFn_one (E := ℂ) (μ := haarT)] with t hmul hst h1 ho
  rw [hmul, Pi.mul_apply, hst, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, h1, one_pow, Complex.ofReal_one, ho, Pi.one_apply]

private lemma mul_star_self_of_ae_norm_eq_one {u : LinfT} (hu : ∀ᵐ t ∂haarT, ‖u t‖ = 1) :
    u * star u = 1 := by
  rw [mul_comm]
  exact star_mul_self_of_ae_norm_eq_one hu

private noncomputable def mulUnitaryOfAeNormEqOne {u : LinfT}
    (hu : ∀ᵐ t ∂haarT, ‖u t‖ = 1) : L2T ≃ₗᵢ[ℂ] L2T :=
  have h1 : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
  have hleft : Lp.multiplicationOperator (star u) ∘L Lp.multiplicationOperator u =
      ContinuousLinearMap.id ℂ L2T := by
    rw [Lp.multiplicationOperator_comp_multiplicationOperator, star_mul_self_of_ae_norm_eq_one hu,
      h1, Lp.multiplicationOperator_algebraMap, one_smul]
  have hright : Lp.multiplicationOperator u ∘L Lp.multiplicationOperator (star u) =
      ContinuousLinearMap.id ℂ L2T := by
    rw [Lp.multiplicationOperator_comp_multiplicationOperator, mul_star_self_of_ae_norm_eq_one hu,
      h1, Lp.multiplicationOperator_algebraMap, one_smul]
  { toLinearEquiv :=
      { toFun := Lp.multiplicationOperator u
        invFun := Lp.multiplicationOperator (star u)
        left_inv := fun f ↦ DFunLike.congr_fun hleft f
        right_inv := fun f ↦ DFunLike.congr_fun hright f
        map_add' := map_add _
        map_smul' := map_smul _ }
    norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hu }

private lemma mulUnitary_maps_modelSpace {u hInf : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace} (hhInf : TauCeti.IsInnerMultiplier hInf)
    (hae : (h : L2T) =ᵐ[haarT] hInf)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    {x : L2T} (hx : x ∈ ambientModelSpace u) :
    mulUnitaryOfAeNormEqOne hhInf.ae_norm_eq_one x ∈ ambientSubspace M := by
  have hx' : x ∈ ambientSubspace (HardyModelSpace.hardyModelSpace u) := hx
  rw [mem_ambientSubspace_iff] at hx'
  rw [mem_ambientSubspace_iff]
  obtain ⟨k, hk, rfl⟩ := hx'
  obtain ⟨f, hfM, hfae, _⟩ := (isIsometricMultiplier_iff.mp hmul).1 k hk
  refine ⟨f, hfM, Lp.ext ?_⟩
  filter_upwards [hfae, hae,
    Lp.multiplicationOperator_ae hInf (k : L2T)] with t hft hht hmul_t
  change (f : L2T) t = (Lp.multiplicationOperator hInf (k : L2T)) t
  rw [hft, hht, hmul_t, smul_eq_mul]

private lemma mulUnitary_symm_maps_ambientSubspace {u hInf : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace} (hhInf : TauCeti.IsInnerMultiplier hInf)
    (hae : (h : L2T) =ᵐ[haarT] hInf)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    {y : L2T} (hy : y ∈ ambientSubspace M) :
    (mulUnitaryOfAeNormEqOne hhInf.ae_norm_eq_one).symm y ∈ ambientModelSpace u := by
  rw [mem_ambientSubspace_iff] at hy
  change _ ∈ ambientSubspace (HardyModelSpace.hardyModelSpace u)
  rw [mem_ambientSubspace_iff]
  obtain ⟨f, hfM, rfl⟩ := hy
  obtain ⟨k, hk, hfae⟩ := (isIsometricMultiplier_iff.mp hmul).2 f hfM
  have hmul_eq : Lp.multiplicationOperator hInf (k : L2T) = (f : L2T) := by
    apply Lp.ext
    filter_upwards [hfae, hae,
      Lp.multiplicationOperator_ae hInf (k : L2T)] with t hft hht hmul_t
    rw [hmul_t, smul_eq_mul, hft, hht]
  refine ⟨k, hk, ?_⟩
  rw [← hmul_eq]
  exact ((mulUnitaryOfAeNormEqOne hhInf.ae_norm_eq_one).symm_apply_apply (k : L2T)).symm

private lemma mulUnitary_maps_orthogonal {u hInf : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace} (hhInf : TauCeti.IsInnerMultiplier hInf)
    (hae : (h : L2T) =ᵐ[haarT] hInf)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    {f : L2T} (hf : f ∈ (ambientModelSpace u)ᗮ) :
    mulUnitaryOfAeNormEqOne hhInf.ae_norm_eq_one f ∈ (ambientSubspace M)ᗮ := by
  rw [Submodule.mem_orthogonal] at hf ⊢
  intro y hy
  let U := mulUnitaryOfAeNormEqOne hhInf.ae_norm_eq_one
  have hy' : U.symm y ∈ ambientModelSpace u :=
    mulUnitary_symm_maps_ambientSubspace hhInf hae hmul hy
  have hinner : ⟪y, U f⟫_ℂ = ⟪U (U.symm y), U f⟫_ℂ := by rw [U.apply_symm_apply]
  rw [hinner, U.inner_map_map]
  exact hf (U.symm y) hy'

private lemma mulUnitary_symm_maps_orthogonal {u hInf : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace} (hhInf : TauCeti.IsInnerMultiplier hInf)
    (hae : (h : L2T) =ᵐ[haarT] hInf)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    {g : L2T} (hg : g ∈ (ambientSubspace M)ᗮ) :
    (mulUnitaryOfAeNormEqOne hhInf.ae_norm_eq_one).symm g ∈ (ambientModelSpace u)ᗮ := by
  rw [Submodule.mem_orthogonal] at hg ⊢
  intro x hx
  let U := mulUnitaryOfAeNormEqOne hhInf.ae_norm_eq_one
  have hx' : U x ∈ ambientSubspace M := mulUnitary_maps_modelSpace hhInf hae hmul hx
  have hinner : ⟪x, U.symm g⟫_ℂ = ⟪U x, U (U.symm g)⟫_ℂ := (U.inner_map_map _ _).symm
  rw [hinner, U.apply_symm_apply]
  exact hg (U x) hx'

/-- When $h \in H^2$ is inner with boundary representative $h_\infty \in H^\infty$, multiplication
by $h_\infty$ restricts to a unitary operator $W_h : \mathcal{K}_u^\perp \simeq_{\mathrm{li}}
\mathcal{M}^\perp$. -/
noncomputable def rigidityUnitary {u hInf : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace} (hhInf : TauCeti.IsInnerMultiplier hInf)
    (hae : (h : L2T) =ᵐ[haarT] hInf)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) :
    ↥(ambientModelSpace u)ᗮ ≃ₗᵢ[ℂ] ↥(ambientSubspace M)ᗮ :=
  let U := mulUnitaryOfAeNormEqOne hhInf.ae_norm_eq_one
  { toLinearEquiv :=
      { toFun := fun f ↦ ⟨U (f : L2T), mulUnitary_maps_orthogonal hhInf hae hmul f.2⟩
        invFun := fun g ↦ ⟨U.symm (g : L2T), mulUnitary_symm_maps_orthogonal hhInf hae hmul g.2⟩
        left_inv := fun f ↦ Subtype.ext (U.symm_apply_apply (f : L2T))
        right_inv := fun g ↦ Subtype.ext (U.apply_symm_apply (g : L2T))
        map_add' := fun f₁ f₂ ↦ Subtype.ext (U.map_add (f₁ : L2T) (f₂ : L2T))
        map_smul' := fun c f ↦ Subtype.ext (U.map_smul c (f : L2T)) }
    norm_map' := fun f ↦ U.norm_map (f : L2T) }

/-- Definitional ambient formula for `rigidityUnitary`. -/
@[simp]
theorem coe_rigidityUnitary_apply {u hInf : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace} (hhInf : TauCeti.IsInnerMultiplier hInf)
    (hae : (h : L2T) =ᵐ[haarT] hInf)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (f : ↥(ambientModelSpace u)ᗮ) :
    (rigidityUnitary hhInf hae hmul f : L2T) = Lp.multiplicationOperator hInf (f : L2T) := by
  rfl

/-- Pointwise a.e. multiplication formula for `rigidityUnitary`. -/
theorem rigidityUnitary_ae {u hInf : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace} (hhInf : TauCeti.IsInnerMultiplier hInf)
    (hae : (h : L2T) =ᵐ[haarT] hInf)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (f : ↥(ambientModelSpace u)ᗮ) :
    (rigidityUnitary hhInf hae hmul f : L2T) =ᵐ[haarT]
      fun t ↦ (h : L2T) t * (f : L2T) t := by
  rw [coe_rigidityUnitary_apply]
  filter_upwards [Lp.multiplicationOperator_ae hInf (f : L2T), hae] with t hm hh
  rw [hm, smul_eq_mul, hh]

private lemma integrable_norm_sq_sub_one (h : TauCeti.HardySpace) :
    Integrable (fun t : AddCircle (1 : ℝ) ↦ ((‖(h : L2T) t‖ ^ 2 - 1 : ℝ) : ℂ)) haarT := by
  have hsq : Integrable (fun t : AddCircle (1 : ℝ) ↦ ‖(h : L2T) t‖ ^ 2) haarT :=
    (Lp.memLp (h : L2T)).integrable_norm_pow two_ne_zero
  exact (hsq.sub (integrable_const (1 : ℝ))).ofReal

private lemma integral_norm_sq_sub_one_mul_eq_zero_of_isometry
    {u : LinfT} {h : TauCeti.HardySpace} {M : Submodule ℂ TauCeti.HardySpace}
    (W : ↥(ambientModelSpace u)ᗮ ≃ₗᵢ[ℂ] ↥(ambientSubspace M)ᗮ)
    (hW : ∀ f : ↥(ambientModelSpace u)ᗮ,
      (W f : L2T) =ᵐ[haarT] fun t ↦ (h : L2T) t * (f : L2T) t)
    (m n : ℕ) (c : ℂ) :
    ∫ t : AddCircle (1 : ℝ),
      ((‖(h : L2T) t‖ ^ 2 - 1 : ℝ) : ℂ) *
        (starRingEnd ℂ (fourier (T := 1) (-(m : ℤ) - 1) t +
          c * fourier (T := 1) (-(n : ℤ) - 1) t) *
          (fourier (T := 1) (-(m : ℤ) - 1) t +
            c * fourier (T := 1) (-(n : ℤ) - 1) t)) ∂haarT = 0 := by
  let f : ↥TauCeti.hardySubmoduleᗮ :=
    TauCeti.negativeHardyBasis m + c • TauCeti.negativeHardyBasis n
  let f' : ↥(ambientModelSpace u)ᗮ :=
    ⟨(f : L2T),
      hardySubmodule_orthogonal_le_ambientSubspace_orthogonal (HardyModelSpace.hardyModelSpace u)
        f.2⟩
  let g : AddCircle (1 : ℝ) → ℂ := fun t ↦
    fourier (T := 1) (-(m : ℤ) - 1) t + c * fourier (T := 1) (-(n : ℤ) - 1) t
  have hf_ae : (f : L2T) =ᵐ[haarT] g := by
    have hm := coeFn_fourierLp (T := 1) 2 (-(m : ℤ) - 1)
    have hn := coeFn_fourierLp (T := 1) 2 (-(n : ℤ) - 1)
    have hm' : (TauCeti.negativeHardyBasis m : L2T) =
        fourierLp (T := 1) 2 (-(m : ℤ) - 1) := by
      rw [TauCeti.coe_negativeHardyBasis, coe_fourierBasis]
    have hn' : (TauCeti.negativeHardyBasis n : L2T) =
        fourierLp (T := 1) 2 (-(n : ℤ) - 1) := by
      rw [TauCeti.coe_negativeHardyBasis, coe_fourierBasis]
    have hf_coe : (f : L2T) = (TauCeti.negativeHardyBasis m : L2T) +
        c • (TauCeti.negativeHardyBasis n : L2T) := rfl
    rw [hf_coe]
    filter_upwards [Lp.coeFn_add (TauCeti.negativeHardyBasis m : L2T)
        (c • (TauCeti.negativeHardyBasis n : L2T)),
      Lp.coeFn_smul c (TauCeti.negativeHardyBasis n : L2T), hm, hn] with t hadd hsmul hmt hnt
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hm', hn', hmt, hnt]
  have hnorm_sq : ‖(W f' : L2T)‖ ^ 2 = ‖(f : L2T)‖ ^ 2 := by
    have hnorm := W.norm_map f'
    change ‖(W f' : L2T)‖ = ‖(f : L2T)‖ at hnorm
    rw [hnorm]
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq] at hnorm_sq
  have hW_int : ∫ t, ‖(W f' : L2T) t‖ ^ 2 ∂haarT =
      ∫ t, ‖(h : L2T) t‖ ^ 2 * ‖g t‖ ^ 2 ∂haarT := by
    refine integral_congr_ae ?_
    filter_upwards [hW f', hf_ae] with t hWt hft
    rw [hWt, hft, norm_mul, mul_pow]
  have hf_int : ∫ t, ‖(f : L2T) t‖ ^ 2 ∂haarT = ∫ t, ‖g t‖ ^ 2 ∂haarT := by
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with t hft
    rw [hft]
  rw [hW_int, hf_int] at hnorm_sq
  have hg_cont : Continuous g :=
    (fourier _).continuous.add (continuous_const.mul (fourier _).continuous)
  have hg_bdd : ∀ t : AddCircle (1 : ℝ), ‖‖g t‖ ^ 2‖ ≤ (1 + ‖c‖) ^ 2 := fun t ↦ by
    have hle : ‖g t‖ ≤ 1 + ‖c‖ := by
      calc ‖g t‖
          ≤ ‖fourier (T := 1) (-(m : ℤ) - 1) t‖ +
              ‖c * fourier (T := 1) (-(n : ℤ) - 1) t‖ := norm_add_le _ _
        _ = 1 + ‖c‖ := by
            rw [norm_mul, fourier_apply, fourier_apply,
              Circle.norm_coe, Circle.norm_coe, mul_one]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg (g t), norm_nonneg c]) hle
  have h1_int : Integrable (fun t ↦ ‖(h : L2T) t‖ ^ 2 * ‖g t‖ ^ 2) haarT := by
    have hsq : Integrable (fun t : AddCircle (1 : ℝ) ↦ ‖(h : L2T) t‖ ^ 2) haarT :=
      (Lp.memLp (h : L2T)).integrable_norm_pow two_ne_zero
    have hmul := hsq.bdd_mul (hg_cont.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall hg_bdd)
    exact hmul.congr (Eventually.of_forall fun t ↦ mul_comm _ _)
  have h2_int : Integrable (fun t ↦ ‖g t‖ ^ 2) haarT :=
    (hg_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : ∫ t, (‖(h : L2T) t‖ ^ 2 - 1) * ‖g t‖ ^ 2 ∂haarT = 0 := by
    have hdiff := integral_sub h1_int h2_int
    rw [hnorm_sq, sub_self] at hdiff
    refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans hdiff
    ring
  have hsub_int : Integrable (fun t : AddCircle (1 : ℝ) ↦
      (‖(h : L2T) t‖ ^ 2 - 1) * ‖g t‖ ^ 2) haarT :=
    (h1_int.sub h2_int).congr (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring)
  have hcast : ∫ t : AddCircle (1 : ℝ),
      (((‖(h : L2T) t‖ ^ 2 - 1) * ‖g t‖ ^ 2 : ℝ) : ℂ) ∂haarT = 0 := by
    have hc : ∫ t : AddCircle (1 : ℝ),
        (((‖(h : L2T) t‖ ^ 2 - 1) * ‖g t‖ ^ 2 : ℝ) : ℂ) ∂haarT =
      ((∫ t : AddCircle (1 : ℝ), (‖(h : L2T) t‖ ^ 2 - 1) * ‖g t‖ ^ 2 ∂haarT : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hsub_int
    rw [hc, hsub, Complex.ofReal_zero]
  refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans hcast
  rw [Complex.ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow]

/-- **Theorem 3.6 (Rigidity, Part 1)** (`thm:rigidity`): the pointwise multiplication map by $h$
defines a unitary operator $W_h : \mathcal{K}_u^\perp \simeq_{\mathrm{li}} \mathcal{M}^\perp$ if
and only if $h$ is inner. -/
theorem rigidity_unitary_iff_isInner (u : LinfT) (_hu : TauCeti.IsInnerMultiplier u)
    (h : TauCeti.HardySpace) (M : Submodule ℂ TauCeti.HardySpace)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) :
    (∃ W : ↥(ambientModelSpace u)ᗮ ≃ₗᵢ[ℂ] ↥(ambientSubspace M)ᗮ,
      ∀ f : ↥(ambientModelSpace u)ᗮ,
        (W f : L2T) =ᵐ[haarT] fun t ↦ (h : L2T) t * (f : L2T) t) ↔
      IsInnerHardy h := by
  constructor
  · rintro ⟨W, hW⟩
    let H : AddCircle (1 : ℝ) → ℂ := fun t ↦ ((‖(h : L2T) t‖ ^ 2 - 1 : ℝ) : ℂ)
    have hH_int : Integrable H haarT := integrable_norm_sq_sub_one h
    have hconst : ∫ t : AddCircle (1 : ℝ), H t ∂haarT = 0 := by
      have h0 := integral_norm_sq_sub_one_mul_eq_zero_of_isometry W hW 0 0 0
      refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans h0
      simp only [zero_mul, add_zero, Complex.conj_mul',
        fourier_apply, Circle.norm_coe, one_pow, Complex.ofReal_one, mul_one, H]
    have hcross : ∀ m n : ℕ, ∫ t : AddCircle (1 : ℝ),
        H t * fourier (T := 1) ((m : ℤ) - (n : ℤ)) t ∂haarT = 0 := by
      intro m n
      let em := fourier (T := 1) (-(m : ℤ) - 1)
      let en := fourier (T := 1) (-(n : ℤ) - 1)
      have hint_prod : ∀ a b : ℤ,
          Integrable (fun t ↦ H t * (fourier (T := 1) a t *
            fourier (T := 1) b t)) haarT := fun a b ↦ by
        have hb := hH_int.bdd_mul
          (((fourier a).continuous.mul (fourier b).continuous).aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ show ‖fourier a t * fourier b t‖ ≤ 1 by
            rw [norm_mul, fourier_apply, fourier_apply, Circle.norm_coe,
              Circle.norm_coe, mul_one])
        exact hb.congr (Eventually.of_forall fun t ↦ mul_comm _ _)
      have hconj_fourier (k : ℤ) (t : AddCircle (1 : ℝ)) :
          starRingEnd ℂ (fourier (T := 1) k t) = fourier (T := 1) (-k) t :=
        (fourier_neg (T := 1) (n := k) (x := t)).symm
      have hpol (c : ℂ) :
          c * (∫ t, H t * (starRingEnd ℂ (em t) * en t) ∂haarT) +
            starRingEnd ℂ c * (∫ t, H t * (starRingEnd ℂ (en t) * em t) ∂haarT) = 0 := by
        have hc := integral_norm_sq_sub_one_mul_eq_zero_of_isometry W hW m n c
        have hexp (t : AddCircle (1 : ℝ)) :
            H t * (starRingEnd ℂ (em t + c * en t) * (em t + c * en t)) =
              ((1 + starRingEnd ℂ c * c) * H t +
                c * (H t * (starRingEnd ℂ (em t) * en t))) +
                starRingEnd ℂ c * (H t * (starRingEnd ℂ (en t) * em t)) := by
          have h1 : starRingEnd ℂ (em t) * em t = 1 := by
            rw [Complex.conj_mul', ← Complex.ofReal_pow, fourier_apply, Circle.norm_coe,
              one_pow, Complex.ofReal_one]
          have h2 : starRingEnd ℂ (en t) * en t = 1 := by
            rw [Complex.conj_mul', ← Complex.ofReal_pow, fourier_apply, Circle.norm_coe,
              one_pow, Complex.ofReal_one]
          simp only [map_add, map_mul]
          calc H t * ((starRingEnd ℂ (em t) + starRingEnd ℂ c * starRingEnd ℂ (en t)) *
                (em t + c * en t))
              = H t * ((starRingEnd ℂ (em t) * em t) +
                  (starRingEnd ℂ c * c) * (starRingEnd ℂ (en t) * en t) +
                  c * (starRingEnd ℂ (em t) * en t) +
                  starRingEnd ℂ c * (starRingEnd ℂ (en t) * em t)) := by ring
            _ = _ := by rw [h1, h2]; ring
        have hI1 : Integrable (fun t ↦ H t * (starRingEnd ℂ (em t) * en t)) haarT := by
          simpa only [em, en, hconj_fourier] using hint_prod (-(-(m : ℤ) - 1)) (-(n : ℤ) - 1)
        have hI2 : Integrable (fun t ↦ H t * (starRingEnd ℂ (en t) * em t)) haarT := by
          simpa only [em, en, hconj_fourier] using hint_prod (-(-(n : ℤ) - 1)) (-(m : ℤ) - 1)
        have hsplit : ∫ t, H t * (starRingEnd ℂ (em t + c * en t) * (em t + c * en t)) ∂haarT =
            (1 + starRingEnd ℂ c * c) * (∫ t, H t ∂haarT) +
              c * (∫ t, H t * (starRingEnd ℂ (em t) * en t) ∂haarT) +
              starRingEnd ℂ c * (∫ t, H t * (starRingEnd ℂ (en t) * em t) ∂haarT) := by
          calc ∫ t, H t * (starRingEnd ℂ (em t + c * en t) * (em t + c * en t)) ∂haarT
              = ∫ t, ((1 + starRingEnd ℂ c * c) * H t +
                  c * (H t * (starRingEnd ℂ (em t) * en t))) +
                  starRingEnd ℂ c * (H t * (starRingEnd ℂ (en t) * em t)) ∂haarT :=
                integral_congr_ae (Eventually.of_forall hexp)
            _ = (∫ t, (1 + starRingEnd ℂ c * c) * H t +
                  c * (H t * (starRingEnd ℂ (em t) * en t)) ∂haarT) +
                  ∫ t, starRingEnd ℂ c * (H t * (starRingEnd ℂ (en t) * em t)) ∂haarT :=
                integral_add ((hH_int.const_mul _).add (hI1.const_mul _)) (hI2.const_mul _)
            _ = (∫ t, (1 + starRingEnd ℂ c * c) * H t ∂haarT) +
                  (∫ t, c * (H t * (starRingEnd ℂ (em t) * en t)) ∂haarT) +
                  ∫ t, starRingEnd ℂ c * (H t * (starRingEnd ℂ (en t) * em t)) ∂haarT := by
                rw [integral_add (hH_int.const_mul _) (hI1.const_mul _)]
            _ = _ := by
                rw [integral_const_mul, integral_const_mul, integral_const_mul]
        rw [hc, hconst, mul_zero, zero_add] at hsplit
        exact hsplit.symm
      have h1 := hpol 1
      have hI := hpol Complex.I
      simp only [map_one, one_mul, Complex.conj_I, neg_mul] at h1 hI
      let A := ∫ t, H t * (starRingEnd ℂ (em t) * en t) ∂haarT
      let B := ∫ t, H t * (starRingEnd ℂ (en t) * em t) ∂haarT
      have hA : A = 0 := by
        have hI' : Complex.I * (A - B) = 0 := by
          calc Complex.I * (A - B) = Complex.I * A + -(Complex.I * B) := by ring
            _ = 0 := hI
        have hAB : A - B = 0 := (mul_eq_zero.mp hI').resolve_left Complex.I_ne_zero
        have h2A : (2 : ℂ) * A = 0 := by
          calc (2 : ℂ) * A = (A + B) + (A - B) := by ring
            _ = 0 := by rw [h1, hAB, add_zero]
        exact (mul_eq_zero.mp h2A).resolve_left (by norm_num)
      refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans hA
      dsimp only [em, en]
      rw [show (m : ℤ) - (n : ℤ) = -(-(m : ℤ) - 1) + (-(n : ℤ) - 1) by ring,
        fourier_add, fourier_neg]
    have hfc : ∀ j : ℤ, fourierCoeff H j = 0 := by
      intro j
      have hdecomp : ∃ m n : ℕ, -j = (m : ℤ) - (n : ℤ) := by
        rcases le_or_gt 0 (-j) with hj | hj
        · exact ⟨(-j).toNat, 0, by omega⟩
        · exact ⟨0, j.toNat, by omega⟩
      obtain ⟨m, n, hmn⟩ := hdecomp
      rw [fourierCoeff, hmn]
      refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans (hcross m n)
      rw [smul_eq_mul, mul_comm]
    have hH0 : H =ᵐ[haarT] 0 := hH_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc
    have hnorm1 : ∀ᵐ t ∂haarT, ‖(h : L2T) t‖ = 1 := by
      filter_upwards [hH0] with t ht
      have hsq : ‖(h : L2T) t‖ ^ 2 - 1 = 0 := Complex.ofReal_injective ht
      have hsq1 : ‖(h : L2T) t‖ ^ 2 = 1 := sub_eq_zero.mp hsq
      nlinarith [norm_nonneg ((h : L2T) t)]
    have hmem : MemLp (h : AddCircle (1 : ℝ) → ℂ) ∞ haarT :=
      memLp_top_of_bound (Lp.aestronglyMeasurable (h : L2T)) 1 (hnorm1.mono fun _ ht ↦ ht.le)
    let hInf : LinfT := hmem.toLp (h : AddCircle (1 : ℝ) → ℂ)
    have hae : (h : L2T) =ᵐ[haarT] hInf := hmem.coeFn_toLp.symm
    have hhInf : TauCeti.IsInnerMultiplier hInf := by
      refine (TauCeti.isInnerMultiplier_iff).mpr
        ⟨(TauCeti.mem_hardyMultiplierAlgebra_iff hInf).mpr fun n hn ↦ ?_, ?_⟩
      · rw [fourierCoeff_congr_ae hae.symm]
        exact TauCeti.HardySpace.fourierCoeff_eq_zero h hn
      · filter_upwards [hae, hnorm1] with t hht ht1
        rw [← hht, ht1]
    exact ⟨hInf, hhInf, hae⟩
  · rintro ⟨hInf, hhInf, hae⟩
    exact ⟨rigidityUnitary hhInf hae hmul, fun f ↦ rigidityUnitary_ae hhInf hae hmul f⟩

/-- **Theorem 3.6 (Intertwining, Part 2)** (`thm:rigidity`): when $h$ is inner with boundary
representative $h_\infty$, the unitary $W_h$ intertwines $D_\varphi^{\mathcal{M}}$ and the
classical DTTO $D_\varphi$ for every $\varphi \in L^\infty(\mathbb{T})$. -/
theorem rigidity_intertwining {u hInf : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hhInf : TauCeti.IsInnerMultiplier hInf) (hae : (h : L2T) =ᵐ[haarT] hInf)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) (φ : LinfT) :
    weightedDTTO M φ ∘L
        (rigidityUnitary hhInf hae hmul).toContinuousLinearEquiv.toContinuousLinearMap =
      (rigidityUnitary hhInf hae hmul).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        classicalDTTO u φ := by
  let U := mulUnitaryOfAeNormEqOne hhInf.ae_norm_eq_one
  have hproj (g : L2T) :
      (ambientSubspace M)ᗮ.starProjection (U g) =
        U ((ambientModelSpace u)ᗮ.starProjection g) := by
    have hsplit : g = (ambientModelSpace u).starProjection g +
        (ambientModelSpace u)ᗮ.starProjection g :=
      (Submodule.starProjection_add_starProjection_orthogonal g).symm
    have hmem : U ((ambientModelSpace u)ᗮ.starProjection g) ∈ (ambientSubspace M)ᗮ :=
      mulUnitary_maps_orthogonal hhInf hae hmul (Submodule.starProjection_apply_mem _ g)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
    have hdiff : U g - U ((ambientModelSpace u)ᗮ.starProjection g) =
        U ((ambientModelSpace u).starProjection g) := by
      rw [← U.map_sub]
      congr 1
      exact sub_eq_of_eq_add hsplit
    rw [hdiff, ← inner_conj_symm]
    have h0 : ⟪w, U ((ambientModelSpace u).starProjection g)⟫_ℂ = 0 := by
      have horth : U ((ambientModelSpace u).starProjection g) ∈ ambientSubspace M :=
        mulUnitary_maps_modelSpace hhInf hae hmul (Submodule.starProjection_apply_mem _ g)
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (ambientSubspace M) w).mp hw _ horth)
    rw [h0, map_zero]
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (weightedDTTO M φ (rigidityUnitary hhInf hae hmul f) : L2T) =
    (rigidityUnitary hhInf hae hmul (classicalDTTO u φ f) : L2T)
  rw [weightedDTTO_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    coe_rigidityUnitary_apply, coe_rigidityUnitary_apply,
    classicalDTTO_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  have hcomm : Lp.multiplicationOperator φ (Lp.multiplicationOperator hInf (f : L2T)) =
      U (Lp.multiplicationOperator φ (f : L2T)) := by
    have hU : U (Lp.multiplicationOperator φ (f : L2T)) =
        Lp.multiplicationOperator hInf (Lp.multiplicationOperator φ (f : L2T)) := rfl
    have h := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (f : L2T))
      (Lp.commute_multiplicationOperator (E := ℂ) φ hInf).eq
    rw [hU]
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
  rw [hcomm, hproj]
  rfl

/-- Any unitary $W : \mathcal{K}_u^\perp \simeq_{\mathrm{li}} \mathcal{M}^\perp$ acting as a.e.
multiplication by an inner $h$ equals `rigidityUnitary` and intertwines $D_\varphi^{\mathcal{M}}$
with $D_\varphi$. -/
theorem rigidity_intertwining_of_ae {u hInf : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hhInf : TauCeti.IsInnerMultiplier hInf) (hae : (h : L2T) =ᵐ[haarT] hInf)
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (W : ↥(ambientModelSpace u)ᗮ ≃ₗᵢ[ℂ] ↥(ambientSubspace M)ᗮ)
    (hW : ∀ f : ↥(ambientModelSpace u)ᗮ,
      (W f : L2T) =ᵐ[haarT] fun t ↦ (h : L2T) t * (f : L2T) t) (φ : LinfT) :
    weightedDTTO M φ ∘L W.toContinuousLinearEquiv.toContinuousLinearMap =
      W.toContinuousLinearEquiv.toContinuousLinearMap ∘L classicalDTTO u φ := by
  have hWeq : W = rigidityUnitary hhInf hae hmul := by
    refine LinearIsometryEquiv.ext fun f ↦ Subtype.ext (Lp.ext ?_)
    filter_upwards [hW f, rigidityUnitary_ae hhInf hae hmul f] with t ht1 ht2
    exact ht1.trans ht2.symm
  rw [hWeq]
  exact rigidity_intertwining hhInf hae hmul φ

/-! ### Section 3.3: Complex symmetry -/

/-- Measurability and $L^\infty$ integrability of the twisting weight integrand
$\omega_{\mathcal{M}}(z) = u(z) \bar{z} \frac{h(z)}{\overline{h(z)}}$. -/
theorem memLp_twistWeight (u : LinfT) (h : TauCeti.HardySpace) :
    MemLp (fun t ↦ u t * fourier (T := 1) (-1) t *
      if (h : L2T) t = 0 then 0 else (h : L2T) t / starRingEnd ℂ ((h : L2T) t)) ∞ haarT := by
  have hu_m : Measurable (u : AddCircle (1 : ℝ) → ℂ) := (Lp.stronglyMeasurable u).measurable
  have hh_m : Measurable ((h : L2T) : AddCircle (1 : ℝ) → ℂ) :=
    (Lp.stronglyMeasurable (h : L2T)).measurable
  have hf_m : Measurable (fourier (T := 1) (-1) : AddCircle (1 : ℝ) → ℂ) :=
    (fourier (T := 1) (-1)).continuous.measurable
  have hconj_m : Measurable (fun t ↦ starRingEnd ℂ ((h : L2T) t)) :=
    (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp hh_m
  have hdiv_m : Measurable (fun t ↦ (h : L2T) t / starRingEnd ℂ ((h : L2T) t)) :=
    hh_m.div hconj_m
  have hite_m : Measurable (fun t ↦
      if (h : L2T) t = 0 then (0 : ℂ) else (h : L2T) t / starRingEnd ℂ ((h : L2T) t)) :=
    Measurable.ite (measurableSet_eq_fun hh_m measurable_const) measurable_const hdiv_m
  have haes : AEStronglyMeasurable (fun t ↦ u t * fourier (T := 1) (-1) t *
      if (h : L2T) t = 0 then 0 else (h : L2T) t / starRingEnd ℂ ((h : L2T) t)) haarT :=
    ((hu_m.mul hf_m).mul hite_m).aestronglyMeasurable
  refine memLp_top_of_bound haes ‖u‖ ?_
  filter_upwards [Lp.ae_norm_le_norm_top u] with t hu
  rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  split_ifs with ht
  · simp [norm_nonneg]
  · rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ht), mul_one]
    exact hu

/-- **Definition 3.8**: the unimodular twisting weight
$\omega_{\mathcal{M}}(z) = u(z) \bar{z} \frac{h(z)}{\overline{h(z)}}$ in $L^\infty(\mathbb{T})$
(taken to be $0$ on the null boundary zero set $\{h = 0\}$). -/
noncomputable def twistWeight (u : LinfT) (h : TauCeti.HardySpace) : LinfT :=
  (memLp_twistWeight u h).toLp _

/-- Definitional formula for `twistWeight`. -/
theorem twistWeight_def (u : LinfT) (h : TauCeti.HardySpace) :
    twistWeight u h = (memLp_twistWeight u h).toLp
      (fun t ↦ u t * fourier (T := 1) (-1) t *
        if (h : L2T) t = 0 then 0 else (h : L2T) t / starRingEnd ℂ ((h : L2T) t)) := by
  rfl

/-- Almost everywhere pointwise formula for `twistWeight`. -/
theorem twistWeight_ae (u : LinfT) (h : TauCeti.HardySpace) :
    (twistWeight u h : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarT]
      fun t ↦ u t * fourier (T := 1) (-1) t *
        (if (h : L2T) t = 0 then 0 else (h : L2T) t / starRingEnd ℂ ((h : L2T) t)) :=
  (memLp_twistWeight u h).coeFn_toLp

/-- **Remark 3.9**: whenever $u$ is inner and $h \ne 0$, the twisting weight $\omega_{\mathcal{M}}$
has modulus $1$ almost everywhere on $\mathbb{T}$. -/
theorem ae_norm_twistWeight_eq_one {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    {h : TauCeti.HardySpace} (hh : h ≠ 0) :
    ∀ᵐ t ∂haarT, ‖twistWeight u h t‖ = 1 := by
  filter_upwards [twistWeight_ae u h, hu.ae_norm_eq_one,
    TauCeti.HardySpace.ae_ne_zero hh] with t htw hu1 hh0
  rw [htw, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hh0), norm_mul, norm_mul, hu1, one_mul,
    fourier_apply, Circle.norm_coe, one_mul, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hh0)]

/-- **Lemma 3.10 (Part 1)**: the twisted conjugation
$J_{\mathcal{M}} f = \omega_{\mathcal{M}} \bar{f}$ on $L^2(\mathbb{T})$. -/
noncomputable def twistedConjugation (u : LinfT) (hu : TauCeti.IsInnerMultiplier u)
    (h : TauCeti.HardySpace) (hh : h ≠ 0) : HilbertConjugation L2T :=
  let Mω := Lp.multiplicationOperator (E := ℂ) (twistWeight u h)
  let hω1 := ae_norm_twistWeight_eq_one hu hh
  let toFun : L2T → L2T := fun f ↦ Mω (star f)
  let lin : L2T →ₗ⋆[ℂ] L2T :=
    { toFun := toFun
      map_add' := fun f g ↦ by simp only [toFun, star_add, map_add]
      map_smul' := fun c f ↦ by
        simp only [toFun, star_smul, map_smul, RCLike.star_def] }
  have hinv : Function.Involutive lin := fun f ↦ by
    apply Lp.ext
    filter_upwards [Lp.multiplicationOperator_ae (twistWeight u h) (star (Mω (star f))),
      Lp.coeFn_star (Mω (star f)),
      Lp.multiplicationOperator_ae (twistWeight u h) (star f),
      Lp.coeFn_star f, hω1] with t hm1 hs1 hm2 hsf h1
    change (Mω (star (Mω (star f)))) t = f t
    rw [hm1, smul_eq_mul, hs1, Pi.star_apply, hm2, smul_eq_mul, hsf, Pi.star_apply,
      RCLike.star_def, map_mul, Complex.conj_conj, ← mul_assoc, Complex.mul_conj',
      ← Complex.ofReal_pow, h1, one_pow, Complex.ofReal_one, one_mul]
  { toLinearIsometryEquiv :=
      { LinearEquiv.ofInvolutive lin hinv with
        norm_map' := fun f ↦ by
          change ‖Mω (star f)‖ = ‖f‖
          rw [Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hω1, norm_star] }
    involutive' := hinv }

/-- Pointwise formula for `twistedConjugation`. -/
@[simp]
theorem twistedConjugation_apply (u : LinfT) (hu : TauCeti.IsInnerMultiplier u)
    (h : TauCeti.HardySpace) (hh : h ≠ 0) (f : L2T) :
    twistedConjugation u hu h hh f = twistWeight u h • star f :=
  Lp.multiplicationOperator_apply (twistWeight u h) (star f)

/-- **Lemma 3.10 (Part 2a)**: $J_{\mathcal{M}}$ leaves $\mathcal{M}$ invariant. -/
theorem twistedConjugation_mapsTo_ambientSubspace {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    {h : TauCeti.HardySpace} (hh : h ≠ 0) {M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    {x : L2T} (hx : x ∈ ambientSubspace M) :
    twistedConjugation u hu h hh x ∈ ambientSubspace M := by
  rw [mem_ambientSubspace_iff] at hx ⊢
  obtain ⟨g, hgM, rfl⟩ := hx
  obtain ⟨k, hk, hgk⟩ := (isIsometricMultiplier_iff.mp hmul).2 g hgM
  let k' : HardyModelSpace.hardyModelSpace u :=
    HardyModelSpace.modelConjugation u hu ⟨k, hk⟩
  obtain ⟨y, hyM, hyk', _⟩ := (isIsometricMultiplier_iff.mp hmul).1 k'.1 k'.2
  refine ⟨y, hyM, Lp.ext ?_⟩
  have hk'_ae : (k'.1 : L2T) =ᵐ[haarT]
      fun t ↦ u t * fourier (T := 1) (-1) t * starRingEnd ℂ ((k : L2T) t) := by
    have hcoe := HardyModelSpace.coe_modelConjugation_apply hu ⟨k, hk⟩
    change (k'.1 : L2T) =
      (u • (fourierLp (T := 1) ∞ (-1) • star (k : L2T)) : L2T) at hcoe
    rw [hcoe]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) u (fourierLp (T := 1) ∞ (-1) • star (k : L2T)),
      TauCeti.coeFn_fourierLp_smul (-1) (star (k : L2T)), Lp.coeFn_star (k : L2T)]
      with t h1 h2 hs
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, hs, Pi.star_apply, RCLike.star_def, mul_assoc]
  rw [twistedConjugation_apply]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (twistWeight u h) (star (g : L2T)),
    Lp.coeFn_star (g : L2T), twistWeight_ae u h, hgk, hk'_ae, hyk',
    TauCeti.HardySpace.ae_ne_zero hh] with t hsm hst htw hgt hk't hyt hh0
  rw [hyt, hk't, hsm, Pi.smul_apply', smul_eq_mul, hst, Pi.star_apply, RCLike.star_def, htw,
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hh0), hgt, map_mul]
  have hh0' : starRingEnd ℂ ((h : L2T) t) ≠ 0 :=
    fun hz ↦ hh0 (by rw [starRingEnd_apply, star_eq_zero] at hz; exact hz)
  refine Eq.symm (calc u t * fourier (T := 1) (-1) t *
        ((h : L2T) t / starRingEnd ℂ ((h : L2T) t)) *
        (starRingEnd ℂ ((h : L2T) t) * starRingEnd ℂ ((k : L2T) t))
      = (u t * fourier (T := 1) (-1) t * starRingEnd ℂ ((k : L2T) t)) *
          (((h : L2T) t / starRingEnd ℂ ((h : L2T) t)) * starRingEnd ℂ ((h : L2T) t)) := by ring
    _ = (u t * fourier (T := 1) (-1) t * starRingEnd ℂ ((k : L2T) t)) *
          (h : L2T) t := by rw [div_mul_cancel₀ _ hh0']
    _ = (h : L2T) t *
          (u t * fourier (T := 1) (-1) t * starRingEnd ℂ ((k : L2T) t)) := by ring)

/-- **Lemma 3.10 (Part 2b)**: $J_{\mathcal{M}}$ leaves $\mathcal{M}^\perp$ invariant. -/
theorem twistedConjugation_mapsTo_orthogonal {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    {h : TauCeti.HardySpace} (hh : h ≠ 0) {M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    {f : L2T} (hf : f ∈ (ambientSubspace M)ᗮ) :
    twistedConjugation u hu h hh f ∈ (ambientSubspace M)ᗮ := by
  rw [Submodule.mem_orthogonal] at hf ⊢
  intro x hx
  rw [(twistedConjugation u hu h hh).inner_map_right x f]
  exact inner_eq_zero_symm.mp
    (hf _ (twistedConjugation_mapsTo_ambientSubspace hu hh hmul hx))

/-- The restricted conjugation $J_{\mathcal{M}}|_{\mathcal{M}^\perp}$ on $\mathcal{M}^\perp$. -/
noncomputable def complementConjugation {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    {h : TauCeti.HardySpace} (hh : h ≠ 0) {M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) :
    HilbertConjugation ↥(ambientSubspace M)ᗮ where
  toLinearIsometryEquiv :=
    let J := twistedConjugation u hu h hh
    { toFun := fun f ↦ ⟨J (f : L2T), twistedConjugation_mapsTo_orthogonal hu hh hmul f.2⟩
      invFun := fun f ↦ ⟨J (f : L2T), twistedConjugation_mapsTo_orthogonal hu hh hmul f.2⟩
      left_inv := fun f ↦ Subtype.ext (J.involutive (f : L2T))
      right_inv := fun f ↦ Subtype.ext (J.involutive (f : L2T))
      map_add' := fun f g ↦ Subtype.ext (J.map_add (f : L2T) (g : L2T))
      map_smul' := fun c f ↦ Subtype.ext (J.map_smul c (f : L2T))
      norm_map' := fun f ↦ J.norm_map (f : L2T) }
  involutive' := fun f ↦ Subtype.ext ((twistedConjugation u hu h hh).involutive (f : L2T))

/-- Ambient $L^2$ formula for `complementConjugation`. -/
@[simp]
theorem coe_complementConjugation_apply {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    {h : TauCeti.HardySpace} (hh : h ≠ 0) {M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (f : ↥(ambientSubspace M)ᗮ) :
    (complementConjugation hu hh hmul f : L2T) = twistedConjugation u hu h hh (f : L2T) := by
  rfl

/-- **Theorem 3.11** (`thm:complex_symmetry`, $J$-symmetry): $D_\varphi^{\mathcal{M}}$ is
$J_{\mathcal{M}}|_{\mathcal{M}^\perp}$-symmetric for every $\varphi \in L^\infty(\mathbb{T})$. -/
theorem weightedDTTO_isSymmetric {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    {h : TauCeti.HardySpace} (hh : h ≠ 0) {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) (φ : LinfT) :
    (complementConjugation hu hh hmul).IsSymmetric (weightedDTTO M φ) := by
  rw [HilbertConjugation.isSymmetric_iff_inner_eq]
  intro x y
  rw [weightedDTTO_apply, weightedDTTO_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪Lp.multiplicationOperator φ (x : L2T),
      (complementConjugation hu hh hmul y : L2T)⟫_ℂ =
    ⟪Lp.multiplicationOperator φ (y : L2T),
      (complementConjugation hu hh hmul x : L2T)⟫_ℂ
  simp_rw [coe_complementConjugation_apply, twistedConjugation_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.multiplicationOperator_ae φ (x : L2T),
    Lp.multiplicationOperator_ae φ (y : L2T),
    Lp.coeFn_lpSMul (r := 2) (twistWeight u h) (star (x : L2T)),
    Lp.coeFn_lpSMul (r := 2) (twistWeight u h) (star (y : L2T)),
    Lp.coeFn_star (x : L2T), Lp.coeFn_star (y : L2T)] with t hmx hmy hjx hjy hsx hsy
  rw [hmx, hmy, hjx, hjy]
  simp only [Pi.smul_apply', hsx, hsy, RCLike.inner_apply, Pi.star_apply, smul_eq_mul,
    RCLike.star_def, map_mul]
  ring

/-- **Theorem 3.11** (conjugation form): $J_{\mathcal{M}} D_\varphi^{\mathcal{M}} J_{\mathcal{M}}
= (D_\varphi^{\mathcal{M}})^*$ on $\mathcal{M}^\perp$. -/
theorem complementConjugation_weightedDTTO_complementConjugation {u : LinfT}
    (hu : TauCeti.IsInnerMultiplier u) {h : TauCeti.HardySpace} (hh : h ≠ 0)
    {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (φ : LinfT) (f : ↥(ambientSubspace M)ᗮ) :
    complementConjugation hu hh hmul
        (weightedDTTO M φ (complementConjugation hu hh hmul f)) =
      ContinuousLinearMap.adjoint (weightedDTTO M φ) f :=
  HilbertConjugation.isSymmetric_iff_conj_eq_adjoint.mp
    (weightedDTTO_isSymmetric hu hh hmul φ) f

/-- **Theorem 3.11** (`thm:complex_symmetry`): for every $\varphi \in L^\infty(\mathbb{T})$,
$D_\varphi^{\mathcal{M}}$ is a complex symmetric operator on $\mathcal{M}^\perp$. -/
theorem weightedDTTO_isComplexSymmetric {u : LinfT} (hu : TauCeti.IsInnerMultiplier u)
    {h : TauCeti.HardySpace} (hh : h ≠ 0) {M : Submodule ℂ TauCeti.HardySpace} [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) (φ : LinfT) :
    HilbertConjugation.IsComplexSymmetric (weightedDTTO M φ) :=
  ⟨complementConjugation hu hh hmul, weightedDTTO_isSymmetric hu hh hmul φ⟩

end

end Papers.arxiv_2608_03334
