module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D semilinear
Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_29258.Defs
public import Papers.arxiv_2608_29258.LiouvilleKernel

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Liouville Cauchy Problem Forward Reduction (`arXiv:2608.29258`, §2.1)

Completes the forward Section 2.1 reduction from radial 3D solutions `u` of `\eqref{qq:1}` to
rescaled radial profiles `w(t, r) = t^(μ/2) u(t, r e_1)` (`\eqref{eq:w-equation}`), including
the right time derivative at the spatial origin `r = 0` via integration along characteristics
for `ψ(t, r) = r w(t, r)`. Converse reconstruction lives in `LiouvilleInverse.lean`.

## Main declarations

* `liouville_forward_w`: forward reduction from `IsEPDSol` to `IsLiouvilleWSol` (including the
  right time derivative at the spatial origin `r = 0`) for `p > 1`, `u₀ ∈ C¹(ℝ³)`, `u₁ ∈ C(ℝ³)`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 2.1 (`\label{liou}`, `\eqref{eq:w-equation}`, `\eqref{eq:psi}`,
    `\eqref{eq:psi-equation}`, `\eqref{eq:Gw}`): `liouville_forward_w`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2608_29258

/-! ### 1. Forward Liouville Reduction at the Origin (`liouville_forward_w`) -/

section ForwardW

private lemma single_zero_eq_smul_e0_equiv (r : ℝ) :
    EuclideanSpace.single 0 r =
      r • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  ext i; simp [PiLp.smul_apply, PiLp.single_apply]

private lemma psiZero_contDiff_one {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) :
    ContDiff ℝ 1 (psiZero u₀) := by
  have hrad : ContDiff ℝ 1 (radialSlice u₀) := by
    have heq : radialSlice u₀ = fun r ↦ u₀ (r • EuclideanSpace.single 0 (1 : ℝ)) :=
      funext fun r ↦ by rw [radialSlice_def, single_zero_eq_smul_e0_equiv]
    rw [heq]; exact hu₀.comp (contDiff_id.smul contDiff_const)
  have heq : psiZero u₀ = fun r ↦ r * radialSlice u₀ r := funext fun r ↦ psiZero_def u₀ r
  rw [heq]; exact contDiff_id.mul hrad

private lemma psiOne_continuous {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁) (μ : ℝ) :
    Continuous (psiOne u₀ u₁ μ) := by
  have hc0 : Continuous (radialSlice u₀) := by
    have heq : radialSlice u₀ = fun r ↦ u₀ (r • EuclideanSpace.single 0 (1 : ℝ)) :=
      funext fun r ↦ by rw [radialSlice_def, single_zero_eq_smul_e0_equiv]
    rw [heq]; exact hu₀.continuous.comp (continuous_id.smul continuous_const)
  have hc1 : Continuous (radialSlice u₁) := by
    have heq : radialSlice u₁ = fun r ↦ u₁ (r • EuclideanSpace.single 0 (1 : ℝ)) :=
      funext fun r ↦ by rw [radialSlice_def, single_zero_eq_smul_e0_equiv]
    rw [heq]; exact hu₁.comp (continuous_id.smul continuous_const)
  have heq : psiOne u₀ u₁ μ = fun r ↦ r * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r) :=
    funext fun r ↦ psiOne_def u₀ u₁ μ r
  rw [heq]; exact continuous_id.mul (hc1.add (continuous_const.mul hc0))

private lemma continuousOn_unitIntegral_2d {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    {H : (ℝ × ℝ) × ℝ → ℝ} (hH : ContinuousOn H (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..1, H (q, θ)) S := by
  intro q₀ hq₀
  let K : Set (ℝ × ℝ) := Metric.closedBall q₀ 1 ∩ S
  have hHK : ContinuousOn H (K ×ˢ Set.Icc (0 : ℝ) 1) :=
    hH.mono (Set.prod_mono inter_subset_right Subset.rfl)
  have hunif := Metric.uniformContinuousOn_iff.mp
    ((((isCompact_closedBall q₀ 1).inter_right hS).prod
      isCompact_Icc).uniformContinuousOn_of_continuous hHK)
  rw [Metric.continuousWithinAt_iff]; intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (η / 2) (half_pos hη)
  refine ⟨min 1 δ, lt_min one_pos hδ_pos, fun q hq hdist ↦ ?_⟩
  have hqK : q ∈ K := ⟨mem_closedBall.mpr (lt_of_lt_of_le hdist (min_le_left _ _)).le, hq⟩
  have hq₀K : q₀ ∈ K := ⟨mem_closedBall_self zero_le_one, hq₀⟩
  have hint : ∀ z ∈ K, IntervalIntegrable (fun θ ↦ H (z, θ)) volume 0 1 := fun z hz ↦
    (hHK.comp (s := Set.uIcc (0 : ℝ) 1)
      ((continuous_const (y := z)).prodMk continuous_id).continuousOn
      fun _ hθ ↦ ⟨hz, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ⟩).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint q hqK) (hint q₀ hq₀K)]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1, ‖H (q, θ) - H (q₀, θ)‖ ≤ η / 2 := fun θ hθ ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hθ; rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδ (q, θ) ⟨hqK, hθ.1.le, hθ.2⟩ (q₀, θ) ⟨hq₀K, hθ.1.le, hθ.2⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg (x := q) (y := q₀))]
    exact lt_of_lt_of_le hdist (min_le_right _ _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hle; linarith [show |1 - (0 : ℝ)| = 1 by norm_num]

private lemma single_zero_zero_equiv :
    (EuclideanSpace.single 0 (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by
  ext i; simp [PiLp.single_apply]

private def forwardS (μ p : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) : ℝ :=
  let lam := liouvilleLambda μ
  (lam * (lam + 1)) / q.1 ^ 2 * liouvillePsi μ u q +
    nonlinearSource μ p (liouvilleW μ u) q.1 q.2

private def forwardPsiT (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ ψ (Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) q (1, 0)

private def forwardPsiR (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ ψ (Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) q (0, 1)

private def forwardDp (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  forwardPsiT ψ q + forwardPsiR ψ q

private def forwardDm (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  forwardPsiT ψ q - forwardPsiR ψ q

private def forwardH (μ p : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) : ℝ :=
  let T : ℝ := 5 / 4
  forwardDm (liouvillePsi μ u) (T, q.2 + T - q.1) -
    ∫ σ in (0 : ℝ)..(T - q.1), forwardS μ p u (q.1 + σ, q.2 + σ)

private def forwardKdp (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ε * (deriv (psiZero u₀) (q.1 + q.2 - 1) + psiOne u₀ u₁ μ (q.1 + q.2 - 1)) +
    ∫ σ in (0 : ℝ)..(q.1 - 1), forwardS μ p u (1 + σ, q.1 + q.2 - 1 - σ)

private def forwardPr (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) : ℝ :=
  (forwardKdp u₀ u₁ μ p ε u q - forwardH μ p u q) / 2

private lemma forwardS_continuousOn
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu : IsEPDSol u₀ u₁ μ p ε u) :
    ContinuousOn (forwardS μ p u) (Set.Ici (1 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨hw_cont, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨hψ_cont, _, _, _, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  let S_dom := Set.Ici (1 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1
  have h1 : ContinuousOn
      (fun q : ℝ × ℝ ↦ (liouvilleLambda μ * (liouvilleLambda μ + 1)) / q.1 ^ 2 *
        liouvillePsi μ u q) S_dom :=
    (continuousOn_const.div (continuousOn_fst.pow 2) fun q hq ↦
      pow_ne_zero 2 (by linarith [Set.mem_Ici.mp hq.1])).mul
      (hψ_cont.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)))
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ nonlinearSource μ p (liouvilleW μ u) q.1 q.2) S_dom := by
    have hw_abs : ContinuousOn (fun q : ℝ × ℝ ↦ liouvilleW μ u (q.1, |q.2|)) S_dom :=
      hw_cont.comp (continuousOn_fst.prodMk (continuous_abs.comp_continuousOn continuousOn_snd))
        fun q hq ↦ ⟨hq.1, trivial⟩
    have hpow_ne : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 ^ (-nonlinearBeta μ p) : ℝ)) S_dom :=
      continuousOn_fst.rpow_const fun q hq ↦ Or.inl (by linarith [Set.mem_Ici.mp hq.1])
    have hpow_w : ContinuousOn (fun q : ℝ × ℝ ↦ |liouvilleW μ u (q.1, |q.2|)| ^ p) S_dom :=
      (continuous_abs.comp_continuousOn hw_abs).rpow_const (p := p) fun _ _ ↦
        Or.inr (by linarith : 0 ≤ p)
    refine ((continuousOn_snd.mul hpow_ne).mul hpow_w).congr fun q _ ↦
      nonlinearSource_def μ p (liouvilleW μ u) q.1 q.2
  exact (h1.add h2).congr fun q _ ↦ rfl

private lemma forwardDm_Dp_properties
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ 1 u₀) (hu : IsEPDSol u₀ u₁ μ p ε u) :
    let U : Set (ℝ × ℝ) := Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
    let B : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
    let ψ := liouvillePsi μ u
    ContinuousOn (forwardDp ψ) B ∧
      ContinuousOn (forwardDm ψ) B ∧
      ContinuousOn (forwardPsiR ψ) B ∧
      ContDiffOn ℝ 1 (forwardDp ψ) U ∧
      ContDiffOn ℝ 1 (forwardDm ψ) U ∧
      (∀ q ∈ U, forwardPsiT ψ q = partialFst ψ q) ∧
      (∀ q ∈ U, forwardPsiR ψ q = partialSnd ψ q) ∧
      (∀ q ∈ B, forwardPsiR ψ q = deriv (fun y ↦ ψ (q.1, y)) q.2) ∧
      (∀ ρ : ℝ, 0 < ρ →
        forwardDp ψ (1, ρ) = ε * (deriv (psiZero u₀) ρ + psiOne u₀ u₁ μ ρ)) ∧
      (∀ s ρ : ℝ, 1 < s → 0 < ρ →
        HasDerivAt (fun τ ↦ forwardDm ψ (s + τ, ρ + τ)) (forwardS μ p u (s, ρ)) 0) ∧
      (∀ s ρ : ℝ, 1 < s → 0 < ρ →
        HasDerivAt (fun τ ↦ forwardDp ψ (s + τ, ρ - τ)) (forwardS μ p u (s, ρ)) 0) := by
  obtain ⟨_, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨_, hψ_cd, _, _, hψ_pde, hψ_ic0, hψ_ic1⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  let ψ := liouvillePsi μ u
  let U : Set (ℝ × ℝ) := Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let B : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hU_open : IsOpen U := isOpen_Ioi.prod isOpen_Ioi
  have hU_sub : U ⊆ Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ) :=
    fun ⟨_, _⟩ ⟨hs, hρ⟩ ↦ ⟨hs.le, ne_of_gt hρ⟩
  have hB_sub : B ⊆ Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ) :=
    fun ⟨_, _⟩ ⟨hs, hρ⟩ ↦ ⟨hs, ne_of_gt hρ⟩
  have hB_ud : UniqueDiffOn ℝ B := (uniqueDiffOn_Ici 1).prod (uniqueDiffOn_Ioi 0)
  have hψ_U : ContDiffOn ℝ 2 ψ U := hψ_cd.mono hU_sub
  have hψ_B : ContDiffOn ℝ 2 ψ B := hψ_cd.mono hB_sub
  have hψt_cont : ContinuousOn (forwardPsiT ψ) B :=
    (hψ_B.fderivWithin hB_ud (m := 1) (by norm_num)).continuousOn.clm_apply continuousOn_const
  have hψr_cont : ContinuousOn (forwardPsiR ψ) B :=
    (hψ_B.fderivWithin hB_ud (m := 1) (by norm_num)).continuousOn.clm_apply continuousOn_const
  have hDp_cont : ContinuousOn (forwardDp ψ) B := hψt_cont.add hψr_cont
  have hDm_cont : ContinuousOn (forwardDm ψ) B := hψt_cont.sub hψr_cont
  have hψt_eq_U : ∀ q ∈ U, forwardPsiT ψ q = partialFst ψ q := fun q hq ↦ by
    have hf : HasFDerivAt ψ (fderiv ℝ ψ q) q :=
      ((hψ_U.contDiffAt (hU_open.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have hfw : fderivWithin ℝ ψ B q = fderiv ℝ ψ q :=
      hf.hasFDerivWithinAt.fderivWithin (hB_ud.uniqueDiffWithinAt ⟨hq.1.le, hq.2⟩)
    dsimp only [forwardPsiT]; rw [hfw, partialFst_def, hf.hasDerivAt_fst.deriv]
  have hψr_eq_U : ∀ q ∈ U, forwardPsiR ψ q = partialSnd ψ q := fun q hq ↦ by
    have hf : HasFDerivAt ψ (fderiv ℝ ψ q) q :=
      ((hψ_U.contDiffAt (hU_open.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have hfw : fderivWithin ℝ ψ B q = fderiv ℝ ψ q :=
      hf.hasFDerivWithinAt.fderivWithin (hB_ud.uniqueDiffWithinAt ⟨hq.1.le, hq.2⟩)
    dsimp only [forwardPsiR]; rw [hfw, partialSnd_def, hf.hasDerivAt_snd.deriv]
  have hψr_eq_B : ∀ q ∈ B, forwardPsiR ψ q = deriv (fun y ↦ ψ (q.1, y)) q.2 := fun q hq ↦ by
    have hdf := (hψ_B.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
    have hmap : HasDerivWithinAt (fun y : ℝ ↦ (q.1, y)) ((0 : ℝ), (1 : ℝ)) (Set.Ioi 0) q.2 :=
      ((hasDerivWithinAt_const q.2 (Set.Ioi 0) q.1).hasFDerivWithinAt.prodMk
        (hasDerivWithinAt_id q.2 (Set.Ioi 0)).hasFDerivWithinAt)
    have hdy := (hdf.comp_hasDerivWithinAt q.2 hmap
      (fun y (hy : 0 < y) ↦ (⟨hq.1, hy⟩ : (q.1, y) ∈ B))).hasDerivAt
      (isOpen_Ioi.mem_nhds hq.2)
    exact hdy.deriv.symm
  have hψ_U_fst : ContDiffOn ℝ 1 (partialFst ψ) U := hψ_U.partialFst hU_open
  have hψ_U_snd : ContDiffOn ℝ 1 (partialSnd ψ) U := hψ_U.partialSnd hU_open
  have hDp_U : ContDiffOn ℝ 1 (forwardDp ψ) U :=
    (hψ_U_fst.add hψ_U_snd).congr fun q hq ↦ by
      dsimp only [forwardDp]; rw [hψt_eq_U q hq, hψr_eq_U q hq]
  have hDm_U : ContDiffOn ℝ 1 (forwardDm ψ) U :=
    (hψ_U_fst.sub hψ_U_snd).congr fun q hq ↦ by
      dsimp only [forwardDm]; rw [hψt_eq_U q hq, hψr_eq_U q hq]
  have hDp_ic : ∀ ρ : ℝ, 0 < ρ →
      forwardDp ψ (1, ρ) = ε * (deriv (psiZero u₀) ρ + psiOne u₀ u₁ μ ρ) := fun ρ hρ ↦ by
    have h1ρ : (1, ρ) ∈ B := ⟨le_rfl, hρ⟩
    have hd_slice : HasDerivWithinAt (fun s ↦ ψ (s, ρ)) (forwardPsiT ψ (1, ρ)) (Set.Ici 1) 1 := by
      have hdf := (hψ_B.differentiableOn (by norm_num) (1, ρ) h1ρ).hasFDerivWithinAt
      have hmap : HasDerivWithinAt (fun s : ℝ ↦ (s, ρ)) ((1 : ℝ), (0 : ℝ)) (Set.Ici 1) 1 :=
        ((hasDerivWithinAt_id (1 : ℝ) (Set.Ici 1)).hasFDerivWithinAt.prodMk
          (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) ρ).hasFDerivWithinAt)
      exact hdf.comp_hasDerivWithinAt (1 : ℝ) hmap
        (fun s (hs : 1 ≤ s) ↦ (⟨hs, hρ⟩ : (s, ρ) ∈ B))
    have hψt1 : forwardPsiT ψ (1, ρ) = ε * psiOne u₀ u₁ μ ρ := by
      rw [← hψ_ic1 ρ]; exact (hd_slice.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl)).symm
    have hd_r : HasDerivAt (fun y ↦ ψ (1, y)) (forwardPsiR ψ (1, ρ)) ρ := by
      have hdf := (hψ_B.differentiableOn (by norm_num) (1, ρ) h1ρ).hasFDerivWithinAt
      have hmap : HasDerivWithinAt (fun y : ℝ ↦ ((1 : ℝ), y)) ((0 : ℝ), (1 : ℝ)) (Set.Ioi 0) ρ :=
        ((hasDerivWithinAt_const ρ (Set.Ioi 0) (1 : ℝ)).hasFDerivWithinAt.prodMk
          (hasDerivWithinAt_id ρ (Set.Ioi 0)).hasFDerivWithinAt)
      exact (hdf.comp_hasDerivWithinAt ρ hmap
        (fun y (hy : 0 < y) ↦ (⟨le_rfl, hy⟩ : ((1 : ℝ), y) ∈ B))).hasDerivAt
        (isOpen_Ioi.mem_nhds hρ)
    have hψ0_d : HasDerivAt (fun y ↦ ε * psiZero u₀ y) (ε * deriv (psiZero u₀) ρ) ρ :=
      (((psiZero_contDiff_one hu₀).differentiable one_ne_zero ρ).hasDerivAt).const_mul ε
    have hψr1 : forwardPsiR ψ (1, ρ) = ε * deriv (psiZero u₀) ρ :=
      hd_r.unique (hψ0_d.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hψ_ic0 y))
    dsimp only [forwardDp]; rw [hψt1, hψr1]; ring
  have hdt2_lemma : ∀ s ρ : ℝ, 1 < s → 0 < ρ →
      partialFst (partialFst ψ) (s, ρ) =
        derivWithin (fun ξ ↦ derivWithin (fun τ ↦ ψ (τ, ρ)) (Set.Ici 1) ξ) (Set.Ici 1) s :=
    fun s ρ hs hρ ↦ by
      have hmem : (s, ρ) ∈ U := ⟨hs, hρ⟩
      have hev1 : (fun ξ ↦ derivWithin (fun τ ↦ ψ (τ, ρ)) (Set.Ici 1) ξ) =ᶠ[𝓝 s]
          fun ξ ↦ partialFst ψ (ξ, ρ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with ξ hξ
        have hf : HasDerivAt (fun τ ↦ ψ (τ, ρ)) (partialFst ψ (ξ, ρ)) ξ := by
          rw [partialFst_def]
          exact (hψ_U.differentiableAt_fst hU_open (by norm_num) (⟨hξ, hρ⟩ : (ξ, ρ) ∈ U)).hasDerivAt
        exact hf.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 ξ (le_of_lt hξ))
      rw [partialFst_def]
      have hd_within : HasDerivAt (fun ξ ↦ partialFst ψ (ξ, ρ))
          (deriv (fun ξ ↦ partialFst ψ (ξ, ρ)) s) s :=
        (hψ_U_fst.differentiableAt_fst hU_open le_rfl hmem).hasDerivAt
      have hev1' : (fun ξ ↦ derivWithin (fun τ ↦ ψ (τ, ρ)) (Set.Ici 1) ξ) =ᶠ[𝓝[Set.Ici 1] s]
          fun ξ ↦ partialFst ψ (ξ, ρ) := hev1.filter_mono nhdsWithin_le_nhds
      exact ((hd_within.hasDerivWithinAt.congr_of_eventuallyEq hev1'
        (hev1'.self_of_nhdsWithin hs.le)).derivWithin (uniqueDiffOn_Ici 1 s hs.le)).symm
  have hdr2_lemma : ∀ s ρ : ℝ,
      partialSnd (partialSnd ψ) (s, ρ) = deriv (deriv (fun y ↦ ψ (s, y))) ρ := fun s ρ ↦ by
    rw [partialSnd_def]
    exact congrArg (fun f ↦ deriv f ρ) (funext fun y ↦ partialSnd_def ψ (s, y))
  have hDm_char : ∀ s ρ : ℝ, 1 < s → 0 < ρ →
      HasDerivAt (fun τ ↦ forwardDm ψ (s + τ, ρ + τ)) (forwardS μ p u (s, ρ)) 0 :=
    fun s ρ hs hρ ↦ by
      have hmem : (s, ρ) ∈ U := ⟨hs, hρ⟩
      have hmem0 : (s + 0, ρ + 0) ∈ U := by simpa only [add_zero] using hmem
      have hd := hasDerivAt_comp_curve hU_open hDm_U hmem0
        ((hasDerivAt_id' 0).const_add s) ((hasDerivAt_id' 0).const_add ρ)
      have hev : forwardDm ψ =ᶠ[𝓝 (s, ρ)] fun q ↦ partialFst ψ q - partialSnd ψ q := by
        filter_upwards [hU_open.mem_nhds hmem] with q hq
        dsimp only [forwardDm]; rw [hψt_eq_U q hq, hψr_eq_U q hq]
      have hfst : partialFst (forwardDm ψ) (s, ρ) =
          partialFst (partialFst ψ) (s, ρ) - partialFst (partialSnd ψ) (s, ρ) := by
        have hev1 : (fun x ↦ forwardDm ψ (x, (s, ρ).2)) =ᶠ[𝓝 (s, ρ).1]
            fun x ↦ (fun q ↦ partialFst ψ q - partialSnd ψ q) (x, (s, ρ).2) :=
          ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hev
        rw [partialFst_congr_of_eventuallyEq
          (G := fun q ↦ partialFst ψ q - partialSnd ψ q) hev1]
        exact partialFst_sub (hψ_U_fst.differentiableAt_fst hU_open le_rfl hmem)
          (hψ_U_snd.differentiableAt_fst hU_open le_rfl hmem)
      have hsnd : partialSnd (forwardDm ψ) (s, ρ) =
          partialSnd (partialFst ψ) (s, ρ) - partialSnd (partialSnd ψ) (s, ρ) := by
        have hev2 : (fun y ↦ forwardDm ψ ((s, ρ).1, y)) =ᶠ[𝓝 (s, ρ).2]
            fun y ↦ (fun q ↦ partialFst ψ q - partialSnd ψ q) ((s, ρ).1, y) :=
          ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hev
        rw [partialSnd_congr_of_eventuallyEq
          (G := fun q ↦ partialFst ψ q - partialSnd ψ q) hev2]
        exact partialSnd_sub (hψ_U_fst.differentiableAt_snd hU_open le_rfl hmem)
          (hψ_U_snd.differentiableAt_snd hU_open le_rfl hmem)
      have hschwarz : partialFst (partialSnd ψ) (s, ρ) = partialSnd (partialFst ψ) (s, ρ) :=
        partialFst_partialSnd_eq_partialSnd_partialFst hU_open hψ_U hmem
      have hpde := hψ_pde s ρ hs.le hρ.ne'
      refine hd.congr_deriv ?_
      rw [one_smul, one_smul, add_zero, add_zero, hfst, hsnd, hschwarz,
        hdt2_lemma s ρ hs hρ, hdr2_lemma s ρ]
      dsimp only [forwardS]; linarith [hpde]
  have hDp_char : ∀ s ρ : ℝ, 1 < s → 0 < ρ →
      HasDerivAt (fun τ ↦ forwardDp ψ (s + τ, ρ - τ)) (forwardS μ p u (s, ρ)) 0 :=
    fun s ρ hs hρ ↦ by
      have hmem : (s, ρ) ∈ U := ⟨hs, hρ⟩
      have hmem0 : (s + 0, ρ - 0) ∈ U := by simpa only [add_zero, sub_zero] using hmem
      have hd := hasDerivAt_comp_curve hU_open hDp_U hmem0
        ((hasDerivAt_id' 0).const_add s) ((hasDerivAt_id' 0).const_sub ρ)
      have hev : forwardDp ψ =ᶠ[𝓝 (s, ρ)] fun q ↦ partialFst ψ q + partialSnd ψ q := by
        filter_upwards [hU_open.mem_nhds hmem] with q hq
        dsimp only [forwardDp]; rw [hψt_eq_U q hq, hψr_eq_U q hq]
      have hfst : partialFst (forwardDp ψ) (s, ρ) =
          partialFst (partialFst ψ) (s, ρ) + partialFst (partialSnd ψ) (s, ρ) := by
        have hev1 : (fun x ↦ forwardDp ψ (x, (s, ρ).2)) =ᶠ[𝓝 (s, ρ).1]
            fun x ↦ (fun q ↦ partialFst ψ q + partialSnd ψ q) (x, (s, ρ).2) :=
          ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hev
        rw [partialFst_congr_of_eventuallyEq
          (G := fun q ↦ partialFst ψ q + partialSnd ψ q) hev1]
        exact partialFst_add (hψ_U_fst.differentiableAt_fst hU_open le_rfl hmem)
          (hψ_U_snd.differentiableAt_fst hU_open le_rfl hmem)
      have hsnd : partialSnd (forwardDp ψ) (s, ρ) =
          partialSnd (partialFst ψ) (s, ρ) + partialSnd (partialSnd ψ) (s, ρ) := by
        have hev2 : (fun y ↦ forwardDp ψ ((s, ρ).1, y)) =ᶠ[𝓝 (s, ρ).2]
            fun y ↦ (fun q ↦ partialFst ψ q + partialSnd ψ q) ((s, ρ).1, y) :=
          ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hev
        rw [partialSnd_congr_of_eventuallyEq
          (G := fun q ↦ partialFst ψ q + partialSnd ψ q) hev2]
        exact partialSnd_add (hψ_U_fst.differentiableAt_snd hU_open le_rfl hmem)
          (hψ_U_snd.differentiableAt_snd hU_open le_rfl hmem)
      have hschwarz : partialFst (partialSnd ψ) (s, ρ) = partialSnd (partialFst ψ) (s, ρ) :=
        partialFst_partialSnd_eq_partialSnd_partialFst hU_open hψ_U hmem
      have hpde := hψ_pde s ρ hs.le hρ.ne'
      refine hd.congr_deriv ?_
      rw [one_smul, smul_eq_mul, add_zero, sub_zero, hfst, hsnd, hschwarz,
        hdt2_lemma s ρ hs hρ, hdr2_lemma s ρ]
      dsimp only [forwardS]; linarith [hpde]
  exact ⟨hDp_cont, hDm_cont, hψr_cont, hDp_U, hDm_U, hψt_eq_U, hψr_eq_U, hψr_eq_B, hDp_ic,
    hDm_char, hDp_char⟩

private lemma forwardH_properties
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu : IsEPDSol u₀ u₁ μ p ε u) :
    let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)
    ContinuousOn (forwardH μ p u) Kbox ∧
      (∀ q : ℝ × ℝ, 1 < q.1 → q.1 ≤ 5 / 4 → 0 < q.2 → q.2 ≤ 1 / 4 →
        forwardDm (liouvillePsi μ u) q = forwardH μ p u q) ∧
      (∀ t : ℝ, 1 ≤ t → t ≤ 17 / 16 → liouvilleW μ u (t, 0) = -forwardH μ p u (t, 0)) := by
  obtain ⟨hw_cont, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨hψ_cont, hψ_cd, hψ_eq, _, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  obtain ⟨_, hDm_cont, _, _, hDm_U, hψt_eq_U, hψr_eq_U, _, _, hDm_char, _⟩ :=
    forwardDm_Dp_properties hu₀ hu
  have hS_cont := forwardS_continuousOn hp hu
  let U : Set (ℝ × ℝ) := Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hU_open : IsOpen U := isOpen_Ioi.prod isOpen_Ioi
  have hψ_U : ContDiffOn ℝ 2 (liouvillePsi μ u) U :=
    hψ_cd.mono fun ⟨_, _⟩ ⟨hs, hρ⟩ ↦ ⟨hs.le, ne_of_gt hρ⟩
  let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)
  have hKbox_closed : IsClosed Kbox := isClosed_Icc.prod isClosed_Icc
  have hDm_eq_H : ∀ q : ℝ × ℝ, 1 < q.1 → q.1 ≤ 5 / 4 → 0 < q.2 → q.2 ≤ 1 / 4 →
      forwardDm (liouvillePsi μ u) q = forwardH μ p u q := fun q hs1 hsT hρ0 hρ2 ↦ by
    rcases q with ⟨s, ρ⟩
    dsimp only at hs1 hsT hρ0 hρ2
    rcases eq_or_lt_of_le hsT with rfl | hsT_lt
    · dsimp only [forwardH]; simp [sub_self]
    · let g : ℝ → ℝ := fun σ ↦ forwardDm (liouvillePsi μ u) (s + σ, ρ + σ)
      have hderiv : ∀ σ ∈ Set.Ioo (0 : ℝ) (5 / 4 - s),
          HasDerivWithinAt g (forwardS μ p u (s + σ, ρ + σ)) (Set.Ioi σ) σ := fun σ hσ ↦ by
        have hσ0 : 0 < σ := hσ.1
        have hd0 := hDm_char (s + σ) (ρ + σ) (by linarith) (by linarith)
        have hd_x := hd0.comp_of_eq σ ((hasDerivAt_id' σ).sub_const σ) (by simp)
        have hcomp :
            (fun x ↦ forwardDm (liouvillePsi μ u) (s + σ + (x - σ), ρ + σ + (x - σ))) = g := by
          ext x; dsimp only [g]; ring_nf
        rw [mul_one] at hd_x
        change HasDerivAt
          (fun x ↦ forwardDm (liouvillePsi μ u) (s + σ + (x - σ), ρ + σ + (x - σ)))
          (forwardS μ p u (s + σ, ρ + σ)) σ at hd_x
        rw [hcomp] at hd_x
        exact hd_x.hasDerivWithinAt
      have hcont_g : ContinuousOn g (Set.uIcc 0 (5 / 4 - s)) := by
        rw [Set.uIcc_of_le (by linarith)]
        refine hDm_cont.comp ((continuous_const.add continuous_id).prodMk
          (continuous_const.add continuous_id)).continuousOn fun σ hσ ↦ ?_
        change 1 ≤ s + σ ∧ 0 < ρ + σ; exact ⟨by linarith [hσ.1], by linarith [hσ.1]⟩
      have hint_S :
          IntervalIntegrable (fun σ ↦ forwardS μ p u (s + σ, ρ + σ)) volume 0 (5 / 4 - s) := by
        have hc : ContinuousOn (fun σ ↦ forwardS μ p u (s + σ, ρ + σ)) (Set.Icc 0 (5 / 4 - s)) := by
          refine hS_cont.comp ((continuous_const.add continuous_id).prodMk
            (continuous_const.add continuous_id)).continuousOn fun σ hσ ↦ ?_
          change 1 ≤ s + σ ∧ (-1 ≤ ρ + σ ∧ ρ + σ ≤ 1)
          exact ⟨by linarith [hσ.1], ⟨by linarith [hσ.1], by linarith [hσ.2]⟩⟩
        rw [← Set.uIcc_of_le (by linarith : 0 ≤ 5 / 4 - s)] at hc
        exact hc.intervalIntegrable
      have hmin : min (0 : ℝ) (5 / 4 - s) = 0 := min_eq_left (by linarith)
      have hmax : max (0 : ℝ) (5 / 4 - s) = 5 / 4 - s := max_eq_right (by linarith)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_g
        (by rwa [hmin, hmax]) hint_S
      dsimp only [forwardH, g] at hftc ⊢
      rw [show s + 0 = s by ring, show ρ + 0 = ρ by ring,
        show s + (5 / 4 - s) = 5 / 4 by ring,
        show ρ + (5 / 4 - s) = ρ + 5 / 4 - s by ring] at hftc
      linarith
  have hH_cont : ContinuousOn (forwardH μ p u) Kbox := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ forwardDm (liouvillePsi μ u) (5 / 4, q.2 + 5 / 4 - q.1))
        Kbox := by
      refine hDm_cont.comp (continuous_const.prodMk
        ((continuous_snd.add continuous_const).sub continuous_fst)).continuousOn fun q hq ↦ ?_
      change 1 ≤ (5 / 4 : ℝ) ∧ 0 < q.2 + 5 / 4 - q.1
      exact ⟨by norm_num, by linarith [hq.1.2, hq.2.1]⟩
    have h2 : ContinuousOn
        (fun q : ℝ × ℝ ↦ ∫ σ in (0 : ℝ)..(5 / 4 - q.1), forwardS μ p u (q.1 + σ, q.2 + σ))
        Kbox := by
      have hF : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦
          (5 / 4 - z.1.1) *
            forwardS μ p u (z.1.1 + (5 / 4 - z.1.1) * z.2, z.1.2 + (5 / 4 - z.1.1) * z.2))
          (Kbox ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine (continuous_const.sub (continuous_fst.comp continuous_fst)).continuousOn.mul ?_
        refine hS_cont.comp
          (((continuous_fst.comp continuous_fst).add
              ((continuous_const.sub (continuous_fst.comp continuous_fst)).mul
                continuous_snd)).prodMk
            ((continuous_snd.comp continuous_fst).add
              ((continuous_const.sub (continuous_fst.comp continuous_fst)).mul
                continuous_snd))).continuousOn ?_
        rintro ⟨⟨s, ρ⟩, θ⟩ ⟨⟨hs, hρ⟩, hθ⟩
        have hTs : 0 ≤ 5 / 4 - s := by linarith [hs.2]
        have hprod0 : 0 ≤ (5 / 4 - s) * θ := mul_nonneg hTs hθ.1
        have hprod1 : (5 / 4 - s) * θ ≤ 5 / 4 - s := mul_le_of_le_one_right hTs hθ.2
        change 1 ≤ s + (5 / 4 - s) * θ ∧ (-1 ≤ ρ + (5 / 4 - s) * θ ∧ ρ + (5 / 4 - s) * θ ≤ 1)
        exact ⟨by linarith [hs.1], ⟨by linarith [hρ.1], by linarith [hρ.2, hs.1, hprod1]⟩⟩
      refine (continuousOn_unitIntegral_2d hKbox_closed hF).congr fun ⟨s, ρ⟩ _ ↦ ?_
      have hsub := intervalIntegral.smul_integral_comp_mul_add
        (f := fun σ ↦ forwardS μ p u (s + σ, ρ + σ)) (a := (0 : ℝ)) (b := 1) (5 / 4 - s) 0
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact (h1.sub h2).congr fun q _ ↦ rfl
  have hDm_int : ∀ t r : ℝ, 1 < t → t ≤ 17 / 16 → 0 < r → r ≤ 1 / 16 →
      -liouvillePsi μ u (t, r) =
        ∫ τ in (0 : ℝ)..r, forwardDm (liouvillePsi μ u) (t + τ, r - τ) :=
    fun t r ht1 htT hr0 hrδ ↦ by
      let g : ℝ → ℝ := fun τ ↦ liouvillePsi μ u (t + τ, r - τ)
      have hderiv : ∀ τ ∈ Set.Ioo (0 : ℝ) r,
          HasDerivWithinAt g (forwardDm (liouvillePsi μ u) (t + τ, r - τ)) (Set.Ioi τ) τ :=
        fun τ hτ ↦ by
          have hmem : (t + τ, r - τ) ∈ U := by
            change 1 < t + τ ∧ 0 < r - τ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          have hd := hasDerivAt_comp_curve hU_open (hψ_U.of_le (by norm_num)) hmem
            ((hasDerivAt_id' τ).const_add t) ((hasDerivAt_id' τ).const_sub r)
          refine (hd.congr_deriv ?_).hasDerivWithinAt
          dsimp only [forwardDm]
          rw [hψt_eq_U _ hmem, hψr_eq_U _ hmem, one_smul, neg_one_smul]
          ring
      have hcont_g : ContinuousOn g (Set.uIcc 0 r) := by
        rw [Set.uIcc_of_le hr0.le]
        exact hψ_cont.comp ((continuous_const.add continuous_id).prodMk
          (continuous_const.sub continuous_id)).continuousOn fun τ hτ ↦ by
            change 1 ≤ t + τ ∧ True; exact ⟨by linarith [hτ.1], trivial⟩
      have hint : IntervalIntegrable
          (fun τ ↦ forwardDm (liouvillePsi μ u) (t + τ, r - τ)) volume 0 r := by
        have hH_slice : ContinuousOn (fun τ ↦ forwardH μ p u (t + τ, r - τ)) (Set.Icc 0 r) := by
          refine hH_cont.comp ((continuous_const.add continuous_id).prodMk
            (continuous_const.sub continuous_id)).continuousOn fun τ hτ ↦ ?_
          change (1 ≤ t + τ ∧ t + τ ≤ 9 / 8) ∧ (0 ≤ r - τ ∧ r - τ ≤ 1 / 4)
          exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩⟩
        rw [← Set.uIcc_of_le hr0.le] at hH_slice
        refine hH_slice.intervalIntegrable.congr_ae ?_
        change ∀ᵐ τ ∂volume.restrict (Set.uIoc 0 r),
          forwardH μ p u (t + τ, r - τ) = forwardDm (liouvillePsi μ u) (t + τ, r - τ)
        rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hr0.le]
        have hIio : ({r}ᶜ : Set ℝ) ∈ ae volume := by simp [mem_ae_iff, measure_singleton]
        filter_upwards [hIio] with τ hτ hmem
        have hτ2 : τ < r := lt_of_le_of_ne hmem.2 hτ
        exact (hDm_eq_H (t + τ, r - τ) (by dsimp only; linarith [hmem.1])
          (by dsimp only; linarith) (by dsimp only; linarith)
          (by dsimp only; linarith [hmem.1])).symm
      have hmin : min (0 : ℝ) r = 0 := min_eq_left hr0.le
      have hmax : max (0 : ℝ) r = r := max_eq_right hr0.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_g
        (by rwa [hmin, hmax]) hint
      have hψ_tr0 : liouvillePsi μ u (t + r, 0) = 0 := by
        have h := hψ_eq (t + r) 0 (by linarith); rwa [zero_mul] at h
      dsimp only [g] at hftc
      rw [add_zero, sub_zero, sub_self, hψ_tr0, zero_sub] at hftc
      exact hftc.symm
  have hw0_eq_H : ∀ t : ℝ, 1 ≤ t → t ≤ 17 / 16 →
      liouvilleW μ u (t, 0) = -forwardH μ p u (t, 0) := by
    have hw_eq_gt : ∀ t : ℝ, 1 < t → t ≤ 17 / 16 →
        liouvilleW μ u (t, 0) = -forwardH μ p u (t, 0) := fun t ht1 htT ↦ by
      have hψ_div : ∀ r : ℝ, 0 < r → r ≤ 1 / 16 →
          liouvilleW μ u (t, r) =
            -∫ θ in (0 : ℝ)..1, forwardH μ p u (t + r * θ, r * (1 - θ)) := fun r hr0 hrδ ↦ by
        have hi := hDm_int t r ht1 htT hr0 hrδ
        have hcongr : ∫ τ in (0 : ℝ)..r, forwardDm (liouvillePsi μ u) (t + τ, r - τ) =
            ∫ τ in (0 : ℝ)..r, forwardH μ p u (t + τ, r - τ) := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [Set.uIoc_of_le hr0.le]
          have hIio : ({r}ᶜ : Set ℝ) ∈ ae volume := by simp [mem_ae_iff, measure_singleton]
          filter_upwards [hIio] with τ hτ hmem
          have hτ2 : τ < r := lt_of_le_of_ne hmem.2 hτ
          exact hDm_eq_H (t + τ, r - τ) (by dsimp only; linarith [hmem.1])
            (by dsimp only; linarith) (by dsimp only; linarith) (by dsimp only; linarith [hmem.1])
        have hsub := intervalIntegral.smul_integral_comp_mul_add
          (f := fun τ ↦ forwardH μ p u (t + τ, r - τ)) (a := (0 : ℝ)) (b := 1) r 0
        simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hsub
        have hψr : liouvillePsi μ u (t, r) = r * liouvilleW μ u (t, r) := hψ_eq t r ht1.le
        have hcalc : r * liouvilleW μ u (t, r) =
            r * -∫ θ in (0 : ℝ)..1, forwardH μ p u (t + r * θ, r * (1 - θ)) := by
          calc r * liouvilleW μ u (t, r) = liouvillePsi μ u (t, r) := hψr.symm
            _ = -(∫ τ in (0 : ℝ)..r, forwardDm (liouvillePsi μ u) (t + τ, r - τ)) := by
                linarith [hi]
            _ = -(∫ τ in (0 : ℝ)..r, forwardH μ p u (t + τ, r - τ)) := by rw [hcongr]
            _ = -(r * ∫ θ in (0 : ℝ)..1, forwardH μ p u (t + r * θ, r - r * θ)) := by
                rw [← hsub]
            _ = r * -∫ θ in (0 : ℝ)..1, forwardH μ p u (t + r * θ, r * (1 - θ)) := by
                rw [mul_neg]; congr 2
                refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring_nf
        exact mul_left_cancel₀ hr0.ne' hcalc
      have hF : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦
            forwardH μ p u (t + z.1.2 * z.2, z.1.2 * (1 - z.2)))
          ((Set.Icc (1 : ℝ) (17 / 16) ×ˢ Set.Icc (0 : ℝ) (1 / 16)) ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine hH_cont.comp ((continuous_const.add
          ((continuous_snd.comp continuous_fst).mul continuous_snd)).prodMk
          ((continuous_snd.comp continuous_fst).mul
            (continuous_const.sub continuous_snd))).continuousOn ?_
        rintro ⟨⟨_, r⟩, θ⟩ ⟨⟨_, hr⟩, hθ⟩
        have h01 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
        have hrθ_le : r * θ ≤ 1 / 16 := (mul_le_of_le_one_right hr.1 hθ.2).trans hr.2
        have hr1_le : r * (1 - θ) ≤ 1 / 16 :=
          (mul_le_of_le_one_right hr.1 (by linarith [hθ.1])).trans hr.2
        change (1 ≤ t + r * θ ∧ t + r * θ ≤ 9 / 8) ∧ (0 ≤ r * (1 - θ) ∧ r * (1 - θ) ≤ 1 / 4)
        exact ⟨⟨by nlinarith [hr.1, hθ.1], by linarith⟩, ⟨mul_nonneg hr.1 h01, by linarith⟩⟩
      have hG_cont : ContinuousOn
          (fun r : ℝ ↦ -∫ θ in (0 : ℝ)..1, forwardH μ p u (t + r * θ, r * (1 - θ)))
          (Set.Icc 0 (1 / 16)) :=
        ((continuousOn_unitIntegral_2d (isClosed_Icc.prod isClosed_Icc) hF).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun r hr ↦ ⟨⟨ht1.le, htT⟩, hr⟩).neg
      have hlim1 : Tendsto (fun r ↦ liouvilleW μ u (t, r)) (𝓝[Set.Ioi 0] 0)
          (𝓝 (liouvilleW μ u (t, 0))) := by
        have hten : Tendsto (fun r : ℝ ↦ (t, r)) (𝓝[Set.Ioi (0 : ℝ)] 0)
            (𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] (t, 0)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds, Filter.Eventually.of_forall fun _ ↦ ⟨ht1.le, trivial⟩⟩
        exact (hw_cont (t, 0) ⟨ht1.le, trivial⟩).tendsto.comp hten
      have hlim2 : Tendsto (fun r ↦ -∫ θ in (0 : ℝ)..1, forwardH μ p u (t + r * θ, r * (1 - θ)))
          (𝓝[Set.Ioi 0] 0) (𝓝 (-forwardH μ p u (t, 0))) := by
        have hG0 : (-∫ θ in (0 : ℝ)..1, forwardH μ p u (t + 0 * θ, 0 * (1 - θ))) =
            -forwardH μ p u (t, 0) := by
          simp [intervalIntegral.integral_const]
        rw [← hG0]
        have hIcc : Set.Icc (0 : ℝ) (1 / 16) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0 :=
          mem_of_superset (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)) fun x hx ↦
            ⟨hx.1.le, hx.2⟩
        exact (hG_cont.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.mono_left
          (nhdsWithin_le_of_mem hIcc)
      have hev : (fun r ↦ liouvilleW μ u (t, r)) =ᶠ[𝓝[Set.Ioi 0] 0]
          fun r ↦ -∫ θ in (0 : ℝ)..1, forwardH μ p u (t + r * θ, r * (1 - θ)) := by
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with r hr
        exact hψ_div r hr.1 hr.2
      have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsGT_neBot 0
      exact tendsto_nhds_unique_of_eventuallyEq hlim1 hlim2 hev
    intro t ht1 htT
    rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · have hlim1 : Tendsto (fun s ↦ liouvilleW μ u (s, 0)) (𝓝[Set.Ioi 1] 1)
          (𝓝 (liouvilleW μ u (1, 0))) := by
        have hten : Tendsto (fun s : ℝ ↦ (s, (0 : ℝ))) (𝓝[Set.Ioi (1 : ℝ)] 1)
            (𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] (1, 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
          exact ⟨hx.le, trivial⟩
        exact (hw_cont (1, 0) ⟨le_rfl, trivial⟩).tendsto.comp hten
      have hlim2 : Tendsto (fun s ↦ -forwardH μ p u (s, 0)) (𝓝[Set.Ioi 1] 1)
          (𝓝 (-forwardH μ p u (1, 0))) := by
        have hH0 : ContinuousWithinAt (fun q : ℝ × ℝ ↦ -forwardH μ p u q) Kbox (1, 0) :=
          (hH_cont.continuousWithinAt ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩).neg
        have hten : Tendsto (fun s : ℝ ↦ (s, (0 : ℝ))) (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝[Kbox] (1, 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 9 / 8)] with x hx
          exact ⟨⟨hx.1.le, hx.2⟩, ⟨le_rfl, by norm_num⟩⟩
        exact hH0.tendsto.comp hten
      have hev : (fun s ↦ liouvilleW μ u (s, 0)) =ᶠ[𝓝[Set.Ioi 1] 1]
          fun s ↦ -forwardH μ p u (s, 0) := by
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 17 / 16)] with s hs
        exact hw_eq_gt s hs.1 hs.2
      have : (𝓝[Set.Ioi (1 : ℝ)] 1).NeBot := nhdsGT_neBot 1
      exact tendsto_nhds_unique_of_eventuallyEq hlim1 hlim2 hev
    · exact hw_eq_gt t ht1_lt htT
  exact ⟨hH_cont, hDm_eq_H, hw0_eq_H⟩

private lemma forwardKdp_properties
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) :
    let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)
    ContinuousOn (forwardKdp u₀ u₁ μ p ε u) Kbox ∧
      (∀ q : ℝ × ℝ, 1 < q.1 → q.1 ≤ 9 / 8 → 0 < q.2 → q.2 ≤ 1 / 4 →
        forwardDp (liouvillePsi μ u) q = forwardKdp u₀ u₁ μ p ε u q) := by
  obtain ⟨hDp_cont, _, _, _, _, _, _, _, hDp_ic, _, hDp_char⟩ :=
    forwardDm_Dp_properties hu₀ hu
  have hS_cont := forwardS_continuousOn hp hu
  let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)
  have hKbox_closed : IsClosed Kbox := isClosed_Icc.prod isClosed_Icc
  have hKdp_cont : ContinuousOn (forwardKdp u₀ u₁ μ p ε u) Kbox := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦
        ε * (deriv (psiZero u₀) (q.1 + q.2 - 1) + psiOne u₀ u₁ μ (q.1 + q.2 - 1))) Kbox :=
      (continuous_const.mul ((((psiZero_contDiff_one hu₀).continuous_deriv le_rfl).add
        (psiOne_continuous hu₀ hu₁ μ)).comp
        ((continuous_fst.add continuous_snd).sub continuous_const))).continuousOn
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦
        ∫ σ in (0 : ℝ)..(q.1 - 1), forwardS μ p u (1 + σ, q.1 + q.2 - 1 - σ)) Kbox := by
      have hF : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦
          (z.1.1 - 1) *
            forwardS μ p u (1 + (z.1.1 - 1) * z.2, z.1.1 + z.1.2 - 1 - (z.1.1 - 1) * z.2))
          (Kbox ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine ((continuous_fst.comp continuous_fst).sub continuous_const).continuousOn.mul ?_
        refine hS_cont.comp
          ((continuous_const.add
              (((continuous_fst.comp continuous_fst).sub continuous_const).mul
                continuous_snd)).prodMk
            ((((continuous_fst.comp continuous_fst).add
                (continuous_snd.comp continuous_fst)).sub continuous_const).sub
              (((continuous_fst.comp continuous_fst).sub continuous_const).mul
                continuous_snd))).continuousOn ?_
        rintro ⟨⟨s, ρ⟩, θ⟩ ⟨⟨hs, hρ⟩, hθ⟩
        have hs0 : 0 ≤ s - 1 := sub_nonneg.mpr hs.1
        have hprod0 : 0 ≤ (s - 1) * θ := mul_nonneg hs0 hθ.1
        have hprod1 : (s - 1) * θ ≤ s - 1 := mul_le_of_le_one_right hs0 hθ.2
        change 1 ≤ 1 + (s - 1) * θ ∧ (-1 ≤ s + ρ - 1 - (s - 1) * θ ∧ s + ρ - 1 - (s - 1) * θ ≤ 1)
        exact ⟨by linarith, ⟨by linarith [hρ.1], by linarith [hs.2, hρ.2]⟩⟩
      refine (continuousOn_unitIntegral_2d hKbox_closed hF).congr fun ⟨s, ρ⟩ _ ↦ ?_
      have hsub := intervalIntegral.smul_integral_comp_mul_add
        (f := fun σ ↦ forwardS μ p u (1 + σ, s + ρ - 1 - σ)) (a := (0 : ℝ)) (b := 1) (s - 1) 0
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact (h1.add h2).congr fun q _ ↦ rfl
  have hDp_eq_Kdp : ∀ q : ℝ × ℝ, 1 < q.1 → q.1 ≤ 9 / 8 → 0 < q.2 → q.2 ≤ 1 / 4 →
      forwardDp (liouvillePsi μ u) q = forwardKdp u₀ u₁ μ p ε u q := fun q hs1 hsT hρ0 hρ2 ↦ by
    rcases q with ⟨s, ρ⟩
    dsimp only at hs1 hsT hρ0 hρ2
    let g : ℝ → ℝ := fun τ ↦ forwardDp (liouvillePsi μ u) (1 + τ, s + ρ - 1 - τ)
    have hderiv : ∀ τ ∈ Set.Ioo (0 : ℝ) (s - 1),
        HasDerivWithinAt g (forwardS μ p u (1 + τ, s + ρ - 1 - τ)) (Set.Ioi τ) τ := fun τ hτ ↦ by
      have hd0 := hDp_char (1 + τ) (s + ρ - 1 - τ) (by linarith [hτ.1]) (by linarith [hτ.2])
      have hd_x := hd0.comp_of_eq τ ((hasDerivAt_id' τ).sub_const τ) (by simp)
      have hcomp :
          (fun x ↦ forwardDp (liouvillePsi μ u) (1 + τ + (x - τ), s + ρ - 1 - τ - (x - τ))) =
            g := by
        ext x; dsimp only [g]; ring_nf
      rw [mul_one] at hd_x
      change HasDerivAt
        (fun x ↦ forwardDp (liouvillePsi μ u) (1 + τ + (x - τ), s + ρ - 1 - τ - (x - τ)))
        (forwardS μ p u (1 + τ, s + ρ - 1 - τ)) τ at hd_x
      rw [hcomp] at hd_x
      exact hd_x.hasDerivWithinAt
    have hcont_g : ContinuousOn g (Set.uIcc 0 (s - 1)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine hDp_cont.comp ((continuous_const.add continuous_id).prodMk
        (continuous_const.sub continuous_id)).continuousOn fun τ hτ ↦ ?_
      change 1 ≤ 1 + τ ∧ 0 < s + ρ - 1 - τ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hint_S : IntervalIntegrable
        (fun τ ↦ forwardS μ p u (1 + τ, s + ρ - 1 - τ)) volume 0 (s - 1) := by
      have hc : ContinuousOn
          (fun τ ↦ forwardS μ p u (1 + τ, s + ρ - 1 - τ)) (Set.Icc 0 (s - 1)) := by
        refine hS_cont.comp ((continuous_const.add continuous_id).prodMk
          (continuous_const.sub continuous_id)).continuousOn fun τ hτ ↦ ?_
        change 1 ≤ 1 + τ ∧ (-1 ≤ s + ρ - 1 - τ ∧ s + ρ - 1 - τ ≤ 1)
        exact ⟨by linarith [hτ.1], ⟨by linarith [hτ.2], by linarith [hτ.1]⟩⟩
      rw [← Set.uIcc_of_le (by linarith : 0 ≤ s - 1)] at hc
      exact hc.intervalIntegrable
    have hmin : min (0 : ℝ) (s - 1) = 0 := min_eq_left (by linarith)
    have hmax : max (0 : ℝ) (s - 1) = s - 1 := max_eq_right (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_g
      (by rwa [hmin, hmax]) hint_S
    have h0 : g 0 = ε * (deriv (psiZero u₀) (s + ρ - 1) + psiOne u₀ u₁ μ (s + ρ - 1)) := by
      dsimp only [g]; rw [add_zero, sub_zero]; exact hDp_ic (s + ρ - 1) (by linarith)
    have h1 : g (s - 1) = forwardDp (liouvillePsi μ u) (s, ρ) := by dsimp only [g]; ring_nf
    dsimp only [forwardKdp]; rw [h0, h1] at hftc; linarith
  exact ⟨hKdp_cont, hDp_eq_Kdp⟩

private lemma forwardPr_cont_and_deriv
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) :
    ContinuousOn (forwardPr u₀ u₁ μ p ε u) (Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)) ∧
      (∀ ξ ρ : ℝ, 1 ≤ ξ → ξ ≤ 9 / 8 → 0 < ρ → ρ ≤ 1 / 4 →
        forwardPr u₀ u₁ μ p ε u (ξ, ρ) = deriv (fun y ↦ liouvillePsi μ u (ξ, y)) ρ) := by
  obtain ⟨_, _, hψr_cont, _, _, _, hψr_eq_U, hψr_eq_B, _, _, _⟩ :=
    forwardDm_Dp_properties hu₀ hu
  obtain ⟨hH_cont, hDm_eq_H, _⟩ := forwardH_properties hp hu₀ hu
  obtain ⟨hKdp_cont, hDp_eq_Kdp⟩ := forwardKdp_properties hp hu₀ hu₁ hu
  let U : Set (ℝ × ℝ) := Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let B : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)
  have hPr_cont : ContinuousOn (forwardPr u₀ u₁ μ p ε u) Kbox :=
    ((hKdp_cont.sub hH_cont).div_const 2).congr fun _ _ ↦ rfl
  refine ⟨hPr_cont, fun ξ ρ hξ1 hξT hρ0 hρ2 ↦ ?_⟩
  have h_gt : ∀ ξ' : ℝ, 1 < ξ' → ξ' ≤ 9 / 8 →
      forwardPr u₀ u₁ μ p ε u (ξ', ρ) = deriv (fun y ↦ liouvillePsi μ u (ξ', y)) ρ :=
    fun ξ' hξ1' hξT' ↦ by
      have hmem : (ξ', ρ) ∈ U := ⟨hξ1', hρ0⟩
      have hdp := hDp_eq_Kdp (ξ', ρ) hξ1' hξT' hρ0 hρ2
      have hdm := hDm_eq_H (ξ', ρ) hξ1' (by linarith) hρ0 hρ2
      have hsub : forwardPr u₀ u₁ μ p ε u (ξ', ρ) = forwardPsiR (liouvillePsi μ u) (ξ', ρ) := by
        dsimp only [forwardPr, forwardDp, forwardDm] at hdp hdm ⊢; linarith
      rw [hsub, hψr_eq_U (ξ', ρ) hmem, partialSnd_def]
  rcases eq_or_lt_of_le hξ1 with rfl | hξ1_lt
  · have hlim1 : Tendsto (fun ξ' ↦ forwardPr u₀ u₁ μ p ε u (ξ', ρ)) (𝓝[Set.Ioi 1] 1)
        (𝓝 (forwardPr u₀ u₁ μ p ε u (1, ρ))) := by
      have hc := hPr_cont (1, ρ) ⟨⟨le_rfl, by norm_num⟩, ⟨hρ0.le, hρ2⟩⟩
      have hten : Tendsto (fun ξ' : ℝ ↦ (ξ', ρ)) (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝[Kbox] (1, ρ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 9 / 8)] with x hx
        exact ⟨⟨hx.1.le, hx.2⟩, ⟨hρ0.le, hρ2⟩⟩
      exact hc.tendsto.comp hten
    have hlim2 : Tendsto (fun ξ' ↦ forwardPsiR (liouvillePsi μ u) (ξ', ρ)) (𝓝[Set.Ioi 1] 1)
        (𝓝 (forwardPsiR (liouvillePsi μ u) (1, ρ))) := by
      have hc := hψr_cont (1, ρ) ⟨le_rfl, hρ0⟩
      have hten : Tendsto (fun ξ' : ℝ ↦ (ξ', ρ)) (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝[B] (1, ρ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
        exact ⟨hx.le, hρ0⟩
      exact hc.tendsto.comp hten
    have hev : (fun ξ' ↦ forwardPr u₀ u₁ μ p ε u (ξ', ρ)) =ᶠ[𝓝[Set.Ioi 1] 1]
        fun ξ' ↦ forwardPsiR (liouvillePsi μ u) (ξ', ρ) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 9 / 8)] with ξ' hξ'
      rw [h_gt ξ' hξ'.1 hξ'.2, ← hψr_eq_B (ξ', ρ) ⟨hξ'.1.le, hρ0⟩]
    have : (𝓝[Set.Ioi (1 : ℝ)] 1).NeBot := nhdsGT_neBot 1
    rw [← hψr_eq_B (1, ρ) ⟨le_rfl, hρ0⟩]
    exact tendsto_nhds_unique_of_eventuallyEq hlim1 hlim2 hev
  · exact h_gt ξ hξ1_lt hξT

private lemma forwardPr_zero_eq_aux
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (Pr : ℝ × ℝ → ℝ)
    (hu : IsEPDSol u₀ u₁ μ p ε u)
    (hPr_cont : ContinuousOn Pr (Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)))
    (hPr_eq_deriv : ∀ ξ ρ : ℝ, 1 ≤ ξ → ξ ≤ 9 / 8 → 0 < ρ → ρ ≤ 1 / 4 →
      Pr (ξ, ρ) = deriv (fun y ↦ liouvillePsi μ u (ξ, y)) ρ) :
    ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ 9 / 8 → Pr (ξ, 0) = liouvilleW μ u (ξ, 0) := by
  obtain ⟨hw_cont, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨hψ_cont, hψ_cd, hψ_eq, _, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  let B : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hψ_B : ContDiffOn ℝ 2 (liouvillePsi μ u) B :=
    hψ_cd.mono fun ⟨_, _⟩ ⟨hs, hρ⟩ ↦ ⟨hs, ne_of_gt hρ⟩
  intro ξ hξ1 hξT
  have hψ_int : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      liouvillePsi μ u (ξ, r) = ∫ ρ in (0 : ℝ)..r, Pr (ξ, ρ) := fun r hr0 hr2 ↦ by
    have hcont_g : ContinuousOn (fun ρ ↦ liouvillePsi μ u (ξ, ρ)) (Set.uIcc 0 r) := by
      rw [Set.uIcc_of_le hr0.le]
      exact hψ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦
        ⟨hξ1, trivial⟩
    have hderiv : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
        HasDerivWithinAt (fun y ↦ liouvillePsi μ u (ξ, y))
          (Pr (ξ, ρ)) (Set.Ioi ρ) ρ := fun ρ hρ ↦ by
      rw [hPr_eq_deriv ξ ρ hξ1 hξT hρ.1 (hρ.2.le.trans hr2)]
      have hcd_r : ContDiffOn ℝ 2 (fun y ↦ liouvillePsi μ u (ξ, y)) (Set.Ioi 0) :=
        hψ_B.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy ↦ ⟨hξ1, hy⟩
      exact ((hcd_r.contDiffAt (isOpen_Ioi.mem_nhds hρ.1)).differentiableAt
        (by norm_num)).hasDerivAt.hasDerivWithinAt
    have hint : IntervalIntegrable (fun ρ ↦ Pr (ξ, ρ)) volume 0 r := by
      have hc : ContinuousOn (fun ρ ↦ Pr (ξ, ρ)) (Set.Icc 0 r) :=
        hPr_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun ρ hρ ↦
          ⟨⟨hξ1, hξT⟩, ⟨hρ.1, hρ.2.trans hr2⟩⟩
      rw [← Set.uIcc_of_le hr0.le] at hc
      exact hc.intervalIntegrable
    have hmin : min (0 : ℝ) r = 0 := min_eq_left hr0.le
    have hmax : max (0 : ℝ) r = r := max_eq_right hr0.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_g
      (by rwa [hmin, hmax]) hint
    have hψ0 : liouvillePsi μ u (ξ, 0) = 0 := by have h := hψ_eq ξ 0 hξ1; rwa [zero_mul] at h
    rw [hψ0, sub_zero] at hftc
    exact hftc.symm
  have hw_div : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      liouvilleW μ u (ξ, r) = ∫ θ in (0 : ℝ)..1, Pr (ξ, r * θ) := fun r hr0 hr2 ↦ by
    have hi := hψ_int r hr0 hr2
    have hsub := intervalIntegral.smul_integral_comp_mul_add
      (f := fun ρ ↦ Pr (ξ, ρ)) (a := (0 : ℝ)) (b := 1) r 0
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hsub
    have hcalc : r * liouvilleW μ u (ξ, r) = r * ∫ θ in (0 : ℝ)..1, Pr (ξ, r * θ) := by
      calc r * liouvilleW μ u (ξ, r) = liouvillePsi μ u (ξ, r) := (hψ_eq ξ r hξ1).symm
        _ = ∫ ρ in (0 : ℝ)..r, Pr (ξ, ρ) := hi
        _ = r * ∫ θ in (0 : ℝ)..1, Pr (ξ, r * θ) := hsub.symm
    exact mul_left_cancel₀ hr0.ne' hcalc
  have hF : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ Pr (ξ, z.1.2 * z.2))
      ((Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)) ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hPr_cont.comp (continuous_const.prodMk
      ((continuous_snd.comp continuous_fst).mul continuous_snd)).continuousOn ?_
    rintro ⟨⟨_, r⟩, θ⟩ ⟨⟨_, hr⟩, hθ⟩
    change (1 ≤ ξ ∧ ξ ≤ 9 / 8) ∧ (0 ≤ r * θ ∧ r * θ ≤ 1 / 4)
    exact ⟨⟨hξ1, hξT⟩, ⟨mul_nonneg hr.1 hθ.1, (mul_le_of_le_one_right hr.1 hθ.2).trans hr.2⟩⟩
  have hG_cont : ContinuousOn (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..1, Pr (ξ, r * θ))
      (Set.Icc 0 (1 / 4)) :=
    (continuousOn_unitIntegral_2d (isClosed_Icc.prod isClosed_Icc) hF).comp
      (continuous_const.prodMk continuous_id).continuousOn fun r hr ↦ ⟨⟨hξ1, hξT⟩, hr⟩
  have hlim1 : Tendsto (fun r ↦ liouvilleW μ u (ξ, r)) (𝓝[Set.Ioi 0] 0)
      (𝓝 (liouvilleW μ u (ξ, 0))) := by
    have hten : Tendsto (fun r : ℝ ↦ (ξ, r)) (𝓝[Set.Ioi (0 : ℝ)] 0)
        (𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] (ξ, 0)) := by
      rw [tendsto_nhdsWithin_iff]
      have h0 : Tendsto (fun r : ℝ ↦ (ξ, r)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (ξ, 0)) :=
        ((continuous_const.prodMk continuous_id).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      exact ⟨h0, Filter.Eventually.of_forall fun _ ↦ ⟨hξ1, trivial⟩⟩
    exact (hw_cont (ξ, 0) ⟨hξ1, trivial⟩).tendsto.comp hten
  have hlim2 : Tendsto (fun r ↦ ∫ θ in (0 : ℝ)..1, Pr (ξ, r * θ))
      (𝓝[Set.Ioi 0] 0) (𝓝 (Pr (ξ, 0))) := by
    have hG0 : (∫ θ in (0 : ℝ)..1, Pr (ξ, 0 * θ)) = Pr (ξ, 0) := by
      simp [intervalIntegral.integral_const]
    rw [← hG0]
    have hIcc : Set.Icc (0 : ℝ) (1 / 4) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0 :=
      mem_of_superset (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) fun x hx ↦ ⟨hx.1.le, hx.2⟩
    exact (hG_cont.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem hIcc)
  have hev : (fun r ↦ liouvilleW μ u (ξ, r)) =ᶠ[𝓝[Set.Ioi 0] 0]
      fun r ↦ ∫ θ in (0 : ℝ)..1, Pr (ξ, r * θ) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
    exact hw_div r hr.1 hr.2
  have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsGT_neBot 0
  exact (tendsto_nhds_unique_of_eventuallyEq hlim1 hlim2 hev).symm

private lemma forwardPr_zero_eq
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsEPDSol u₀ u₁ μ p ε u)
    (hPr_cont : ContinuousOn (forwardPr u₀ u₁ μ p ε u)
      (Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)))
    (hPr_eq_deriv : ∀ ξ ρ : ℝ, 1 ≤ ξ → ξ ≤ 9 / 8 → 0 < ρ → ρ ≤ 1 / 4 →
      forwardPr u₀ u₁ μ p ε u (ξ, ρ) = deriv (fun y ↦ liouvillePsi μ u (ξ, y)) ρ) :
    ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ 9 / 8 →
      forwardPr u₀ u₁ μ p ε u (ξ, 0) = liouvilleW μ u (ξ, 0) :=
  forwardPr_zero_eq_aux (forwardPr u₀ u₁ μ p ε u) hu hPr_cont hPr_eq_deriv

private lemma forwardPr_properties
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) :
    let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)
    ContinuousOn (forwardPr u₀ u₁ μ p ε u) Kbox ∧
      (∀ ξ ρ : ℝ, 1 ≤ ξ → ξ ≤ 9 / 8 → 0 < ρ → ρ ≤ 1 / 4 →
        forwardPr u₀ u₁ μ p ε u (ξ, ρ) = deriv (fun y ↦ liouvillePsi μ u (ξ, y)) ρ) ∧
      (∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ 9 / 8 →
        forwardPr u₀ u₁ μ p ε u (ξ, 0) = liouvilleW μ u (ξ, 0)) := by
  obtain ⟨hPr_cont, hPr_eq_deriv⟩ := forwardPr_cont_and_deriv hp hu₀ hu₁ hu
  exact ⟨hPr_cont, hPr_eq_deriv, forwardPr_zero_eq hu hPr_cont hPr_eq_deriv⟩

private lemma forwardS_hasDerivAt_snd
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) :
    let g_d : ℝ → ℝ := deriv (fun x : ℝ ↦ |x| ^ p)
    let c₁ : ℝ := liouvilleLambda μ * (liouvilleLambda μ + 1)
    let P_r := forwardPr u₀ u₁ μ p ε u
    let S_ρ : ℝ × ℝ → ℝ := fun q ↦
      c₁ / q.1 ^ 2 * P_r q + q.1 ^ (-nonlinearBeta μ p) *
        (|liouvilleW μ u q| ^ p + g_d (liouvilleW μ u q) * (P_r q - liouvilleW μ u q))
    ContinuousOn S_ρ (Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)) ∧
      (∀ ξ y : ℝ, 1 ≤ ξ → ξ ≤ 9 / 8 → |y| ≤ 1 / 4 →
        HasDerivAt (fun z ↦ forwardS μ p u (ξ, z)) (S_ρ (ξ, |y|)) y) := by
  obtain ⟨hw_cont, hw_cd, hw_even, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨_, hψ_cd, hψ_eq, hψ_odd, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  obtain ⟨hPr_cont, hPr_eq_deriv, hPr0_eq_w0⟩ := forwardPr_properties hp hu₀ hu₁ hu
  let w := liouvilleW μ u
  let ψ := liouvillePsi μ u
  let c₁ := liouvilleLambda μ * (liouvilleLambda μ + 1)
  let P_r := forwardPr u₀ u₁ μ p ε u
  let g_d : ℝ → ℝ := deriv (fun x : ℝ ↦ |x| ^ p)
  have hg_d_cont : Continuous g_d :=
    (contDiff_norm_rpow (E := ℝ) hp).continuous_deriv le_rfl
  have hg_d_deriv : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ |z| ^ p) (g_d x) x := fun x ↦ by
    have h0 := hasDerivAt_abs_rpow x hp
    simpa only [g_d, h0.deriv] using h0
  let S_ρ : ℝ × ℝ → ℝ := fun q ↦
    c₁ / q.1 ^ 2 * P_r q + q.1 ^ (-nonlinearBeta μ p) *
      (|w q| ^ p + g_d (w q) * (P_r q - w q))
  let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) (9 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 4)
  have hSρ_cont : ContinuousOn S_ρ Kbox := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ c₁ / q.1 ^ 2 * P_r q) Kbox :=
      (continuousOn_const.div (continuousOn_fst.pow 2) fun q hq ↦
        pow_ne_zero 2 (by linarith [hq.1.1])).mul hPr_cont
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦
        q.1 ^ (-nonlinearBeta μ p) * (|w q| ^ p + g_d (w q) * (P_r q - w q))) Kbox := by
      have hw_K : ContinuousOn w Kbox := hw_cont.mono fun q hq ↦ ⟨hq.1.1, trivial⟩
      have hpow_q : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 ^ (-nonlinearBeta μ p) : ℝ)) Kbox :=
        continuousOn_fst.rpow_const fun q hq ↦ Or.inl (by linarith [hq.1.1])
      have hpow_w : ContinuousOn (fun q : ℝ × ℝ ↦ |w q| ^ p) Kbox :=
        (continuous_abs.comp_continuousOn hw_K).rpow_const (p := p) fun _ _ ↦
          Or.inr (by linarith : 0 ≤ p)
      have hgd_w : ContinuousOn (fun q : ℝ × ℝ ↦ g_d (w q)) Kbox :=
        hg_d_cont.comp_continuousOn hw_K
      exact hpow_q.mul (hpow_w.add (hgd_w.mul (hPr_cont.sub hw_K)))
    exact h1.add h2
  have hS_deriv_ρ : ∀ ξ y : ℝ, 1 ≤ ξ → ξ ≤ 9 / 8 → |y| ≤ 1 / 4 →
      HasDerivAt (fun z ↦ forwardS μ p u (ξ, z)) (S_ρ (ξ, |y|)) y := fun ξ y hξ1 hξT hy2 ↦ by
    have hpos : ∀ z : ℝ, 0 < z → z ≤ 1 / 4 →
        HasDerivAt (fun x ↦ forwardS μ p u (ξ, x)) (S_ρ (ξ, z)) z := fun z hz0 hz2 ↦ by
      have hw_at : ContDiffAt ℝ 2 (fun x ↦ w (ξ, x)) z :=
        (hw_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (s := Set.Ioi (0 : ℝ)) fun x (hx : 0 < x) ↦ ⟨hξ1, hx.ne'⟩).contDiffAt
          (isOpen_Ioi.mem_nhds hz0)
      have hψ_at : ContDiffAt ℝ 2 (fun x ↦ ψ (ξ, x)) z :=
        (hψ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (s := Set.Ioi (0 : ℝ)) fun x (hx : 0 < x) ↦ ⟨hξ1, hx.ne'⟩).contDiffAt
          (isOpen_Ioi.mem_nhds hz0)
      have hdw : HasDerivAt (fun x ↦ w (ξ, x)) (deriv (fun x ↦ w (ξ, x)) z) z :=
        (hw_at.differentiableAt (by norm_num)).hasDerivAt
      have hdψ : HasDerivAt (fun x ↦ ψ (ξ, x)) (P_r (ξ, z)) z := by
        dsimp only [P_r]
        rw [hPr_eq_deriv ξ z hξ1 hξT hz0 hz2]
        exact (hψ_at.differentiableAt (by norm_num)).hasDerivAt
      have hev_x : (fun x ↦ forwardS μ p u (ξ, x)) =ᶠ[𝓝 z] fun x ↦
          c₁ / ξ ^ 2 * ψ (ξ, x) + x * ξ ^ (-nonlinearBeta μ p) * |w (ξ, x)| ^ p := by
        filter_upwards [isOpen_Ioi.mem_nhds hz0] with x hx
        dsimp only [forwardS, c₁]; rw [nonlinearSource_def, abs_of_pos hx]
      have hpow_d : HasDerivAt (fun x ↦ |w (ξ, x)| ^ p)
          (g_d (w (ξ, z)) * deriv (fun x ↦ w (ξ, x)) z) z := by
        change HasDerivAt ((fun r : ℝ ↦ |r| ^ p) ∘ (fun x ↦ w (ξ, x)))
          (g_d (w (ξ, z)) * deriv (fun x ↦ w (ξ, x)) z) z
        exact (hg_d_deriv (w (ξ, z))).comp z hdw
      have hmul_d : HasDerivAt (fun x ↦ x * ξ ^ (-nonlinearBeta μ p) * |w (ξ, x)| ^ p)
          ((1 * ξ ^ (-nonlinearBeta μ p)) * |w (ξ, z)| ^ p +
            (z * ξ ^ (-nonlinearBeta μ p)) * (g_d (w (ξ, z)) * deriv (fun x ↦ w (ξ, x)) z)) z :=
        (((hasDerivAt_id' z).mul_const (ξ ^ (-nonlinearBeta μ p))).mul hpow_d)
      have hd_raw := ((hdψ.const_mul (c₁ / ξ ^ 2)).add hmul_d).congr_of_eventuallyEq hev_x
      have hprod_rel : z * deriv (fun x ↦ w (ξ, x)) z = P_r (ξ, z) - w (ξ, z) := by
        have hψ_prod : HasDerivAt (fun x ↦ x * w (ξ, x))
            (1 * w (ξ, z) + z * deriv (fun x ↦ w (ξ, x)) z) z :=
          (hasDerivAt_id' z).mul hdw
        have hev_w : (fun x ↦ x * w (ξ, x)) =ᶠ[𝓝 z] fun x ↦ ψ (ξ, x) :=
          Eventually.of_forall fun x ↦ (hψ_eq ξ x hξ1).symm
        have hd_eq := hdψ.unique (hψ_prod.congr_of_eventuallyEq hev_w.symm)
        linarith
      refine hd_raw.congr_deriv ?_
      dsimp only [S_ρ]
      calc c₁ / ξ ^ 2 * P_r (ξ, z) +
            (1 * ξ ^ (-nonlinearBeta μ p) * |w (ξ, z)| ^ p +
              z * ξ ^ (-nonlinearBeta μ p) * (g_d (w (ξ, z)) * deriv (fun x ↦ w (ξ, x)) z))
          = c₁ / ξ ^ 2 * P_r (ξ, z) + ξ ^ (-nonlinearBeta μ p) *
              (|w (ξ, z)| ^ p + g_d (w (ξ, z)) * (z * deriv (fun x ↦ w (ξ, x)) z)) := by ring
        _ = c₁ / ξ ^ 2 * P_r (ξ, z) + ξ ^ (-nonlinearBeta μ p) *
              (|w (ξ, z)| ^ p + g_d (w (ξ, z)) * (P_r (ξ, z) - w (ξ, z))) := by rw [hprod_rel]
    have hS_odd : ∀ x : ℝ, forwardS μ p u (ξ, -x) = -forwardS μ p u (ξ, x) := fun x ↦ by
      dsimp only [forwardS]
      rw [hψ_odd ξ x hξ1, nonlinearSource_neg]; ring
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · have hy_pos' : 0 < -y := neg_pos.mpr hy_neg
      have hy2' : -y ≤ 1 / 4 := by linarith [abs_of_neg hy_neg]
      have hd_neg := (hpos (-y) hy_pos' hy2').comp y (hasDerivAt_neg y)
      have hev_y : (fun z ↦ forwardS μ p u (ξ, z)) =ᶠ[𝓝 y] fun z ↦ -forwardS μ p u (ξ, -z) :=
        Eventually.of_forall fun z ↦ by
          dsimp only; rw [hS_odd z, neg_neg]
      have hd_final := (hd_neg.neg).congr_of_eventuallyEq hev_y
      rw [abs_of_neg hy_neg]
      refine hd_final.congr_deriv ?_; ring
    · rw [abs_zero]
      have hS0 : forwardS μ p u (ξ, 0) = 0 := by
        dsimp only [forwardS, ψ]
        have hψ0 : liouvillePsi μ u (ξ, 0) = 0 := by
          have h := hψ_eq ξ 0 hξ1; rwa [zero_mul] at h
        rw [hψ0, nonlinearSource_zero_snd, mul_zero, add_zero]
      rw [hasDerivAt_iff_tendsto_slope]
      have hsl : (slope (fun z ↦ forwardS μ p u (ξ, z)) 0) =ᶠ[𝓝[({(0 : ℝ)}ᶜ)] 0] fun z ↦
          c₁ / ξ ^ 2 * w (ξ, |z|) + ξ ^ (-nonlinearBeta μ p) * |w (ξ, |z|)| ^ p := by
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
        rw [slope_def_field, hS0, sub_zero, sub_zero]
        dsimp only [forwardS, c₁, w]
        rw [hψ_eq ξ z hξ1, nonlinearSource_def]
        have hw_abs : liouvilleW μ u (ξ, z) = liouvilleW μ u (ξ, |z|) := by
          rcases abs_choice z with h | h
          · rw [h]
          · rw [h, hw_even ξ z hξ1]
        rw [hw_abs]
        field_simp [hz]
      have hlim_rhs : Tendsto (fun z ↦
          c₁ / ξ ^ 2 * w (ξ, |z|) + ξ ^ (-nonlinearBeta μ p) * |w (ξ, |z|)| ^ p)
          (𝓝[({(0 : ℝ)}ᶜ)] 0) (𝓝 (S_ρ (ξ, 0))) := by
        have hw_c : Tendsto (fun z ↦ w (ξ, |z|)) (𝓝[({(0 : ℝ)}ᶜ)] 0) (𝓝 (w (ξ, 0))) := by
          have hc0 := hw_cont (ξ, 0) ⟨hξ1, trivial⟩
          have hten : Tendsto (fun z : ℝ ↦ (ξ, |z|)) (𝓝[({(0 : ℝ)}ᶜ)] 0)
              (𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] (ξ, 0)) := by
            rw [tendsto_nhdsWithin_iff]
            have h0 : Tendsto (fun z : ℝ ↦ (ξ, |z|)) (𝓝[({(0 : ℝ)}ᶜ)] 0) (𝓝 (ξ, 0)) := by
              simpa [abs_zero] using
                ((continuous_const.prodMk continuous_abs).continuousAt
                  (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            exact ⟨h0, Filter.Eventually.of_forall fun _ ↦ ⟨hξ1, trivial⟩⟩
          exact hc0.tendsto.comp hten
        have hlim0 : Tendsto (fun z ↦
            c₁ / ξ ^ 2 * w (ξ, |z|) + ξ ^ (-nonlinearBeta μ p) * |w (ξ, |z|)| ^ p)
            (𝓝[({(0 : ℝ)}ᶜ)] 0)
            (𝓝 (c₁ / ξ ^ 2 * w (ξ, 0) + ξ ^ (-nonlinearBeta μ p) * |w (ξ, 0)| ^ p)) :=
          ((tendsto_const_nhds (x := c₁ / ξ ^ 2)).mul hw_c).add
            ((tendsto_const_nhds (x := ξ ^ (-nonlinearBeta μ p))).mul
              (hw_c.abs.rpow_const (Or.inr (by linarith : 0 ≤ p))))
        have hval : c₁ / ξ ^ 2 * w (ξ, 0) + ξ ^ (-nonlinearBeta μ p) * |w (ξ, 0)| ^ p =
            S_ρ (ξ, 0) := by
          dsimp only [S_ρ, P_r]
          rw [hPr0_eq_w0 ξ hξ1 hξT, sub_self, mul_zero, add_zero]
        exact hval ▸ hlim0
      exact hlim_rhs.congr' hsl.symm
    · rw [abs_of_pos hy_pos]
      exact hpos y hy_pos (by rwa [abs_of_pos hy_pos] at hy2)
  exact ⟨hSρ_cont, hS_deriv_ρ⟩

private lemma liouvilleW_differentiableWithinAt_origin
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) :
    DifferentiableWithinAt ℝ (fun t ↦ liouvilleW μ u (t, 0)) (Set.Ici 1) 1 := by
  obtain ⟨_, hψ_cd, hψ_eq, _, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp
      (liouville_forward_psi hu)
  obtain ⟨_, _, _, _, hDm_U, _, _, _, _, _, _⟩ := forwardDm_Dp_properties hu₀ hu
  obtain ⟨_, _, hw0_eq_H⟩ := forwardH_properties hp hu₀ hu
  obtain ⟨hSρ_cont, hS_deriv_ρ⟩ := forwardS_hasDerivAt_snd hp hu₀ hu₁ hu
  have hS_cont := forwardS_continuousOn hp hu
  let U : Set (ℝ × ℝ) := Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hU_open : IsOpen U := isOpen_Ioi.prod isOpen_Ioi
  have hψ_U : ContDiffOn ℝ 2 (liouvillePsi μ u) U :=
    hψ_cd.mono fun ⟨_, _⟩ ⟨hs, hρ⟩ ↦ ⟨hs.le, ne_of_gt hρ⟩
  have hsplit : ∀ t ∈ Set.Icc (1 : ℝ) (17 / 16), liouvilleW μ u (t, 0) =
      (-forwardDm (liouvillePsi μ u) (5 / 4, 5 / 4 - t) +
        ∫ ξ in t..(9 / 8), forwardS μ p u (ξ, ξ - t)) +
        ∫ ξ in (9 / 8 : ℝ)..(5 / 4), forwardS μ p u (ξ, ξ - t) := fun t ht ↦ by
    rw [hw0_eq_H t ht.1 ht.2]
    dsimp only [forwardH]
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun ξ ↦ forwardS μ p u (ξ, ξ - t)) (a := (0 : ℝ)) (b := 5 / 4 - t) t
    simp only [add_zero, add_sub_cancel] at hcomp
    have hcomp' : ∫ σ in (0 : ℝ)..(5 / 4 - t), forwardS μ p u (t + σ, 0 + σ) =
        ∫ ξ in t..(5 / 4), forwardS μ p u (ξ, ξ - t) := by
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [zero_add, add_sub_cancel_left]
    have hc1 : ContinuousOn (fun ξ ↦ forwardS μ p u (ξ, ξ - t)) (Set.uIcc t (9 / 8)) := by
      rw [Set.uIcc_of_le (by linarith [ht.2])]
      refine hS_cont.comp (continuous_id.prodMk (continuous_id.sub continuous_const)).continuousOn
        fun ξ hξ ↦ ?_
      change 1 ≤ ξ ∧ (-1 ≤ ξ - t ∧ ξ - t ≤ 1)
      exact ⟨by linarith [hξ.1, ht.1], ⟨by linarith [hξ.1, ht.2], by linarith [hξ.2, ht.1]⟩⟩
    have hc2 : ContinuousOn (fun ξ ↦ forwardS μ p u (ξ, ξ - t)) (Set.uIcc (9 / 8) (5 / 4)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      refine hS_cont.comp (continuous_id.prodMk (continuous_id.sub continuous_const)).continuousOn
        fun ξ hξ ↦ ?_
      change 1 ≤ ξ ∧ (-1 ≤ ξ - t ∧ ξ - t ≤ 1)
      exact ⟨by linarith [hξ.1], ⟨by linarith [hξ.1, ht.2], by linarith [hξ.2, ht.1]⟩⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      hc1.intervalIntegrable hc2.intervalIntegrable
    rw [zero_add, hcomp', ← hadj]
    ring
  have hd_dm :
      DifferentiableWithinAt ℝ (fun t ↦ -forwardDm (liouvillePsi μ u) (5 / 4, 5 / 4 - t))
        (Set.Icc 1 (17 / 16)) 1 := by
    have hmem : ((5 / 4 : ℝ), (5 / 4 : ℝ) - 1) ∈ U := by
      change 1 < (5 / 4 : ℝ) ∧ 0 < 5 / 4 - 1; norm_num
    have hdf :=
      ((hDm_U.contDiffAt (hU_open.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
    have hmap := (hasDerivAt_const (1 : ℝ) (5 / 4 : ℝ)).hasFDerivAt.prodMk
      ((hasDerivAt_id' (1 : ℝ)).const_sub (5 / 4 : ℝ)).hasFDerivAt
    exact (hdf.comp 1 hmap).hasDerivAt.neg.differentiableAt.differentiableWithinAt
  have hd_I1 :
      DifferentiableWithinAt ℝ (fun t ↦ ∫ ξ in t..(9 / 8), forwardS μ p u (ξ, ξ - t))
        (Set.Icc 1 (17 / 16)) 1 := by
    have hF : ContinuousOn (Function.uncurry fun ξ t : ℝ ↦ forwardS μ p u (ξ, ξ - t))
        (Set.Icc 1 (9 / 8) ×ˢ Set.Icc 1 (17 / 16)) := by
      refine hS_cont.comp
        (continuous_fst.prodMk (continuous_fst.sub continuous_snd)).continuousOn ?_
      rintro ⟨ξ, t⟩ ⟨hξ, ht⟩
      change 1 ≤ ξ ∧ (-1 ≤ ξ - t ∧ ξ - t ≤ 1)
      exact ⟨hξ.1, ⟨by linarith [hξ.1, ht.2], by linarith [hξ.2, ht.1]⟩⟩
    have hFt : ContinuousOn (Function.uncurry fun ξ t : ℝ ↦
        -(liouvilleLambda μ * (liouvilleLambda μ + 1) / ξ ^ 2 *
          forwardPr u₀ u₁ μ p ε u (ξ, |ξ - t|) +
          ξ ^ (-nonlinearBeta μ p) *
            (|liouvilleW μ u (ξ, |ξ - t|)| ^ p +
              deriv (fun x : ℝ ↦ |x| ^ p) (liouvilleW μ u (ξ, |ξ - t|)) *
                (forwardPr u₀ u₁ μ p ε u (ξ, |ξ - t|) - liouvilleW μ u (ξ, |ξ - t|)))))
        (Set.Icc 1 (9 / 8) ×ˢ Set.Icc 1 (17 / 16)) := by
      refine (hSρ_cont.comp (continuous_fst.prodMk
        (continuous_abs.comp (continuous_fst.sub continuous_snd))).continuousOn ?_).neg
      rintro ⟨ξ, t⟩ ⟨hξ, ht⟩
      change (1 ≤ ξ ∧ ξ ≤ 9 / 8) ∧ (0 ≤ |ξ - t| ∧ |ξ - t| ≤ 1 / 4)
      exact ⟨hξ, ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hξ.1, ht.2], by linarith [hξ.2, ht.1]⟩⟩⟩
    have hder : ∀ ξ ∈ Set.Icc (1 : ℝ) (9 / 8), ∀ t ∈ Set.Icc (1 : ℝ) (17 / 16),
        HasDerivWithinAt (fun τ ↦ forwardS μ p u (ξ, ξ - τ))
          (-(liouvilleLambda μ * (liouvilleLambda μ + 1) / ξ ^ 2 *
            forwardPr u₀ u₁ μ p ε u (ξ, |ξ - t|) +
            ξ ^ (-nonlinearBeta μ p) *
              (|liouvilleW μ u (ξ, |ξ - t|)| ^ p +
                deriv (fun x : ℝ ↦ |x| ^ p) (liouvilleW μ u (ξ, |ξ - t|)) *
                  (forwardPr u₀ u₁ μ p ε u (ξ, |ξ - t|) - liouvilleW μ u (ξ, |ξ - t|)))))
          (Set.Icc 1 (17 / 16)) t := fun ξ hξ t ht ↦ by
      have hsd := hS_deriv_ρ ξ (ξ - t) hξ.1 hξ.2
        (abs_le.mpr ⟨by linarith [hξ.1, ht.2], by linarith [hξ.2, ht.1]⟩)
      exact ((hsd.comp t ((hasDerivAt_id' t).const_sub ξ)).congr_deriv (by ring)).hasDerivWithinAt
    have hr_mem : ∀ᶠ t in 𝓝[Set.Icc (1 : ℝ) (17 / 16)] 1, t ∈ Set.Icc (1 : ℝ) (9 / 8) := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact ⟨ht.1, ht.2.trans (by norm_num)⟩
    exact (intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn hF hFt hder
      (by constructor <;> norm_num) (by constructor <;> norm_num) hr_mem
      (hasDerivWithinAt_id (1 : ℝ) (Set.Icc 1 (17 / 16)))).differentiableWithinAt
  have hd_I2 :
      DifferentiableWithinAt ℝ (fun t ↦ ∫ ξ in (9 / 8 : ℝ)..(5 / 4), forwardS μ p u (ξ, ξ - t))
        (Set.Icc 1 (17 / 16)) 1 := by
    let c₁ := liouvilleLambda μ * (liouvilleLambda μ + 1)
    let S_y : ℝ × ℝ → ℝ := partialSnd (forwardS μ p u)
    have hS_U : ContDiffOn ℝ 1 (forwardS μ p u) U := by
      have hψ_loc : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ c₁ / q.1 ^ 2 * liouvillePsi μ u q) U :=
        ((contDiffOn_const.div (contDiffOn_fst.pow 2) fun q hq ↦
          pow_ne_zero 2 (by linarith [Set.mem_Ioi.mp hq.1])).mul
          (hψ_U.of_le (by norm_num)))
      have hw_loc : ContDiffOn ℝ 1 (liouvilleW μ u) U := by
        have heq : EqOn (fun q : ℝ × ℝ ↦ liouvillePsi μ u q / q.2) (liouvilleW μ u) U :=
          fun q hq ↦ by
            have hq2 : q.2 ≠ 0 := (Set.mem_Ioi.mp hq.2).ne'
            have hq1 : 1 ≤ q.1 := (Set.mem_Ioi.mp hq.1).le
            dsimp only
            rw [show liouvillePsi μ u q = liouvillePsi μ u (q.1, q.2) from rfl,
              hψ_eq q.1 q.2 hq1]
            field_simp [hq2]
        exact ((hψ_U.of_le (by norm_num)).div contDiffOn_snd
          fun q hq ↦ (Set.mem_Ioi.mp hq.2).ne').congr heq.symm
      have hpow_loc : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
          q.2 * q.1 ^ (-nonlinearBeta μ p) * |liouvilleW μ u q| ^ p) U := by
        have hp1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.1 ^ (-nonlinearBeta μ p)) U :=
          contDiffOn_fst.rpow_const_of_ne
            fun q hq ↦ (by linarith [Set.mem_Ioi.mp hq.1] : q.1 ≠ 0)
        have hp2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ |liouvilleW μ u q| ^ p) U :=
          ((contDiff_norm_rpow (E := ℝ) hp).contDiffOn).comp hw_loc (fun _ _ ↦ Set.mem_univ _)
        exact (contDiffOn_snd.mul hp1).mul hp2
      refine (hψ_loc.add hpow_loc).congr fun q hq ↦ ?_
      dsimp only [forwardS, c₁]
      rw [nonlinearSource_def, abs_of_pos (Set.mem_Ioi.mp hq.2)]
    have hSy_cont : ContinuousOn S_y U :=
      (hS_U.partialSnd (n := (0 : WithTop ℕ∞)) hU_open).continuousOn
    have hF : ContinuousOn (Function.uncurry fun ξ t : ℝ ↦ forwardS μ p u (ξ, ξ - t))
        (Set.Icc (9 / 8) (5 / 4) ×ˢ Set.Icc 1 (17 / 16)) := by
      refine hS_cont.comp
        (continuous_fst.prodMk (continuous_fst.sub continuous_snd)).continuousOn ?_
      rintro ⟨ξ, t⟩ ⟨hξ, ht⟩
      change 1 ≤ ξ ∧ (-1 ≤ ξ - t ∧ ξ - t ≤ 1)
      exact ⟨by linarith [hξ.1], ⟨by linarith [hξ.1, ht.2], by linarith [hξ.2, ht.1]⟩⟩
    have hFt : ContinuousOn (Function.uncurry fun ξ t : ℝ ↦ -S_y (ξ, ξ - t))
        (Set.Icc (9 / 8) (5 / 4) ×ˢ Set.Icc 1 (17 / 16)) := by
      refine (hSy_cont.comp (continuous_fst.prodMk
        (continuous_fst.sub continuous_snd)).continuousOn ?_).neg
      rintro ⟨ξ, t⟩ ⟨hξ, ht⟩
      change 1 < ξ ∧ 0 < ξ - t
      exact ⟨by linarith [hξ.1], by linarith [hξ.1, ht.2]⟩
    have hder : ∀ ξ ∈ Set.Icc (9 / 8 : ℝ) (5 / 4), ∀ t ∈ Set.Icc (1 : ℝ) (17 / 16),
        HasDerivWithinAt (fun τ ↦ forwardS μ p u (ξ, ξ - τ)) (-S_y (ξ, ξ - t))
          (Set.Icc 1 (17 / 16)) t := fun ξ hξ t ht ↦ by
      have hmem : (ξ, ξ - t) ∈ U := by
        change 1 < ξ ∧ 0 < ξ - t; exact ⟨by linarith [hξ.1], by linarith [hξ.1, ht.2]⟩
      have hds := (hS_U.differentiableAt_snd hU_open le_rfl hmem).hasDerivAt
      have hd_comp := hds.comp t ((hasDerivAt_id' t).const_sub ξ)
      refine (hd_comp.congr_deriv ?_).hasDerivWithinAt
      dsimp only [S_y]; rw [partialSnd_def]; ring
    exact (intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn hF hFt hder
      (by constructor <;> norm_num) (by constructor <;> norm_num)
      (Eventually.of_forall fun _ ↦ (by constructor <;> norm_num))
      (hasDerivWithinAt_const (1 : ℝ) (Set.Icc 1 (17 / 16)) (9 / 8))).differentiableWithinAt
  have hDiff_Icc : DifferentiableWithinAt ℝ (fun t ↦ liouvilleW μ u (t, 0))
      (Set.Icc 1 (17 / 16)) 1 :=
    ((hd_dm.add hd_I1).add hd_I2).congr hsplit (hsplit 1 (by constructor <;> norm_num))
  have hIcc_mem : Set.Icc (1 : ℝ) (17 / 16) ∈ 𝓝[Set.Ici 1] 1 := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio (17 / 16), Iio_mem_nhds (by norm_num), fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
  exact hDiff_Icc.mono_of_mem_nhdsWithin hIcc_mem

/-- Forward Liouville reduction from `IsEPDSol` to the rescaled radial formulation
`IsLiouvilleWSol` (matching `\eqref{eq:w-equation}` including at `r = 0`) under `p > 1`,
`u₀ ∈ C¹(ℝ³)`, and `u₁ ∈ C(ℝ³)`. -/
theorem liouville_forward_w {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) :
    IsLiouvilleWSol u₀ u₁ μ p ε (liouvilleW μ u) := by
  obtain ⟨hw_cont, hw_cd, hw_even, hw_pde, hw_ic0, hw_ic1_ne, _⟩ := liouville_forward_core hu
  obtain ⟨_, _, _, _, hu_ic0, hu_ic1⟩ := (isEPDSol_def u₀ u₁ μ p ε u).mp hu
  refine (isLiouvilleWSol_def u₀ u₁ μ p ε (liouvilleW μ u)).mpr
    ⟨hw_cont, hw_cd, hw_even, hw_pde, hw_ic0, fun r ↦ ?_⟩
  by_cases hr : r = 0
  · subst hr
    have hw_diff : DifferentiableWithinAt ℝ (fun s ↦ liouvilleW μ u (s, 0)) (Set.Ici 1) 1 :=
      liouvilleW_differentiableWithinAt_origin hp hu₀ hu₁ hu
    have hpow_diff : DifferentiableWithinAt ℝ (fun s : ℝ ↦ s ^ (-μ / 2)) (Set.Ici 1) 1 :=
      ((hasDerivAt_id' (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
        (p := -μ / 2)).differentiableAt.differentiableWithinAt
    have hu_eq : ∀ s ∈ Set.Ici (1 : ℝ), u (s, 0) = s ^ (-μ / 2) * liouvilleW μ u (s, 0) :=
      fun s (hs : 1 ≤ s) ↦ by
        have hs0 : 0 < s := by linarith
        rw [liouvilleW_def μ u (s, 0), radialSlice_def, single_zero_zero_equiv, ← mul_assoc,
          ← Real.rpow_add hs0, show -μ / 2 + μ / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have hu_diff : DifferentiableWithinAt ℝ (fun s ↦ u (s, 0)) (Set.Ici 1) 1 :=
      (hpow_diff.mul hw_diff).congr hu_eq (hu_eq 1 le_rfl)
    have hu_hd : HasDerivWithinAt (fun s ↦ u (s, 0)) (ε * u₁ 0) (Set.Ici 1) 1 := by
      rw [← hu_ic1 0]; exact hu_diff.hasDerivWithinAt
    have hpow_hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ (μ / 2)) (μ / 2) (Set.Ici 1) 1 := by
      have hd := ((hasDerivAt_id' (1 : ℝ)).rpow_const (Or.inl one_ne_zero) (p := μ / 2))
      simpa using hd.hasDerivWithinAt
    have hw_eq_u : ∀ s ∈ Set.Ici (1 : ℝ), liouvilleW μ u (s, 0) = s ^ (μ / 2) * u (s, 0) :=
      fun s _ ↦ by rw [liouvilleW_def, radialSlice_def, single_zero_zero_equiv]
    have hprod := (hpow_hd.mul hu_hd).congr hw_eq_u (hw_eq_u 1 le_rfl)
    rw [hprod.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl), Real.one_rpow, one_mul, hu_ic0 0,
      liouvilleA_def, radialSlice_def, radialSlice_def, single_zero_zero_equiv]
    ring
  · exact hw_ic1_ne r hr

end ForwardW

end Papers.arxiv_2608_29258

end
