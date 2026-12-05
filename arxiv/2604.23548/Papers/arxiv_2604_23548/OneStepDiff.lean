module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiebao Zhang, Haoyu Yan, Zhichao Sheng,
   Hongwen Yu, Shuang Ye, Haoyu Wang, Ye Shi, "Unsupervised Learning for AC Optimal Power Flow
   with Fast Physics-Aware Layer", arXiv:2604.23548 (v2), https://arxiv.org/abs/2604.23548v2, DOI:
   https://doi.org/10.1145/3744255.3811718. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Ring.Units
public import Papers.arxiv_2604_23548.Defs

/-!
# Contraction, Implicit Differentiation, Chain Rules, and Lemma 4.2 (`arXiv:2604.23548v2`)

This module formalizes the fixed-point contraction, implicit differentiation, chain rule,
one-step Jacobian error, and composite-operator results of Sections 4.3, 4.4.2, and 5.3 of
Zhang et al., *Unsupervised Learning for AC Optimal Power Flow with Fast Physics-Aware Layer*
(`arXiv:2604.23548v2`, `eenergy26-28-arxiv.tex`), under standard Lean axioms:

1. Local contraction and linear convergence consequences of Lemma 4.1 (`lemma:fdpf_contraction`,
   lines 588--597).
2. Neumann series bounds for `(I - J_z T)⁻¹`, uniqueness of the implicit sensitivity Jacobian,
   and full existence via the Implicit Function Theorem (`eq:ift_fixed_point`, lines 604--614).
3. Chain rules for the exact and one-step parameter loss gradients (`eq:loss_grad_for_phi`,
   lines 566--576; `eq:grad_for_phi_by_os`, lines 641--655).
4. Lemma 4.2 (`lemma:os_id_error`, lines 629--636): operator-norm error bound for the one-step
   Jacobian approximation.
5. Contraction, sensitivity derivative, Lipschitz constants (`L_{T,K}`, `L_{J,K}`), implicit
   Jacobian invariance, and asymptotic error decay for the `K`-fold composite fixed-point
   operator `T^[K]` (Section 4.3 line 777, Section 4.4.2 line 789, Section 5.3 line 1129 &
   Table 7).
-/

namespace Papers.arxiv_2604_23548

public section

noncomputable section

open Filter Topology

/-! ## Section 1: Lemma 4.1 Contraction and Convergence Consequences -/

section Contraction

variable {Ez Ex : Type*}
  [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
  [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  {T : Ez → Ex → Ez} {x : Ex}

/-- Every fixed-point iterate starting in the invariant neighborhood `Z` remains in `Z`
(Lemma 4.1, invariance property). -/
theorem fpIterate_mem (hc : LocalContractionData T x) {z0 : Ez} (hz0 : z0 ∈ hc.Z) (k : ℕ) :
    fpIterate T x z0 k ∈ hc.Z := by
  induction k with
  | zero =>
    rw [fpIterate_zero]
    exact hz0
  | succ k ih =>
    rw [fpIterate_succ]
    exact hc.hMapsTo _ ih

/-- The fixed-point operator `T(·, x)` is `ρ`-Lipschitz on the convex neighborhood `Z`
(mean value theorem consequence of Lemma 4.1). -/
theorem norm_T_sub_le (hc : LocalContractionData T x)
    {z₁ z₂ : Ez} (hz₁ : z₁ ∈ hc.Z) (hz₂ : z₂ ∈ hc.Z) :
    ‖T z₁ x - T z₂ x‖ ≤ hc.ρ * ‖z₁ - z₂‖ :=
  hc.hZ_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hc.hHasFDeriv z hz).hasFDerivWithinAt) hc.hOpNorm hz₂ hz₁

/-- Linear convergence bound `‖z^k - z⋆‖ ≤ ρ^k d_0` for iterates in `Z` (Lemma 4.1). -/
theorem norm_fpIterate_sub_zStar_le (hc : LocalContractionData T x)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) (k : ℕ) :
    ‖fpIterate T x z0 k - hc.zStar‖ ≤ hc.ρ ^ k * initialDist z0 hc.zStar := by
  induction k with
  | zero =>
    rw [fpIterate_zero, pow_zero, one_mul, initialDist_def]
  | succ k ih =>
    rw [fpIterate_succ]
    calc
      ‖T (fpIterate T x z0 k) x - hc.zStar‖
          = ‖T (fpIterate T x z0 k) x - T hc.zStar x‖ := by rw [hc.hFixed]
      _ ≤ hc.ρ * ‖fpIterate T x z0 k - hc.zStar‖ :=
        norm_T_sub_le hc (fpIterate_mem hc hz0 k) hc.hzStar_mem
      _ ≤ hc.ρ * (hc.ρ ^ k * initialDist z0 hc.zStar) :=
        mul_le_mul_of_nonneg_left ih hc.hρ_nonneg
      _ = hc.ρ ^ (k + 1) * initialDist z0 hc.zStar := by
        rw [pow_succ', mul_assoc]

/-- The fixed-point iterates converge to `z⋆` for any initial point `z0 ∈ Z` (Lemma 4.1). -/
theorem tendsto_fpIterate (hc : LocalContractionData T x) {z0 : Ez} (hz0 : z0 ∈ hc.Z) :
    Tendsto (fpIterate T x z0) atTop (𝓝 hc.zStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (norm_fpIterate_sub_zStar_le hc hz0) ?_
  have hpow : Tendsto (fun k : ℕ => hc.ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc.hρ_nonneg hc.hρ_lt_one
  simpa [zero_mul] using hpow.mul_const (initialDist z0 hc.zStar)

/-- Uniqueness of the fixed point `z⋆` inside the contracting neighborhood `Z` (Lemma 4.1). -/
theorem fixedPoint_unique_in_Z (hc : LocalContractionData T x)
    {z : Ez} (hz : z ∈ hc.Z) (hfix : T z x = z) : z = hc.zStar := by
  have hle : ‖z - hc.zStar‖ ≤ hc.ρ * ‖z - hc.zStar‖ := by
    calc
      ‖z - hc.zStar‖ = ‖T z x - T hc.zStar x‖ := by rw [hfix, hc.hFixed]
      _ ≤ hc.ρ * ‖z - hc.zStar‖ := norm_T_sub_le hc hz hc.hzStar_mem
  have hpos : 0 < 1 - hc.ρ := sub_pos.mpr hc.hρ_lt_one
  have hzero : ‖z - hc.zStar‖ = 0 := by nlinarith [norm_nonneg (z - hc.zStar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end Contraction

/-! ## Section 2: Neumann Series Bounds and Implicit Function Theorem -/

section ImplicitDiff

variable {Ez Ex : Type*}
  [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
  [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]

/-- Algebraic identity `(I - A)⁻¹ - I = A ∘ (I - A)⁻¹` for `‖A‖ < 1`. -/
theorem oneSub_inv_sub_one_eq {A : Ez →L[ℝ] Ez} (hA : ‖A‖ < 1) :
    ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val - 1 =
      A.comp ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val := by
  have hmul : (1 - A) * ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val = 1 := by
    simpa [Units.oneSub] using (Units.oneSub A hA).mul_inv
  have hsub :
      ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val -
        A * ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val = 1 := by
    simpa [sub_mul, one_mul] using hmul
  exact sub_eq_iff_eq_add.mpr (eq_add_of_sub_eq' hsub)

/-- Algebraic identity `(I - A)⁻¹ - I = (I - A)⁻¹ ∘ A` for `‖A‖ < 1`. -/
theorem oneSub_inv_sub_one_eq_right {A : Ez →L[ℝ] Ez} (hA : ‖A‖ < 1) :
    ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val - 1 =
      (((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val).comp A := by
  have hmul : ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val * (1 - A) = 1 := by
    simpa [Units.oneSub] using (Units.oneSub A hA).inv_mul
  have hsub :
      ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val -
        ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val * A = 1 := by
    simpa [mul_sub, mul_one] using hmul
  exact sub_eq_iff_eq_add.mpr (eq_add_of_sub_eq' hsub)

/-- Neumann series operator-norm bound `‖(I - A)⁻¹‖ ≤ (1 - ρ)⁻¹` for `‖A‖ ≤ ρ < 1`. -/
theorem norm_oneSub_inv_le {A : Ez →L[ℝ] Ez} {ρ : ℝ}
    (hAρ : ‖A‖ ≤ ρ) (hρ : ρ < 1) :
    ‖((Units.oneSub A (lt_of_le_of_lt hAρ hρ))⁻¹ : (Ez →L[ℝ] Ez)ˣ).val‖ ≤ (1 - ρ)⁻¹ := by
  have hA : ‖A‖ < 1 := lt_of_le_of_lt hAρ hρ
  have hval : ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val = ∑' n : ℕ, A ^ n := by
    rw [← NormedRing.inverse_one_sub A hA, ← geom_series_eq_inverse A hA]
  rw [hval]
  have hgeom := tsum_geometric_le_of_norm_lt_one A hA
  have hone : ‖(1 : Ez →L[ℝ] Ez)‖ ≤ 1 := by
    change ‖ContinuousLinearMap.id ℝ Ez‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ
  have hinv : (1 - ‖A‖)⁻¹ ≤ (1 - ρ)⁻¹ :=
    inv_anti₀ hpos (sub_le_sub_left hAρ 1)
  linarith

/-- Operator-norm bound `‖(I - A)⁻¹ - I‖ ≤ ρ / (1 - ρ)` for `‖A‖ ≤ ρ < 1`. -/
theorem norm_oneSub_inv_sub_one_le {A : Ez →L[ℝ] Ez} {ρ : ℝ}
    (hAρ : ‖A‖ ≤ ρ) (hρ : ρ < 1) :
    ‖((Units.oneSub A (lt_of_le_of_lt hAρ hρ))⁻¹ : (Ez →L[ℝ] Ez)ˣ).val - 1‖ ≤ ρ / (1 - ρ) := by
  have hA : ‖A‖ < 1 := lt_of_le_of_lt hAρ hρ
  rw [oneSub_inv_sub_one_eq hA, div_eq_mul_inv]
  calc
    ‖A.comp ((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val‖
        ≤ ‖A‖ * ‖((Units.oneSub A hA)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ρ * (1 - ρ)⁻¹ :=
      mul_le_mul hAρ (norm_oneSub_inv_le hAρ hρ) (norm_nonneg _)
        (le_trans (norm_nonneg A) hAρ)

/-- Implicit sensitivity derivative identity (`eq:ift_fixed_point`, lines 604--614): any
differentiable local fixed-point map `zStarFn` has Fréchet derivative equal to
`exactImplicitJacobian hc ho`. -/
theorem hasFDerivAt_fixedPoint_eq_exactImplicitJacobian
    {T : Ez → Ex → Ez} {x : Ex} (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc)
    {zStarFn : Ex → Ez} {Dz : Ex →L[ℝ] Ez} {DT : Ez × Ex →L[ℝ] Ez}
    (hzStarFn_x : zStarFn x = hc.zStar)
    (hFixedEv : ∀ᶠ x' in 𝓝 x, T (zStarFn x') x' = zStarFn x')
    (hDz : HasFDerivAt zStarFn Dz x)
    (hDT : HasFDerivAt (Function.uncurry T) DT (hc.zStar, x))
    (hDTz : DT.comp (ContinuousLinearMap.inl ℝ Ez Ex) = hc.JzT hc.zStar)
    (hDTx : DT.comp (ContinuousLinearMap.inr ℝ Ez Ex) = ho.JxT hc.zStar) :
    Dz = exactImplicitJacobian hc ho := by
  have hComp :
      HasFDerivAt (fun x' => T (zStarFn x') x')
        (DT.comp (Dz.prod (ContinuousLinearMap.id ℝ Ex))) x := by
    have hpair : HasFDerivAt (fun x' => (zStarFn x', x'))
        (Dz.prod (ContinuousLinearMap.id ℝ Ex)) x :=
      hDz.prodMk (hasFDerivAt_id x)
    have hDT' : HasFDerivAt (Function.uncurry T) DT (zStarFn x, x) := by
      simpa [hzStarFn_x] using hDT
    exact HasFDerivAt.comp (g := Function.uncurry T) (f := fun x' => (zStarFn x', x'))
      x hDT' hpair
  have hEqFDeriv : HasFDerivAt (fun x' => T (zStarFn x') x') Dz x :=
    hDz.congr_of_eventuallyEq hFixedEv
  have hDzEq : Dz = DT.comp (Dz.prod (ContinuousLinearMap.id ℝ Ex)) :=
    hEqFDeriv.unique hComp
  have hExpand :
      DT.comp (Dz.prod (ContinuousLinearMap.id ℝ Ex)) =
        (hc.JzT hc.zStar).comp Dz + ho.JxT hc.zStar := by
    ext v
    have hv : (Dz v, v) = (ContinuousLinearMap.inl ℝ Ez Ex) (Dz v) +
        (ContinuousLinearMap.inr ℝ Ez Ex) v := by
      simp
    calc
      (DT.comp (Dz.prod (ContinuousLinearMap.id ℝ Ex))) v = DT (Dz v, v) := rfl
      _ = DT ((ContinuousLinearMap.inl ℝ Ez Ex) (Dz v) +
            (ContinuousLinearMap.inr ℝ Ez Ex) v) := by rw [hv]
      _ = (DT.comp (ContinuousLinearMap.inl ℝ Ez Ex)) (Dz v) +
            (DT.comp (ContinuousLinearMap.inr ℝ Ez Ex)) v := by
        rw [map_add]; rfl
      _ = ((hc.JzT hc.zStar).comp Dz + ho.JxT hc.zStar) v := by
        rw [hDTz, hDTx]; rfl
  have hLin : ((1 : Ez →L[ℝ] Ez) - hc.JzT hc.zStar).comp Dz = ho.JxT hc.zStar := by
    ext v
    have h1 := congrArg (fun f : Ex →L[ℝ] Ez => f v) (hDzEq.trans hExpand)
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub,
      Pi.sub_apply, FunLike.coe_add, Pi.add_apply] at h1 ⊢
    change Dz v - hc.JzT hc.zStar (Dz v) = ho.JxT hc.zStar v
    exact sub_eq_of_eq_add' h1
  have hNormLt : ‖hc.JzT hc.zStar‖ < 1 :=
    lt_of_le_of_lt (hc.hOpNorm hc.zStar hc.hzStar_mem) hc.hρ_lt_one
  let u : (Ez →L[ℝ] Ez)ˣ := Units.oneSub (hc.JzT hc.zStar) hNormLt
  have huVal : u.val = 1 - hc.JzT hc.zStar := rfl
  have hInvMul : u⁻¹.val.comp (1 - hc.JzT hc.zStar) = 1 := by
    rw [← huVal]
    exact u.inv_mul
  rw [exactImplicitJacobian_def]
  calc
    Dz = (1 : Ez →L[ℝ] Ez).comp Dz := by ext v; rfl
    _ = (u⁻¹.val.comp (1 - hc.JzT hc.zStar)).comp Dz := by rw [hInvMul]
    _ = u⁻¹.val.comp ((1 - hc.JzT hc.zStar).comp Dz) := by
      rw [ContinuousLinearMap.comp_assoc]
    _ = u⁻¹.val.comp (ho.JxT hc.zStar) := by rw [hLin]

/-- Full Implicit Function Theorem existence and strict differentiability of the local
fixed-point solution map `zStarFn` with derivative `exactImplicitJacobian hc ho`
(`eq:ift_fixed_point`, lines 604--614). -/
theorem exists_fixedPoint_hasStrictFDerivAt_exactImplicitJacobian [CompleteSpace Ex]
    {T : Ez → Ex → Ez} {x : Ex} (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc)
    {DT : Ex × Ez →L[ℝ] Ez}
    (hDT : HasStrictFDerivAt (fun p : Ex × Ez => T p.2 p.1) DT (x, hc.zStar))
    (hDTz : DT.comp (ContinuousLinearMap.inr ℝ Ex Ez) = hc.JzT hc.zStar)
    (hDTx : DT.comp (ContinuousLinearMap.inl ℝ Ex Ez) = ho.JxT hc.zStar) :
    ∃ zStarFn : Ex → Ez,
      zStarFn x = hc.zStar ∧
      (∀ᶠ x' in 𝓝 x, T (zStarFn x') x' = zStarFn x') ∧
      HasStrictFDerivAt zStarFn (exactImplicitJacobian hc ho) x := by
  let F : Ex × Ez → Ez := fun p => p.2 - T p.2 p.1
  let DF : Ex × Ez →L[ℝ] Ez := ContinuousLinearMap.snd ℝ Ex Ez - DT
  have hF : HasStrictFDerivAt F DF (x, hc.zStar) :=
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (x, hc.zStar))).sub hDT
  have hDFz : DF.comp (ContinuousLinearMap.inr ℝ Ex Ez) = 1 - hc.JzT hc.zStar := by
    ext v
    have h1 := congrArg (fun f : Ez →L[ℝ] Ez => f v) hDTz
    simpa [DF] using congrArg (v - ·) h1
  have hDFx : DF.comp (ContinuousLinearMap.inl ℝ Ex Ez) = -ho.JxT hc.zStar := by
    ext v
    have h1 := congrArg (fun f : Ex →L[ℝ] Ez => f v) hDTx
    simpa [DF] using congrArg (- ·) h1
  have hNormLt : ‖hc.JzT hc.zStar‖ < 1 :=
    lt_of_le_of_lt (hc.hOpNorm hc.zStar hc.hzStar_mem) hc.hρ_lt_one
  let u : (Ez →L[ℝ] Ez)ˣ := Units.oneSub (hc.JzT hc.zStar) hNormLt
  have hMulR : (DF.comp (ContinuousLinearMap.inr ℝ Ex Ez)).comp u⁻¹.val =
      ContinuousLinearMap.id ℝ Ez := by
    rw [hDFz]
    exact u.mul_inv
  have hMulL : u⁻¹.val.comp (DF.comp (ContinuousLinearMap.inr ℝ Ex Ez)) =
      ContinuousLinearMap.id ℝ Ez := by
    rw [hDFz]
    exact u.inv_mul
  have hInv : (DF.comp (ContinuousLinearMap.inr ℝ Ex Ez)).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hMulR hMulL
  let zStarFn : Ex → Ez := hF.implicitFunctionOfProdDomain hInv
  refine ⟨zStarFn, ?_, ?_, ?_⟩
  · have hiff := (hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hInv).self_of_nhds
    exact hiff.mp rfl
  · have hev := hF.eventually_apply_implicitFunctionOfProdDomain hInv
    filter_upwards [hev] with x' hx'
    have hF0 : F (x, hc.zStar) = 0 := sub_eq_zero.mpr hc.hFixed.symm
    rw [hF0] at hx'
    exact (sub_eq_zero.mp hx').symm
  · have hStrict := hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hInv
    have hInvEq : (DF.comp (ContinuousLinearMap.inr ℝ Ex Ez)).inverse = u⁻¹.val :=
      ContinuousLinearMap.inverse_eq hMulR hMulL
    have hDerivEq :
        -(DF.comp (ContinuousLinearMap.inr ℝ Ex Ez)).inverse.comp
            (DF.comp (ContinuousLinearMap.inl ℝ Ex Ez)) =
          exactImplicitJacobian hc ho := by
      rw [hInvEq, hDFx, exactImplicitJacobian_def]
      ext v
      simp [u]
    simpa [hDerivEq] using hStrict

end ImplicitDiff

/-! ## Section 3: Chain Rules for Exact and One-Step Loss Gradients -/

section ChainRules

variable {Eφ Ex Ez Ezt : Type*}
  [NormedAddCommGroup Eφ] [NormedSpace ℝ Eφ]
  [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
  [NormedAddCommGroup Ezt] [NormedSpace ℝ Ezt]

/-- Exact loss gradient chain rule (`eq:loss_grad_for_phi`, lines 566--576): differentiating
`φ ↦ L (M φ, zStarFn (M φ), zTilde (M φ, zStarFn (M φ)))` yields
`(∂_x L + ∂_{zTilde} L ∘ ∂_x zTilde + (∂_z L + ∂_{zTilde} L ∘ ∂_z zTilde) ∘ ∂_x zStarFn) ∘ ∂_φ M`.
-/
theorem hasFDerivAt_exact_loss_comp
    {M : Eφ → Ex} {zStarFn : Ex → Ez} {zTilde : Ex × Ez → Ezt} {L : Ex × Ez × Ezt → ℝ}
    {φ : Eφ} {DM : Eφ →L[ℝ] Ex} {Dz : Ex →L[ℝ] Ez}
    {DzT : Ex × Ez →L[ℝ] Ezt} {DL : Ex × Ez × Ezt →L[ℝ] ℝ}
    (hM : HasFDerivAt M DM φ)
    (hz : HasFDerivAt zStarFn Dz (M φ))
    (hzT : HasFDerivAt zTilde DzT (M φ, zStarFn (M φ)))
    (hL : HasFDerivAt L DL (M φ, zStarFn (M φ), zTilde (M φ, zStarFn (M φ)))) :
    HasFDerivAt
      (fun φ' => L (M φ', zStarFn (M φ'), zTilde (M φ', zStarFn (M φ'))))
      ((DL.comp (ContinuousLinearMap.inl ℝ Ex (Ez × Ezt)) +
        (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
          (ContinuousLinearMap.inr ℝ Ez Ezt))).comp
          (DzT.comp (ContinuousLinearMap.inl ℝ Ex Ez)) +
        (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
          (ContinuousLinearMap.inl ℝ Ez Ezt)) +
          (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
            (ContinuousLinearMap.inr ℝ Ez Ezt))).comp
            (DzT.comp (ContinuousLinearMap.inr ℝ Ex Ez))).comp Dz).comp DM)
      φ := by
  have hPair : HasFDerivAt (fun x' => (x', zStarFn x'))
      ((ContinuousLinearMap.id ℝ Ex).prod Dz) (M φ) :=
    (hasFDerivAt_id (M φ)).prodMk hz
  have hPost : HasFDerivAt (fun x' => zTilde (x', zStarFn x'))
      (DzT.comp ((ContinuousLinearMap.id ℝ Ex).prod Dz)) (M φ) :=
    hzT.comp (M φ) hPair
  have hTriple : HasFDerivAt (fun x' => (x', zStarFn x', zTilde (x', zStarFn x')))
      ((ContinuousLinearMap.id ℝ Ex).prod
        (Dz.prod (DzT.comp ((ContinuousLinearMap.id ℝ Ex).prod Dz)))) (M φ) :=
    (hasFDerivAt_id (M φ)).prodMk (hz.prodMk hPost)
  have hLossX : HasFDerivAt (fun x' => L (x', zStarFn x', zTilde (x', zStarFn x')))
      (DL.comp ((ContinuousLinearMap.id ℝ Ex).prod
        (Dz.prod (DzT.comp ((ContinuousLinearMap.id ℝ Ex).prod Dz))))) (M φ) :=
    hL.comp (M φ) hTriple
  have hLossPhi :
      HasFDerivAt (fun φ' => L (M φ', zStarFn (M φ'), zTilde (M φ', zStarFn (M φ'))))
        ((DL.comp ((ContinuousLinearMap.id ℝ Ex).prod
          (Dz.prod (DzT.comp ((ContinuousLinearMap.id ℝ Ex).prod Dz))))).comp DM) φ :=
    hLossX.comp φ hM
  have hEq :
      (DL.comp ((ContinuousLinearMap.id ℝ Ex).prod
        (Dz.prod (DzT.comp ((ContinuousLinearMap.id ℝ Ex).prod Dz))))).comp DM =
      ((DL.comp (ContinuousLinearMap.inl ℝ Ex (Ez × Ezt)) +
        (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
          (ContinuousLinearMap.inr ℝ Ez Ezt))).comp
          (DzT.comp (ContinuousLinearMap.inl ℝ Ex Ez)) +
        (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
          (ContinuousLinearMap.inl ℝ Ez Ezt)) +
          (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
            (ContinuousLinearMap.inr ℝ Ez Ezt))).comp
            (DzT.comp (ContinuousLinearMap.inr ℝ Ex Ez))).comp Dz).comp DM) := by
    ext v
    set u : Ex := DM v
    have hDzT : DzT (u, Dz u) = DzT (u, 0) + DzT (0, Dz u) := by
      have hp : (u, Dz u) = (u, (0 : Ez)) + ((0 : Ex), Dz u) := by simp
      rw [hp, map_add]
    have hDL :
        DL (u, Dz u, DzT (u, Dz u)) =
          DL (u, 0, 0) + DL (0, Dz u, 0) + DL (0, 0, DzT (u, 0)) + DL (0, 0, DzT (0, Dz u)) := by
      have hp :
          (u, Dz u, DzT (u, Dz u)) =
            (u, (0 : Ez), (0 : Ezt)) + ((0 : Ex), Dz u, (0 : Ezt)) +
              ((0 : Ex), (0 : Ez), DzT (u, 0)) + ((0 : Ex), (0 : Ez), DzT (0, Dz u)) := by
        simp [hDzT]
      rw [hp, map_add, map_add, map_add]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    change DL (u, Dz u, DzT (u, Dz u)) =
      DL (u, 0, 0) + DL (0, 0, DzT (u, 0)) + (DL (0, Dz u, 0) + DL (0, 0, DzT (0, Dz u)))
    rw [hDL]
    ring
  rwa [← hEq]

/-- One-step detached surrogate loss gradient chain rule (`eq:grad_for_phi_by_os`, lines 641--655):
holding `zk` constant outside the AD graph differentiates
`φ ↦ L (M φ, T zk (M φ), zTilde (M φ, T zk (M φ)))` via `J_x T(zk, x)`. -/
theorem hasFDerivAt_oneStep_loss_comp
    {M : Eφ → Ex} {T : Ez → Ex → Ez} {zTilde : Ex × Ez → Ezt} {L : Ex × Ez × Ezt → ℝ}
    {φ : Eφ} {zk : Ez} {DM : Eφ →L[ℝ] Ex} {JxT : Ex →L[ℝ] Ez}
    {DzT : Ex × Ez →L[ℝ] Ezt} {DL : Ex × Ez × Ezt →L[ℝ] ℝ}
    (hM : HasFDerivAt M DM φ)
    (hT : HasFDerivAt (fun x' => T zk x') JxT (M φ))
    (hzT : HasFDerivAt zTilde DzT (M φ, T zk (M φ)))
    (hL : HasFDerivAt L DL (M φ, T zk (M φ), zTilde (M φ, T zk (M φ)))) :
    HasFDerivAt
      (fun φ' => L (M φ', T zk (M φ'), zTilde (M φ', T zk (M φ'))))
      ((DL.comp (ContinuousLinearMap.inl ℝ Ex (Ez × Ezt)) +
        (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
          (ContinuousLinearMap.inr ℝ Ez Ezt))).comp
          (DzT.comp (ContinuousLinearMap.inl ℝ Ex Ez)) +
        (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
          (ContinuousLinearMap.inl ℝ Ez Ezt)) +
          (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
            (ContinuousLinearMap.inr ℝ Ez Ezt))).comp
            (DzT.comp (ContinuousLinearMap.inr ℝ Ex Ez))).comp JxT).comp DM)
      φ :=
  hasFDerivAt_exact_loss_comp hM hT hzT hL

/-- Specialization of `hasFDerivAt_oneStep_loss_comp` to the `k`-th fixed-point iterate
`z^k = fpIterate T (M φ) z0 k` and `oneStepJacobian ho z0 k`
(`eq:grad_for_phi_by_os`, lines 641--655). -/
theorem hasFDerivAt_oneStep_loss_comp_iterate
    {M : Eφ → Ex} {T : Ez → Ex → Ez} {zTilde : Ex × Ez → Ezt} {L : Ex × Ez × Ezt → ℝ}
    {φ : Eφ} {hc : LocalContractionData T (M φ)}
    (ho : OneStepJacobianAssumptions T (M φ) hc)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) (k : ℕ)
    {DM : Eφ →L[ℝ] Ex} {DzT : Ex × Ez →L[ℝ] Ezt} {DL : Ex × Ez × Ezt →L[ℝ] ℝ}
    (hM : HasFDerivAt M DM φ)
    (hzT : HasFDerivAt zTilde DzT (M φ, fpIterate T (M φ) z0 (k + 1)))
    (hL : HasFDerivAt L DL
      (M φ, fpIterate T (M φ) z0 (k + 1), zTilde (M φ, fpIterate T (M φ) z0 (k + 1)))) :
    HasFDerivAt
      (fun φ' =>
        L (M φ', T (fpIterate T (M φ) z0 k) (M φ'),
          zTilde (M φ', T (fpIterate T (M φ) z0 k) (M φ'))))
      ((DL.comp (ContinuousLinearMap.inl ℝ Ex (Ez × Ezt)) +
        (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
          (ContinuousLinearMap.inr ℝ Ez Ezt))).comp
          (DzT.comp (ContinuousLinearMap.inl ℝ Ex Ez)) +
        (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
          (ContinuousLinearMap.inl ℝ Ez Ezt)) +
          (DL.comp ((ContinuousLinearMap.inr ℝ Ex (Ez × Ezt)).comp
            (ContinuousLinearMap.inr ℝ Ez Ezt))).comp
            (DzT.comp (ContinuousLinearMap.inr ℝ Ex Ez))).comp
            (oneStepJacobian ho z0 k)).comp DM)
      φ := by
  rw [oneStepJacobian_def]
  rw [fpIterate_succ] at hzT hL
  exact hasFDerivAt_oneStep_loss_comp hM (ho.hHasFDerivX _ (fpIterate_mem hc hz0 k)) hzT hL

end ChainRules

/-! ## Section 4: Lipschitz Bound on `J_x T` and Lemma 4.2 -/

section Lemma42

variable {Ez Ex : Type*}
  [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
  [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  {T : Ez → Ex → Ez} {x : Ex}

/-- Operator-norm bound `‖J_x T(z, x)‖ ≤ L_T` deduced from `L_T`-Lipschitz continuity
of `x' ↦ T(z, x')`. -/
theorem norm_JxT_le (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) {z : Ez} (hz : z ∈ hc.Z) :
    ‖ho.JxT z‖ ≤ ho.LT := by
  have h := (ho.hHasFDerivX z hz).le_of_lipschitz (ho.hLipschitzX z hz)
  simpa [Real.coe_toNNReal ho.LT ho.hLT_nonneg] using h

/-- Irreducible truncation error at the fixed point:
`‖J_x T(z⋆, x) - J^{ID}_x z⋆‖ ≤ ρ L_T / (1 - ρ)`. -/
theorem norm_JxT_zStar_sub_exactImplicitJacobian_le [CompleteSpace Ez]
    (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc) :
    ‖ho.JxT hc.zStar - exactImplicitJacobian hc ho‖ ≤ hc.ρ * ho.LT / (1 - hc.ρ) := by
  have hOp : ‖hc.JzT hc.zStar‖ ≤ hc.ρ := hc.hOpNorm hc.zStar hc.hzStar_mem
  have hNormLt : ‖hc.JzT hc.zStar‖ < 1 := lt_of_le_of_lt hOp hc.hρ_lt_one
  let uInv : Ez →L[ℝ] Ez := ((Units.oneSub (hc.JzT hc.zStar) hNormLt)⁻¹ : (Ez →L[ℝ] Ez)ˣ).val
  have hDiff :
      ho.JxT hc.zStar - exactImplicitJacobian hc ho = -((uInv - 1).comp (ho.JxT hc.zStar)) := by
    rw [exactImplicitJacobian_def]
    ext v
    simp [uInv]
  rw [hDiff, norm_neg]
  calc
    ‖(uInv - 1).comp (ho.JxT hc.zStar)‖
        ≤ ‖uInv - 1‖ * ‖ho.JxT hc.zStar‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (hc.ρ / (1 - hc.ρ)) * ho.LT :=
      mul_le_mul (norm_oneSub_inv_sub_one_le hOp hc.hρ_lt_one)
        (norm_JxT_le hc ho hc.hzStar_mem) (norm_nonneg _)
        (div_nonneg hc.hρ_nonneg (sub_nonneg.mpr hc.hρ_lt_one.le))
    _ = hc.ρ * ho.LT / (1 - hc.ρ) := by ring

/-- **Lemma 4.2** (`lemma:os_id_error`, lines 629--636): operator-norm approximation error of
the one-step Jacobian `J^{OS}_x z^{k+1}` relative to `J^{ID}_x z⋆`. -/
theorem one_step_jacobian_approx_error [CompleteSpace Ez]
    (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) (k : ℕ) :
    ‖oneStepJacobian ho z0 k - exactImplicitJacobian hc ho‖ ≤
      hc.ρ * ho.LT / (1 - hc.ρ) + ho.LJ * ‖fpIterate T x z0 k - hc.zStar‖ := by
  rw [oneStepJacobian_def]
  have hSplit :
      ho.JxT (fpIterate T x z0 k) - exactImplicitJacobian hc ho =
        (ho.JxT (fpIterate T x z0 k) - ho.JxT hc.zStar) +
          (ho.JxT hc.zStar - exactImplicitJacobian hc ho) := by
    abel
  rw [hSplit]
  have hTri := norm_add_le (ho.JxT (fpIterate T x z0 k) - ho.JxT hc.zStar)
    (ho.JxT hc.zStar - exactImplicitJacobian hc ho)
  have hLip := ho.hLipschitzJx (fpIterate T x z0 k) (fpIterate_mem hc hz0 k)
    hc.zStar hc.hzStar_mem
  have hTrunc := norm_JxT_zStar_sub_exactImplicitJacobian_le hc ho
  linarith

/-- Geometric-decay form of **Lemma 4.2** (`lemma:os_id_error`, lines 629--636) combining
`one_step_jacobian_approx_error` with Lemma 4.1 (`norm_fpIterate_sub_zStar_le`). -/
theorem one_step_jacobian_approx_error_geom [CompleteSpace Ez]
    (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) (k : ℕ) :
    ‖oneStepJacobian ho z0 k - exactImplicitJacobian hc ho‖ ≤
      hc.ρ * ho.LT / (1 - hc.ρ) + ho.LJ * hc.ρ ^ k * initialDist z0 hc.zStar := by
  have h1 := one_step_jacobian_approx_error hc ho hz0 k
  have h2 := norm_fpIterate_sub_zStar_le hc hz0 k
  have h3 : ho.LJ * ‖fpIterate T x z0 k - hc.zStar‖ ≤
      ho.LJ * (hc.ρ ^ k * initialDist z0 hc.zStar) :=
    mul_le_mul_of_nonneg_left h2 ho.hLJ_nonneg
  linarith

end Lemma42

/-! ## Section 5: Composite Operator `T^[K]` Contraction and Asymptotic Decay -/

section CompositeOp

variable {Ez Ex : Type*}
  [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
  [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  {T : Ez → Ex → Ez} {x : Ex}

/-- Recursive partial Jacobian `J_z (T^[K])(z, x)` of the `K`-fold composite operator. -/
def compositeJzT (hc : LocalContractionData T x) : ℕ → Ez → (Ez →L[ℝ] Ez)
  | 0, _ => ContinuousLinearMap.id ℝ Ez
  | K + 1, z => (hc.JzT (compositeOp T K z x)).comp (compositeJzT hc K z)

@[simp]
theorem compositeJzT_zero (hc : LocalContractionData T x) (z : Ez) :
    compositeJzT hc 0 z = ContinuousLinearMap.id ℝ Ez := by
  rfl

@[simp]
theorem compositeJzT_succ (hc : LocalContractionData T x) (K : ℕ) (z : Ez) :
    compositeJzT hc (K + 1) z = (hc.JzT (compositeOp T K z x)).comp (compositeJzT hc K z) := by
  rfl

private theorem compositeOp_fixed (hc : LocalContractionData T x) (K : ℕ) :
    compositeOp T K hc.zStar x = hc.zStar := by
  induction K with
  | zero => exact compositeOp_zero T hc.zStar x
  | succ K ih =>
    rw [compositeOp_succ, ih, hc.hFixed]

private theorem compositeOp_mem (hc : LocalContractionData T x) (K : ℕ)
    {z : Ez} (hz : z ∈ hc.Z) :
    compositeOp T K z x ∈ hc.Z := by
  induction K with
  | zero =>
    rw [compositeOp_zero]
    exact hz
  | succ K ih =>
    rw [compositeOp_succ]
    exact hc.hMapsTo _ ih

private theorem compositeOp_hasFDerivAt_z (hc : LocalContractionData T x) (K : ℕ)
    {z : Ez} (hz : z ∈ hc.Z) :
    HasFDerivAt (fun z' => compositeOp T K z' x) (compositeJzT hc K z) z := by
  induction K with
  | zero =>
    have h0 : (fun z' => compositeOp T 0 z' x) = id := funext fun z' => compositeOp_zero T z' x
    rw [h0, compositeJzT_zero]
    exact hasFDerivAt_id z
  | succ K ih =>
    have hOuter : HasFDerivAt (fun w => T w x) (hc.JzT (compositeOp T K z x))
        (compositeOp T K z x) :=
      hc.hHasFDeriv _ (compositeOp_mem hc K hz)
    have hComp : HasFDerivAt ((fun w => T w x) ∘ fun z' => compositeOp T K z' x)
        ((hc.JzT (compositeOp T K z x)).comp (compositeJzT hc K z)) z :=
      hOuter.comp z ih
    have hEqFun : (fun z' => compositeOp T (K + 1) z' x) =
        (fun w => T w x) ∘ fun z' => compositeOp T K z' x :=
      funext fun z' => compositeOp_succ T K z' x
    rw [hEqFun, compositeJzT_succ]
    exact hComp

private theorem compositeJzT_opNorm_le (hc : LocalContractionData T x) (K : ℕ)
    {z : Ez} (hz : z ∈ hc.Z) :
    ‖compositeJzT hc K z‖ ≤ hc.ρ ^ K := by
  induction K with
  | zero =>
    rw [compositeJzT_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ K ih =>
    rw [compositeJzT_succ, pow_succ']
    calc
      ‖(hc.JzT (compositeOp T K z x)).comp (compositeJzT hc K z)‖
          ≤ ‖hc.JzT (compositeOp T K z x)‖ * ‖compositeJzT hc K z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ hc.ρ * hc.ρ ^ K :=
        mul_le_mul (hc.hOpNorm _ (compositeOp_mem hc K hz)) ih (norm_nonneg _) hc.hρ_nonneg

/-- For `K ≥ 1`, the `K`-fold composite operator `T^[K]` inherits `LocalContractionData` on
the same neighborhood `Z` and fixed point `z⋆`, with strengthened contraction factor `ρ^K`
(Section 4.3 line 777, Section 4.4.2 line 789, Section 5.3 line 1129 & Table 7). -/
def compositeOp_localContractionData (hc : LocalContractionData T x) (K : ℕ) (hK : 1 ≤ K) :
    LocalContractionData (compositeOp T K) x where
  zStar := hc.zStar
  Z := hc.Z
  JzT := compositeJzT hc K
  ρ := hc.ρ ^ K
  hρ_nonneg := pow_nonneg hc.hρ_nonneg K
  hρ_lt_one := pow_lt_one₀ hc.hρ_nonneg hc.hρ_lt_one (by omega)
  hZ_convex := hc.hZ_convex
  hzStar_mem := hc.hzStar_mem
  hFixed := compositeOp_fixed hc K
  hMapsTo := fun _ hz => compositeOp_mem hc K hz
  hHasFDeriv := fun _ hz => compositeOp_hasFDerivAt_z hc K hz
  hOpNorm := fun _ hz => compositeJzT_opNorm_le hc K hz

@[simp]
theorem compositeOp_localContractionData_zStar (hc : LocalContractionData T x)
    (K : ℕ) (hK : 1 ≤ K) :
    (compositeOp_localContractionData hc K hK).zStar = hc.zStar := by
  rfl

@[simp]
theorem compositeOp_localContractionData_Z (hc : LocalContractionData T x)
    (K : ℕ) (hK : 1 ≤ K) :
    (compositeOp_localContractionData hc K hK).Z = hc.Z := by
  rfl

@[simp]
theorem compositeOp_localContractionData_ρ (hc : LocalContractionData T x)
    (K : ℕ) (hK : 1 ≤ K) :
    (compositeOp_localContractionData hc K hK).ρ = hc.ρ ^ K := by
  rfl

/-- Recursive partial Jacobian `J_x (T^[K])(z, x)` of `x' ↦ compositeOp T K z x'` at `x`. -/
def compositeJxT (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc) :
    ℕ → Ez → (Ex →L[ℝ] Ez)
  | 0, _ => 0
  | K + 1, z =>
      (hc.JzT (compositeOp T K z x)).comp (compositeJxT hc ho K z) +
        ho.JxT (compositeOp T K z x)

@[simp]
theorem compositeJxT_zero (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) (z : Ez) :
    compositeJxT hc ho 0 z = 0 := by
  rfl

@[simp]
theorem compositeJxT_succ (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) (K : ℕ) (z : Ez) :
    compositeJxT hc ho (K + 1) z =
      (hc.JzT (compositeOp T K z x)).comp (compositeJxT hc ho K z) +
        ho.JxT (compositeOp T K z x) := by
  rfl

/-- Fréchet derivative of `x' ↦ T^[K](z, x')` at `x` equals `compositeJxT hc ho K z` when
`T` is jointly Fréchet differentiable along `Z × {x}`. -/
theorem hasFDerivAt_compositeOp_x (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc)
    (hJoint : ∀ w ∈ hc.Z,
      HasFDerivAt (Function.uncurry T) ((hc.JzT w).coprod (ho.JxT w)) (w, x))
    (K : ℕ) {z : Ez} (hz : z ∈ hc.Z) :
    HasFDerivAt (fun x' => compositeOp T K z x') (compositeJxT hc ho K z) x := by
  induction K with
  | zero =>
    have h0 : (fun x' => compositeOp T 0 z x') = fun _ => z :=
      funext fun x' => compositeOp_zero T z x'
    rw [h0, compositeJxT_zero]
    exact hasFDerivAt_const z x
  | succ K ih =>
    have hPair : HasFDerivAt (fun x' => (compositeOp T K z x', x'))
        ((compositeJxT hc ho K z).prod (ContinuousLinearMap.id ℝ Ex)) x :=
      ih.prodMk (hasFDerivAt_id x)
    have hComp :
        HasFDerivAt (Function.uncurry T ∘ fun x' => (compositeOp T K z x', x'))
          (((hc.JzT (compositeOp T K z x)).coprod (ho.JxT (compositeOp T K z x))).comp
            ((compositeJxT hc ho K z).prod (ContinuousLinearMap.id ℝ Ex))) x :=
      HasFDerivAt.comp (g := Function.uncurry T)
        (f := fun x' => (compositeOp T K z x', x'))
        x (hJoint (compositeOp T K z x) (compositeOp_mem hc K hz)) hPair
    have hEqFun : (fun x' => compositeOp T (K + 1) z x') =
        Function.uncurry T ∘ fun x' => (compositeOp T K z x', x') :=
      funext fun x' => compositeOp_succ T K z x'
    have hEqDeriv :
        ((hc.JzT (compositeOp T K z x)).coprod (ho.JxT (compositeOp T K z x))).comp
          ((compositeJxT hc ho K z).prod (ContinuousLinearMap.id ℝ Ex)) =
        compositeJxT hc ho (K + 1) z := by
      ext v
      simp [compositeJxT_succ]
    rw [hEqFun, ← hEqDeriv]
    exact hComp

private theorem sum_range_pow_succ_eq (ρ : ℝ) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), ρ ^ j = ρ * (∑ j ∈ Finset.range K, ρ ^ j) + 1 := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']

private theorem sum_range_pow_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, ρ ^ j ≤ (1 - ρ)⁻¹ := by
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hgeom := geom_sum_mul ρ K
  have hEq : ∑ j ∈ Finset.range K, ρ ^ j = (1 - ρ ^ K) / (1 - ρ) := by
    have h1 : (∑ j ∈ Finset.range K, ρ ^ j) * (1 - ρ) = 1 - ρ ^ K := by linarith
    exact eq_div_of_mul_eq (ne_of_gt hpos) h1
  rw [hEq, div_eq_mul_inv]
  have hpow : 0 ≤ ρ ^ K := pow_nonneg hρ0 K
  have hle : 1 - ρ ^ K ≤ 1 := by linarith
  simpa using mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le)

/-- Operator-norm geometric-sum bound on `J_x (T^[K])(z, x)`. -/
theorem norm_compositeJxT_le_sum (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) (K : ℕ) {z : Ez} (hz : z ∈ hc.Z) :
    ‖compositeJxT hc ho K z‖ ≤ (∑ j ∈ Finset.range K, hc.ρ ^ j) * ho.LT := by
  induction K with
  | zero =>
    simp [compositeJxT_zero]
  | succ K ih =>
    rw [compositeJxT_succ]
    have hStep1 :
        ‖(hc.JzT (compositeOp T K z x)).comp (compositeJxT hc ho K z)‖ ≤
          hc.ρ * ((∑ j ∈ Finset.range K, hc.ρ ^ j) * ho.LT) :=
      calc
        ‖(hc.JzT (compositeOp T K z x)).comp (compositeJxT hc ho K z)‖
            ≤ ‖hc.JzT (compositeOp T K z x)‖ * ‖compositeJxT hc ho K z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ hc.ρ * ((∑ j ∈ Finset.range K, hc.ρ ^ j) * ho.LT) :=
          mul_le_mul (hc.hOpNorm _ (compositeOp_mem hc K hz)) ih (norm_nonneg _) hc.hρ_nonneg
    have hStep2 : ‖ho.JxT (compositeOp T K z x)‖ ≤ ho.LT :=
      norm_JxT_le hc ho (compositeOp_mem hc K hz)
    calc
      ‖(hc.JzT (compositeOp T K z x)).comp (compositeJxT hc ho K z) +
          ho.JxT (compositeOp T K z x)‖
          ≤ ‖(hc.JzT (compositeOp T K z x)).comp (compositeJxT hc ho K z)‖ +
            ‖ho.JxT (compositeOp T K z x)‖ := norm_add_le _ _
      _ ≤ hc.ρ * ((∑ j ∈ Finset.range K, hc.ρ ^ j) * ho.LT) + ho.LT := add_le_add hStep1 hStep2
      _ = (∑ j ∈ Finset.range (K + 1), hc.ρ ^ j) * ho.LT := by
        rw [sum_range_pow_succ_eq]
        ring

/-- Uniform operator-norm bound `‖J_x (T^[K])(z, x)‖ ≤ L_T / (1 - ρ)` independent of `K`
(Section 4.3 line 777, Section 5.3 line 1129 & Table 7). -/
theorem norm_compositeJxT_le (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) (K : ℕ) {z : Ez} (hz : z ∈ hc.Z) :
    ‖compositeJxT hc ho K z‖ ≤ ho.LT / (1 - hc.ρ) := by
  calc
    ‖compositeJxT hc ho K z‖
        ≤ (∑ j ∈ Finset.range K, hc.ρ ^ j) * ho.LT := norm_compositeJxT_le_sum hc ho K hz
    _ ≤ (1 - hc.ρ)⁻¹ * ho.LT :=
      mul_le_mul_of_nonneg_right (sum_range_pow_le_inv_one_sub hc.hρ_nonneg hc.hρ_lt_one K)
        ho.hLT_nonneg
    _ = ho.LT / (1 - hc.ρ) := by rw [div_eq_inv_mul]

/-- At the fixed point `z⋆`, the partial `z`-Jacobian of `T^[K]` equals `(J_z T(z⋆, x))^K`
(Section 4.3 line 777, Section 4.4.2 line 789). -/
theorem compositeJzT_zStar_eq_pow (hc : LocalContractionData T x) (K : ℕ) :
    compositeJzT hc K hc.zStar = (hc.JzT hc.zStar) ^ K := by
  induction K with
  | zero =>
    rw [compositeJzT_zero, pow_zero]
    rfl
  | succ K ih =>
    rw [compositeJzT_succ, compositeOp_fixed hc K, ih, pow_succ']
    rfl

/-- At the fixed point `z⋆`, the partial `x`-Jacobian of `T^[K]` equals the finite geometric
sum `(∑_{j < K} (J_z T(z⋆, x))^j) ∘ J_x T(z⋆, x)` (Section 4.3 line 777). -/
theorem compositeJxT_zStar_eq_geomSum (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) (K : ℕ) :
    compositeJxT hc ho K hc.zStar =
      (∑ j ∈ Finset.range K, (hc.JzT hc.zStar) ^ j).comp (ho.JxT hc.zStar) := by
  induction K with
  | zero =>
    simp [compositeJxT_zero]
  | succ K ih =>
    rw [compositeJxT_succ, compositeOp_fixed hc K, ih]
    set A : Ez →L[ℝ] Ez := hc.JzT hc.zStar
    have hSum :
        ∑ j ∈ Finset.range (K + 1), A ^ j =
          A * (∑ j ∈ Finset.range K, A ^ j) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
    rw [hSum, ContinuousLinearMap.add_comp]
    ext v
    rfl

/-- Invariance of the exact implicit sensitivity Jacobian under `K`-fold operator composition:
`J^{ID}_x z⋆(T^[K]) = J^{ID}_x z⋆(T)` for all `K ≥ 1` (`eq:ift_fixed_point` lines 604--614,
Section 4.3 line 777, Section 4.4.2 line 789). -/
theorem exactImplicitJacobian_compositeOp [CompleteSpace Ez]
    (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc)
    {K : ℕ} (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    exactImplicitJacobian (compositeOp_localContractionData hc K hK) hoK =
      exactImplicitJacobian hc ho := by
  let A : Ez →L[ℝ] Ez := hc.JzT hc.zStar
  let hcK : LocalContractionData (compositeOp T K) x :=
    compositeOp_localContractionData hc K hK
  have hA : ‖A‖ < 1 := lt_of_le_of_lt (hc.hOpNorm hc.zStar hc.hzStar_mem) hc.hρ_lt_one
  have hAK : ‖hcK.JzT hcK.zStar‖ < 1 :=
    lt_of_le_of_lt (hcK.hOpNorm hcK.zStar hcK.hzStar_mem) hcK.hρ_lt_one
  let u : (Ez →L[ℝ] Ez)ˣ := Units.oneSub A hA
  let uK : (Ez →L[ℝ] Ez)ˣ := Units.oneSub (hcK.JzT hcK.zStar) hAK
  have huKVal : uK.val = 1 - A ^ K := by
    change 1 - compositeJzT hc K hc.zStar = 1 - A ^ K
    rw [compositeJzT_zStar_eq_pow]
  have huKInvMul : uK⁻¹.val * (1 - A ^ K) = 1 := by
    rw [← huKVal]
    exact uK.inv_mul
  have huMulInv : (1 - A) * u⁻¹.val = 1 := u.mul_inv
  have hGeom : (∑ j ∈ Finset.range K, A ^ j) * (1 - A) = 1 - A ^ K := by
    have hneg := congrArg Neg.neg (geom_sum_mul A K)
    rw [← mul_neg, neg_sub, neg_sub] at hneg
    exact hneg
  have hFactor : uK⁻¹.val * (∑ j ∈ Finset.range K, A ^ j) = u⁻¹.val := by
    calc
      uK⁻¹.val * (∑ j ∈ Finset.range K, A ^ j)
          = uK⁻¹.val * (∑ j ∈ Finset.range K, A ^ j) * 1 := (mul_one _).symm
      _ = uK⁻¹.val * (∑ j ∈ Finset.range K, A ^ j) * ((1 - A) * u⁻¹.val) := by
        rw [huMulInv]
      _ = uK⁻¹.val * ((∑ j ∈ Finset.range K, A ^ j) * (1 - A)) * u⁻¹.val := by
        simp only [mul_assoc]
      _ = uK⁻¹.val * (1 - A ^ K) * u⁻¹.val := by rw [hGeom]
      _ = 1 * u⁻¹.val := by rw [huKInvMul]
      _ = u⁻¹.val := one_mul _
  rw [exactImplicitJacobian_def, exactImplicitJacobian_def]
  change uK⁻¹.val.comp (hoK.JxT hc.zStar) = u⁻¹.val.comp (ho.JxT hc.zStar)
  rw [hJxStar, compositeJxT_zStar_eq_geomSum hc ho K, ← ContinuousLinearMap.comp_assoc]
  exact congrArg (fun M : Ez →L[ℝ] Ez => M.comp (ho.JxT hc.zStar)) hFactor

/-- Contraction distance bound `‖T^[K](z₁, x) - T^[K](z₂, x)‖ ≤ ρ^K ‖z₁ - z₂‖` on `Z`
(Section 4.3 line 777, Section 4.4.2 line 789). -/
theorem compositeOp_sub_le_z (hc : LocalContractionData T x) (K : ℕ)
    {z₁ z₂ : Ez} (hz₁ : z₁ ∈ hc.Z) (hz₂ : z₂ ∈ hc.Z) :
    ‖compositeOp T K z₁ x - compositeOp T K z₂ x‖ ≤ hc.ρ ^ K * ‖z₁ - z₂‖ := by
  induction K with
  | zero =>
    rw [compositeOp_zero, compositeOp_zero, pow_zero, one_mul]
  | succ K ih =>
    rw [compositeOp_succ, compositeOp_succ, pow_succ']
    calc
      ‖T (compositeOp T K z₁ x) x - T (compositeOp T K z₂ x) x‖
          ≤ hc.ρ * ‖compositeOp T K z₁ x - compositeOp T K z₂ x‖ :=
        norm_T_sub_le hc (compositeOp_mem hc K hz₁) (compositeOp_mem hc K hz₂)
      _ ≤ hc.ρ * (hc.ρ ^ K * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left ih hc.hρ_nonneg
      _ = hc.ρ * hc.ρ ^ K * ‖z₁ - z₂‖ := (mul_assoc _ _ _).symm

/-- Constructive operator-norm Lipschitz constant `L_{J,K}` for `z ↦ J_x (T^[K])(z, x)` on `Z`
(Section 4.3 line 777, Section 5.3 line 1129 & Table 7). -/
theorem compositeJxT_lipschitz (hc : LocalContractionData T x)
    (ho : OneStepJacobianAssumptions T x hc) {Lzz : ℝ} (hLzz : 0 ≤ Lzz)
    (hLipJz : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖hc.JzT z₁ - hc.JzT z₂‖ ≤ Lzz * ‖z₁ - z₂‖)
    (K : ℕ) (hK : 1 ≤ K) {z₁ z₂ : Ez} (hz₁ : z₁ ∈ hc.Z) (hz₂ : z₂ ∈ hc.Z) :
    ‖compositeJxT hc ho K z₁ - compositeJxT hc ho K z₂‖ ≤
      ((K : ℝ) * hc.ρ ^ (K - 1) * (Lzz * (ho.LT / (1 - hc.ρ)) + ho.LJ)) * ‖z₁ - z₂‖ := by
  set M : ℝ := Lzz * (ho.LT / (1 - hc.ρ)) + ho.LJ
  have hLT' : 0 ≤ ho.LT / (1 - hc.ρ) :=
    div_nonneg ho.hLT_nonneg (sub_nonneg.mpr hc.hρ_lt_one.le)
  refine Nat.le_induction ?_ ?_ K hK
  · have h1 : ∀ z, compositeJxT hc ho 1 z = ho.JxT z := fun z => by
      simp [compositeJxT_succ, compositeJxT_zero, compositeOp_zero]
    rw [h1 z₁, h1 z₂]
    have hLip := ho.hLipschitzJx z₁ hz₁ z₂ hz₂
    have hNonneg : 0 ≤ Lzz * (ho.LT / (1 - hc.ρ)) := mul_nonneg hLzz hLT'
    have hM : ho.LJ ≤ M := by linarith
    calc
      ‖ho.JxT z₁ - ho.JxT z₂‖ ≤ ho.LJ * ‖z₁ - z₂‖ := hLip
      _ ≤ M * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
      _ = ((1 : ℕ) : ℝ) * hc.ρ ^ (1 - 1) * M * ‖z₁ - z₂‖ := by simp
  · intro m hm ih
    set w₁ : Ez := compositeOp T m z₁ x
    set w₂ : Ez := compositeOp T m z₂ x
    have hw₁ : w₁ ∈ hc.Z := compositeOp_mem hc m hz₁
    have hw₂ : w₂ ∈ hc.Z := compositeOp_mem hc m hz₂
    have hwDist : ‖w₁ - w₂‖ ≤ hc.ρ ^ m * ‖z₁ - z₂‖ := compositeOp_sub_le_z hc m hz₁ hz₂
    have hSplit :
        compositeJxT hc ho (m + 1) z₁ - compositeJxT hc ho (m + 1) z₂ =
          (hc.JzT w₁ - hc.JzT w₂).comp (compositeJxT hc ho m z₁) +
            (hc.JzT w₂).comp (compositeJxT hc ho m z₁ - compositeJxT hc ho m z₂) +
              (ho.JxT w₁ - ho.JxT w₂) := by
      rw [compositeJxT_succ, compositeJxT_succ]
      ext v
      simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.comp_apply, map_sub]
      abel
    have hTerm1 :
        ‖(hc.JzT w₁ - hc.JzT w₂).comp (compositeJxT hc ho m z₁)‖ ≤
          hc.ρ ^ m * (Lzz * (ho.LT / (1 - hc.ρ))) * ‖z₁ - z₂‖ := by
      calc
        ‖(hc.JzT w₁ - hc.JzT w₂).comp (compositeJxT hc ho m z₁)‖
            ≤ ‖hc.JzT w₁ - hc.JzT w₂‖ * ‖compositeJxT hc ho m z₁‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (Lzz * ‖w₁ - w₂‖) * (ho.LT / (1 - hc.ρ)) :=
          mul_le_mul (hLipJz w₁ hw₁ w₂ hw₂) (norm_compositeJxT_le hc ho m hz₁)
            (norm_nonneg _) (mul_nonneg hLzz (norm_nonneg _))
        _ ≤ (Lzz * (hc.ρ ^ m * ‖z₁ - z₂‖)) * (ho.LT / (1 - hc.ρ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwDist hLzz) hLT'
        _ = hc.ρ ^ m * (Lzz * (ho.LT / (1 - hc.ρ))) * ‖z₁ - z₂‖ := by ring
    have hPowM : hc.ρ * hc.ρ ^ (m - 1) = hc.ρ ^ m := by
      conv_rhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < m), pow_succ']
      rfl
    have hTerm2 :
        ‖(hc.JzT w₂).comp (compositeJxT hc ho m z₁ - compositeJxT hc ho m z₂)‖ ≤
          (m : ℝ) * hc.ρ ^ m * M * ‖z₁ - z₂‖ := by
      calc
        ‖(hc.JzT w₂).comp (compositeJxT hc ho m z₁ - compositeJxT hc ho m z₂)‖
            ≤ ‖hc.JzT w₂‖ * ‖compositeJxT hc ho m z₁ - compositeJxT hc ho m z₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ hc.ρ * (((m : ℝ) * hc.ρ ^ (m - 1) * M) * ‖z₁ - z₂‖) :=
          mul_le_mul (hc.hOpNorm w₂ hw₂) ih (norm_nonneg _) hc.hρ_nonneg
        _ = (m : ℝ) * (hc.ρ * hc.ρ ^ (m - 1)) * M * ‖z₁ - z₂‖ := by ring
        _ = (m : ℝ) * hc.ρ ^ m * M * ‖z₁ - z₂‖ := by rw [hPowM]
    have hTerm3 :
        ‖ho.JxT w₁ - ho.JxT w₂‖ ≤ hc.ρ ^ m * ho.LJ * ‖z₁ - z₂‖ := by
      calc
        ‖ho.JxT w₁ - ho.JxT w₂‖ ≤ ho.LJ * ‖w₁ - w₂‖ := ho.hLipschitzJx w₁ hw₁ w₂ hw₂
        _ ≤ ho.LJ * (hc.ρ ^ m * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left hwDist ho.hLJ_nonneg
        _ = hc.ρ ^ m * ho.LJ * ‖z₁ - z₂‖ := by ring
    rw [hSplit]
    have hTri1 := norm_add_le
      ((hc.JzT w₁ - hc.JzT w₂).comp (compositeJxT hc ho m z₁) +
        (hc.JzT w₂).comp (compositeJxT hc ho m z₁ - compositeJxT hc ho m z₂))
      (ho.JxT w₁ - ho.JxT w₂)
    have hTri2 := norm_add_le
      ((hc.JzT w₁ - hc.JzT w₂).comp (compositeJxT hc ho m z₁))
      ((hc.JzT w₂).comp (compositeJxT hc ho m z₁ - compositeJxT hc ho m z₂))
    have hSum :
        hc.ρ ^ m * (Lzz * (ho.LT / (1 - hc.ρ))) * ‖z₁ - z₂‖ +
          (m : ℝ) * hc.ρ ^ m * M * ‖z₁ - z₂‖ +
          hc.ρ ^ m * ho.LJ * ‖z₁ - z₂‖ =
        (((m + 1 : ℕ) : ℝ) * hc.ρ ^ (m + 1 - 1) * M) * ‖z₁ - z₂‖ := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      change hc.ρ ^ m * (Lzz * (ho.LT / (1 - hc.ρ))) * ‖z₁ - z₂‖ +
          (m : ℝ) * hc.ρ ^ m * (Lzz * (ho.LT / (1 - hc.ρ)) + ho.LJ) * ‖z₁ - z₂‖ +
          hc.ρ ^ m * ho.LJ * ‖z₁ - z₂‖ =
        (((m : ℝ) + 1) * hc.ρ ^ m * (Lzz * (ho.LT / (1 - hc.ρ)) + ho.LJ)) * ‖z₁ - z₂‖
      ring
    linarith

end CompositeOp

section CompositeOpLip

variable {Ez Ex : Type*}
  [NormedAddCommGroup Ez] [NormedAddCommGroup Ex]
  {T : Ez → Ex → Ez}

/-- Distance Lipschitz estimate for `x' ↦ compositeOp T K z x'` under uniform contraction
in `z` across inputs `x'` (Section 4.3 line 777, Section 5.3 line 1129 & Table 7). -/
theorem norm_compositeOp_sub_le_x {Z : Set Ez} {ρ LT : ℝ}
    (hρ0 : 0 ≤ ρ) (hLT0 : 0 ≤ LT)
    (hMaps : ∀ x', ∀ w ∈ Z, T w x' ∈ Z)
    (hLipZ : ∀ x', ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖T z₁ x' - T z₂ x'‖ ≤ ρ * ‖z₁ - z₂‖)
    (hLipX : ∀ w ∈ Z, LipschitzWith (Real.toNNReal LT) (fun x' => T w x'))
    (K : ℕ) {z : Ez} (hz : z ∈ Z) (x₁ x₂ : Ex) :
    ‖compositeOp T K z x₁ - compositeOp T K z x₂‖ ≤
      (∑ j ∈ Finset.range K, ρ ^ j) * LT * ‖x₁ - x₂‖ := by
  have hMem : ∀ m : ℕ, ∀ x' : Ex, compositeOp T m z x' ∈ Z := by
    intro m x'
    induction m with
    | zero =>
      rw [compositeOp_zero]
      exact hz
    | succ m ih =>
      rw [compositeOp_succ]
      exact hMaps x' _ ih
  induction K with
  | zero =>
    simp [compositeOp_zero]
  | succ K ih =>
    rw [compositeOp_succ, compositeOp_succ]
    have hSplit :
        T (compositeOp T K z x₁) x₁ - T (compositeOp T K z x₂) x₂ =
          (T (compositeOp T K z x₁) x₁ - T (compositeOp T K z x₂) x₁) +
            (T (compositeOp T K z x₂) x₁ - T (compositeOp T K z x₂) x₂) := by
      abel
    have hTerm1 :
        ‖T (compositeOp T K z x₁) x₁ - T (compositeOp T K z x₂) x₁‖ ≤
          ρ * ((∑ j ∈ Finset.range K, ρ ^ j) * LT * ‖x₁ - x₂‖) :=
      le_trans (hLipZ x₁ _ (hMem K x₁) _ (hMem K x₂)) (mul_le_mul_of_nonneg_left ih hρ0)
    have hTerm2 :
        ‖T (compositeOp T K z x₂) x₁ - T (compositeOp T K z x₂) x₂‖ ≤ LT * ‖x₁ - x₂‖ := by
      have h := (hLipX _ (hMem K x₂)).dist_le_mul x₁ x₂
      simpa [dist_eq_norm, Real.coe_toNNReal LT hLT0] using h
    calc
      ‖T (compositeOp T K z x₁) x₁ - T (compositeOp T K z x₂) x₂‖
          ≤ ‖T (compositeOp T K z x₁) x₁ - T (compositeOp T K z x₂) x₁‖ +
            ‖T (compositeOp T K z x₂) x₁ - T (compositeOp T K z x₂) x₂‖ := by
        rw [hSplit]; exact norm_add_le _ _
      _ ≤ ρ * ((∑ j ∈ Finset.range K, ρ ^ j) * LT * ‖x₁ - x₂‖) + LT * ‖x₁ - x₂‖ :=
        add_le_add hTerm1 hTerm2
      _ = (∑ j ∈ Finset.range (K + 1), ρ ^ j) * LT * ‖x₁ - x₂‖ := by
        rw [sum_range_pow_succ_eq]
        ring

/-- Uniform Lipschitz constant `L_{T,K} ≤ L_T / (1 - ρ)` for `x' ↦ compositeOp T K z x'`
(Section 4.3 line 777, Section 5.3 line 1129 & Table 7). -/
theorem compositeOp_lipschitzWith_x {Z : Set Ez} {ρ LT : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hLT0 : 0 ≤ LT)
    (hMaps : ∀ x', ∀ w ∈ Z, T w x' ∈ Z)
    (hLipZ : ∀ x', ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖T z₁ x' - T z₂ x'‖ ≤ ρ * ‖z₁ - z₂‖)
    (hLipX : ∀ w ∈ Z, LipschitzWith (Real.toNNReal LT) (fun x' => T w x'))
    (K : ℕ) {z : Ez} (hz : z ∈ Z) :
    LipschitzWith (Real.toNNReal (LT / (1 - ρ))) (fun x' => compositeOp T K z x') := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
  have hNonneg : 0 ≤ LT / (1 - ρ) := div_nonneg hLT0 (sub_nonneg.mpr hρ1.le)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (LT / (1 - ρ)) hNonneg]
  calc
    ‖compositeOp T K z x₁ - compositeOp T K z x₂‖
        ≤ (∑ j ∈ Finset.range K, ρ ^ j) * LT * ‖x₁ - x₂‖ :=
      norm_compositeOp_sub_le_x hρ0 hLT0 hMaps hLipZ hLipX K hz x₁ x₂
    _ ≤ (1 - ρ)⁻¹ * LT * ‖x₁ - x₂‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sum_range_pow_le_inv_one_sub hρ0 hρ1 K) hLT0)
        (norm_nonneg _)
    _ = LT / (1 - ρ) * ‖x₁ - x₂‖ := by rw [div_eq_inv_mul]

/-- Constructive `OneStepJacobianAssumptions` package for the `K`-fold composite operator
`T^[K]` (`K ≥ 1`) with Lipschitz constants `L_{T,K} = L_T / (1 - ρ)` and
`L_{J,K} = K ρ^{K - 1} (L_{zz} L_T / (1 - ρ) + L_J)` (Section 4.3 line 777, Section 4.4.2
line 789, Section 5.3 line 1129 & Table 7). -/
def compositeOp_oneStepJacobianAssumptions
    [NormedSpace ℝ Ez] [NormedSpace ℝ Ex] {x : Ex}
    (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc)
    {Lzz : ℝ} (hLzz : 0 ≤ Lzz)
    (hJoint : ∀ w ∈ hc.Z,
      HasFDerivAt (Function.uncurry T) ((hc.JzT w).coprod (ho.JxT w)) (w, x))
    (hMapsAll : ∀ x', ∀ w ∈ hc.Z, T w x' ∈ hc.Z)
    (hLipZAll : ∀ x', ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖T z₁ x' - T z₂ x'‖ ≤ hc.ρ * ‖z₁ - z₂‖)
    (hLipXAll : ∀ w ∈ hc.Z, LipschitzWith (Real.toNNReal ho.LT) (fun x' => T w x'))
    (hLipJz : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖hc.JzT z₁ - hc.JzT z₂‖ ≤ Lzz * ‖z₁ - z₂‖)
    (K : ℕ) (hK : 1 ≤ K) :
    OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK) where
  JxT := compositeJxT hc ho K
  LT := ho.LT / (1 - hc.ρ)
  LJ := (K : ℝ) * hc.ρ ^ (K - 1) * (Lzz * (ho.LT / (1 - hc.ρ)) + ho.LJ)
  hLT_nonneg := div_nonneg ho.hLT_nonneg (sub_nonneg.mpr hc.hρ_lt_one.le)
  hLJ_nonneg :=
    mul_nonneg
      (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg hc.hρ_nonneg (K - 1)))
      (add_nonneg
        (mul_nonneg hLzz (div_nonneg ho.hLT_nonneg (sub_nonneg.mpr hc.hρ_lt_one.le)))
        ho.hLJ_nonneg)
  hHasFDerivX := fun _ hz => hasFDerivAt_compositeOp_x hc ho hJoint K hz
  hLipschitzX := fun _ hz =>
    compositeOp_lipschitzWith_x hc.hρ_nonneg hc.hρ_lt_one ho.hLT_nonneg
      hMapsAll hLipZAll hLipXAll K hz
  hLipschitzJx := fun _ hz₁ _ hz₂ => compositeJxT_lipschitz hc ho hLzz hLipJz K hK hz₁ hz₂

@[simp]
theorem compositeOp_oneStepJacobianAssumptions_JxT
    [NormedSpace ℝ Ez] [NormedSpace ℝ Ex] {x : Ex}
    (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc)
    {Lzz : ℝ} (hLzz : 0 ≤ Lzz)
    (hJoint : ∀ w ∈ hc.Z,
      HasFDerivAt (Function.uncurry T) ((hc.JzT w).coprod (ho.JxT w)) (w, x))
    (hMapsAll : ∀ x', ∀ w ∈ hc.Z, T w x' ∈ hc.Z)
    (hLipZAll : ∀ x', ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖T z₁ x' - T z₂ x'‖ ≤ hc.ρ * ‖z₁ - z₂‖)
    (hLipXAll : ∀ w ∈ hc.Z, LipschitzWith (Real.toNNReal ho.LT) (fun x' => T w x'))
    (hLipJz : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖hc.JzT z₁ - hc.JzT z₂‖ ≤ Lzz * ‖z₁ - z₂‖)
    (K : ℕ) (hK : 1 ≤ K) :
    (compositeOp_oneStepJacobianAssumptions hc ho hLzz hJoint hMapsAll hLipZAll
      hLipXAll hLipJz K hK).JxT = compositeJxT hc ho K := by
  rfl

@[simp]
theorem compositeOp_oneStepJacobianAssumptions_LT
    [NormedSpace ℝ Ez] [NormedSpace ℝ Ex] {x : Ex}
    (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc)
    {Lzz : ℝ} (hLzz : 0 ≤ Lzz)
    (hJoint : ∀ w ∈ hc.Z,
      HasFDerivAt (Function.uncurry T) ((hc.JzT w).coprod (ho.JxT w)) (w, x))
    (hMapsAll : ∀ x', ∀ w ∈ hc.Z, T w x' ∈ hc.Z)
    (hLipZAll : ∀ x', ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖T z₁ x' - T z₂ x'‖ ≤ hc.ρ * ‖z₁ - z₂‖)
    (hLipXAll : ∀ w ∈ hc.Z, LipschitzWith (Real.toNNReal ho.LT) (fun x' => T w x'))
    (hLipJz : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖hc.JzT z₁ - hc.JzT z₂‖ ≤ Lzz * ‖z₁ - z₂‖)
    (K : ℕ) (hK : 1 ≤ K) :
    (compositeOp_oneStepJacobianAssumptions hc ho hLzz hJoint hMapsAll hLipZAll
      hLipXAll hLipJz K hK).LT = ho.LT / (1 - hc.ρ) := by
  rfl

@[simp]
theorem compositeOp_oneStepJacobianAssumptions_LJ
    [NormedSpace ℝ Ez] [NormedSpace ℝ Ex] {x : Ex}
    (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc)
    {Lzz : ℝ} (hLzz : 0 ≤ Lzz)
    (hJoint : ∀ w ∈ hc.Z,
      HasFDerivAt (Function.uncurry T) ((hc.JzT w).coprod (ho.JxT w)) (w, x))
    (hMapsAll : ∀ x', ∀ w ∈ hc.Z, T w x' ∈ hc.Z)
    (hLipZAll : ∀ x', ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖T z₁ x' - T z₂ x'‖ ≤ hc.ρ * ‖z₁ - z₂‖)
    (hLipXAll : ∀ w ∈ hc.Z, LipschitzWith (Real.toNNReal ho.LT) (fun x' => T w x'))
    (hLipJz : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖hc.JzT z₁ - hc.JzT z₂‖ ≤ Lzz * ‖z₁ - z₂‖)
    (K : ℕ) (hK : 1 ≤ K) :
    (compositeOp_oneStepJacobianAssumptions hc ho hLzz hJoint hMapsAll hLipZAll
      hLipXAll hLipJz K hK).LJ =
      (K : ℝ) * hc.ρ ^ (K - 1) * (Lzz * (ho.LT / (1 - hc.ρ)) + ho.LJ) := by
  rfl

/-- The composite-operator asymptotic error bound
`ε_∞(T^[K]) = (σ_A / C_g) * (ρ^K * (L_T / (1 - ρ)) * C_z / (1 - ρ^K))` tends to `0`
as `K → ∞` (Section 4.3 line 777, Section 4.4.2 line 789, Section 5.3 line 1129 & Table 7). -/
theorem epsInf_composite_tendsto_zero (σA Cg ρ LT Cz : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun K : ℕ => epsInf σA Cg (ρ ^ K) (LT / (1 - ρ)) Cz) atTop (𝓝 0) := by
  have hpow : Tendsto (fun K : ℕ => ρ ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hnum : Tendsto (fun K : ℕ => ρ ^ K * (LT / (1 - ρ)) * Cz) atTop (𝓝 0) := by
    simpa [zero_mul] using (hpow.mul_const (LT / (1 - ρ))).mul_const Cz
  have hden : Tendsto (fun K : ℕ => 1 - ρ ^ K) atTop (𝓝 1) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hpow
  have hdiv :
      Tendsto (fun K : ℕ => ρ ^ K * (LT / (1 - ρ)) * Cz / (1 - ρ ^ K)) atTop (𝓝 0) := by
    have h := (hnum.div hden one_ne_zero).congr (fun K => Pi.div_apply _ _ K)
    simpa [zero_div] using h
  have hmul :
      Tendsto (fun K : ℕ => (σA / Cg) * (ρ ^ K * (LT / (1 - ρ)) * Cz / (1 - ρ ^ K)))
        atTop (𝓝 0) := by
    simpa [mul_zero] using hdiv.const_mul (σA / Cg)
  simpa [epsInf_def] using hmul

/-- For sufficiently large `K ≥ 1`, the composite-operator asymptotic error bound satisfies
`ε_∞(T^[K]) < 1` (Section 4.3 line 777, Section 4.4.2 line 789, Section 5.3 line 1129). -/
theorem exists_composite_epsInf_lt_one (σA Cg ρ LT Cz : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ K : ℕ, 1 ≤ K ∧ epsInf σA Cg (ρ ^ K) (LT / (1 - ρ)) Cz < 1 := by
  have hLim := epsInf_composite_tendsto_zero σA Cg ρ LT Cz hρ0 hρ1
  have hEv : ∀ᶠ K : ℕ in atTop, epsInf σA Cg (ρ ^ K) (LT / (1 - ρ)) Cz < 1 :=
    hLim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N, hN⟩
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

end CompositeOpLip

end

end

end Papers.arxiv_2604_23548
