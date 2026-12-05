module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.CentralPath
public import Papers.arxiv_2608_17830.IPMAlgorithm
public import PaperLib.Optimization.InteriorPoint.InfeasibleComplexity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Sequences
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Decoupled Crucial Positivity, Global Central Path, and Appendix C Bounds (`A_I = 0`)

Formalization of Lemma 3.8, global central path existence on
`[0, ∞)`, and Appendix C iterate/Newton estimates (`(E1)`–`(E2)`, `(N1)`–`(N2)`) from Section
3.3.1 and Appendix C of Stefano Cipolla, Oliver Stein, and Alain Zemkoho, *A single loop method for
quadratic minmax optimization* (`arXiv:2608.17830`):

- **Crucial positivity & mixed-`$P_0$` nonsingularity (Lemma 3.8)**:
  `dotProduct_hatQ_mulVec_nonneg`, `dotProduct_nonneg_of_homog_of_AI_eq_zero`,
  `HasNonSingularityHyp.injective_hatAT_mulVec`, and `isUnit_dHatF_pos_of_AI_eq_zero`.
- **Global central path on `[0, ∞)`**: `exists_centralPath_for_all_mu_of_AI_eq_zero` and
  `mem_centralPath_for_all_mu_of_AI_eq_zero`.
- **Appendix C estimates (`(E1)`–`(E2)` and `(N1)`–`(N2)`)**: `wright_lemma_6_3_nonneg`,
  `appendixC_E1_bound`, `appendixC_E2_bound`, `appendixC_N1_bound`, `polyOmega`, and
  `appendixC_N2_bound`.

## Formalization Notes

See `Papers.arxiv_2608_17830.PolynomialConvergence` and `README.md#formalization-notes`.
-/

public section

open Matrix Set Optimization.InteriorPoint
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

/-! ### 1. Crucial Positivity Lemma (Lemma 3.8) and Interior Nonsingularity (`A_I = 0`) -/

section CrucialLemmaAndNonsingularity

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma dotProduct_elim_split {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Quadratic identity `zᵀ \hat{Q} z = xᵀ Q_{11} x + yᵀ Q_{22} y` from cancellation of the
skew-symmetric off-diagonal blocks `Q_{12}` and `-Q_{12}ᵀ`. -/
theorem dotProduct_hatQ_mulVec_eq (zBar : Fin n ⊕ Fin m → ℝ) :
    zBar ⬝ᵥ (P.hatQ *ᵥ zBar) =
      (zBar ∘ Sum.inl) ⬝ᵥ (P.Q11 *ᵥ (zBar ∘ Sum.inl)) +
        (zBar ∘ Sum.inr) ⬝ᵥ (P.Q22 *ᵥ (zBar ∘ Sum.inr)) := by
  have hz : zBar = Sum.elim (zBar ∘ Sum.inl) (zBar ∘ Sum.inr) := by ext (i | j) <;> rfl
  have h12 : (zBar ∘ Sum.inr) ⬝ᵥ (P.Q12ᵀ *ᵥ (zBar ∘ Sum.inl)) =
      (zBar ∘ Sum.inl) ⬝ᵥ (P.Q12 *ᵥ (zBar ∘ Sum.inr)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
  conv_lhs => rw [hz, P.hatQ_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_elim_split, dotProduct_add,
    Matrix.neg_mulVec, dotProduct_neg, h12]
  ring

/-- Positivity `zᵀ \hat{Q} z ≥ 0` from positive semidefiniteness of `Q_{11}` and `Q_{22}`. -/
theorem dotProduct_hatQ_mulVec_nonneg (zBar : Fin n ⊕ Fin m → ℝ) :
    0 ≤ zBar ⬝ᵥ (P.hatQ *ᵥ zBar) := by
  rw [P.dotProduct_hatQ_mulVec_eq]
  exact add_nonneg
    (by simpa only [star_trivial] using P.Q11_posSemidef.dotProduct_mulVec_nonneg _)
    (by simpa only [star_trivial] using P.Q22_posSemidef.dotProduct_mulVec_nonneg _)

/-- When `A_I = 0`, `A z = 0` implies `zᵀ \hat{A}ᵀ λ = 0`. -/
theorem dotProduct_hatAT_mulVec_eq_zero_of_AI_eq_zero (hAI : P.AI = 0)
    {zBar : Fin n ⊕ Fin m → ℝ} {lamBar : Fin p ⊕ Fin q → ℝ} (hA : P.jointA *ᵥ zBar = 0) :
    zBar ⬝ᵥ (P.hatAT *ᵥ lamBar) = 0 := by
  have hz : zBar = Sum.elim (zBar ∘ Sum.inl) (zBar ∘ Sum.inr) := by ext (i | j) <;> rfl
  have hl : lamBar = Sum.elim (lamBar ∘ Sum.inl) (lamBar ∘ Sum.inr) := by ext (i | j) <;> rfl
  have hAO : P.AO *ᵥ (zBar ∘ Sum.inl) = 0 := by
    simpa [P.jointA_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec] using
      congrArg (fun v : Fin p ⊕ Fin q → ℝ ↦ v ∘ Sum.inl) hA
  have hBI : P.BI *ᵥ (zBar ∘ Sum.inr) = 0 := by
    simpa [P.jointA_def, hAI, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec] using
      congrArg (fun v : Fin p ⊕ Fin q → ℝ ↦ v ∘ Sum.inr) hA
  have h1 : (zBar ∘ Sum.inl) ⬝ᵥ (P.AOᵀ *ᵥ (lamBar ∘ Sum.inl)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose, hAO, zero_dotProduct]
  have h2 : (zBar ∘ Sum.inr) ⬝ᵥ (P.BIᵀ *ᵥ (lamBar ∘ Sum.inr)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose, hBI, zero_dotProduct]
  conv_lhs => rw [hz, hl, P.hatAT_def, hAI, Matrix.transpose_zero, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.neg_mulVec, dotProduct_elim_split, dotProduct_neg, h1, h2, neg_zero]

/-- **Lemma 3.8 (`lme:crucial_lemma`)**: when `A_I = 0`, any homogeneous solution `(z̄, λ̄, s̄)`
satisfying `A z̄ = 0` and `\hat{Q} z̄ + \hat{A}ᵀ λ̄ - s̄ = 0` satisfies `z̄ᵀ s̄ ≥ 0`. -/
theorem dotProduct_nonneg_of_homog_of_AI_eq_zero (hAI : P.AI = 0)
    {zBar : Fin n ⊕ Fin m → ℝ} {lamBar : Fin p ⊕ Fin q → ℝ} {sBar : Fin n ⊕ Fin m → ℝ}
    (hA : P.jointA *ᵥ zBar = 0) (hQ : P.hatQ *ᵥ zBar + P.hatAT *ᵥ lamBar - sBar = 0) :
    0 ≤ zBar ⬝ᵥ sBar := by
  rw [(sub_eq_zero.mp hQ).symm, dotProduct_add,
    P.dotProduct_hatAT_mulVec_eq_zero_of_AI_eq_zero hAI hA, add_zero]
  exact P.dotProduct_hatQ_mulVec_nonneg zBar

private lemma isUnit_iff_forall_mulVec_eq_zero_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : IsUnit M ↔ ∀ v : ι → ℝ, M *ᵥ v = 0 → v = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.nullity_eq_zero_iff_det_ne_zero,
    ← show M.rank = Fintype.card ι ↔ M.nullity = 0 from by have h := M.rank_add_nullity; omega,
    Matrix.rank_eq_card_iff_mulVec_injective]
  exact ⟨fun hinj v hv ↦ hinj (hv.trans (Matrix.mulVec_zero M).symm),
    fun h v₁ v₂ hv ↦ sub_eq_zero.mp (h _ (by rw [Matrix.mulVec_sub, hv, sub_self]))⟩

/-- Invertibility of `D\hat{F}(z, s)` implies injectivity of `\hat{A}ᵀ.mulVec`. -/
theorem injective_hatAT_mulVec_of_isUnit_dHatF {z s : Fin n ⊕ Fin m → ℝ}
    (hU : IsUnit (P.dHatF z s)) : Function.Injective P.hatAT.mulVec := by
  intro lam₁ lam₂ hlam
  have hdiff : P.hatAT *ᵥ (lam₁ - lam₂) = 0 := by rw [Matrix.mulVec_sub, hlam, sub_self]
  have hker : P.dHatF z s *ᵥ Sum.elim 0 (Sum.elim (lam₁ - lam₂) 0) = 0 := by
    rw [P.dHatF_mulVec_elim]; ext (k | j | k) <;> simp [hdiff]
  have hz := (isUnit_iff_forall_mulVec_eq_zero_poly _).mp hU _ hker
  exact funext fun j ↦ sub_eq_zero.mp (congrFun hz (Sum.inr (Sum.inl j)))

/-- Standing nonsingularity at `v*` implies injectivity of `\hat{A}ᵀ.mulVec`. -/
theorem HasNonSingularityHyp.injective_hatAT_mulVec {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) : Function.Injective P.hatAT.mulVec :=
  P.injective_hatAT_mulVec_of_isUnit_dHatF hNS.2.2.2

/-- Injectivity of `\hat{A}ᵀ.mulVec` is equivalent to full row rank of `A`. -/
theorem injective_hatAT_mulVec_iff_jointA_rank :
    Function.Injective P.hatAT.mulVec ↔ P.jointA.rank = p + q := by
  have hmul : signBlock n m * signBlock n m = 1 := by
    rw [signBlock_def, Matrix.fromBlocks_multiply]; simp
  have hsign : ∀ u : Fin p ⊕ Fin q → ℝ, P.hatAT *ᵥ u = 0 ↔ P.jointAᵀ *ᵥ u = 0 := fun u ↦ by
    rw [← P.signBlock_mul_jointAT, ← Matrix.mulVec_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
    rw [← Matrix.one_mulVec (P.jointAᵀ *ᵥ u), ← hmul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have hinj : Function.Injective P.hatAT.mulVec ↔ Function.Injective P.jointAᵀ.mulVec := by
    constructor <;> intro h u₁ u₂ hu
    · exact sub_eq_zero.mp (h ((hsign _).mpr (by rw [Matrix.mulVec_sub, hu, sub_self]) |>.trans
        (Matrix.mulVec_zero _).symm))
    · exact sub_eq_zero.mp (h ((hsign _).mp (by rw [Matrix.mulVec_sub, hu, sub_self]) |>.trans
        (Matrix.mulVec_zero _).symm))
  rw [hinj, ← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Mixed-`$P_0$` / interior nonsingularity when `A_I = 0`: for every `z > 0`, `s > 0`, the IPM
Jacobian `D\hat{F}(z, s)` is invertible. -/
theorem isUnit_dHatF_pos_of_AI_eq_zero (hAI : P.AI = 0)
    (hInj : Function.Injective P.hatAT.mulVec) {z s : Fin n ⊕ Fin m → ℝ}
    (hz : ∀ k, 0 < z k) (hs : ∀ k, 0 < s k) : IsUnit (P.dHatF z s) := by
  rw [isUnit_iff_forall_mulVec_eq_zero_poly]
  intro w hw
  let dz : Fin n ⊕ Fin m → ℝ := fun k ↦ w (Sum.inl k)
  let dlam : Fin p ⊕ Fin q → ℝ := fun j ↦ w (Sum.inr (Sum.inl j))
  let ds : Fin n ⊕ Fin m → ℝ := fun k ↦ w (Sum.inr (Sum.inr k))
  have hw_e : w = Sum.elim dz (Sum.elim dlam ds) := by ext (k | j | k) <;> rfl
  rw [hw_e, P.dHatF_mulVec_elim] at hw
  have h1 : P.hatQ *ᵥ dz + P.hatAT *ᵥ dlam - ds = 0 := funext fun k ↦ congrFun hw (Sum.inl k)
  have h2 : P.jointA *ᵥ dz = 0 := funext fun j ↦ congrFun hw (Sum.inr (Sum.inl j))
  have h3 : ∀ k, s k * dz k + z k * ds k = 0 := fun k ↦ congrFun hw (Sum.inr (Sum.inr k))
  have hdot_nn := P.dotProduct_nonneg_of_homog_of_AI_eq_zero hAI h2 h1
  have hmul_eq : ∀ k, z k * (dz k * ds k) = -(s k * dz k ^ 2) := fun k ↦ by
    have hk := h3 k; linear_combination dz k * hk
  have hterm_np : ∀ k, dz k * ds k ≤ 0 := fun k ↦
    nonpos_of_mul_nonpos_right (by rw [hmul_eq k]; nlinarith [hs k, sq_nonneg (dz k)]) (hz k)
  have hterm_zero : ∀ k, dz k * ds k = 0 := fun k ↦ by
    have hsum : ∑ j, -(dz j * ds j) = 0 := le_antisymm
      (by change 0 ≤ ∑ x, dz x * ds x at hdot_nn
          simpa only [Finset.sum_neg_distrib, neg_nonpos] using hdot_nn)
      (Finset.sum_nonneg fun j _ ↦ neg_nonneg.mpr (hterm_np j))
    linarith [(Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      fun j _ ↦ neg_nonneg.mpr (hterm_np j)).mp hsum k (Finset.mem_univ k)]
  have hdz : dz = 0 := funext fun k ↦ by
    have h := hmul_eq k; rw [hterm_zero k, mul_zero] at h
    exact sq_eq_zero_iff.mp (by nlinarith [hs k])
  have hds : ds = 0 := funext fun k ↦ by
    have hk := h3 k; rw [hdz, Pi.zero_apply, mul_zero, zero_add] at hk
    exact (mul_eq_zero.mp hk).resolve_left (hz k).ne'
  have hdlam : dlam = 0 := hInj (by
    rw [hdz, hds, Matrix.mulVec_zero, zero_add, sub_zero] at h1; rw [h1, Matrix.mulVec_zero])
  rw [hw_e, hdz, hds, hdlam]; ext (k | j | k) <;> rfl

/-- Interior nonsingularity corollary under `HasNonSingularityHyp v*` when `A_I = 0`. -/
theorem isUnit_dHatF_pos_of_AI_eq_zero_of_hasNonSingularityHyp (hAI : P.AI = 0)
    {vStar : IPMVec n m p q} (hNS : P.HasNonSingularityHyp vStar)
    {z s : Fin n ⊕ Fin m → ℝ} (hz : ∀ k, 0 < z k) (hs : ∀ k, 0 < s k) :
    IsUnit (P.dHatF z s) :=
  P.isUnit_dHatF_pos_of_AI_eq_zero hAI hNS.injective_hatAT_mulVec hz hs

end CrucialLemmaAndNonsingularity

/-! ### 2. Global Existence of the Central Path on `[0, ∞)` (`A_I = 0`) -/

section GlobalCentralPath

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private def centralPathMuSet : Set ℝ :=
  {μ : ℝ | 0 < μ ∧ ∃ (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ),
    (∀ k, 0 < z k) ∧ (∀ k, 0 < s k) ∧ P.ipmH (packIPM z lam s) μ = 0}

private lemma isOpen_centralPathMu (hAI : P.AI = 0)
    (hInj : Function.Injective P.hatAT.mulVec) : IsOpen P.centralPathMuSet := by
  rw [isOpen_iff_mem_nhds]
  rintro μ₀ ⟨hμ₀, z₀, lam₀, s₀, hz₀, hs₀, hH₀⟩
  let v₀ : IPMVec n m p q := packIPM z₀ lam₀ s₀
  let L := (P.dHatFLin (ipmZ v₀) (ipmS v₀)).comp
      (ContinuousLinearMap.snd ℝ ℝ (IPMVec n m p q)) -
    (ContinuousLinearMap.fst ℝ ℝ (IPMVec n m p q)).smulRight (eHatVec n m p q)
  have hF : HasStrictFDerivAt P.ipmHatFVec (P.dHatFLin (ipmZ v₀) (ipmS v₀)) v₀ :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.of_forall P.hasFDerivAt_ipmHatFVec)
      (P.continuous_dHatFLin.continuousAt (x := v₀))
  have hStrict : HasStrictFDerivAt (fun x : ℝ × IPMVec n m p q ↦ P.ipmH x.2 x.1) L (μ₀, v₀) := by
    have heq : (fun x : ℝ × IPMVec n m p q ↦ P.ipmH x.2 x.1) =
        fun x : ℝ × IPMVec n m p q ↦ P.ipmHatFVec x.2 - x.1 • eHatVec n m p q :=
      funext fun x ↦ P.ipmH_def x.2 x.1
    rw [heq]
    exact (hF.comp (μ₀, v₀) (hasStrictFDerivAt_snd (p := (μ₀, v₀)))).sub
      ((hasStrictFDerivAt_fst (p := (μ₀, v₀))).smul_const (eHatVec n m p q))
  have hCompInr : L ∘L ContinuousLinearMap.inr ℝ ℝ (IPMVec n m p q) =
      P.dHatFLin (ipmZ v₀) (ipmS v₀) := ContinuousLinearMap.ext fun w ↦ by
    change (P.dHatFLin (ipmZ v₀) (ipmS v₀)) w - (0 : ℝ) • eHatVec n m p q = _
    rw [zero_smul, sub_zero]
  have hInv : (L ∘L ContinuousLinearMap.inr ℝ ℝ (IPMVec n m p q)).IsInvertible := by
    rw [hCompInr]
    exact (P.isInvertible_dHatFLin_iff_isUnit_dHatF (ipmZ v₀) (ipmS v₀)).mpr
      (P.isUnit_dHatF_pos_of_AI_eq_zero hAI hInj (fun k ↦ by simpa [v₀] using hz₀ k)
        (fun k ↦ by simpa [v₀] using hs₀ k))
  let ψ := hStrict.implicitFunctionOfProdDomain hInv
  have hTend := hStrict.tendsto_implicitFunctionOfProdDomain hInv
  have hEvZ : ∀ k, ∀ᶠ μ in 𝓝 μ₀, 0 < ipmZ (ψ μ) k := fun k ↦
    (((EuclideanSpace.proj (Sum.inl k)).continuous.tendsto v₀).comp hTend).eventually
      (isOpen_Ioi.mem_nhds (hz₀ k))
  have hEvS : ∀ k, ∀ᶠ μ in 𝓝 μ₀, 0 < ipmS (ψ μ) k := fun k ↦
    (((EuclideanSpace.proj (Sum.inr (Sum.inr k))).continuous.tendsto v₀).comp hTend).eventually
      (isOpen_Ioi.mem_nhds (hs₀ k))
  filter_upwards [isOpen_Ioi.mem_nhds hμ₀,
    hStrict.eventually_apply_implicitFunctionOfProdDomain hInv,
    Filter.eventually_all.mpr hEvZ, Filter.eventually_all.mpr hEvS] with μ hμ hEq hz hs
  exact ⟨hμ, ipmZ (ψ μ), ipmLam (ψ μ), ipmS (ψ μ), hz, hs, by rw [packIPM_eta, hEq, hH₀]⟩

private lemma ipmH_coords_of_eq_zero {μ : ℝ} {z : Fin n ⊕ Fin m → ℝ}
    {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (hH : P.ipmH (packIPM z lam s) μ = 0) :
    P.hatQ *ᵥ z + P.hatC + P.hatAT *ᵥ lam - s = 0 ∧
      P.jointA *ᵥ z = P.jointB ∧ ∀ k, z k * s k = μ := by
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · have hz := congrArg ipmZ hH
    rwa [ipmZ_ipmH, ipmZ_packIPM, ipmLam_packIPM, ipmS_packIPM, ipmZ_zero] at hz
  · have hl := congrArg ipmLam hH
    rw [ipmLam_ipmH, ipmZ_packIPM, ipmLam_zero] at hl; exact sub_eq_zero.mp hl
  · have h0 := congrFun (congrArg ipmS hH) k
    rw [ipmS_ipmH, ipmZ_packIPM, ipmS_packIPM] at h0
    simp only [ipmS_zero, Pi.zero_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, sub_eq_zero] at h0; exact h0

private lemma sum_sq_le_card_mul_sq {ι : Type*} [Fintype ι] {u : ι → ℝ} {R : ℝ}
    (hu : ∀ j, |u j| ≤ R) : ∑ j, u j ^ 2 ≤ (Fintype.card ι : ℝ) * R ^ 2 := by
  calc ∑ j, u j ^ 2 ≤ ∑ _j : ι, R ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        simpa [sq_abs] using sq_le_sq' (by linarith [hu j, abs_nonneg (u j)]) (hu j)
    _ = (Fintype.card ι : ℝ) * R ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma exists_ipmVec_ball_bound_of_seq (hAI : P.AI = 0)
    (hInj : Function.Injective P.hatAT.mulVec) {μ₀ μ : ℝ} (hμ₀ : 0 < μ₀)
    {z₀ : Fin n ⊕ Fin m → ℝ} {lam₀ : Fin p ⊕ Fin q → ℝ} {s₀ : Fin n ⊕ Fin m → ℝ}
    (hz₀ : ∀ k, 0 < z₀ k) (hs₀ : ∀ k, 0 < s₀ k)
    (hH₀ : P.ipmH (packIPM z₀ lam₀ s₀) μ₀ = 0)
    {μSeq : ℕ → ℝ} {zSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {sSeq : ℕ → Fin n ⊕ Fin m → ℝ} (hLim : Filter.Tendsto μSeq Filter.atTop (𝓝 μ))
    (hμSeq_pos : ∀ t, 0 < μSeq t) (hzSeq : ∀ t k, 0 < zSeq t k)
    (hsSeq : ∀ t k, 0 < sSeq t k)
    (hHSeq : ∀ t, P.ipmH (packIPM (zSeq t) (lamSeq t) (sSeq t)) (μSeq t) = 0) :
    ∃ (vSeq : ℕ → IPMVec n m p q) (Rv : ℝ),
      (∀ t, P.ipmH (vSeq t) (μSeq t) = 0 ∧ (∀ k, 0 < ipmZ (vSeq t) k) ∧
        (∀ k, 0 < ipmS (vSeq t) k)) ∧
      ∀ t, vSeq t ∈ Metric.closedBall (0 : IPMVec n m p q) Rv := by
  obtain ⟨hQ₀, hA₀, hZS₀⟩ := P.ipmH_coords_of_eq_zero hH₀
  have hDot_bd : ∀ t, zSeq t ⬝ᵥ s₀ + z₀ ⬝ᵥ sSeq t ≤
      ((n + m : ℕ) : ℝ) * (μSeq t + μ₀) := fun t ↦ by
    obtain ⟨hQ_t, hA_t, hZS_t⟩ := P.ipmH_coords_of_eq_zero (hHSeq t)
    have hA_diff : P.jointA *ᵥ (zSeq t - z₀) = 0 := by
      simp only [Matrix.mulVec_sub, hA_t, hA₀, sub_self]
    have hQ_diff : P.hatQ *ᵥ (zSeq t - z₀) + P.hatAT *ᵥ (lamSeq t - lam₀) - (sSeq t - s₀) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; ext k
      have h1 := congrFun hQ_t k; have h2 := congrFun hQ₀ k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
    have hnn := P.dotProduct_nonneg_of_homog_of_AI_eq_zero hAI hA_diff hQ_diff
    have hexp : (zSeq t - z₀) ⬝ᵥ (sSeq t - s₀) =
        zSeq t ⬝ᵥ sSeq t - (zSeq t ⬝ᵥ s₀ + z₀ ⬝ᵥ sSeq t) + z₀ ⬝ᵥ s₀ := by
      simp only [sub_dotProduct, dotProduct_sub]; ring
    have ht : zSeq t ⬝ᵥ sSeq t = ((n + m : ℕ) : ℝ) * μSeq t := by
      simp [dotProduct, hZS_t, Fintype.card_sum]
    have h0 : z₀ ⬝ᵥ s₀ = ((n + m : ℕ) : ℝ) * μ₀ := by simp [dotProduct, hZS₀, Fintype.card_sum]
    rw [hexp, ht, h0] at hnn; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLim 1 zero_lt_one
  let Mμ := max (μ + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ μSeq)
  have hμ_le : ∀ t, μSeq t ≤ Mμ := fun t ↦ by
    by_cases ht : t < N + 1
    · exact (Finset.le_sup' μSeq (Finset.mem_range.mpr ht)).trans (le_max_right _ _)
    · have h := hN t (by omega); rw [Real.dist_eq, abs_lt] at h; linarith [le_max_left (μ + 1)
        ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ μSeq)]
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  let cMin := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ min (z₀ k) (s₀ k))
  have hcMin : 0 < cMin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ lt_min (hz₀ k) (hs₀ k)
  let Rzs := ((n + m : ℕ) : ℝ) * (Mμ + μ₀) / cMin
  have hRzs : 0 ≤ Rzs := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (by linarith [hμSeq_pos 0, hμ_le 0])) hcMin.le
  have hzs_bd : ∀ t k, |zSeq t k| ≤ Rzs ∧ |sSeq t k| ≤ Rzs := fun t k ↦ by
    have hM := (hDot_bd t).trans
      (mul_le_mul_of_nonneg_left (show μSeq t + μ₀ ≤ Mμ + μ₀ by linarith [hμ_le t])
        (Nat.cast_nonneg _))
    have hnn1 : 0 ≤ z₀ ⬝ᵥ sSeq t := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hz₀ j).le (hsSeq t j).le
    have hnn2 : 0 ≤ zSeq t ⬝ᵥ s₀ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hzSeq t j).le (hs₀ j).le
    have hs_le : zSeq t k * s₀ k ≤ zSeq t ⬝ᵥ s₀ :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hzSeq t j).le (hs₀ j).le) (Finset.mem_univ k)
    have hz_le : z₀ k * sSeq t k ≤ z₀ ⬝ᵥ sSeq t :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hz₀ j).le (hsSeq t j).le) (Finset.mem_univ k)
    have hcm := Finset.inf'_le (fun j ↦ min (z₀ j) (s₀ j)) (Finset.mem_univ k)
    have ht1 : zSeq t k * cMin ≤ zSeq t k * s₀ k :=
      mul_le_mul_of_nonneg_left (hcm.trans (min_le_right _ _)) (hzSeq t k).le
    have ht2 : sSeq t k * cMin ≤ z₀ k * sSeq t k := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hcm.trans (min_le_left _ _))
        (hsSeq t k).le
    rw [abs_of_pos (hzSeq t k), abs_of_pos (hsSeq t k)]
    dsimp only [Rzs]
    exact ⟨(le_div_iff₀ hcMin).mpr (by linarith), (le_div_iff₀ hcMin).mpr (by linarith)⟩
  obtain ⟨K, _, hAnti⟩ := P.hatAT.mulVecLin.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hInj)
  let CQ := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ∑ j, |P.hatQ k j|)
  let Rlam := (K : ℝ) * (Rzs + CQ * Rzs + ‖P.hatC‖)
  have hlam_bd : ∀ t, ‖lamSeq t‖ ≤ Rlam := fun t ↦ by
    obtain ⟨hQ_t, _, _⟩ := P.ipmH_coords_of_eq_zero (hHSeq t)
    have hAT_eq : P.hatAT *ᵥ lamSeq t = sSeq t - P.hatQ *ᵥ zSeq t - P.hatC := by
      ext k; have hk := congrFun hQ_t k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hk ⊢; linarith
    have hCQ : 0 ≤ CQ := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun k ↦ ∑ j, |P.hatQ k j|) (Finset.mem_univ (Classical.arbitrary _)))
    have hQ_norm : ‖P.hatQ *ᵥ zSeq t‖ ≤ CQ * Rzs :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg hCQ hRzs)).mpr fun k ↦ by
        rw [Real.norm_eq_abs, mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hzs_bd t j).1 (abs_nonneg _)).trans
          ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun k' ↦ ∑ j, |P.hatQ k' j|) (Finset.mem_univ k)) hRzs)))
    have hs_norm : ‖sSeq t‖ ≤ Rzs := (pi_norm_le_iff_of_nonneg hRzs).mpr fun k ↦ by
      simpa [Real.norm_eq_abs] using (hzs_bd t k).2
    have hRHS : ‖P.hatAT *ᵥ lamSeq t‖ ≤ Rzs + CQ * Rzs + ‖P.hatC‖ := by
      rw [hAT_eq]
      exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (sSeq t) (P.hatQ *ᵥ zSeq t)])
    have hdist := hAnti.le_mul_dist (lamSeq t) 0
    rw [dist_zero_right, map_zero, dist_zero_right] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left hRHS (NNReal.coe_nonneg K))
  refine ⟨fun t ↦ packIPM (zSeq t) (lamSeq t) (sSeq t),
    Real.sqrt (((n + m : ℕ) : ℝ) * Rzs ^ 2 + ((p + q : ℕ) : ℝ) * Rlam ^ 2 +
      ((n + m : ℕ) : ℝ) * Rzs ^ 2), fun t ↦ ⟨hHSeq t, hzSeq t, hsSeq t⟩, fun t ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq_ipmVec, ipmZ_packIPM, ipmLam_packIPM, ipmS_packIPM]
  have h1 := sum_sq_le_card_mul_sq fun k ↦ (hzs_bd t k).1
  have h2 := sum_sq_le_card_mul_sq fun j ↦ (norm_le_pi_norm (lamSeq t) j).trans (hlam_bd t)
  have h3 := sum_sq_le_card_mul_sq fun k ↦ (hzs_bd t k).2
  simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2 h3; push_cast at h1 h2 h3 ⊢; linarith

private lemma closure_inter_Ioi_subset_centralPathMu (hAI : P.AI = 0)
    (hInj : Function.Injective P.hatAT.mulVec) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {z₀ : Fin n ⊕ Fin m → ℝ} {lam₀ : Fin p ⊕ Fin q → ℝ} {s₀ : Fin n ⊕ Fin m → ℝ}
    (hz₀ : ∀ k, 0 < z₀ k) (hs₀ : ∀ k, 0 < s₀ k)
    (hH₀ : P.ipmH (packIPM z₀ lam₀ s₀) μ₀ = 0) :
    closure P.centralPathMuSet ∩ Set.Ioi 0 ⊆ P.centralPathMuSet := by
  intro μ ⟨hμ_cl, hμ_pos⟩
  have hμ_mem : 0 < μ := Set.mem_Ioi.mp hμ_pos
  obtain ⟨μSeq, hμSeq_mem, hLim⟩ := mem_closure_iff_seq_limit.mp hμ_cl
  choose hμSeq_pos zSeq lamSeq sSeq hzSeq hsSeq hHSeq using hμSeq_mem
  obtain ⟨vSeq, Rv, hvSeq_prop, hvSeq_ball⟩ := P.exists_ipmVec_ball_bound_of_seq hAI hInj hμ₀
    hz₀ hs₀ hH₀ hLim hμSeq_pos hzSeq hsSeq hHSeq
  obtain ⟨v, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : IPMVec n m p q) Rv).tendsto_subseq hvSeq_ball
  have hH_v : P.ipmH v μ = 0 := by
    have hlim : Filter.Tendsto (fun t ↦ P.ipmH (vSeq (φ t)) (μSeq (φ t)))
        Filter.atTop (𝓝 (P.ipmH v μ)) := by
      have heq : (fun t ↦ P.ipmH (vSeq (φ t)) (μSeq (φ t))) =
          fun t ↦ P.ipmHatFVec (vSeq (φ t)) - μSeq (φ t) • eHatVec n m p q :=
        funext fun t ↦ P.ipmH_def _ _
      rw [heq, P.ipmH_def]
      exact (((P.hasFDerivAt_ipmHatFVec v).continuousAt.tendsto).comp hφ_lim).sub
        ((hLim.comp hφ_mono.tendsto_atTop).smul (tendsto_const_nhds (x := eHatVec n m p q)))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun t ↦ (hvSeq_prop (φ t)).1.symm)
  have hz_nn : ∀ k, 0 ≤ ipmZ v k := fun k ↦ ge_of_tendsto
    (((EuclideanSpace.proj (Sum.inl k)).continuous.tendsto v).comp hφ_lim)
    (Filter.Eventually.of_forall fun t ↦ ((hvSeq_prop (φ t)).2.1 k).le)
  have hs_nn : ∀ k, 0 ≤ ipmS v k := fun k ↦ ge_of_tendsto
    (((EuclideanSpace.proj (Sum.inr (Sum.inr k))).continuous.tendsto v).comp hφ_lim)
    (Filter.Eventually.of_forall fun t ↦ ((hvSeq_prop (φ t)).2.2 k).le)
  have hZS_v : ∀ k, ipmZ v k * ipmS v k = μ := fun k ↦ by
    have h0 := congrFun (congrArg ipmS hH_v) k; rw [ipmS_ipmH] at h0
    simp only [ipmS_zero, Pi.zero_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, sub_eq_zero] at h0; exact h0
  refine ⟨hμ_mem, ipmZ v, ipmLam v, ipmS v,
    fun k ↦ lt_of_le_of_ne (hz_nn k) fun h ↦ by
      have hp : 0 < ipmZ v k * ipmS v k := (hZS_v k).symm ▸ hμ_mem
      rw [← h, zero_mul] at hp; exact lt_irrefl 0 hp,
    fun k ↦ lt_of_le_of_ne (hs_nn k) fun h ↦ by
      have hp : 0 < ipmZ v k * ipmS v k := (hZS_v k).symm ▸ hμ_mem
      rw [← h, mul_zero] at hp; exact lt_irrefl 0 hp,
    by rw [packIPM_eta, hH_v]⟩

/-- Global existence of the central path for every `μ > 0` when `A_I = 0` under
`HasNonSingularityHyp v*` (`MinMax.tex:1649`). -/
theorem exists_centralPath_for_all_mu_of_AI_eq_zero (hAI : P.AI = 0)
    {vStar : IPMVec n m p q} (hNS : P.HasNonSingularityHyp vStar) :
    ∀ μ > 0, ∃ (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ) (s : Fin n ⊕ Fin m → ℝ),
      (∀ k, 0 < z k) ∧ (∀ k, 0 < s k) ∧ P.ipmH (packIPM z lam s) μ = 0 := by
  obtain ⟨δ, hδ, hContr⟩ := P.exists_ift_radius hNS
  obtain ⟨μPos, hμPos_gt, hμPos_le, hLoc⟩ := P.localPositivity_centralPath hNS hδ hContr
  have hμ₀_Ioo : μPos / 2 ∈ Set.Ioo 0 μPos := ⟨by linarith, by linarith⟩
  obtain ⟨hz₀, hs₀, _⟩ := hLoc (μPos / 2) hμ₀_Ioo
  let g₀ := P.centralPathSol hNS hδ hContr (μPos / 2)
  have hH₀ : P.ipmH (packIPM (ipmZ g₀) (ipmLam g₀) (ipmS g₀)) (μPos / 2) = 0 := by
    rw [packIPM_eta]; exact P.ipmH_centralPathSol hNS hδ hContr (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hμ₀_Ioo.1]
      exact lt_of_lt_of_le hμ₀_Ioo.2 hμPos_le)
  have hAll := isPreconnected_Ioi.subset_left_of_subset_union
    (P.isOpen_centralPathMu hAI hNS.injective_hatAT_mulVec) isClosed_closure.isOpen_compl
    (Set.disjoint_compl_right_iff_subset.mpr subset_closure)
    (fun μ hμ ↦ by
      by_cases hcl : μ ∈ closure P.centralPathMuSet
      · exact Or.inl (P.closure_inter_Ioi_subset_centralPathMu hAI hNS.injective_hatAT_mulVec
          hμ₀_Ioo.1 hz₀ hs₀ hH₀ ⟨hcl, hμ⟩)
      · exact Or.inr hcl)
    ⟨μPos / 2, hμ₀_Ioo.1, hμ₀_Ioo.1, ipmZ g₀, ipmLam g₀, ipmS g₀, hz₀, hs₀, hH₀⟩
  exact fun μ hμ ↦ (hAll hμ).2

/-- Global existence of the central path on `[0, ∞)` when `A_I = 0` under
`HasNonSingularityHyp v*` (`MinMax.tex:1649`). -/
theorem mem_centralPath_for_all_mu_of_AI_eq_zero (hAI : P.AI = 0)
    {vStar : IPMVec n m p q} (hNS : P.HasNonSingularityHyp vStar) :
    ∀ μ ≥ 0, ∃ v : IPMVec n m p q,
      (∀ k, 0 ≤ ipmZ v k) ∧ (∀ k, 0 ≤ ipmS v k) ∧ P.ipmH v μ = 0 ∧
        (0 < μ → (ipmZ v, ipmLam v, ipmS v) ∈ P.centralPath) := by
  intro μ hμ
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · exact ⟨vStar, hNS.1, hNS.2.1, hNS.2.2.1, fun hlt ↦ absurd hlt (lt_irrefl 0)⟩
  · obtain ⟨z, lam, s, hz, hs, hH⟩ := P.exists_centralPath_for_all_mu_of_AI_eq_zero hAI hNS μ hμ_pos
    refine ⟨packIPM z lam s, fun k ↦ (hz k).le, fun k ↦ (hs k).le, hH, fun _ ↦ ?_⟩
    rw [mem_centralPath_iff]
    exact ⟨fun k ↦ by simpa [ipmZ_packIPM] using hz k,
      fun k ↦ by simpa [ipmS_packIPM] using hs k, μ, hμ_pos, by simpa [packIPM_eta] using hH⟩

end GlobalCentralPath

/-! ### 3. Appendix C Iterate and Scaled Newton-Direction Bounds (`(E1)`–`(E2)`, `(N1)`–`(N2)`) -/

section AppendixCBounds

private lemma dualityMeasure_eq_compMeasure {n m : ℕ} (z s : Fin n ⊕ Fin m → ℝ) :
    dualityMeasure z s = compMeasure z s := rfl

private lemma abs_coord_le_vecNorm_poly {ι : Type*} [Fintype ι] (u : ι → ℝ) (j : ι) :
    |u j| ≤ vecNorm u := by
  have hsq : u j ^ 2 ≤ vecNorm u ^ 2 := by
    rw [vecNorm_sq, dotProduct]; simp_rw [← sq]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k)) (Finset.mem_univ j)
  simpa only [Real.sqrt_sq_eq_abs] using
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (vecNorm_nonneg u))

private lemma compMeasure_mul_card_poly {ι : Type*} [Fintype ι] (x s : ι → ℝ) :
    (Fintype.card ι : ℝ) * compMeasure x s = x ⬝ᵥ s := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard; simp [dotProduct, compMeasure_def]
  · simp only [compMeasure_def, hcard, ↓reduceIte]
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard; field_simp

private lemma div_sqrt_mul_mu_eq {C γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    C * μ / Real.sqrt (γ * μ) = (C / Real.sqrt γ) * Real.sqrt μ := by
  rw [Real.sqrt_mul hγ.le]; nth_rw 1 [← Real.mul_self_sqrt hμ.le]
  have h1 : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have h2 : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'; field_simp

private lemma scaled_vecNorm_le_of_sum_sq {ι : Type*} [Fintype ι] {a b d : ι → ℝ}
    {γ μ ν M : ℝ} (hab : ∀ j, 0 < a j ∧ 0 < b j) (hcomp : ∀ j, γ * μ ≤ a j * b j)
    (hγ0 : 0 < γ) (hμ0 : 0 < μ) (hν : 0 ≤ ν) (hM : 0 ≤ M)
    (hbd : ∑ j, b j ^ 2 * d j ^ 2 ≤ M ^ 2) :
    vecNorm (fun j ↦ ν * Real.sqrt (b j / a j) * d j) ≤ ν * M / Real.sqrt (γ * μ) := by
  refine le_of_sq_le_sq ?_ (div_nonneg (mul_nonneg hν hM) (Real.sqrt_nonneg _))
  rw [vecNorm_sq, dotProduct, div_pow, Real.sq_sqrt (mul_pos hγ0 hμ0).le]
  have hterm : ∀ j, (ν * Real.sqrt (b j / a j) * d j) *
      (ν * Real.sqrt (b j / a j) * d j) ≤ ν ^ 2 / (γ * μ) * (b j ^ 2 * d j ^ 2) := fun j ↦ by
    have haj := (hab j).1; have hbj := (hab j).2; have := haj.ne'; have := hbj.ne'
    have hdiv : b j / a j ≤ b j ^ 2 / (γ * μ) := by
      rw [show b j / a j = b j ^ 2 / (a j * b j) by field_simp]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hγ0 hμ0) (hcomp j)
    have hsq : Real.sqrt (b j / a j) ^ 2 = b j / a j := Real.sq_sqrt (div_nonneg hbj.le haj.le)
    calc (ν * Real.sqrt (b j / a j) * d j) * (ν * Real.sqrt (b j / a j) * d j)
        = ν ^ 2 * Real.sqrt (b j / a j) ^ 2 * d j ^ 2 := by ring
      _ ≤ ν ^ 2 * (b j ^ 2 / (γ * μ)) * d j ^ 2 := by rw [hsq]; gcongr
      _ = ν ^ 2 / (γ * μ) * (b j ^ 2 * d j ^ 2) := by ring
  calc ∑ j, _ ≤ ∑ j, ν ^ 2 / (γ * μ) * (b j ^ 2 * d j ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ν ^ 2 / (γ * μ) * ∑ j, b j ^ 2 * d j ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (ν * M) ^ 2 / (γ * μ) := by
        rw [show (ν * M) ^ 2 / (γ * μ) = ν ^ 2 / (γ * μ) * M ^ 2 by ring]; gcongr

private lemma sum_sq_mul_sq_le_vecNorm {ι : Type*} [Fintype ι] {b d : ι → ℝ} (hb : ∀ j, 0 < b j) :
    ∑ j, b j ^ 2 * d j ^ 2 ≤ ((∑ j, b j) * vecNorm d) ^ 2 := by
  have hb_sum : 0 ≤ ∑ k, b k := Finset.sum_nonneg fun k _ ↦ (hb k).le
  calc ∑ j, b j ^ 2 * d j ^ 2 ≤ ∑ j, (∑ k, b k) ^ 2 * d j ^ 2 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [hb j])
          (Finset.single_le_sum (fun k _ ↦ (hb k).le) (Finset.mem_univ j))) (sq_nonneg _)
    _ = ((∑ j, b j) * vecNorm d) ^ 2 := by
        rw [mul_pow, vecNorm_sq, dotProduct, ← Finset.mul_sum]; simp_rw [← sq]

private lemma sum_sq_mul_sq_le_inf {ι : Type*} [Fintype ι] {b d : ι → ℝ} {ζ : ℝ}
    (hb : ∀ j, 0 < b j) (hinf : ∀ j, |d j| ≤ ζ) :
    ∑ j, b j ^ 2 * d j ^ 2 ≤ (ζ * ∑ j, b j) ^ 2 := by
  have hb_le : ∑ j, b j * b j ≤ (∑ j, b j) ^ 2 := by
    calc ∑ j, b j * b j ≤ ∑ j, b j * (∑ k, b k) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ ↦ (hb k).le) (Finset.mem_univ j))
            (hb j).le
      _ = (∑ j, b j) ^ 2 := by rw [← Finset.sum_mul, sq]
  calc ∑ j, b j ^ 2 * d j ^ 2 ≤ ∑ j, ζ ^ 2 * (b j * b j) :=
        Finset.sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left (by
          simpa [sq_abs] using sq_le_sq' (by linarith [hinf j, abs_nonneg (d j)]) (hinf j))
          (sq_nonneg _)).trans_eq (by ring)
    _ = ζ ^ 2 * ∑ j, b j * b j := (Finset.mul_sum _ _ _).symm
    _ ≤ (ζ * ∑ j, b j) ^ 2 := (mul_le_mul_of_nonneg_left hb_le (sq_nonneg ζ)).trans_eq (by ring)

/-- Complementarity measure of constant starting vectors `(ζ e, ζ e)` equals `ζ ^ 2`. -/
theorem dualityMeasure_const {n m : ℕ} [Nonempty (Fin n ⊕ Fin m)] (ζ : ℝ) :
    dualityMeasure (fun _ : Fin n ⊕ Fin m ↦ ζ) (fun _ ↦ ζ) = ζ ^ 2 := by
  rw [dualityMeasure_eq_div, dotProduct]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
  have hnm : ((n + m : ℕ) : ℝ) ≠ 0 := by
    rw [← Fintype.card_fin n, ← Fintype.card_fin m, ← Fintype.card_sum]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Generalized Wright Lemma 6.3 replacing ray orthogonality with ray nonnegativity
`0 ≤ (x - ν x⁰ - (1 - ν) x*) ⬝ᵥ (s - ν s⁰ - (1 - ν) s*)` (`MinMax.tex:2540`). -/
theorem wright_lemma_6_3_nonneg {ι : Type*} [Fintype ι]
    {x x0 xStar s s0 sStar : ι → ℝ} {ν beta min0 max0 optL1 : ℝ}
    (hRay : 0 ≤ (x - ν • x0 - (1 - ν) • xStar) ⬝ᵥ (s - ν • s0 - (1 - ν) • sStar))
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνμ : ν ≤ beta * (compMeasure x s / compMeasure x0 s0))
    (hmu0 : 0 < compMeasure x0 s0) (hmin0 : 0 < min0)
    (hxs : ∀ j, 0 < x j ∧ 0 < s j)
    (h0 : ∀ j, min0 ≤ x0 j ∧ min0 ≤ s0 j ∧ x0 j ≤ max0 ∧ s0 j ≤ max0)
    (hStar : ∀ j, 0 ≤ xStar j ∧ 0 ≤ sStar j)
    (hcompStar : xStar ⬝ᵥ sStar = 0) (hoptL1 : ∑ j, (xStar j + sStar j) ≤ optL1) :
    ν * (∑ j, x j + ∑ j, s j) ≤
      wrightC1 beta (Fintype.card ι) min0 max0 (compMeasure x0 s0) optL1 * compMeasure x s := by
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν1
  have hexpand : (x - ν • x0 - (1 - ν) • xStar) ⬝ᵥ (s - ν • s0 - (1 - ν) • sStar) =
      x ⬝ᵥ s - ν * (x ⬝ᵥ s0 + x0 ⬝ᵥ s) - (1 - ν) * (x ⬝ᵥ sStar + xStar ⬝ᵥ s) +
        ν ^ 2 * (x0 ⬝ᵥ s0) + ν * (1 - ν) * (x0 ⬝ᵥ sStar + xStar ⬝ᵥ s0) +
        (1 - ν) ^ 2 * (xStar ⬝ᵥ sStar) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [hexpand, hcompStar, mul_zero, add_zero] at hRay
  have hcross_nn : 0 ≤ (1 - ν) * (x ⬝ᵥ sStar + xStar ⬝ᵥ s) := mul_nonneg h1ν
    (add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hxs j).1.le (hStar j).2)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hStar j).1 (hxs j).2.le))
  have h_lhs : min0 * (ν * (∑ j, x j + ∑ j, s j)) ≤ ν * (x ⬝ᵥ s0 + x0 ⬝ᵥ s) := by
    have hxs0 : min0 * ∑ j, x j ≤ x ⬝ᵥ s0 := by
      rw [Finset.mul_sum, dotProduct]; exact Finset.sum_le_sum fun j _ ↦
        (mul_le_mul_of_nonneg_right (h0 j).2.1 (hxs j).1.le).trans_eq (mul_comm _ _)
    have hx0s : min0 * ∑ j, s j ≤ x0 ⬝ᵥ s := by
      rw [Finset.mul_sum, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h0 j).1 (hxs j).2.le
    calc min0 * (ν * (∑ j, x j + ∑ j, s j)) = ν * (min0 * ∑ j, x j + min0 * ∑ j, s j) := by ring
      _ ≤ ν * (x ⬝ᵥ s0 + x0 ⬝ᵥ s) := mul_le_mul_of_nonneg_left (add_le_add hxs0 hx0s) hν0
  have hcard_ne : Fintype.card ι ≠ 0 := fun hzero ↦ by simp [compMeasure_def, hzero] at hmu0
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_ne)
  have hxs_eq := (compMeasure_mul_card_poly x s).symm
  have hx0s0_eq := (compMeasure_mul_card_poly x0 s0).symm
  have hterm2 : ν ^ 2 * (x0 ⬝ᵥ s0) ≤ beta * (Fintype.card ι : ℝ) * compMeasure x s := by
    calc ν ^ 2 * (x0 ⬝ᵥ s0) ≤ ν * (x0 ⬝ᵥ s0) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by rw [hx0s0_eq]; positivity)
      _ ≤ (beta * (compMeasure x s / compMeasure x0 s0)) *
          ((Fintype.card ι : ℝ) * compMeasure x0 s0) := by
          rw [hx0s0_eq]; exact mul_le_mul_of_nonneg_right hνμ (mul_nonneg hN_pos.le hmu0.le)
      _ = beta * (Fintype.card ι : ℝ) * compMeasure x s := by have := hmu0.ne'; field_simp
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard_ne)
  have hmax0_pos : 0 < max0 := lt_of_lt_of_le hmin0 ((h0 j₀).1.trans (h0 j₀).2.2.1)
  have hterm3 : ν * (1 - ν) * (x0 ⬝ᵥ sStar + xStar ⬝ᵥ s0) ≤
      beta * (max0 / compMeasure x0 s0) * optL1 * compMeasure x s := by
    have hstar_bd : x0 ⬝ᵥ sStar + xStar ⬝ᵥ s0 ≤ max0 * optL1 := by
      have h1 : x0 ⬝ᵥ sStar + xStar ⬝ᵥ s0 = ∑ j, (x0 j * sStar j + xStar j * s0 j) := by
        simp only [dotProduct, Finset.sum_add_distrib]
      have h2 : ∑ j, (x0 j * sStar j + xStar j * s0 j) ≤ max0 * ∑ j, (xStar j + sStar j) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        linarith [mul_le_mul_of_nonneg_right (h0 j).2.2.1 (hStar j).2,
          mul_le_mul_of_nonneg_left (h0 j).2.2.2 (hStar j).1]
      exact h1.trans_le (h2.trans (mul_le_mul_of_nonneg_left hoptL1 hmax0_pos.le))
    have hopt_nn : 0 ≤ optL1 :=
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (hStar j).1 (hStar j).2).trans hoptL1
    have hν_1ν := ((mul_le_mul_of_nonneg_left (by linarith : 1 - ν ≤ 1) hν0).trans_eq
      (mul_one ν)).trans hνμ
    exact (mul_le_mul_of_nonneg_left hstar_bd (mul_nonneg hν0 h1ν)).trans
      ((mul_le_mul_of_nonneg_right hν_1ν (mul_nonneg hmax0_pos.le hopt_nn)).trans_eq (by ring))
  rw [wrightC1_def, div_mul_eq_mul_div, le_div_iff₀ hmin0]; linarith

private lemma scaled_step_bounds_of_ray_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {z z0 zStar s s0 sStar dz ds : ι → ℝ} {ν σ γ B : ℝ}
    (hRay : 0 ≤ (dz + ν • (z0 - zStar)) ⬝ᵥ (ds + ν • (s0 - sStar)))
    (hcomp_lin : ∀ k, s k * dz k + z k * ds k = σ * compMeasure z s - z k * s k)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hxs : ∀ k, 0 < z k ∧ 0 < s k)
    (hcomp : ∀ k, γ * compMeasure z s ≤ z k * s k)
    (hpq : vecNorm (fun k ↦ ν * Real.sqrt (s k / z k) * (z0 k - zStar k)) +
      vecNorm (fun k ↦ ν * Real.sqrt (z k / s k) * (s0 k - sStar k)) ≤
      B * Real.sqrt (compMeasure z s)) :
    let C : ℝ := 2 * B + (Fintype.card ι : ℝ) / Real.sqrt γ
    vecNorm (fun k ↦ Real.sqrt (s k / z k) * dz k) ≤ C * Real.sqrt (compMeasure z s) ∧
      vecNorm (fun k ↦ Real.sqrt (z k / s k) * ds k) ≤ C * Real.sqrt (compMeasure z s) ∧
      (∀ k, |dz k * ds k| ≤ C ^ 2 * compMeasure z s) ∧
      |dz ⬝ᵥ ds| ≤ C ^ 2 * compMeasure z s := by
  intro C; set μ := compMeasure z s
  have hμ_pos := compMeasure_pos (fun k ↦ (hxs k).1) (fun k ↦ (hxs k).2)
  set u : ι → ℝ := fun k ↦ Real.sqrt (s k / z k) * dz k
  set v : ι → ℝ := fun k ↦ Real.sqrt (z k / s k) * ds k
  set pVec : ι → ℝ := fun k ↦ ν * Real.sqrt (s k / z k) * (z0 k - zStar k)
  set qVec : ι → ℝ := fun k ↦ ν * Real.sqrt (z k / s k) * (s0 k - sStar k)
  set u' : ι → ℝ := u + pVec; set v' : ι → ℝ := v + qVec
  have hsqrt_prod : ∀ k, Real.sqrt (s k / z k) * Real.sqrt (z k / s k) = 1 := fun k ↦ by
    have := (hxs k).1.ne'; have := (hxs k).2.ne'
    rw [← Real.sqrt_mul (div_nonneg (hxs k).2.le (hxs k).1.le),
      show (s k / z k) * (z k / s k) = 1 by field_simp, Real.sqrt_one]
  have hdot_uv'_nn : 0 ≤ u' ⬝ᵥ v' := by
    have hdot_eq : u' ⬝ᵥ v' = (dz + ν • (z0 - zStar)) ⬝ᵥ (ds + ν • (s0 - sStar)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [u', v', u, v, pVec, qVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination ((dz k + ν * (z0 k - zStar k)) * (ds k + ν * (s0 k - sStar k))) *
        hsqrt_prod k
    exact hdot_eq ▸ hRay
  have hpyth : vecNorm u' ^ 2 + vecNorm v' ^ 2 ≤ vecNorm (u' + v') ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq, vecNorm_sq, add_dotProduct u' v' (u' + v'),
      dotProduct_add u' u' v', dotProduct_add v' u' v', dotProduct_comm v' u']; linarith
  have hu'_le : vecNorm u' ≤ vecNorm (u' + v') :=
    le_of_sq_le_sq (by linarith [sq_nonneg (vecNorm v')]) (vecNorm_nonneg (u' + v'))
  have hv'_le : vecNorm v' ≤ vecNorm (u' + v') :=
    le_of_sq_le_sq (by linarith [sq_nonneg (vecNorm u')]) (vecNorm_nonneg (u' + v'))
  have huv_le : vecNorm (u + v) ≤ ((Fintype.card ι : ℝ) / Real.sqrt γ) * Real.sqrt μ := by
    have hterm : ∀ k, (u k + v k) ^ 2 = σ ^ 2 * μ ^ 2 / (z k * s k) - 2 * σ * μ + z k * s k :=
      fun k ↦ by
        have hzk := (hxs k).1; have hsk := (hxs k).2; have := hzk.ne'; have := hsk.ne'
        have hcalc : (u k + v k) ^ 2 = (s k * dz k + z k * ds k) ^ 2 / (z k * s k) := by
          calc (u k + v k) ^ 2 = Real.sqrt (s k / z k) ^ 2 * dz k ^ 2 +
                2 * (Real.sqrt (s k / z k) * Real.sqrt (z k / s k)) * (dz k * ds k) +
                Real.sqrt (z k / s k) ^ 2 * ds k ^ 2 := by simp only [u, v]; ring
            _ = (s k * dz k + z k * ds k) ^ 2 / (z k * s k) := by
                rw [Real.sq_sqrt (div_nonneg hsk.le hzk.le),
                  Real.sq_sqrt (div_nonneg hzk.le hsk.le), hsqrt_prod k]; field_simp; ring
        rw [hcalc, hcomp_lin k]; field_simp; ring
    have hsum_uv_sq : vecNorm (u + v) ^ 2 ≤ ((Fintype.card ι : ℝ) / γ) * μ := by
      rw [vecNorm_sq, dotProduct]; simp only [Pi.add_apply]
      simp_rw [← sq, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hinv_le : ∑ k, σ ^ 2 * μ ^ 2 / (z k * s k) ≤
          (Fintype.card ι : ℝ) * (σ ^ 2 * μ ^ 2 / (γ * μ)) := by
        rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun k _ ↦
          div_le_div_of_nonneg_left (by positivity) (mul_pos hγ0 hμ_pos) (hcomp k)
      have hxs_sum : ∑ k, z k * s k = (Fintype.card ι : ℝ) * μ :=
        (compMeasure_mul_card_poly z s).symm
      have hpoly : σ ^ 2 / γ - 2 * σ + 1 ≤ 1 / γ := by
        rw [← sub_nonneg, show 1 / γ - (σ ^ 2 / γ - 2 * σ + 1) =
          ((1 - σ) * (1 + σ - γ) + γ * σ) / γ by have := hγ0.ne'; field_simp; ring]
        exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hσ1) (by linarith))
          (mul_nonneg hγ0.le hσ0)) hγ0.le
      calc ∑ k, σ ^ 2 * μ ^ 2 / (z k * s k) - (Fintype.card ι : ℝ) * (2 * σ * μ) + ∑ k, z k * s k
          ≤ (σ ^ 2 / γ - 2 * σ + 1) * ((Fintype.card ι : ℝ) * μ) := by
              have := hμ_pos.ne'; linarith [show (Fintype.card ι : ℝ) * (σ ^ 2 * μ ^ 2 / (γ * μ)) -
                (Fintype.card ι : ℝ) * (2 * σ * μ) + (Fintype.card ι : ℝ) * μ =
                (σ ^ 2 / γ - 2 * σ + 1) * ((Fintype.card ι : ℝ) * μ) by field_simp]
        _ ≤ ((Fintype.card ι : ℝ) / γ) * μ := by
              calc _ ≤ (1 / γ) * ((Fintype.card ι : ℝ) * μ) := by gcongr
                _ = ((Fintype.card ι : ℝ) / γ) * μ := by ring
    have hN_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    have hN_le_sq : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, div_pow, Real.sq_sqrt hγ0.le, Real.sq_sqrt hμ_pos.le]
    exact hsum_uv_sq.trans (by gcongr)
  have hu'_tri : vecNorm (u' + v') ≤ vecNorm (u + v) + (vecNorm pVec + vecNorm qVec) := by
    rw [show u' + v' = (u + v) + (pVec + qVec) by ext k; simp only [u', v', Pi.add_apply]; ring]
    exact (vecNorm_add_le _ _).trans (by linarith [vecNorm_add_le pVec qVec])
  have htri_le : ∀ a a' b : ι → ℝ, a = a' + (-b) → vecNorm a ≤ vecNorm a' + vecNorm b :=
    fun a a' b hab ↦ by rw [hab, ← vecNorm_neg b]; exact vecNorm_add_le a' (-b)
  have hu_le : vecNorm u ≤ C * Real.sqrt μ := by
    have h1 := htri_le u u' pVec (by ext k; simp only [u', Pi.add_apply, Pi.neg_apply]; ring)
    have := vecNorm_nonneg qVec
    change _ ≤ (2 * B + (Fintype.card ι : ℝ) / Real.sqrt γ) * Real.sqrt μ; linarith
  have hv_le : vecNorm v ≤ C * Real.sqrt μ := by
    have h1 := htri_le v v' qVec (by ext k; simp only [v', Pi.add_apply, Pi.neg_apply]; ring)
    have := vecNorm_nonneg pVec
    change _ ≤ (2 * B + (Fintype.card ι : ℝ) / Real.sqrt γ) * Real.sqrt μ; linarith
  have huv_prod : vecNorm u * vecNorm v ≤ C ^ 2 * μ :=
    (mul_le_mul hu_le hv_le (vecNorm_nonneg v) ((vecNorm_nonneg u).trans hu_le)).trans_eq
      (by rw [mul_mul_mul_comm, Real.mul_self_sqrt hμ_pos.le, sq])
  have hdzds_eq : ∀ k, dz k * ds k = u k * v k := fun k ↦ by
    calc dz k * ds k = (Real.sqrt (s k / z k) * Real.sqrt (z k / s k)) * (dz k * ds k) := by
          rw [hsqrt_prod k, one_mul]
      _ = u k * v k := by simp only [u, v]; ring
  have hmul : ∀ k, |dz k * ds k| ≤ C ^ 2 * μ := fun k ↦ by
    rw [hdzds_eq k, abs_mul]
    exact (mul_le_mul (abs_coord_le_vecNorm_poly u k) (abs_coord_le_vecNorm_poly v k)
      (abs_nonneg _) (vecNorm_nonneg u)).trans huv_prod
  have hdot : |dz ⬝ᵥ ds| ≤ C ^ 2 * μ := by
    have heq : dz ⬝ᵥ ds = u ⬝ᵥ v := Finset.sum_congr rfl fun k _ ↦ hdzds_eq k
    have h1 : (u ⬝ᵥ v) ^ 2 ≤ vecNorm u ^ 2 * vecNorm v ^ 2 := by
      rw [vecNorm_sq, vecNorm_sq]
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hcs : |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))]
      exact Real.sqrt_le_sqrt (h1.trans_eq (mul_pow _ _ 2).symm)
    rw [heq]; exact hcs.trans huv_prod
  exact ⟨hu_le, hv_le, hmul, hdot⟩

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma kkt_blocks_of_ipmHatF_eq_zero {zStar : Fin n ⊕ Fin m → ℝ}
    {lamStar : Fin p ⊕ Fin q → ℝ} {sStar : Fin n ⊕ Fin m → ℝ}
    (hKKT : P.ipmHatF zStar lamStar sStar = 0) :
    P.hatQ *ᵥ zStar + P.hatC + P.hatAT *ᵥ lamStar - sStar = 0 ∧
      P.jointA *ᵥ zStar = P.jointB ∧ zStar ⬝ᵥ sStar = 0 := by
  rw [P.ipmHatF_def] at hKKT
  refine ⟨funext fun k ↦ congrFun hKKT (Sum.inl k),
    sub_eq_zero.mp (funext fun j ↦ congrFun hKKT (Sum.inr (Sum.inl j))), ?_⟩
  rw [dotProduct]; exact Finset.sum_eq_zero fun k _ ↦ congrFun hKKT (Sum.inr (Sum.inr k))

private lemma ray_dotProduct_nonneg_of_residuals (hAI : P.AI = 0)
    {z z0 zStar s s0 sStar : Fin n ⊕ Fin m → ℝ} {lam lam0 lamStar : Fin p ⊕ Fin q → ℝ}
    {ν : ℝ} (hResB : P.residualB z = ν • P.residualB z0)
    (hResC : P.residualC z lam s = ν • P.residualC z0 lam0 s0)
    (hKKT : P.ipmHatF zStar lamStar sStar = 0) :
    0 ≤ (z - ν • z0 - (1 - ν) • zStar) ⬝ᵥ (s - ν • s0 - (1 - ν) • sStar) := by
  obtain ⟨hQStar, hAStar, _⟩ := P.kkt_blocks_of_ipmHatF_eq_zero hKKT
  have hA : P.jointA *ᵥ (z - ν • z0 - (1 - ν) • zStar) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]; ext j
    have hjB := congrFun hResB j; have hjS := congrFun hAStar j
    simp only [residualB_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hjB ⊢
    rw [hjS]; linear_combination hjB
  have hQ : P.hatQ *ᵥ (z - ν • z0 - (1 - ν) • zStar) +
      P.hatAT *ᵥ (lam - ν • lam0 - (1 - ν) • lamStar) -
      (s - ν • s0 - (1 - ν) • sStar) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]; ext k
    have hkC := congrFun hResC k; have hkS := congrFun hQStar k
    simp only [residualC_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hkC hkS ⊢
    linear_combination hkC - (1 - ν) * hkS
  exact P.dotProduct_nonneg_of_homog_of_AI_eq_zero hAI hA hQ

/-- **Appendix C `(E1)`** (`MinMax.tex:2536-2540`): when `A_I = 0`, any iterate `(z, λ, s)` with
`(r_b, r_c) = ν (r_b⁰, r_c⁰)` and `ν ≤ β μ / μ₀` satisfies the `ℓ₁` bound
`ν ‖(z, s)‖₁ ≤ C₁ μ` with Wright's constant `C₁ = wrightC1`. -/
theorem appendixC_E1_bound (hAI : P.AI = 0)
    {z z0 zStar s s0 sStar : Fin n ⊕ Fin m → ℝ} {lam lam0 lamStar : Fin p ⊕ Fin q → ℝ}
    {ν beta min0 max0 optL1 : ℝ}
    (hResB : P.residualB z = ν • P.residualB z0)
    (hResC : P.residualC z lam s = ν • P.residualC z0 lam0 s0)
    (hKKT : P.ipmHatF zStar lamStar sStar = 0) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνμ : ν ≤ beta * (dualityMeasure z s / dualityMeasure z0 s0))
    (hmin0 : 0 < min0) (hxs : ∀ k, 0 < z k ∧ 0 < s k)
    (h0 : ∀ k, min0 ≤ z0 k ∧ min0 ≤ s0 k ∧ z0 k ≤ max0 ∧ s0 k ≤ max0)
    (hStar : ∀ k, 0 ≤ zStar k ∧ 0 ≤ sStar k) (hoptL1 : ∑ k, (zStar k + sStar k) ≤ optL1) :
    ν * (∑ k, z k + ∑ k, s k) ≤
      wrightC1 beta (n + m) min0 max0 (dualityMeasure z0 s0) optL1 * dualityMeasure z s := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hmu0 := dualityMeasure_pos (fun k ↦ lt_of_lt_of_le hmin0 (h0 k).1)
    (fun k ↦ lt_of_lt_of_le hmin0 (h0 k).2.1)
  have hW := wright_lemma_6_3_nonneg (P.ray_dotProduct_nonneg_of_residuals hAI hResB hResC hKKT)
    hν0 hν1 hνμ hmu0 hmin0 hxs h0 hStar (P.kkt_blocks_of_ipmHatF_eq_zero hKKT).2.2 hoptL1
  rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    ← dualityMeasure_eq_compMeasure, ← dualityMeasure_eq_compMeasure] at hW

/-- **Appendix C `(E2)`** (`MinMax.tex:2541-2545`): for the box starting point `(ζ e, 0, ζ e)`
with `ζ ≥ ‖(z*, s*)‖₂` and `β ≥ 1`, `ζ ν ‖(z, s)‖₁ ≤ 4 β (n + m) μ`. -/
theorem appendixC_E2_bound (hAI : P.AI = 0)
    {z zStar s sStar : Fin n ⊕ Fin m → ℝ} {lam lam0 lamStar : Fin p ⊕ Fin q → ℝ}
    {ν beta ζ : ℝ}
    (hResB : P.residualB z = ν • P.residualB (fun _ ↦ ζ))
    (hResC : P.residualC z lam s = ν • P.residualC (fun _ ↦ ζ) lam0 (fun _ ↦ ζ))
    (hKKT : P.ipmHatF zStar lamStar sStar = 0)
    (hζ : 0 < ζ) (hβ : 1 ≤ beta) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνμ : ν ≤ beta * (dualityMeasure z s /
      dualityMeasure (fun _ : Fin n ⊕ Fin m ↦ ζ) (fun _ ↦ ζ)))
    (hxs : ∀ k, 0 < z k ∧ 0 < s k) (hStar : ∀ k, 0 ≤ zStar k ∧ 0 ≤ sStar k)
    (hStarNorm : vecNorm (Sum.elim zStar sStar) ≤ ζ) :
    ζ * ν * (∑ k, z k + ∑ k, s k) ≤ 4 * beta * ((n + m : ℕ) : ℝ) * dualityMeasure z s := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hoptL1 : ∑ k, (zStar k + sStar k) ≤ 2 * ((n + m : ℕ) : ℝ) * ζ := by
    calc ∑ k, (zStar k + sStar k) ≤ ∑ _k : Fin n ⊕ Fin m, 2 * ζ := Finset.sum_le_sum fun k _ ↦ by
          have hz := (le_abs_self _).trans
            ((abs_coord_le_vecNorm_poly _ (Sum.inl k)).trans hStarNorm)
          have hs := (le_abs_self _).trans
            ((abs_coord_le_vecNorm_poly _ (Sum.inr k)).trans hStarNorm)
          simp only [Sum.elim_inl, Sum.elim_inr] at hz hs; linarith
      _ = 2 * ((n + m : ℕ) : ℝ) * ζ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul]; ring
  have hE1 := P.appendixC_E1_bound hAI hResB hResC hKKT hν0 hν1 hνμ hζ hxs
    (fun _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩) hStar hoptL1
  rw [dualityMeasure_const] at hE1
  have hμ_nn := dualityMeasure_nonneg (fun k ↦ (hxs k).1.le) (fun k ↦ (hxs k).2.le)
  have hC1_eq : ζ * wrightC1 beta (n + m) ζ ζ (ζ ^ 2) (2 * ((n + m : ℕ) : ℝ) * ζ) =
      (3 * beta + 1) * ((n + m : ℕ) : ℝ) := by
    rw [wrightC1_def]; have := hζ.ne'; field_simp; ring
  have h1 : (3 * beta + 1) * ((n + m : ℕ) : ℝ) ≤ 4 * beta * ((n + m : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  calc ζ * ν * (∑ k, z k + ∑ k, s k) = ζ * (ν * (∑ k, z k + ∑ k, s k)) := by ring
    _ ≤ (3 * beta + 1) * ((n + m : ℕ) : ℝ) * dualityMeasure z s := by
        calc _ ≤ ζ * (wrightC1 beta (n + m) ζ ζ (ζ ^ 2) (2 * ((n + m : ℕ) : ℝ) * ζ) *
              dualityMeasure z s) := mul_le_mul_of_nonneg_left hE1 hζ.le
          _ = (3 * beta + 1) * ((n + m : ℕ) : ℝ) * dualityMeasure z s := by rw [← mul_assoc, hC1_eq]
    _ ≤ 4 * beta * ((n + m : ℕ) : ℝ) * dualityMeasure z s := mul_le_mul_of_nonneg_right h1 hμ_nn

private lemma newton_ray_dotProduct_nonneg (hAI : P.AI = 0)
    {z z0 zStar s s0 sStar dz ds : Fin n ⊕ Fin m → ℝ}
    {lam lam0 lamStar dlam : Fin p ⊕ Fin q → ℝ} {σ ν : ℝ}
    (hstep : P.IsIPMNewtonStep z lam s σ dz dlam ds)
    (hResB : P.residualB z = ν • P.residualB z0)
    (hResC : P.residualC z lam s = ν • P.residualC z0 lam0 s0)
    (hKKT : P.ipmHatF zStar lamStar sStar = 0) :
    0 ≤ (dz + ν • (z0 - zStar)) ⬝ᵥ (ds + ν • (s0 - sStar)) := by
  obtain ⟨hQStar, hAStar, _⟩ := P.kkt_blocks_of_ipmHatF_eq_zero hKKT
  have hNewt := P.isIPMNewtonStep_iff.mp hstep
  have hA : P.jointA *ᵥ (dz + ν • (z0 - zStar)) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]; ext j
    have hjN := congrFun hNewt.2.1 j; have hjB := congrFun hResB j; have hjS := congrFun hAStar j
    simp only [residualB_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
      smul_eq_mul, Pi.zero_apply] at hjN hjB ⊢
    rw [hjN, hjB, hjS]; ring
  have hQ : P.hatQ *ᵥ (dz + ν • (z0 - zStar)) +
      P.hatAT *ᵥ (dlam + ν • (lam0 - lamStar)) - (ds + ν • (s0 - sStar)) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]; ext k
    have hkN := congrFun hNewt.1 k; have hkC := congrFun hResC k; have hkS := congrFun hQStar k
    simp only [residualC_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, Pi.zero_apply] at hkN hkC hkS ⊢
    linear_combination hkN - hkC - ν * hkS
  exact P.dotProduct_nonneg_of_homog_of_AI_eq_zero hAI hA hQ

private lemma appendixC_N_core (hAI : P.AI = 0)
    {z z0 zStar s s0 sStar dz ds : Fin n ⊕ Fin m → ℝ}
    {lam lam0 lamStar dlam : Fin p ⊕ Fin q → ℝ} {ν σ gammaUnder B : ℝ}
    (hstep : P.IsIPMNewtonStep z lam s σ dz dlam ds)
    (hResB : P.residualB z = ν • P.residualB z0)
    (hResC : P.residualC z lam s = ν • P.residualC z0 lam0 s0)
    (hKKT : P.ipmHatF zStar lamStar sStar = 0)
    (hγ0 : 0 < gammaUnder) (hγ1 : gammaUnder ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hxs : ∀ k, 0 < z k ∧ 0 < s k) (hcomp : ∀ k, gammaUnder * dualityMeasure z s ≤ z k * s k)
    (hpq : vecNorm (fun k ↦ ν * Real.sqrt (s k / z k) * (z0 k - zStar k)) +
      vecNorm (fun k ↦ ν * Real.sqrt (z k / s k) * (s0 k - sStar k)) ≤
      B * Real.sqrt (dualityMeasure z s)) :
    let C : ℝ := 2 * B + ((n + m : ℕ) : ℝ) / Real.sqrt gammaUnder
    vecNorm (fun k ↦ Real.sqrt (s k / z k) * dz k) ≤ C * Real.sqrt (dualityMeasure z s) ∧
      vecNorm (fun k ↦ Real.sqrt (z k / s k) * ds k) ≤ C * Real.sqrt (dualityMeasure z s) ∧
      (∀ k, |dz k * ds k| ≤ C ^ 2 * dualityMeasure z s) ∧
      |dz ⬝ᵥ ds| ≤ C ^ 2 * dualityMeasure z s := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
    ← dualityMeasure_eq_compMeasure] using scaled_step_bounds_of_ray_nonneg
    (P.newton_ray_dotProduct_nonneg hAI hstep hResB hResC hKKT)
    (fun k ↦ (P.isIPMNewtonStep_iff.mp hstep).2.2 k) hγ0 hγ1 hσ0 hσ1 hxs hcomp hpq

/-- **Appendix C `(N1)`** (`MinMax.tex:2556-2560`): scaled Newton-direction `ℓ₂` norm bounds
`‖D⁻¹ Δz‖ ≤ C₂ √μ`, `‖D Δs‖ ≤ C₂ √μ`, and second-order bounds using `C₂ = wrightC2`. -/
theorem appendixC_N1_bound (hAI : P.AI = 0)
    {z z0 zStar s s0 sStar dz ds : Fin n ⊕ Fin m → ℝ}
    {lam lam0 lamStar dlam : Fin p ⊕ Fin q → ℝ}
    {ν σ gammaUnder C1 maxDist : ℝ}
    (hstep : P.IsIPMNewtonStep z lam s σ dz dlam ds)
    (hResB : P.residualB z = ν • P.residualB z0)
    (hResC : P.residualC z lam s = ν • P.residualC z0 lam0 s0)
    (hKKT : P.ipmHatF zStar lamStar sStar = 0)
    (hγ0 : 0 < gammaUnder) (hγ1 : gammaUnder ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hxs : ∀ k, 0 < z k ∧ 0 < s k) (hcomp : ∀ k, gammaUnder * dualityMeasure z s ≤ z k * s k)
    (hray : ν * (∑ k, z k + ∑ k, s k) ≤ C1 * dualityMeasure z s) (hν : 0 ≤ ν)
    (hz0 : vecNorm (z0 - zStar) ≤ maxDist) (hs0 : vecNorm (s0 - sStar) ≤ maxDist) :
    vecNorm (fun k ↦ Real.sqrt (s k / z k) * dz k) ≤
        wrightC2 C1 gammaUnder maxDist (n + m) * Real.sqrt (dualityMeasure z s) ∧
      vecNorm (fun k ↦ Real.sqrt (z k / s k) * ds k) ≤
        wrightC2 C1 gammaUnder maxDist (n + m) * Real.sqrt (dualityMeasure z s) ∧
      (∀ k, |dz k * ds k| ≤ wrightC2 C1 gammaUnder maxDist (n + m) ^ 2 * dualityMeasure z s) ∧
      |dz ⬝ᵥ ds| ≤ wrightC2 C1 gammaUnder maxDist (n + m) ^ 2 * dualityMeasure z s := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hμ_pos := dualityMeasure_pos (fun k ↦ (hxs k).1) (fun k ↦ (hxs k).2)
  have hmaxDist : 0 ≤ maxDist := (vecNorm_nonneg _).trans hz0
  have hp_le := (scaled_vecNorm_le_of_sum_sq hxs hcomp hγ0 hμ_pos hν
    (mul_nonneg (Finset.sum_nonneg fun k _ ↦ (hxs k).2.le) (vecNorm_nonneg _))
    (sum_sq_mul_sq_le_vecNorm (d := z0 - zStar) fun k ↦ (hxs k).2)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz0
      (Finset.sum_nonneg fun k _ ↦ (hxs k).2.le)) hν) (Real.sqrt_nonneg _))
  have hq_le := (scaled_vecNorm_le_of_sum_sq (fun k ↦ ⟨(hxs k).2, (hxs k).1⟩)
    (fun k ↦ by simpa only [mul_comm] using hcomp k) hγ0 hμ_pos hν
    (mul_nonneg (Finset.sum_nonneg fun k _ ↦ (hxs k).1.le) (vecNorm_nonneg _))
    (sum_sq_mul_sq_le_vecNorm (d := s0 - sStar) fun k ↦ (hxs k).1)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs0
      (Finset.sum_nonneg fun k _ ↦ (hxs k).1.le)) hν) (Real.sqrt_nonneg _))
  have hpq_le : vecNorm (fun k ↦ ν * Real.sqrt (s k / z k) * (z0 k - zStar k)) +
      vecNorm (fun k ↦ ν * Real.sqrt (z k / s k) * (s0 k - sStar k)) ≤
      (C1 / Real.sqrt gammaUnder) * maxDist * Real.sqrt (dualityMeasure z s) := by
    calc _ ≤ (ν * (∑ k, z k + ∑ k, s k)) * maxDist / Real.sqrt (gammaUnder * dualityMeasure z s) :=
          (add_le_add hp_le hq_le).trans_eq (by ring)
      _ ≤ (C1 * maxDist) * dualityMeasure z s / Real.sqrt (gammaUnder * dualityMeasure z s) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hray hmaxDist)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)
      _ = (C1 / Real.sqrt gammaUnder) * maxDist * Real.sqrt (dualityMeasure z s) := by
          rw [div_sqrt_mul_mu_eq hγ0 hμ_pos]; ring
  have hmain := P.appendixC_N_core hAI hstep hResB hResC hKKT hγ0 hγ1 hσ0 hσ1 hxs hcomp hpq_le
  rwa [show 2 * ((C1 / Real.sqrt gammaUnder) * maxDist) +
      ((n + m : ℕ) : ℝ) / Real.sqrt gammaUnder =
      wrightC2 C1 gammaUnder maxDist (n + m) by rw [wrightC2_def]; push_cast; ring] at hmain

/-- Dimension-independent constant `ω = (8 β + 1) / √γ̲` in Appendix C `(N2)`. -/
@[expose] noncomputable def polyOmega (gammaUnder beta : ℝ) : ℝ :=
  (8 * beta + 1) / Real.sqrt gammaUnder

theorem polyOmega_def (gammaUnder beta : ℝ) :
    polyOmega gammaUnder beta = (8 * beta + 1) / Real.sqrt gammaUnder := rfl

theorem polyOmega_pos {gammaUnder beta : ℝ} (hγ : 0 < gammaUnder) (hβ : 0 ≤ beta) :
    0 < polyOmega gammaUnder beta := by
  rw [polyOmega_def]; exact div_pos (by linarith) (Real.sqrt_pos.mpr hγ)

/-- **Appendix C `(N2)`** (`MinMax.tex:2561-2564`): for the box starting point `(ζ e, 0, ζ e)`
with `ζ ≥ ‖(z*, s*)‖₂` and `β ≥ 1`, using the `ℓ_∞` bound `|ζ - z*_k|, |ζ - s*_k| ≤ ζ` gives
the sharp `O(n + m)` scaled Newton-direction bounds with constant `polyOmega γ̲ β` independent
of `n, m, p, q, ζ, ε`. -/
theorem appendixC_N2_bound (hAI : P.AI = 0)
    {z zStar s sStar dz ds : Fin n ⊕ Fin m → ℝ}
    {lam lam0 lamStar dlam : Fin p ⊕ Fin q → ℝ}
    {ν σ gammaUnder beta ζ : ℝ}
    (hstep : P.IsIPMNewtonStep z lam s σ dz dlam ds)
    (hResB : P.residualB z = ν • P.residualB (fun _ ↦ ζ))
    (hResC : P.residualC z lam s = ν • P.residualC (fun _ ↦ ζ) lam0 (fun _ ↦ ζ))
    (hKKT : P.ipmHatF zStar lamStar sStar = 0)
    (hζ : 0 < ζ) (hβ : 1 ≤ beta) (hγ0 : 0 < gammaUnder) (hγ1 : gammaUnder ≤ 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνμ : ν ≤ beta * (dualityMeasure z s /
      dualityMeasure (fun _ : Fin n ⊕ Fin m ↦ ζ) (fun _ ↦ ζ)))
    (hxs : ∀ k, 0 < z k ∧ 0 < s k) (hcomp : ∀ k, gammaUnder * dualityMeasure z s ≤ z k * s k)
    (hStar : ∀ k, 0 ≤ zStar k ∧ 0 ≤ sStar k)
    (hStarNorm : vecNorm (Sum.elim zStar sStar) ≤ ζ) :
    vecNorm (fun k ↦ Real.sqrt (s k / z k) * dz k) ≤
        polyOmega gammaUnder beta * ((n + m : ℕ) : ℝ) * Real.sqrt (dualityMeasure z s) ∧
      vecNorm (fun k ↦ Real.sqrt (z k / s k) * ds k) ≤
        polyOmega gammaUnder beta * ((n + m : ℕ) : ℝ) * Real.sqrt (dualityMeasure z s) ∧
      (∀ k, |dz k * ds k| ≤
        (polyOmega gammaUnder beta * ((n + m : ℕ) : ℝ)) ^ 2 * dualityMeasure z s) ∧
      |dz ⬝ᵥ ds| ≤
        (polyOmega gammaUnder beta * ((n + m : ℕ) : ℝ)) ^ 2 * dualityMeasure z s := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hμ_pos := dualityMeasure_pos (fun k ↦ (hxs k).1) (fun k ↦ (hxs k).2)
  have hE2 := P.appendixC_E2_bound hAI hResB hResC hKKT hζ hβ hν0 hν1 hνμ hxs hStar hStarNorm
  have hz_inf : ∀ k, |ζ - zStar k| ≤ ζ := fun k ↦ by
    have hz := (le_abs_self _).trans ((abs_coord_le_vecNorm_poly _ (Sum.inl k)).trans hStarNorm)
    simp only [Sum.elim_inl] at hz; exact abs_le.mpr ⟨by linarith, by linarith [(hStar k).1]⟩
  have hs_inf : ∀ k, |ζ - sStar k| ≤ ζ := fun k ↦ by
    have hs := (le_abs_self _).trans ((abs_coord_le_vecNorm_poly _ (Sum.inr k)).trans hStarNorm)
    simp only [Sum.elim_inr] at hs; exact abs_le.mpr ⟨by linarith, by linarith [(hStar k).2]⟩
  have hp_le := scaled_vecNorm_le_of_sum_sq hxs hcomp hγ0 hμ_pos hν0
    (mul_nonneg hζ.le (Finset.sum_nonneg fun k _ ↦ (hxs k).2.le))
    (sum_sq_mul_sq_le_inf (fun k ↦ (hxs k).2) hz_inf)
  have hq_le := scaled_vecNorm_le_of_sum_sq (fun k ↦ ⟨(hxs k).2, (hxs k).1⟩)
    (fun k ↦ by simpa only [mul_comm] using hcomp k) hγ0 hμ_pos hν0
    (mul_nonneg hζ.le (Finset.sum_nonneg fun k _ ↦ (hxs k).1.le))
    (sum_sq_mul_sq_le_inf (fun k ↦ (hxs k).1) hs_inf)
  have hpq_le : vecNorm (fun k ↦ ν * Real.sqrt (s k / z k) * (ζ - zStar k)) +
      vecNorm (fun k ↦ ν * Real.sqrt (z k / s k) * (ζ - sStar k)) ≤
      (4 * beta / Real.sqrt gammaUnder) * ((n + m : ℕ) : ℝ) * Real.sqrt (dualityMeasure z s) := by
    calc _ ≤ (ζ * ν * (∑ k, z k + ∑ k, s k)) / Real.sqrt (gammaUnder * dualityMeasure z s) :=
          (add_le_add hp_le hq_le).trans_eq (by ring)
      _ ≤ (4 * beta * ((n + m : ℕ) : ℝ) * dualityMeasure z s) /
            Real.sqrt (gammaUnder * dualityMeasure z s) := by gcongr
      _ = (4 * beta / Real.sqrt gammaUnder) * ((n + m : ℕ) : ℝ) *
            Real.sqrt (dualityMeasure z s) := by rw [div_sqrt_mul_mu_eq hγ0 hμ_pos]; ring
  have hmain := P.appendixC_N_core hAI hstep hResB hResC hKKT hγ0 hγ1 hσ0 hσ1 hxs hcomp hpq_le
  rwa [show 2 * ((4 * beta / Real.sqrt gammaUnder) * ((n + m : ℕ) : ℝ)) +
      ((n + m : ℕ) : ℝ) / Real.sqrt gammaUnder =
      polyOmega gammaUnder beta * ((n + m : ℕ) : ℝ) by rw [polyOmega_def]; ring] at hmain

end AppendixCBounds

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
