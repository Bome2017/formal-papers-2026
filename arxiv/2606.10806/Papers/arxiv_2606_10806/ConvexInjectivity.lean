module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Chen, Xiang Jiang, "Moonshine: An
   Autonomous Mathematical Research Agent Centered on Conjecture Generation", arXiv:2606.10806
   (v1), https://arxiv.org/abs/2606.10806v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10806.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Injectivity Lemma on Convex Sets and First Algebraic Proof for `N = n + 1`

This module formalizes Section 3.2.1 of Xiaoyang Chen and Xiang Jiang, *Moonshine: An Autonomous
Mathematical Research Agent Centered on Conjecture Generation* (`arXiv:2606.10806v1`), proved
under standard Lean axioms.

## Main declarations

* `det_add_mulVec_mul_row`: the rank-one matrix determinant lemma
  `det (I_n + p vᵀ) = 1 + v ⬝ᵥ p`.
* `injective_of_graph_projection_det_ne_zero`: Lemma 3.3, showing that
  `T(y) = L(y, h(y))` is injective on a nonempty open convex set `Ω ⊆ ℝ^n` whenever `h ∈ C^1(Ω)`,
  `L : ℝ^{n+1} → ℝ^n` is linear, and `det DT(y) ≠ 0` on `Ω`.
* `exists_normalized_succ_width`: reduction of a network in `𝓝_{n,n+1}^+` to normalized form
  `y ↦ C y + h(y) w` on `(0, 1)^n` with `h(y) = σ(aᵀ logit(y) + β)`.
* `AffineRidgeSigmoidNet.injective_of_succ_width_algebraic₁`: Theorem 3.2,
  establishing global injectivity of every positive-Jacobian network of width `N = n + 1` via
  Lemma 3.3.

## Source correspondence

* Section 3.2.1 (`arXiv:2606.10806v1`, Lemma 3.3) ->
  `injective_of_graph_projection_det_ne_zero`.
* Section 3.2.1 (`arXiv:2606.10806v1`, Theorem 3.2, first algebraic proof) ->
  `exists_normalized_succ_width`, `AffineRidgeSigmoidNet.injective_of_succ_width_algebraic₁`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_10806

open scoped Matrix

/-! ### Matrix determinant lemma for rank-one updates of the identity -/

/-- **Matrix determinant lemma** for rank-one updates of the identity:
`det (I_n + p vᵀ) = 1 + v ⬝ᵥ p`. -/
theorem det_add_mulVec_mul_row {n : ℕ} (p v : Fin n → ℝ) :
    (1 + Matrix.replicateCol (Fin 1) p * Matrix.replicateRow (Fin 1) v).det =
      1 + dotProduct v p := by
  have h1 : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  have h := Matrix.det_add_replicateCol_mul_replicateRow (ι := Fin 1) h1 p v
  refine h.trans ?_
  simp [Matrix.mul_apply, dotProduct]

/-! ### Linear algebra and calculus helpers for Lemma 3.3 -/

private lemma bijective_toLinearMap_of_det_jacobianMatrix_ne_zero {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hdet : (jacobianMatrix F y).det ≠ 0) :
    Function.Bijective (fderiv ℝ F y).toLinearMap := by
  rw [jacobianMatrix_def, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det] at hdet
  rcases hdet with ⟨u, hu⟩
  let N : Matrix (Fin n) (Fin n) ℝ := (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ)
  have hM : ∀ v, (LinearMap.toMatrix' (fderiv ℝ F y).toLinearMap) *ᵥ v = fderiv ℝ F y v :=
    fun v ↦ by simp
  refine ⟨fun v w hvw ↦ ?_, fun v ↦ ⟨N *ᵥ v, ?_⟩⟩
  · have h1 : LinearMap.toMatrix' (fderiv ℝ F y).toLinearMap *ᵥ v =
        LinearMap.toMatrix' (fderiv ℝ F y).toLinearMap *ᵥ w := by
      simpa [hM] using hvw
    have h2 : (N * LinearMap.toMatrix' (fderiv ℝ F y).toLinearMap) *ᵥ v =
        (N * LinearMap.toMatrix' (fderiv ℝ F y).toLinearMap) *ᵥ w := by
      rw [← Matrix.mulVec_mulVec v N _, ← Matrix.mulVec_mulVec w N _, h1]
    have hNu : N * LinearMap.toMatrix' (fderiv ℝ F y).toLinearMap = 1 := by
      rw [← hu]
      simp [N]
    simpa [hNu] using h2
  · change fderiv ℝ F y (N *ᵥ v) = v
    rw [← hM (N *ᵥ v), Matrix.mulVec_mulVec v _ N, ← hu]
    simp [N]

private lemma range_eq_top_of_graph_det_ne_zero {n : ℕ}
    {Ω : Set (Fin n → ℝ)} (hopen : IsOpen Ω) {y₀ : Fin n → ℝ} (hy₀ : y₀ ∈ Ω)
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ 1 h Ω)
    (L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hdet : (jacobianMatrix (fun y ↦ L (y, h y)) y₀).det ≠ 0) :
    LinearMap.range L = ⊤ := by
  have hh_at : ContDiffAt ℝ 1 h y₀ := hh.contDiffAt (hopen.mem_nhds hy₀)
  have hh_diff : DifferentiableAt ℝ h y₀ := hh_at.differentiableAt one_ne_zero
  have hg_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ (y, h y)) y₀ :=
    differentiableAt_id.prodMk hh_diff
  have hL_cont : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ ↦ L p) L.toContinuousLinearMap (y₀, h y₀) :=
    L.toContinuousLinearMap.hasFDerivAt
  have hT_fderiv : HasFDerivAt (fun y ↦ L (y, h y))
      (L.toContinuousLinearMap.comp (fderiv ℝ (fun y : Fin n → ℝ ↦ (y, h y)) y₀)) y₀ :=
    hL_cont.comp y₀ hg_diff.hasFDerivAt
  have hbij : Function.Bijective (fderiv ℝ (fun y ↦ L (y, h y)) y₀).toLinearMap :=
    bijective_toLinearMap_of_det_jacobianMatrix_ne_zero hdet
  rw [hT_fderiv.fderiv] at hbij
  refine LinearMap.range_eq_top.mpr fun w ↦ ?_
  obtain ⟨v, hv⟩ := hbij.2 w
  exact ⟨fderiv ℝ (fun y : Fin n → ℝ ↦ (y, h y)) y₀ v, hv⟩

private lemma exists_ker_basis_of_range_top {n : ℕ}
    (L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hrange : LinearMap.range L = ⊤) :
    ∃ k : (Fin n → ℝ) × ℝ, k ≠ 0 ∧ LinearMap.ker L = Submodule.span ℝ {k} := by
  have hdim : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) =
      Module.finrank ℝ ((Fin n → ℝ) × ℝ) :=
    LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin] at hdim
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = 1 := by omega
  have hnt : Nontrivial (LinearMap.ker L) :=
    Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ (LinearMap.ker L))
  obtain ⟨k₀, hk₀⟩ := exists_ne (0 : LinearMap.ker L)
  refine ⟨(k₀ : (Fin n → ℝ) × ℝ), Subtype.coe_ne_coe.mpr hk₀, ?_⟩
  have hle : Submodule.span ℝ {(k₀ : (Fin n → ℝ) × ℝ)} ≤ LinearMap.ker L :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr k₀.2
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {(k₀ : (Fin n → ℝ) × ℝ)}) = 1 :=
    finrank_span_singleton (Subtype.coe_ne_coe.mpr hk₀)
  exact (Submodule.eq_of_le_of_finrank_eq hle (hspan_dim.trans hker_dim.symm)).symm

private lemma exists_linEquiv_rank_one_add {n : ℕ}
    (L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hrange : LinearMap.range L = ⊤)
    (p₀ : Fin n → ℝ) (hker : LinearMap.ker L = Submodule.span ℝ {(p₀, (-1 : ℝ))}) :
    ∃ A₀ : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), ∀ y z, A₀ (L (y, z)) = y + z • p₀ := by
  let Q : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun q ↦ q.1 + q.2 • p₀
      map_add' := fun a b ↦ by simp [add_smul]; abel
      map_smul' := fun c a ↦ by simp [smul_add, mul_smul] }
  have hrangeQ : LinearMap.range Q = ⊤ :=
    LinearMap.range_eq_top.mpr fun w ↦ ⟨(w, 0), by simp [Q]⟩
  have hkerQ : LinearMap.ker Q = Submodule.span ℝ {(p₀, (-1 : ℝ))} := by
    ext ⟨y, z⟩
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul,
      Prod.mk.injEq, Q]
    constructor
    · intro h0
      refine ⟨-z, ?_, by ring⟩
      have hy : y = -(z • p₀) := eq_neg_of_add_eq_zero_left h0
      rw [hy, neg_smul]
    · rintro ⟨c, rfl, rfl⟩
      simp [neg_smul]
  have hker_eq : LinearMap.ker L = LinearMap.ker Q := hker.trans hkerQ.symm
  let eL : (((Fin n → ℝ) × ℝ) ⧸ LinearMap.ker L) ≃ₗ[ℝ] (Fin n → ℝ) :=
    L.quotKerEquivRange.trans (LinearEquiv.ofTop (LinearMap.range L) hrange)
  let eQ : (((Fin n → ℝ) × ℝ) ⧸ LinearMap.ker Q) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Q.quotKerEquivRange.trans (LinearEquiv.ofTop (LinearMap.range Q) hrangeQ)
  let eKer : (((Fin n → ℝ) × ℝ) ⧸ LinearMap.ker L) ≃ₗ[ℝ]
      (((Fin n → ℝ) × ℝ) ⧸ LinearMap.ker Q) :=
    Submodule.quotEquivOfEq _ _ hker_eq
  refine ⟨eL.symm.trans (eKer.trans eQ), fun y z ↦ ?_⟩
  have hmem : L (y, z) ∈ LinearMap.range L := ⟨(y, z), rfl⟩
  have h1 : eL.symm (L (y, z)) = (LinearMap.ker L).mkQ (y, z) := by
    change L.quotKerEquivRange.symm ⟨L (y, z), hmem⟩ = (LinearMap.ker L).mkQ (y, z)
    exact LinearMap.quotKerEquivRange_symm_apply_image L (y, z) hmem
  simp only [LinearEquiv.trans_apply, h1]
  change (Q.quotKerEquivRange (Submodule.Quotient.mk (y, z)) : Fin n → ℝ) = Q (y, z)
  exact LinearMap.quotKerEquivRange_apply_mk Q (y, z)

private lemma injective_of_add_smul_det_ne_zero {n : ℕ}
    {Ω : Set (Fin n → ℝ)} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ 1 h Ω) (p₀ : Fin n → ℝ)
    (hdet : ∀ y ∈ Ω, (jacobianMatrix (fun y ↦ y + h y • p₀) y).det ≠ 0) :
    Set.InjOn (fun y ↦ y + h y • p₀) Ω := by
  by_cases hp : p₀ = 0
  · subst hp
    intro y₁ _ y₂ _ h12
    simpa using h12
  · have hpos_case : ∀ {y₁ y₂ : Fin n → ℝ} {s : ℝ},
        y₁ ∈ Ω → y₂ ∈ Ω → 0 < s → y₂ = y₁ + s • p₀ →
        y₁ + h y₁ • p₀ = y₂ + h y₂ • p₀ → False := by
      intro y₁ y₂ s hy₁ hy₂ hs hy2 hT12
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) s, y₁ + t • p₀ ∈ Ω := by
        intro t ht
        have ha : 0 ≤ 1 - t / s := sub_nonneg.mpr ((div_le_one hs).mpr ht.2)
        have hb : 0 ≤ t / s := div_nonneg ht.1 hs.le
        have hab : (1 - t / s) + t / s = 1 := sub_add_cancel _ _
        have hcomb : (1 - t / s) • y₁ + (t / s) • y₂ = y₁ + t • p₀ := by
          rw [hy2, smul_add, ← add_assoc, ← add_smul, hab, one_smul, smul_smul,
            div_mul_cancel₀ _ hs.ne']
        rw [← hcomb]
        exact hconv hy₁ hy₂ ha hb hab
      let γ : ℝ → Fin n → ℝ := fun t ↦ y₁ + t • p₀
      let ψ : ℝ → ℝ := fun t ↦ t + h (γ t)
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ p₀ t := by
        intro t
        simpa [γ] using ((hasDerivAt_id t).smul_const p₀).const_add y₁
      have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) s,
          HasDerivAt ψ (1 + fderiv ℝ h (γ t) p₀) t := by
        intro t ht
        have hh_at : ContDiffAt ℝ 1 h (γ t) := hh.contDiffAt (hopen.mem_nhds (hseg t ht))
        have hh_diff : DifferentiableAt ℝ h (γ t) := hh_at.differentiableAt one_ne_zero
        have hcomp : HasDerivAt (fun τ ↦ h (γ τ)) (fderiv ℝ h (γ t) p₀) t :=
          hh_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        exact (hasDerivAt_id t).fun_add hcomp
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) s) :=
        fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
      have hsp : s • p₀ = (h y₁ - h y₂) • p₀ := by
        have hdiff : y₂ - y₁ = (h y₁ - h y₂) • p₀ := by
          rw [sub_smul]
          exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hT12.symm)
        simpa [hy2] using hdiff
      have hs_eq : s = h y₁ - h y₂ := smul_left_injective ℝ hp hsp
      have hψ_eq : ψ 0 = ψ s := by
        have hγ0 : γ 0 = y₁ := by simp [γ]
        have hγs : γ s = y₂ := hy2.symm
        simp only [ψ, hγ0, hγs, zero_add]
        linarith
      obtain ⟨c, hc, hc_deriv⟩ := exists_hasDerivAt_eq_zero hs hψ_cont hψ_eq
        (fun t ht ↦ hψ_deriv t ⟨ht.1.le, ht.2.le⟩)
      have hyc : γ c ∈ Ω := hseg c ⟨hc.1.le, hc.2.le⟩
      have hh_at : ContDiffAt ℝ 1 h (γ c) := hh.contDiffAt (hopen.mem_nhds hyc)
      have hh_diff : DifferentiableAt ℝ h (γ c) := hh_at.differentiableAt one_ne_zero
      have hTf : HasFDerivAt (fun y ↦ y + h y • p₀)
          (ContinuousLinearMap.id ℝ (Fin n → ℝ) + (fderiv ℝ h (γ c)).smulRight p₀) (γ c) :=
        (hasFDerivAt_id (γ c)).add (hh_diff.hasFDerivAt.smul_const p₀)
      have hJ : jacobianMatrix (fun y ↦ y + h y • p₀) (γ c) =
          1 + Matrix.replicateCol (Fin 1) p₀ *
            Matrix.replicateRow (Fin 1) (fun j ↦ fderiv ℝ h (γ c) (Pi.single j 1)) := by
        rw [jacobianMatrix_eq_toMatrix'_of_hasFDerivAt hTf]
        ext i j
        simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          mul_comm]
      have hdet0 : (jacobianMatrix (fun y ↦ y + h y • p₀) (γ c)).det = 0 := by
        rw [hJ, det_add_mulVec_mul_row]
        have hp_sum : p₀ = ∑ j : Fin n, p₀ j • Pi.single j 1 := by
          ext k
          simp [Pi.single_apply]
        have hf_sum : fderiv ℝ h (γ c) p₀ =
            ∑ j : Fin n, fderiv ℝ h (γ c) (Pi.single j 1) * p₀ j := by
          conv_lhs => rw [hp_sum]
          simp [map_sum, map_smul, smul_eq_mul, mul_comm]
        rw [dotProduct, ← hf_sum]
        exact hc_deriv
      exact hdet (γ c) hyc hdet0
    intro y₁ hy₁ y₂ hy₂ hT12
    have hdiff : y₂ - y₁ = (h y₁ - h y₂) • p₀ := by
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hT12.symm)
    have hy2 : y₂ = y₁ + (h y₁ - h y₂) • p₀ := eq_add_of_sub_eq' hdiff
    rcases lt_trichotomy (h y₁ - h y₂) 0 with hs_neg | hs_zero | hs_pos
    · have hy1 : y₁ = y₂ + (h y₂ - h y₁) • p₀ := by
        calc y₁ = y₁ + ((h y₁ - h y₂) + (h y₂ - h y₁)) • p₀ := by simp
          _ = (y₁ + (h y₁ - h y₂) • p₀) + (h y₂ - h y₁) • p₀ := by rw [add_smul, add_assoc]
          _ = y₂ + (h y₂ - h y₁) • p₀ := by rw [← hy2]
      exact (hpos_case hy₂ hy₁ (by linarith) hy1 hT12.symm).elim
    · rw [hs_zero, zero_smul, add_zero] at hy2
      exact hy2.symm
    · exact (hpos_case hy₁ hy₂ hs_pos hy2 hT12).elim

private lemma exists_splitting_of_nonzero {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℝ) (hp : p ≠ 0) :
    ∃ P : ((Fin (n - 1) → ℝ) × ℝ) ≃ₗ[ℝ] (Fin n → ℝ), P (0, 1) = p := by
  let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {p}
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl S
  have hdim_sum : Module.finrank ℝ S + Module.finrank ℝ W = Module.finrank ℝ (Fin n → ℝ) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq S W
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    exact h1.symm
  have hdim_S : Module.finrank ℝ S = 1 := finrank_span_singleton hp
  have hdim_n : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hdim_W : Module.finrank ℝ W = n - 1 := by omega
  let eW : (Fin (n - 1) → ℝ) ≃ₗ[ℝ] W :=
    LinearEquiv.ofFinrankEq (Fin (n - 1) → ℝ) W (by simp [hdim_W])
  let eS : ℝ ≃ₗ[ℝ] S := LinearEquiv.toSpanNonzeroSingleton ℝ (Fin n → ℝ) p hp
  let eProd : ((Fin (n - 1) → ℝ) × ℝ) ≃ₗ[ℝ] (S × W) :=
    (LinearEquiv.prodComm ℝ (Fin (n - 1) → ℝ) ℝ).trans (eS.prodCongr eW)
  refine ⟨eProd.trans (Submodule.prodEquivOfIsCompl S W hcompl), ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
    LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
    ZeroMemClass.coe_zero, add_zero, eProd, eS]
  exact congrArg Subtype.val (LinearEquiv.toSpanNonzeroSingleton_one ℝ (Fin n → ℝ) p hp)

private lemma injective_of_ker_zero_last {n : ℕ}
    {Ω : Set (Fin n → ℝ)} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ 1 h Ω)
    (L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hrange : LinearMap.range L = ⊤)
    (p : Fin n → ℝ) (hp : p ≠ 0) (hker : LinearMap.ker L = Submodule.span ℝ {(p, (0 : ℝ))})
    (hdet : ∀ y ∈ Ω, (jacobianMatrix (fun y ↦ L (y, h y)) y).det ≠ 0) :
    Set.InjOn (fun y ↦ L (y, h y)) Ω := by
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hp (Subsingleton.elim p 0)
  obtain ⟨P, hP01⟩ := exists_splitting_of_nonzero hn p hp
  let m := n - 1
  let L' : ((Fin m → ℝ) × ℝ) × ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    L.comp (P.toLinearMap.prodMap LinearMap.id)
  have hL'_zero : ∀ s : ℝ, L' ((0, s), 0) = 0 := by
    intro s
    have hPs : P (0, s) = s • p := by
      have : ((0 : Fin m → ℝ), s) = s • ((0 : Fin m → ℝ), (1 : ℝ)) := by simp
      rw [this, map_smul, hP01]
    simp only [L', LinearMap.comp_apply, LinearMap.prodMap_apply, LinearEquiv.coe_coe,
      LinearMap.id_coe, id_eq, hPs]
    have hmem : (s • p, (0 : ℝ)) ∈ LinearMap.ker L := by
      rw [hker]
      refine Submodule.mem_span_singleton.mpr ⟨s, ?_⟩
      simp
    exact hmem
  let L₀ : (Fin m → ℝ) × ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun q ↦ L' ((q.1, 0), q.2)
      map_add' := fun a b ↦ by
        have h1 : (((a + b).1, (0 : ℝ)), (a + b).2) = ((a.1, 0), a.2) + ((b.1, 0), b.2) := by
          simp
        rw [h1, map_add]
      map_smul' := fun c a ↦ by
        have h1 : (((c • a).1, (0 : ℝ)), (c • a).2) = c • ((a.1, 0), a.2) := by simp
        rw [h1, map_smul]
        rfl }
  have hL₀_inj : Function.Injective L₀ := by
    rw [← LinearMap.ker_eq_bot]
    ext ⟨u, z⟩
    simp only [LinearMap.mem_ker, Submodule.mem_bot, Prod.mk_eq_zero, L₀, L',
      LinearMap.comp_apply, LinearMap.prodMap_apply, LinearEquiv.coe_coe, LinearMap.id_coe, id_eq]
    constructor
    · intro h0
      have hmem : (P (u, 0), z) ∈ LinearMap.ker L := h0
      rw [hker, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have hz : z = 0 := by simpa using (congrArg Prod.snd hc).symm
      have hPu : P (u, 0) = P (0, c) := by
        have h1 : P (u, 0) = c • p := by simpa using (congrArg Prod.fst hc).symm
        have h2 : P (0, c) = c • p := by
          have : ((0 : Fin m → ℝ), c) = c • ((0 : Fin m → ℝ), (1 : ℝ)) := by simp
          rw [this, map_smul, hP01]
        exact h1.trans h2.symm
      have hu0 : (u, (0 : ℝ)) = (0, c) := P.injective hPu
      exact ⟨congrArg Prod.fst hu0, hz⟩
    · rintro ⟨rfl, rfl⟩
      change L (P (0, 0), 0) = 0
      rw [← Prod.zero_eq_mk, map_zero, ← Prod.zero_eq_mk, map_zero]
  have hL₀_bij : Function.Bijective L₀ := by
    refine ⟨hL₀_inj, LinearMap.range_eq_top.mp ?_⟩
    have hdim := LinearMap.finrank_range_add_finrank_ker L₀
    rw [LinearMap.ker_eq_bot.mpr hL₀_inj, finrank_bot, add_zero, Module.finrank_prod,
      Module.finrank_pi, Module.finrank_self, Fintype.card_fin] at hdim
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hdim, Module.finrank_pi, Fintype.card_fin]
    omega
  let M : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × ℝ := (LinearEquiv.ofBijective L₀ hL₀_bij).symm
  have hML' : ∀ u s z, M (L' ((u, s), z)) = (u, z) := by
    intro u s z
    have hsplit : ((u, s), z) = ((u, (0 : ℝ)), z) + ((0, s), 0) := by simp
    have hval : L' ((u, s), z) = L₀ (u, z) := by
      rw [hsplit, map_add, hL'_zero, add_zero]
      rfl
    rw [hval]
    exact (LinearEquiv.ofBijective L₀ hL₀_bij).symm_apply_apply (u, z)
  let Ω' : Set ((Fin m → ℝ) × ℝ) := P ⁻¹' Ω
  have hopen' : IsOpen Ω' := hopen.preimage P.toContinuousLinearMap.continuous
  have hconv' : Convex ℝ Ω' := hconv.linear_preimage P.toLinearMap
  let h' : (Fin m → ℝ) × ℝ → ℝ := h ∘ P
  have hh' : ContDiffOn ℝ 1 h' Ω' :=
    hh.comp P.toContinuousLinearMap.contDiff.contDiffOn (Set.mapsTo_preimage P Ω)
  let T' : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × ℝ := fun w ↦ M (L (P w, h (P w)))
  have hT'_eq : ∀ u s, T' (u, s) = (u, h' (u, s)) := by
    intro u s
    exact hML' u s (h' (u, s))
  have hds_ne : ∀ u s, (u, s) ∈ Ω' → fderiv ℝ h' (u, s) (0, 1) ≠ 0 := by
    intro u s hw h0
    have hy : P (u, s) ∈ Ω := hw
    have hh_at : ContDiffAt ℝ 1 h (P (u, s)) := hh.contDiffAt (hopen.mem_nhds hy)
    have hh_diff : DifferentiableAt ℝ h (P (u, s)) := hh_at.differentiableAt one_ne_zero
    have hg_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ (y, h y)) (P (u, s)) :=
      differentiableAt_id.prodMk hh_diff
    have hT_fderiv : HasFDerivAt (fun y ↦ L (y, h y))
        (L.toContinuousLinearMap.comp (fderiv ℝ (fun y : Fin n → ℝ ↦ (y, h y)) (P (u, s))))
        (P (u, s)) :=
      L.toContinuousLinearMap.hasFDerivAt.comp (P (u, s)) hg_diff.hasFDerivAt
    have hT_bij : Function.Bijective (fderiv ℝ (fun y ↦ L (y, h y)) (P (u, s))).toLinearMap :=
      bijective_toLinearMap_of_det_jacobianMatrix_ne_zero (hdet (P (u, s)) hy)
    have hT_diff : DifferentiableAt ℝ (fun y ↦ L (y, h y)) (P (u, s)) :=
      hT_fderiv.differentiableAt
    have hT'_fderiv : HasFDerivAt T'
        (M.toContinuousLinearMap.comp
          ((fderiv ℝ (fun y ↦ L (y, h y)) (P (u, s))).comp P.toContinuousLinearMap)) (u, s) :=
      M.toContinuousLinearMap.hasFDerivAt.comp (u, s)
        (hT_diff.hasFDerivAt.comp (u, s) P.toContinuousLinearMap.hasFDerivAt)
    have hT'_bij : Function.Bijective (fderiv ℝ T' (u, s)).toLinearMap := by
      rw [hT'_fderiv.fderiv]
      exact M.bijective.comp (hT_bij.comp P.bijective)
    have hh'_at : ContDiffAt ℝ 1 h' (u, s) := hh'.contDiffAt (hopen'.mem_nhds hw)
    have hh'_diff : DifferentiableAt ℝ h' (u, s) := hh'_at.differentiableAt one_ne_zero
    have hT'_alt : HasFDerivAt T'
        ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).prod (fderiv ℝ h' (u, s))) (u, s) := by
      have hfun : T' = fun q : (Fin m → ℝ) × ℝ ↦ (q.1, h' q) := by
        ext q <;> simp [hT'_eq q.1 q.2]
      rw [hfun]
      exact (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).hasFDerivAt.prodMk hh'_diff.hasFDerivAt
    have hderiv01 : fderiv ℝ T' (u, s) (0, 1) = (0, 0) := by
      rw [hT'_alt.fderiv]
      simp [h0]
    have h01_eq : ((0 : Fin m → ℝ), (1 : ℝ)) = (0, 0) :=
      hT'_bij.1 (hderiv01.trans (map_zero (fderiv ℝ T' (u, s)).toLinearMap).symm)
    exact one_ne_zero (congrArg Prod.snd h01_eq)
  have hT'_inj : Set.InjOn T' Ω' := by
    have hmono : ∀ {u : Fin m → ℝ} {s₁ s₂ : ℝ},
        (u, s₁) ∈ Ω' → (u, s₂) ∈ Ω' → s₁ < s₂ → h' (u, s₁) = h' (u, s₂) → False := by
      intro u s₁ s₂ hs₁ hs₂ hlt heq
      have hseg : ∀ t ∈ Set.Icc s₁ s₂, (u, t) ∈ Ω' := by
        intro t ht
        have hd : 0 < s₂ - s₁ := sub_pos.mpr hlt
        have ha : 0 ≤ (s₂ - t) / (s₂ - s₁) := div_nonneg (sub_nonneg.mpr ht.2) hd.le
        have hb : 0 ≤ (t - s₁) / (s₂ - s₁) := div_nonneg (sub_nonneg.mpr ht.1) hd.le
        have hab : (s₂ - t) / (s₂ - s₁) + (t - s₁) / (s₂ - s₁) = 1 := by
          rw [← add_div, sub_add_sub_cancel, div_self hd.ne']
        have hcomb : ((s₂ - t) / (s₂ - s₁)) • (u, s₁) + ((t - s₁) / (s₂ - s₁)) • (u, s₂) =
            (u, t) := by
          ext
          · simp [← add_smul, hab]
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp [hd.ne']
            ring
        rw [← hcomb]
        exact hconv' hs₁ hs₂ ha hb hab
      let φ : ℝ → ℝ := fun t ↦ h' (u, t)
      have hφ_deriv : ∀ t ∈ Set.Icc s₁ s₂, HasDerivAt φ (fderiv ℝ h' (u, t) (0, 1)) t := by
        intro t ht
        have hh'_at : ContDiffAt ℝ 1 h' (u, t) := hh'.contDiffAt (hopen'.mem_nhds (hseg t ht))
        have hh'_diff : DifferentiableAt ℝ h' (u, t) := hh'_at.differentiableAt one_ne_zero
        have hline : HasDerivAt (fun τ : ℝ ↦ (u, τ)) ((0 : Fin m → ℝ), (1 : ℝ)) t :=
          (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
        exact hh'_diff.hasFDerivAt.comp_hasDerivAt t hline
      have hφ_cont : ContinuousOn φ (Set.Icc s₁ s₂) :=
        fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt hφ_cont heq
        (fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le⟩)
      exact hds_ne u c (hseg c ⟨hc.1.le, hc.2.le⟩) hc0
    rintro ⟨u₁, s₁⟩ hw₁ ⟨u₂, s₂⟩ hw₂ h12
    rw [hT'_eq u₁ s₁, hT'_eq u₂ s₂, Prod.mk.injEq] at h12
    rcases h12 with ⟨rfl, hh12⟩
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact (hmono hw₁ hw₂ hlt hh12).elim
    · rfl
    · exact (hmono hw₂ hw₁ hgt hh12.symm).elim
  intro y₁ hy₁ y₂ hy₂ h12
  have h12' : T' (P.symm y₁) = T' (P.symm y₂) := by
    simp only [T', P.apply_symm_apply, h12]
  have hsymm := hT'_inj (by simpa [Ω'] using hy₁) (by simpa [Ω'] using hy₂) h12'
  exact P.symm.injective hsymm

/-! ### Lemma 3.3: Injectivity lemma on convex sets -/

/-- **Lemma 3.3 (`arXiv:2606.10806v1`)**:
Let `Ω ⊆ ℝ^n` be nonempty, open, and convex, let `h ∈ C^1(Ω)`, and let `L : ℝ^{n+1} → ℝ^n` be
linear. Define `T(y) = L(y, h(y))`. If `det DT(y) ≠ 0` for all `y ∈ Ω`, then `T` is injective
on `Ω`. -/
theorem injective_of_graph_projection_det_ne_zero {n : ℕ}
    {Ω : Set (Fin n → ℝ)} (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ 1 h Ω)
    (L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hdet : ∀ y ∈ Ω, (jacobianMatrix (fun y ↦ L (y, h y)) y).det ≠ 0) :
    Set.InjOn (fun y ↦ L (y, h y)) Ω := by
  by_cases hn : n = 0
  · subst hn
    intro y₁ _ y₂ _ _
    exact Subsingleton.elim y₁ y₂
  · obtain ⟨y₀, hy₀⟩ := hne
    have hrange : LinearMap.range L = ⊤ :=
      range_eq_top_of_graph_det_ne_zero hopen hy₀ hh L (hdet y₀ hy₀)
    obtain ⟨⟨p, r⟩, hk_ne, hker⟩ := exists_ker_basis_of_range_top L hrange
    by_cases hr : r = 0
    · subst hr
      have hp : p ≠ 0 := fun hp0 ↦ hk_ne (Prod.ext hp0 rfl)
      exact injective_of_ker_zero_last hopen hconv hh L hrange p hp hker hdet
    · let p₀ : Fin n → ℝ := (-r⁻¹) • p
      have hker' : LinearMap.ker L = Submodule.span ℝ {(p₀, (-1 : ℝ))} := by
        rw [hker]
        have hvec : (p₀, (-1 : ℝ)) = (-r⁻¹) • (p, r) := by
          ext
          · simp [p₀]
          · simp only [Prod.smul_snd, smul_eq_mul]
            rw [neg_mul, inv_mul_cancel₀ hr]
        have hunit : IsUnit (-r⁻¹) := IsUnit.mk0 _ (neg_ne_zero.mpr (inv_ne_zero hr))
        rw [hvec, Submodule.span_singleton_smul_eq hunit]
      obtain ⟨A₀, hA₀⟩ := exists_linEquiv_rank_one_add L hrange p₀ hker'
      have hdet₁ : ∀ y ∈ Ω, (jacobianMatrix (fun y ↦ y + h y • p₀) y).det ≠ 0 := by
        intro y hy
        have hh_at : ContDiffAt ℝ 1 h y := hh.contDiffAt (hopen.mem_nhds hy)
        have hh_diff : DifferentiableAt ℝ h y := hh_at.differentiableAt one_ne_zero
        have hg_diff : DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ (u, h u)) y :=
          differentiableAt_id.prodMk hh_diff
        have hT_diff : DifferentiableAt ℝ (fun u ↦ L (u, h u)) y :=
          (L.toContinuousLinearMap.differentiableAt).comp y hg_diff
        have hcomp : (fun u ↦ u + h u • p₀) =
            A₀.toContinuousLinearMap ∘ (fun u ↦ L (u, h u)) :=
          funext fun u ↦ (hA₀ u (h u)).symm
        rw [hcomp, jacobianMatrix_comp A₀.toContinuousLinearMap.differentiableAt hT_diff,
          Matrix.det_mul]
        have hA₀_det : (jacobianMatrix A₀.toContinuousLinearMap (L (y, h y))).det ≠ 0 := by
          rw [jacobianMatrix_eq_toMatrix'_of_hasFDerivAt A₀.toContinuousLinearMap.hasFDerivAt,
            ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
          have h1 : A₀.toLinearMap.comp A₀.symm.toLinearMap = LinearMap.id := by
            ext x; simp
          have h2 : A₀.symm.toLinearMap.comp A₀.toLinearMap = LinearMap.id := by
            ext x; simp
          refine ⟨⟨LinearMap.toMatrix' A₀.toLinearMap,
            LinearMap.toMatrix' A₀.symm.toLinearMap, ?_, ?_⟩, rfl⟩
          · rw [← LinearMap.toMatrix'_comp, h1, LinearMap.toMatrix'_id]
          · rw [← LinearMap.toMatrix'_comp, h2, LinearMap.toMatrix'_id]
        exact mul_ne_zero hA₀_det (hdet y hy)
      have hinj₁ := injective_of_add_smul_det_ne_zero hopen hconv hh p₀ hdet₁
      intro y₁ hy₁ y₂ hy₂ h12
      have h12' : y₁ + h y₁ • p₀ = y₂ + h y₂ • p₀ := by
        have h12_app : L (y₁, h y₁) = L (y₂, h y₂) := h12
        rw [← hA₀ y₁ (h y₁), ← hA₀ y₂ (h y₂), h12_app]
      exact hinj₁ hy₁ hy₂ h12'

/-! ### Normalization in width `N = n + 1` and Theorem 3.2 -/

/-- Any `(n + 1) × n` real matrix `B` with injective `mulVecLin` (rank `n`) admits a row
permutation `σ` whose leading `n × n` submatrix is invertible. -/
theorem exists_perm_isUnit_top_rows {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hinj : Function.Injective B.mulVecLin) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      IsUnit (Matrix.of fun j k : Fin n ↦ B (σ (Fin.castSucc j)) k).det := by
  have hkerB : LinearMap.ker B.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hdimB : Module.finrank ℝ (LinearMap.range B.mulVecLin) = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hkerB, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at h1
    exact h1
  have hdimBt : Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) = n := by
    change Bᵀ.rank = n
    rw [Matrix.rank_transpose]
    exact hdimB
  have hrangeBt : LinearMap.range Bᵀ.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simp [hdimBt])
  have hspanB : Submodule.span ℝ (Set.range B) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hrangeBt]
    rintro _ ⟨c, rfl⟩
    have hsum : Bᵀ *ᵥ c = ∑ i : Fin (n + 1), c i • B i := by
      ext k
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent (K := ℝ) (t := Set.range B)
  rw [hspanB] at hs_span
  have hfin_s : s.Finite := (Set.finite_range B).subset hs_sub
  let _ : Fintype s := hfin_s.fintype
  have hs_span_coe : Submodule.span ℝ (Set.range ((↑) : s → Fin n → ℝ)) = ⊤ := by
    simpa [Subtype.range_coe_subtype] using hs_span
  let b : Module.Basis s ℝ (Fin n → ℝ) := Module.Basis.mk hs_li (le_of_eq hs_span_coe.symm)
  have hcard_s : Fintype.card s = n := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    exact h1.symm
  let e_s : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let ι : Fin n → Fin (n + 1) := fun j ↦ Classical.choose (hs_sub (e_s j).2)
  have hι_spec : ∀ j : Fin n, B (ι j) = (e_s j : Fin n → ℝ) :=
    fun j ↦ Classical.choose_spec (hs_sub (e_s j).2)
  have hι_inj : Function.Injective ι := by
    intro j₁ j₂ hj
    have h1 : (e_s j₁ : Fin n → ℝ) = (e_s j₂ : Fin n → ℝ) := by
      rw [← hι_spec j₁, ← hι_spec j₂, hj]
    exact e_s.injective (Subtype.ext h1)
  let rem : Finset (Fin (n + 1)) := Finset.univ \ Finset.univ.image ι
  have hrem_card : rem.card = 1 := by
    have hsub : Finset.univ.image ι ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hι_inj, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k_last, hk_last⟩ := Finset.card_eq_one.mp hrem_card
  have hk_not_mem : ∀ j : Fin n, ι j ≠ k_last := by
    intro j hjk
    have hk_in : k_last ∈ rem := by simp [hk_last]
    simp only [rem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
      not_exists] at hk_in
    exact hk_in j hjk
  let f : Fin (n + 1) → Fin (n + 1) := Fin.lastCases k_last ι
  have hf_inj : Function.Injective f := by
    refine Fin.lastCases ?_ ?_
    · refine Fin.lastCases ?_ ?_
      · intro _
        rfl
      · intro j h
        simp only [f, Fin.lastCases_castSucc, Fin.lastCases_last] at h
        exact (hk_not_mem j h.symm).elim
    · intro j₁
      refine Fin.lastCases ?_ ?_
      · intro h
        simp only [f, Fin.lastCases_castSucc, Fin.lastCases_last] at h
        exact (hk_not_mem j₁ h).elim
      · intro j₂ h
        simpa [f] using hι_inj (by simpa [f] using h)
  let σ : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, ?_⟩
  let B₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ B (σ (Fin.castSucc j)) k
  have hB₁_row : ∀ j : Fin n, B₁ j = (e_s j : Fin n → ℝ) := by
    intro j
    ext k
    have hσj : σ (Fin.castSucc j) = ι j := by simp [σ, f]
    simp [B₁, hσj, hι_spec j]
  have hB₁_li : LinearIndependent ℝ (fun j : Fin n ↦ B₁ j) := by
    have hcomp : (fun j : Fin n ↦ B₁ j) = ((↑) : s → Fin n → ℝ) ∘ e_s :=
      funext hB₁_row
    rw [hcomp]
    exact hs_li.comp e_s e_s.injective
  have hB₁t_inj : Function.Injective B₁ᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    ext c
    simp only [LinearMap.mem_ker, Submodule.mem_bot, Matrix.mulVecLin_apply]
    constructor
    · intro hc
      have hsum : ∑ j : Fin n, c j • B₁ j = 0 := by
        ext k
        have hck := congrFun hc k
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hck
      exact funext (Fintype.linearIndependent_iff.mp hB₁_li c hsum)
    · rintro rfl
      simp
  have hB₁t_bij : Function.Bijective B₁ᵀ.mulVecLin := by
    refine ⟨hB₁t_inj, LinearMap.range_eq_top.mp ?_⟩
    have hdim := LinearMap.finrank_range_add_finrank_ker B₁ᵀ.mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hB₁t_inj, finrank_bot, add_zero] at hdim
    exact Submodule.eq_top_of_finrank_eq hdim
  rw [← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  let eB₁t : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective B₁ᵀ.mulVecLin hB₁t_bij
  let M_inv : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' eB₁t.symm.toLinearMap
  have hB₁t_eq : B₁ᵀ = LinearMap.toMatrix' eB₁t.toLinearMap := by
    ext i j
    simp [eB₁t, LinearMap.toMatrix'_apply]
  have h1 : eB₁t.toLinearMap.comp eB₁t.symm.toLinearMap = LinearMap.id := by
    ext x; simp
  have h2 : eB₁t.symm.toLinearMap.comp eB₁t.toLinearMap = LinearMap.id := by
    ext x; simp
  refine ⟨⟨B₁ᵀ, M_inv, ?_, ?_⟩, rfl⟩
  · rw [hB₁t_eq, ← LinearMap.toMatrix'_comp, h1, LinearMap.toMatrix'_id]
  · rw [hB₁t_eq, ← LinearMap.toMatrix'_comp, h2, LinearMap.toMatrix'_id]

/-- **Normalization in width `N = n + 1`** (`arXiv:2606.10806v1`, Section 3.2.1):
Every network `net : AffineRidgeSigmoidNet n (n + 1)` with `net.IsPositiveJacobian` is globally
injective if and only if the normalized map `T(y) = C y + σ(aᵀ logit(y) + β) w` is injective on
the open unit box `(0, 1)^n`, and `det DT(y) ≠ 0` on `(0, 1)^n`. -/
theorem exists_normalized_succ_width {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian) :
    ∃ (C : Matrix (Fin n) (Fin n) ℝ) (w a : Fin n → ℝ) (β : ℝ),
      (Function.Injective net ↔
        Set.InjOn (fun y ↦ C *ᵥ y + Real.sigmoid (dotProduct a (vecLogit y) + β) • w)
          {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1}) ∧
      ∀ y ∈ {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1},
        (jacobianMatrix (fun y ↦ C *ᵥ y + Real.sigmoid (dotProduct a (vecLogit y) + β) • w)
          y).det ≠ 0 := by
  have hinjB : Function.Injective net.inputWeights.mulVecLin := by
    have hbij0 := bijective_toLinearMap_of_det_jacobianMatrix_ne_zero (hpos 0).ne'
    rw [← LinearMap.ker_eq_bot]
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have hJv : (jacobianMatrix net 0) *ᵥ v = 0 := by
        rw [net.jacobianMatrix_eval 0, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have hf0 : fderiv ℝ net 0 v = 0 := by
        have hM : (jacobianMatrix net 0) *ᵥ v = fderiv ℝ net 0 v := by
          rw [jacobianMatrix_def]
          simp
        exact hM.symm.trans hJv
      exact hbij0.1 (hf0.trans (map_zero (fderiv ℝ net 0).toLinearMap).symm)
    · rintro rfl
      simp
  obtain ⟨σ, hB₁_unit⟩ := exists_perm_isUnit_top_rows net.inputWeights hinjB
  let B₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ net.inputWeights (σ (Fin.castSucc j)) k
  let c₁ : Fin n → ℝ := fun j ↦ net.hiddenBias (σ (Fin.castSucc j))
  let a_row : Fin n → ℝ := fun k ↦ net.inputWeights (σ (Fin.last n)) k
  let β₀ : ℝ := net.hiddenBias (σ (Fin.last n))
  let a : Fin n → ℝ := B₁⁻¹ᵀ *ᵥ a_row
  let β : ℝ := β₀ - dotProduct a_row (B₁⁻¹ *ᵥ c₁)
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ net.outputWeights i (σ (Fin.castSucc j))
  let w : Fin n → ℝ := fun i ↦ net.outputWeights i (σ (Fin.last n))
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ B₁⁻¹ *ᵥ (z - c₁)
  let T : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun y ↦ C *ᵥ y + Real.sigmoid (dotProduct a (vecLogit y) + β) • w
  have hB₁_mul_inv : B₁ * B₁⁻¹ = 1 := Matrix.mul_nonsing_inv B₁ hB₁_unit
  have hB₁_inv_mul : B₁⁻¹ * B₁ = 1 := Matrix.nonsing_inv_mul B₁ hB₁_unit
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun z₁ z₂ h12 ↦ ?_, fun x ↦ ⟨B₁ *ᵥ x + c₁, ?_⟩⟩
    · have h1 : B₁ *ᵥ (B₁⁻¹ *ᵥ (z₁ - c₁)) = B₁ *ᵥ (B₁⁻¹ *ᵥ (z₂ - c₁)) := congrArg (B₁ *ᵥ ·) h12
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB₁_mul_inv, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
      exact sub_left_inj.mp h1
    · simp [φ, Matrix.mulVec_mulVec, hB₁_inv_mul]
  have hpre_top : ∀ (z : Fin n → ℝ) (j : Fin n),
      (net.inputWeights *ᵥ φ z + net.hiddenBias) (σ (Fin.castSucc j)) = z j := by
    intro z j
    have hrow : (net.inputWeights *ᵥ φ z + net.hiddenBias) (σ (Fin.castSucc j)) =
        (B₁ *ᵥ φ z + c₁) j := by
      simp [B₁, c₁, Matrix.mulVec, dotProduct]
    rw [hrow]
    simp [φ, Matrix.mulVec_mulVec, hB₁_mul_inv]
  have hpre_last : ∀ z : Fin n → ℝ,
      (net.inputWeights *ᵥ φ z + net.hiddenBias) (σ (Fin.last n)) = dotProduct a z + β := by
    intro z
    have hrow : (net.inputWeights *ᵥ φ z + net.hiddenBias) (σ (Fin.last n)) =
        dotProduct a_row (B₁⁻¹ *ᵥ (z - c₁)) + β₀ := by
      simp only [φ, Pi.add_apply, Matrix.mulVec, dotProduct, a_row, β₀]
    have hdot1 : dotProduct a_row (B₁⁻¹ *ᵥ (z - c₁)) = dotProduct a (z - c₁) := by
      dsimp [a]
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have hdot2 : dotProduct a c₁ = dotProduct a_row (B₁⁻¹ *ᵥ c₁) := by
      dsimp [a]
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [hrow, hdot1, dotProduct_sub, hdot2]
    dsimp [β]
    ring
  have hnet_eq : ∀ z : Fin n → ℝ, net (φ z) = T (vecSigmoid z) + net.outputBias := by
    intro z
    rw [AffineRidgeSigmoidNet.eval_apply]
    ext i
    simp only [Pi.add_apply]
    have hsum_perm :
        (net.outputWeights *ᵥ vecSigmoid (net.inputWeights *ᵥ φ z + net.hiddenBias)) i =
        ∑ k : Fin (n + 1),
          net.outputWeights i (σ k) *
            vecSigmoid (net.inputWeights *ᵥ φ z + net.hiddenBias) (σ k) := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Equiv.sum_comp σ _).symm
    rw [hsum_perm, Fin.sum_univ_castSucc]
    simp only [vecSigmoid_apply, hpre_top, hpre_last]
    simp [T, C, w, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨C, w, a, β, ?_, ?_⟩
  · constructor
    · intro hnet_inj y₁ hy₁ y₂ hy₂ hT12
      change T y₁ = T y₂ at hT12
      have h1 : net (φ (vecLogit y₁)) = net (φ (vecLogit y₂)) := by
        rw [hnet_eq, hnet_eq, vecSigmoid_vecLogit hy₁, vecSigmoid_vecLogit hy₂, hT12]
      have h2 : vecLogit y₁ = vecLogit y₂ := hφ_bij.1 (hnet_inj h1)
      rw [← vecSigmoid_vecLogit hy₁, ← vecSigmoid_vecLogit hy₂, h2]
    · intro hT_inj x₁ x₂ hx12
      obtain ⟨z₁, rfl⟩ := hφ_bij.2 x₁
      obtain ⟨z₂, rfl⟩ := hφ_bij.2 x₂
      rw [hnet_eq, hnet_eq] at hx12
      have hT12 : T (vecSigmoid z₁) = T (vecSigmoid z₂) := add_right_cancel hx12
      have hs12 : vecSigmoid z₁ = vecSigmoid z₂ :=
        hT_inj (vecSigmoid_mem_Ioo z₁) (vecSigmoid_mem_Ioo z₂) hT12
      rw [vecSigmoid_injective hs12]
  · intro y hy
    let z := vecLogit y
    have hzy : vecSigmoid z = y := vecSigmoid_vecLogit hy
    have hφ_eq : φ = fun u : Fin n → ℝ ↦ B₁⁻¹ *ᵥ u + (-(B₁⁻¹ *ᵥ c₁)) := by
      ext u
      simp [φ, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg]
    have hφ_diff : Differentiable ℝ φ := by
      rw [hφ_eq]
      exact (B₁⁻¹.mulVecLin.toContinuousLinearMap.differentiable).add_const _
    have hφ_jac : jacobianMatrix φ z = B₁⁻¹ := by
      rw [hφ_eq]
      exact jacobianMatrix_mulVec_add B₁⁻¹ (-(B₁⁻¹ *ᵥ c₁)) z
    have hfun_eq : (net ∘ φ) = (fun u ↦ u + net.outputBias) ∘ (T ∘ vecSigmoid) :=
      funext hnet_eq
    have hT_cont : ContDiffAt ℝ 1 T y := by
      have hlogit_cont : ContDiffAt ℝ 1 vecLogit y := by
        refine contDiffAt_pi.mpr fun i ↦ ?_
        have hpos_i : 0 < y i := (hy i).1
        have hlt_i : y i < 1 := (hy i).2
        have hne_i : y i / (1 - y i) ≠ 0 := div_ne_zero hpos_i.ne' (sub_pos.mpr hlt_i).ne'
        have hproj : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ u i) y :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt
        have hdiv : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ u i / (1 - u i)) y :=
          hproj.div (contDiffAt_const.sub hproj) (sub_pos.mpr hlt_i).ne'
        exact (Real.contDiffAt_log.mpr hne_i).comp y hdiv
      have hdot_cont : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ dotProduct a (vecLogit u) + β) y := by
        have hsum : (fun u : Fin n → ℝ ↦ dotProduct a (vecLogit u)) =
            fun u ↦ ∑ i : Fin n, a i * vecLogit u i := rfl
        have h1 : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ dotProduct a (vecLogit u)) y := by
          rw [hsum]
          exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ((contDiffAt_pi.mp hlogit_cont) i)
        exact h1.add contDiffAt_const
      have hsig_cont :
          ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ Real.sigmoid (dotProduct a (vecLogit u) + β)) y :=
        (contDiff_sigmoid.of_le le_top).contDiffAt.comp y hdot_cont
      exact (C.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt).add
        (hsig_cont.smul contDiffAt_const)
    have hT_diff : DifferentiableAt ℝ T (vecSigmoid z) := by
      rw [hzy]
      exact hT_cont.differentiableAt one_ne_zero
    have hshift_diff : DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ u + net.outputBias)
        ((T ∘ vecSigmoid) z) :=
      differentiableAt_id.add_const _
    have hshift_jac : jacobianMatrix (fun u : Fin n → ℝ ↦ u + net.outputBias)
        ((T ∘ vecSigmoid) z) = 1 := by
      have h1 : (fun u : Fin n → ℝ ↦ u + net.outputBias) =
          fun u ↦ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u + net.outputBias := by
        ext u
        simp
      rw [h1, jacobianMatrix_mulVec_add]
    have hlhs := jacobianMatrix_comp (net.differentiable_eval (φ z)) (hφ_diff z)
    have hrhs1 := jacobianMatrix_comp hshift_diff (hT_diff.comp z (differentiable_vecSigmoid z))
    have hrhs2 := jacobianMatrix_comp hT_diff (differentiable_vecSigmoid z)
    have hjac_eq : jacobianMatrix net (φ z) * B₁⁻¹ =
        jacobianMatrix T y * jacobianMatrix vecSigmoid z := by
      have h1 : jacobianMatrix (net ∘ φ) z =
          jacobianMatrix ((fun u ↦ u + net.outputBias) ∘ (T ∘ vecSigmoid)) z := by
        rw [hfun_eq]
      rw [hlhs, hφ_jac, hrhs1, hshift_jac, Matrix.one_mul, hrhs2, hzy] at h1
      exact h1
    have hdet_lhs : (jacobianMatrix net (φ z) * B₁⁻¹).det ≠ 0 := by
      rw [Matrix.det_mul]
      have hinv_unit : IsUnit B₁⁻¹.det := by
        rw [← Matrix.isUnit_iff_isUnit_det] at hB₁_unit ⊢
        rcases hB₁_unit with ⟨u, hu⟩
        refine ⟨u⁻¹, ?_⟩
        have hinv : B₁⁻¹ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
          apply Matrix.inv_eq_right_inv
          have huB : B₁ = ↑u := hu.symm
          rw [huB, Units.mul_inv]
        exact hinv.symm
      exact mul_ne_zero (hpos (φ z)).ne' hinv_unit.ne_zero
    rw [hjac_eq, Matrix.det_mul] at hdet_lhs
    exact left_ne_zero_of_mul hdet_lhs

/-! ### Theorem 3.2: First algebraic proof for `N = n + 1` -/

/-- **Theorem 3.2 (`arXiv:2606.10806v1`, first algebraic proof)**:
Every one-hidden-layer affine-ridge sigmoid network `F : ℝ^n → ℝ^n` with `N = n + 1` hidden units
and `det DF(x) > 0` for all `x ∈ ℝ^n` is globally injective. -/
theorem AffineRidgeSigmoidNet.injective_of_succ_width_algebraic₁ {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian) :
    Function.Injective net := by
  obtain ⟨C, w, a, β, hinj_iff, hdet⟩ := exists_normalized_succ_width hpos
  rw [hinj_iff]
  let Ω : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1}
  have hne : Ω.Nonempty := ⟨fun _ ↦ (1 : ℝ) / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hopen : IsOpen Ω := by
    have hΩ_eq : Ω = ⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext y
      simp [Ω]
    rw [hΩ_eq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)
  have hconv : Convex ℝ Ω := by
    have hΩ_eq : Ω = Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := by
      ext y
      simp [Ω]
    rw [hΩ_eq]
    exact convex_pi fun _ _ ↦ convex_Ioo 0 1
  let h : (Fin n → ℝ) → ℝ := fun y ↦ Real.sigmoid (dotProduct a (vecLogit y) + β)
  have hh : ContDiffOn ℝ 1 h Ω := by
    intro y hy
    have hlogit_cont : ContDiffAt ℝ 1 vecLogit y := by
      refine contDiffAt_pi.mpr fun i ↦ ?_
      have hpos_i : 0 < y i := (hy i).1
      have hlt_i : y i < 1 := (hy i).2
      have hne_i : y i / (1 - y i) ≠ 0 := div_ne_zero hpos_i.ne' (sub_pos.mpr hlt_i).ne'
      have hproj : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ u i) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt
      have hdiv : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ u i / (1 - u i)) y :=
        hproj.div (contDiffAt_const.sub hproj) (sub_pos.mpr hlt_i).ne'
      exact (Real.contDiffAt_log.mpr hne_i).comp y hdiv
    have hdot_cont : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ dotProduct a (vecLogit u) + β) y := by
      have hsum : (fun u : Fin n → ℝ ↦ dotProduct a (vecLogit u)) =
          fun u ↦ ∑ i : Fin n, a i * vecLogit u i := rfl
      have h1 : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ dotProduct a (vecLogit u)) y := by
        rw [hsum]
        exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ((contDiffAt_pi.mp hlogit_cont) i)
      exact h1.add contDiffAt_const
    exact ((contDiff_sigmoid.of_le le_top).contDiffAt.comp y hdot_cont).contDiffWithinAt
  let L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun q ↦ C *ᵥ q.1 + q.2 • w
      map_add' := fun q₁ q₂ ↦ by simp [Matrix.mulVec_add, add_smul]; abel
      map_smul' := fun c q ↦ by simp [Matrix.mulVec_smul, smul_add, mul_smul] }
  exact injective_of_graph_projection_det_ne_zero hne hopen hconv hh L hdet

end Papers.arxiv_2606_10806
