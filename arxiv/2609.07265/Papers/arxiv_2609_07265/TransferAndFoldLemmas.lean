module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.SubspaceLemmas

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Membership Translation, Preimage Transfer, and Fold Lemmas (`\label{lemB2}`–`\label{lemB3}`)

Formalization of Section 5.2–5.3 Lemmas `\label{lembasic}`,
and `\label{lemB3}` of Murad Banaji, *"On the computation of fold and cusp bifurcations in mass
action networks via dual equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`.

## Main declarations
- `lembasic_stoich`, `lembasic_altEq`, `lembasic`, `lemtransfer`: membership characterization in
  $\mathcal{M}$ and preimage transfer.
- `lemB2_equiv`, `lemB2`, `lemB3_equiv`, `lemB3`: Condition B2 and Condition B3 transfer
  equivalences.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 5.2–5.3.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

/-! ## Membership Translation `\label{lembasic}` and Preimage Transfer `\label{lemtransfer}` -/

section LemBasicAndTransfer

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

/-- Lemma `\label{lembasic}`(a): $\Gamma D_{c_0} u_0 \in \mathrm{im}(\hat{J} \Gamma)
\iff u_0 \in \mathcal{M}$. -/
theorem lembasic_stoich (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0) (u₀ : Fin m → ℝ) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let c₀ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
    M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * u₀) ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) ↔ u₀ ∈ subspaceM M P CS x₀ α₀ := by
  intro x₀ c₀
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := exists_flux_ray_at_zero CS hW hQ hG hα₀ hμ₀ hk₀
    ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  constructor
  · rintro ⟨s, hs⟩
    have hs_im : M.stoichiometricMatrixRing ℝ *ᵥ s ∈ M.stoichiometricSubspace ℝ := by
      rw [M.stoichiometricSubspace_eq_range_mulVecLin]; exact ⟨s, rfl⟩
    have hs' : M.stoichiometricMatrixRing ℝ *ᵥ
        (c₀ * (u₀ - vHatOf M x₀ (M.stoichiometricMatrixRing ℝ *ᵥ s))) = 0 := by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, mulVecLin_apply] at hs
      rw [stateJac_massActionMap M hx₀_pos k₀] at hs
      change M.stoichiometricMatrixRing ℝ *ᵥ
        (c₀ * vHatOf M x₀ (M.stoichiometricMatrixRing ℝ *ᵥ s)) =
        M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * u₀) at hs
      rw [mul_sub, mulVec_sub, hs, sub_self]
    rw [show u₀ = vHatOf M x₀ (M.stoichiometricMatrixRing ℝ *ᵥ s) +
        (u₀ - vHatOf M x₀ (M.stoichiometricMatrixRing ℝ *ᵥ s)) from by abel]
    exact add_mem (subspaceA_le_subspaceM M P CS x₀ α₀ (vHatOf_mem_subspaceA hs_im))
      (subspaceY_sup_subspaceZ_le_subspaceM M P CS x₀ α₀
        ((c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mp hs'))
  · intro hu₀
    obtain ⟨a, ha, y, hy, z, hz, rfl⟩ := (mem_subspaceM_iff M P CS x₀ α₀ u₀).mp hu₀
    obtain ⟨x, hx_im, rfl⟩ := (mem_subspaceA_iff M x₀ a).mp ha
    rw [M.stoichiometricSubspace_eq_range_mulVecLin] at hx_im; obtain ⟨s, rfl⟩ := hx_im
    refine ⟨s, ?_⟩
    have h0 := (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mpr
      (Submodule.mem_sup.mpr ⟨y, hy, z, hz, rfl⟩)
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, mulVecLin_apply]
    rw [stateJac_massActionMap M hx₀_pos k₀]
    change M.stoichiometricMatrixRing ℝ *ᵥ
        (c₀ * vHatOf M x₀ (M.stoichiometricMatrixRing ℝ *ᵥ s)) =
      M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * (vHatOf M x₀ (M.stoichiometricMatrixRing ℝ *ᵥ s) +
        y + z))
    rw [add_assoc, mul_add, mulVec_add, h0, add_zero]

/-- Lemma `\label{lembasic}`(b): block right-hand side membership in $\mathrm{im}\,J^{(f_K)}$
is equivalent to $u_1 + A u_3 \in \mathcal{M}$. -/
theorem lembasic_altEq (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hsolv : vecMatPow (CS.toFun α₀) W = vecMatPow k₀ W)
    (u₁ : Fin m → ℝ) (u₂ : Fin dQ → ℝ) (u₃ : Fin n → ℝ) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    ((vecMatPow k₀ W * (W *ᵥ u₁),
        Z *ᵥ (x₀ * (topGenInverse G *ᵥ u₁ + topSourceKernel Q *ᵥ u₂ + u₃))) :
          (Fin dW → ℝ) × (Fin dZ → ℝ)) ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      u₁ + exponentMatrixReal M *ᵥ u₃ ∈ subspaceM M P CS x₀ α₀ := by
  intro x₀
  have hcHat₀_pos := CS.toFun_mem_posOrthant hα₀
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  constructor
  · rintro ⟨⟨s₁, s₂⟩, hs⟩
    change stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) (s₁, s₂) = _ at hs
    rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ (s₁, s₂), Prod.mk.injEq] at hs
    have hWdiff : W *ᵥ (u₁ - vOf CS α₀ s₁) = 0 := by
      rw [mulVec_sub, sub_eq_zero]; ext r
      have hr := congrFun hs.1 r; rw [← hsolv] at hr
      exact (mul_left_cancel₀ (vecMatPow_ne_zero hcHat₀_pos W r) hr).symm
    have hZdiff : x₀ * (topGenInverse G *ᵥ (u₁ - vOf CS α₀ s₁) +
        topSourceKernel Q *ᵥ (u₂ - wOf μ₀ s₂) + u₃) ∈ M.stoichiometricSubspace ℝ := by
      rw [← hZ.mulVec_eq_zero_iff]
      have heq : x₀ * (topGenInverse G *ᵥ (u₁ - vOf CS α₀ s₁) +
            topSourceKernel Q *ᵥ (u₂ - wOf μ₀ s₂) + u₃) =
          x₀ * (topGenInverse G *ᵥ u₁ + topSourceKernel Q *ᵥ u₂ + u₃) -
            x₀ * (topGenInverse G *ᵥ vOf CS α₀ s₁ + topSourceKernel Q *ᵥ wOf μ₀ s₂) := by
        rw [mulVec_sub, mulVec_sub]; ext i; simp; ring
      have hs2 : Z *ᵥ (x₀ * (topGenInverse G *ᵥ vOf CS α₀ s₁ + topSourceKernel Q *ᵥ wOf μ₀ s₂)) =
          Z *ᵥ (x₀ * (topGenInverse G *ᵥ u₁ + topSourceKernel Q *ᵥ u₂ + u₃)) := hs.2
      rw [heq, mulVec_sub, hs2, sub_self]
    rw [M.stoichiometricSubspace_eq_range_mulVecLin] at hZdiff; obtain ⟨s₃, hs₃⟩ := hZdiff
    have hdiv : topGenInverse G *ᵥ (u₁ - vOf CS α₀ s₁) + topSourceKernel Q *ᵥ (u₂ - wOf μ₀ s₂) =
        M.stoichiometricMatrixRing ℝ *ᵥ s₃ / x₀ - u₃ := by
      ext i; have hi := congrFun hs₃ i; have hx0i := posOrthant_ne_zero hx₀_pos i
      simp only [mulVecLin_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply] at hi ⊢
      rw [eq_sub_iff_add_eq, eq_div_iff hx0i]; linarith
    obtain ⟨t, ht⟩ := exists_part_eq_of_genInverse_add_kernel hQ hG
      ((hW.mulVec_eq_zero_iff _).mp hWdiff) hdiv
    rw [show u₁ + exponentMatrixReal M *ᵥ u₃ = vHatOf M x₀ (M.stoichiometricMatrixRing ℝ *ᵥ s₃) +
        vOf CS α₀ s₁ + P.partMatrix *ᵥ t from by
      rw [eq_add_of_sub_eq ht, vHatOf_def, mulVec_sub]; abel]
    have hm : M.stoichiometricMatrixRing ℝ *ᵥ s₃ ∈ M.stoichiometricSubspace ℝ := by
      rw [M.stoichiometricSubspace_eq_range_mulVecLin]; exact ⟨s₃, rfl⟩
    exact add_mem (add_mem (subspaceA_le_subspaceM M P CS x₀ α₀ (vHatOf_mem_subspaceA hm))
      (subspaceY_le_subspaceM M P CS x₀ α₀ (vOf_mem_subspaceY CS α₀ s₁)))
      (subspaceZ_le_subspaceM M P CS x₀ α₀ (partMatrix_mulVec_mem_subspaceZ P t))
  · intro hmem
    obtain ⟨a, ha, y, hy, z, hz, heq⟩ := (mem_subspaceM_iff M P CS x₀ α₀ _).mp hmem
    obtain ⟨x, hx_im, rfl⟩ := (mem_subspaceA_iff M x₀ a).mp ha
    obtain ⟨s₁, rfl⟩ := (mem_subspaceY_iff CS α₀ y).mp hy
    obtain ⟨t, rfl⟩ := (mem_subspaceZ_iff P z).mp hz
    have h1 : u₁ - vOf CS α₀ s₁ = exponentMatrixReal M *ᵥ (x / x₀ - u₃) + P.partMatrix *ᵥ t := by
      rw [mulVec_sub, show u₁ - vOf CS α₀ s₁ =
          (u₁ + exponentMatrixReal M *ᵥ u₃) - exponentMatrixReal M *ᵥ u₃ - vOf CS α₀ s₁ from by
        abel, heq, vHatOf_def]; abel
    have hdiff_range : u₁ - vOf CS α₀ s₁ ∈ LinearMap.range (augSourceMatrix M P).mulVecLin :=
      ⟨Sum.elim (x / x₀ - u₃) t, by simp [h1]⟩
    obtain ⟨v_ker, hv_ker, -⟩ := existsUnique_kernel_of_genInverse_add hQ hG (x / x₀ - u₃) t
    let s₂ : Fin dQ → ℝ := μ₀ * (u₂ - v_ker)
    refine ⟨(s₁, s₂), ?_⟩
    change stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) (s₁, s₂) = _
    rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ (s₁, s₂)]
    refine Prod.ext ?_ ?_
    · have hW0 := (hW.mulVec_eq_zero_iff _).mpr hdiff_range
      rw [mulVec_sub, sub_eq_zero] at hW0
      change vecMatPow (CS.toFun α₀) W * (W *ᵥ vOf CS α₀ s₁) = _; rw [← hW0, hsolv]
    · have hw : wOf μ₀ s₂ = u₂ - v_ker := funext fun l ↦ by
        simp only [wOf_apply, s₂, Pi.mul_apply]
        exact mul_div_cancel_left₀ _ (posOrthant_ne_zero hμ₀ l)
      have hv_eq' : topGenInverse G *ᵥ (u₁ - vOf CS α₀ s₁) + topSourceKernel Q *ᵥ v_ker =
          x / x₀ - u₃ := h1 ▸ hv_ker
      have hdiff_Z : x₀ * (topGenInverse G *ᵥ vOf CS α₀ s₁ + topSourceKernel Q *ᵥ wOf μ₀ s₂) -
          x₀ * (topGenInverse G *ᵥ u₁ + topSourceKernel Q *ᵥ u₂ + u₃) = -x := by
        rw [hw]
        have hlin : topGenInverse G *ᵥ vOf CS α₀ s₁ + topSourceKernel Q *ᵥ (u₂ - v_ker) -
            (topGenInverse G *ᵥ u₁ + topSourceKernel Q *ᵥ u₂ + u₃) = -(x / x₀) := by
          rw [mulVec_sub] at hv_eq' ⊢; ext i; have hi := congrFun hv_eq' i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
        ext i; have hi := congrFun hlin i; have hx0i := posOrthant_ne_zero hx₀_pos i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.neg_apply] at hi ⊢
        have hmul := congrArg (x₀ i * ·) hi
        have hdiv : x₀ i * (x i / x₀ i) = x i := mul_div_cancel₀ _ hx0i; linarith
      rw [← hZ.mulVec_eq_zero_iff] at hx_im
      change Z *ᵥ (x₀ * (topGenInverse G *ᵥ vOf CS α₀ s₁ + topSourceKernel Q *ᵥ wOf μ₀ s₂)) =
        Z *ᵥ (x₀ * (topGenInverse G *ᵥ u₁ + topSourceKernel Q *ᵥ u₂ + u₃))
      rw [← sub_eq_zero, ← mulVec_sub, hdiff_Z, mulVec_neg, hx_im, neg_zero]

/-- Combined statement of Lemma `\label{lembasic}`(a)–(b). -/
theorem lembasic (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (u₀ u₁ : Fin m → ℝ) (u₂ : Fin dQ → ℝ) (u₃ : Fin n → ℝ) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let c₀ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
    (M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * u₀) ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) ↔ u₀ ∈ subspaceM M P CS x₀ α₀) ∧
    (((vecMatPow k₀ W * (W *ᵥ u₁),
        Z *ᵥ (x₀ * (topGenInverse G *ᵥ u₁ + topSourceKernel Q *ᵥ u₂ + u₃))) :
          (Fin dW → ℝ) × (Fin dZ → ℝ)) ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      u₁ + exponentMatrixReal M *ᵥ u₃ ∈ subspaceM M P CS x₀ α₀) :=
  ⟨lembasic_stoich hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hzero u₀,
   lembasic_altEq CS K hW hQ hG hZ hα₀ hμ₀ hk₀
     ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1 u₁ u₂ u₃⟩

/-- Lemma `\label{lemtransfer}`: technical preimage transfer between
$\hat{J} \hat{h} = \dots$ and $J h = \dots$. -/
theorem lemtransfer (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) (hq_ne : q ≠ 0)
    {x : Fin n → ℝ} (hx : x ∈ M.stoichiometricSubspace ℝ)
    {u₀ u₁ : Fin m → ℝ} {u₂ : Fin dQ → ℝ} {u₃ : Fin n → ℝ} (hu₀ : u₀ ∈ subspaceY CS α₀)
    (hu₀₁ : u₀ + u₁ ∈ LinearMap.range (augSourceMatrix M P).mulVecLin)
    (heq₁ : M.stoichiometricMatrixRing ℝ *ᵥ
      ((k₀ * vecMatPow (equilibriumParam CS G Q (α₀, μ₀) k₀) (exponentMatrixReal M)) *
        (vHatOf M (equilibriumParam CS G Q (α₀, μ₀) k₀) x - u₁ - exponentMatrixReal M *ᵥ u₃)) = 0)
    (heq₂ : Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
      (topGenInverse G *ᵥ (u₀ + u₁) + topSourceKernel Q *ᵥ u₂ + u₃)) = 0) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    ∃ t : ℝ, ∃ z ∈ subspaceZ P,
      topGenInverse G *ᵥ (u₀ + u₁) + topSourceKernel Q *ᵥ u₂ + u₃ = x / x₀ + t • (qHat / x₀) ∧
      u₀ = vHatOf M x₀ x - u₁ - exponentMatrixReal M *ᵥ u₃ + t • vHatOf M x₀ qHat + z := by
  intro x₀ qHat
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := exists_flux_ray_at_zero CS hW hQ hG hα₀ hμ₀ hk₀
    ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  set c₀ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
  set θ := u₁ + exponentMatrixReal M *ᵥ u₃
  set y := topGenInverse G *ᵥ (u₀ + u₁) + topSourceKernel Q *ᵥ u₂ + u₃
  have hAy : exponentMatrixReal M *ᵥ y - u₀ - θ ∈ subspaceZ P := by
    obtain ⟨t₁, ht₁⟩ := exists_part_eq_of_genInverse_add_kernel hQ hG hu₀₁
      (rfl : topGenInverse G *ᵥ (u₀ + u₁) + topSourceKernel Q *ᵥ u₂ = _)
    refine (mem_subspaceZ_iff P _).mpr ⟨-t₁, ?_⟩
    have hAy' : exponentMatrixReal M *ᵥ y =
        exponentMatrixReal M *ᵥ (topGenInverse G *ᵥ (u₀ + u₁) + topSourceKernel Q *ᵥ u₂) +
          exponentMatrixReal M *ᵥ u₃ := by simp [y, mulVec_add]
    rw [hAy', eq_sub_of_add_eq ht₁.symm, mulVec_neg]; simp only [θ]; abel
  have hy_im : x₀ * y ∈ M.stoichiometricSubspace ℝ := (hZ.mulVec_eq_zero_iff _).mp heq₂
  have hAy_mem : exponentMatrixReal M *ᵥ y ∈ subspaceA M x₀ := by
    refine (mem_subspaceA_iff M x₀ _).mpr ⟨x₀ * y, hy_im, ?_⟩
    rw [vHatOf_def]; congr 1; ext i
    rw [Pi.div_apply, Pi.mul_apply, mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀_pos i)]
  have h_nu₀_AZ : (-u₀) - θ ∈ subspaceA M x₀ ⊔ subspaceZ P := by
    rw [show (-u₀) - θ = -(exponentMatrixReal M *ᵥ y) + (exponentMatrixReal M *ᵥ y - u₀ - θ)
      from by abel]
    exact add_mem (Submodule.mem_sup_left (neg_mem hAy_mem)) (Submodule.mem_sup_right hAy)
  have hvx_YZ : vHatOf M x₀ x - θ ∈ subspaceY CS α₀ ⊔ subspaceZ P := by
    rw [← c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀]; simpa [θ, sub_sub] using heq₁
  obtain ⟨ttilde, z', hz', hcouple⟩ :=
    coupling_subspaceY_subspaceA hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 hq_ker hq_ne
      (neg_mem hu₀) h_nu₀_AZ (vHatOf_mem_subspaceA hx) hvx_YZ
  have hAy_diff : exponentMatrixReal M *ᵥ y - vHatOf M x₀ x + ttilde • vHatOf M x₀ qHat ∈
      subspaceZ P := by
    rw [show exponentMatrixReal M *ᵥ y - vHatOf M x₀ x + ttilde • vHatOf M x₀ qHat =
        (exponentMatrixReal M *ᵥ y - u₀ - θ) - z' -
          ((-u₀ + vHatOf M x₀ x) - (θ + ttilde • vHatOf M x₀ qHat + z')) from by abel,
      sub_eq_zero.mpr hcouple, sub_zero]
    exact sub_mem hAy hz'
  obtain ⟨hqHat_ker, hqHat_im, hqHat_ne'⟩ :=
    qHat_spec hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker
  have hJ_eq : stateJac (massActionMap M) (x₀, k₀) (x₀ * y) =
      stateJac (massActionMap M) (x₀, k₀) x := by
    set z'' := exponentMatrixReal M *ᵥ y - vHatOf M x₀ x + ttilde • vHatOf M x₀ qHat
    have h1 : c₀ * (exponentMatrixReal M *ᵥ y) =
        c₀ * vHatOf M x₀ x - ttilde • (c₀ * vHatOf M x₀ qHat) + c₀ * z'' := by
      ext j; simp only [z'', Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * vHatOf M x₀ qHat) = 0 := by
      have h0 := hqHat_ker; rwa [stateJac_massActionMap M hx₀_pos k₀ qHat] at h0
    have h3 : M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * z'') = 0 :=
      (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ z'').mpr
        (Submodule.mem_sup_right hAy_diff)
    rw [stateJac_massActionMap M hx₀_pos k₀ (x₀ * y), stateJac_massActionMap M hx₀_pos k₀ x]
    have hxy_div : (x₀ * y) / x₀ = y := funext fun i ↦ by
      rw [Pi.div_apply, Pi.mul_apply, mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀_pos i)]
    change M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * (exponentMatrixReal M *ᵥ ((x₀ * y) / x₀))) =
      M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * vHatOf M x₀ x)
    rw [hxy_div, h1, mulVec_add, mulVec_sub, mulVec_smul, h2, smul_zero, sub_zero, h3, add_zero]
  have hB0g := (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ
    hα₀ hμ₀ hk₀ hzero).mpr hB0
  have hker_diff : stateJac (massActionMap M) (x₀, k₀) (x₀ * y - x) = 0 := by
    rw [map_sub, hJ_eq, sub_self]
  obtain ⟨t, ht⟩ := hB0g.exists_smul_eq_of_mem_ker
    ((mem_ker_stateJac_stoichRestrictedMap_iff M x₀ k₀ ⟨qHat, hqHat_im⟩).mpr hqHat_ker)
    (fun h0 ↦ hqHat_ne' hq_ne (congrArg Subtype.val h0))
    ((mem_ker_stateJac_stoichRestrictedMap_iff M x₀ k₀ ⟨x₀ * y - x, sub_mem hy_im hx⟩).mpr
      hker_diff)
  have hxy_eq : x₀ * y = x + t • qHat := eq_add_of_sub_eq' (congrArg Subtype.val ht).symm
  have hy_eq : y = x / x₀ + t • (qHat / x₀) := funext fun i ↦ by
    have hi := congrFun hxy_eq i; have hx0i := posOrthant_ne_zero hx₀_pos i
    simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [← mul_div_cancel_left₀ (y i) hx0i, hi]; ring
  refine ⟨t, -(exponentMatrixReal M *ᵥ y - u₀ - θ), neg_mem hAy, hy_eq, ?_⟩
  rw [show exponentMatrixReal M *ᵥ y = vHatOf M x₀ x + t • vHatOf M x₀ qHat from by
    rw [hy_eq, mulVec_add, mulVec_smul]; rfl]
  simp only [θ]; abel

end LemBasicAndTransfer

section FoldBifurcationLemmas

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

/-- Negated `altEqBlock` right-hand side membership in `im J^{(f_K)}` iff `u ∈ subspaceM`. -/
theorem neg_altEqBlock_mem_range_iff (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hsolv : vecMatPow (CS.toFun α₀) W = vecMatPow k₀ W) (u : Fin m → ℝ) :
    (-(vecMatPow k₀ W * (W *ᵥ u)),
        -(Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ * (topGenInverse G *ᵥ u)))) ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      u ∈ subspaceM M P CS (equilibriumParam CS G Q (α₀, μ₀) k₀) α₀ := by
  have h := lembasic_altEq CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hsolv (-u) 0 0
  have hlhs : (vecMatPow k₀ W * (W *ᵥ (-u)),
      Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
        (topGenInverse G *ᵥ (-u) + topSourceKernel Q *ᵥ 0 + 0))) =
      (-(vecMatPow k₀ W * (W *ᵥ u)),
        -(Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ * (topGenInverse G *ᵥ u)))) := by
    refine Prod.ext (by rw [mulVec_neg, mul_neg]) ?_
    dsimp only; rw [mulVec_zero, add_zero, add_zero]; ext j; simp [mulVec_neg]
  dsimp only at h; rwa [hlhs, mulVec_zero, add_zero, neg_mem_iff] at h

/-- Witness extraction pairing nonzero kernel vectors under Condition B0. -/
theorem qHat_res_spec (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    ∃ q ∈ LinearMap.ker (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap,
      q ≠ 0 ∧ SatisfiesB0 (stoichRestrictedMap M x₀) (0, k₀) ∧
      let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
      ∃ hqHat_im : qHat ∈ M.stoichiometricSubspace ℝ,
        (⟨qHat, hqHat_im⟩ : M.stoichiometricSubspace ℝ) ∈
          LinearMap.ker (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap ∧
        (⟨qHat, hqHat_im⟩ : M.stoichiometricSubspace ℝ) ≠ 0 := by
  obtain ⟨q, hq_ker, hq_ne⟩ := hB0.exists_ne_zero_mem_ker
  obtain ⟨hqHat_ker, hqHat_im, hqHat_ne'⟩ :=
    qHat_spec hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker
  have hB0g := (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ
    hα₀ hμ₀ hk₀ hzero).mpr hB0
  exact ⟨q, hq_ker, hq_ne, hB0g, hqHat_im,
    (mem_ker_stateJac_stoichRestrictedMap_iff M _ k₀ _).mpr hqHat_ker,
    fun h0 ↦ hqHat_ne' hq_ne (congrArg Subtype.val h0)⟩

/-! ### Lemma `\label{lemB2}` (Condition B2) -/

/-- Lemma `\label{lemB2}`, five-way equivalence for a fixed nonzero $q \in \ker J^{(f_K)}$. -/
theorem lemB2_equiv (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    let v := vOf CS α₀ q.1
    let vHat := vHatOf M x₀ qHat
    (quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q q ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      quadForm (massActionMap M) (x₀, k₀) qHat qHat ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin)) ∧
    (quadForm (massActionMap M) (x₀, k₀) qHat qHat ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) ↔
      vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀) ∧
    (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀ ↔
      v ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀) ∧
    (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀ ↔
      CS.toFun α₀ * (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) ∈
        (subspaceA M x₀).map (diagonal (CS.toFun α₀)).mulVecLin ⊔
          LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin) := by
  intro x₀ qHat v vHat
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  have hcHat₀_pos := CS.toFun_mem_posOrthant hα₀
  have hsolv := ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  have h23 : quadForm (massActionMap M) (x₀, k₀) qHat qHat ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) ↔
      vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀ := by
    rw [quadForm_massActionMap_diag M hx₀_pos k₀ qHat]
    exact lembasic_stoich hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hzero _
  have h34 : vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀ ↔
      v ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀ := by
    have hsqM : vHat ^ 2 - v ^ 2 ∈ subspaceM M P CS x₀ α₀ :=
      subspaceY_sup_subspaceZ_le_subspaceM M P CS x₀ α₀
        (vHat_sq_sub_v_sq_mem_sup hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker).1
    exact ⟨fun h ↦ (show v ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) =
        (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) - (vHat ^ 2 - v ^ 2) by abel) ▸
      sub_mem h hsqM, fun h ↦ (show vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) =
        (vHat ^ 2 - v ^ 2) + (v ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) by abel) ▸
      add_mem hsqM h⟩
  have h14 : quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q q ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      v ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀ := by
    have hq_div := qHat_div_eq CS G Q hα₀ hμ₀ hk₀ q
    have heq := lembasic_altEq CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hsolv (-(v ^ 2))
      (-(wOf μ₀ q.2 ^ 2)) ((qHat / x₀) ^ 2)
    have hlhs : (vecMatPow k₀ W * (W *ᵥ (-(v ^ 2))),
        Z *ᵥ (x₀ * (topGenInverse G *ᵥ (-(v ^ 2)) + topSourceKernel Q *ᵥ (-(wOf μ₀ q.2 ^ 2)) +
          (qHat / x₀) ^ 2))) =
        quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q q := by
      rw [quadForm_altEqBlockMap_diag CS W G Q Z K hα₀ hμ₀ hk₀ hsolv hq_ker]
      refine Prod.ext (by rw [mulVec_neg, mul_neg]; rfl) (congrArg (Z *ᵥ ·) ?_)
      change x₀ * (topGenInverse G *ᵥ -(v ^ 2) + topSourceKernel Q *ᵥ -(wOf μ₀ q.2 ^ 2) +
          (qHat / x₀) ^ 2) =
        x₀ * ((topGenInverse G *ᵥ v + topSourceKernel Q *ᵥ wOf μ₀ q.2) ^ 2 -
          topGenInverse G *ᵥ (v ^ 2) - topSourceKernel Q *ᵥ (wOf μ₀ q.2 ^ 2))
      rw [mulVec_neg, mulVec_neg, ← hq_div]; ext i
      simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
    dsimp only at heq
    rw [hlhs, show -(v ^ 2) + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) =
      -(v ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) by abel, neg_mem_iff] at heq
    exact heq
  have h35 : vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀ ↔
      CS.toFun α₀ * (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) ∈
        (subspaceA M x₀).map (diagonal (CS.toFun α₀)).mulVecLin ⊔
          LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin := by
    let D := (diagonal (CS.toFun α₀)).mulVecLin
    have hD_apply (u : Fin m → ℝ) : D u = CS.toFun α₀ * u := by ext j; simp [D, mulVec_diagonal]
    have hD_inj : Function.Injective D := fun u₁ u₂ h ↦ funext fun j ↦ by
      have hj := congrFun h j; rw [hD_apply, hD_apply] at hj
      exact mul_left_cancel₀ (posOrthant_ne_zero hcHat₀_pos j) hj
    have hDM : (subspaceM M P CS x₀ α₀).map D =
        (subspaceA M x₀).map D ⊔ LinearMap.ker (M.stoichiometricMatrixRing ℝ).mulVecLin := by
      rw [subspaceM_def, sup_assoc, Submodule.map_sup,
        ← ker_stoich_eq_map_sup_subspaceY_subspaceZ hfac CS hα₀]
    rw [← hD_apply, ← hDM, Submodule.mem_map]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ hD_inj heq ▸ hu⟩
  exact ⟨(h14.trans h34.symm).trans h23.symm, h23, h34, h35⟩

/-- Lemma `\label{lemB2}`: Condition B2 holds for `stoichRestrictedMap M x₀` at `(0, k₀)` iff it
holds for `altEqBlockMap` at `((α₀, μ₀), k₀)`. -/
theorem lemB2 (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)) :
    SatisfiesB2 (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) ↔
      SatisfiesB2 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) := by
  obtain ⟨q, hq_ker, hq_ne, hB0g, hqHat_im, hqRes_ker, hqRes_ne⟩ :=
    qHat_res_spec hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0
  rw [satisfiesB2_iff_of_ne_zero hB0g hqRes_ker hqRes_ne,
    satisfiesB2_iff_of_ne_zero hB0 hq_ker hq_ne,
    mem_range_stateJac_stoichRestrictedMap_iff, coe_quadForm_stoichRestrictedMap]
  exact (lemB2_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker).1.symm


/-! ### Lemma `\label{lemB3}` (Condition B3) -/

/-- Lemma `\label{lemB3}` for fixed parameter index $i$. -/
theorem lemB3_equiv (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0) (i : Fin m) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    (paramPartial (stoichRestrictedMap M x₀) (0, k₀) i ∈
        LinearMap.range (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap ↔
      Pi.single i (1 : ℝ) / k₀ ∈ subspaceM M P CS x₀ α₀) ∧
    (paramPartial (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      Pi.single i (1 : ℝ) / k₀ ∈ subspaceM M P CS x₀ α₀) := by
  intro x₀
  have hsolv := ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  refine ⟨?_, ?_⟩
  · rw [mem_range_stateJac_stoichRestrictedMap_iff, coe_paramPartial_stoichRestrictedMap,
      paramPartial_massActionMap M x₀ hk₀ i]
    exact lembasic_stoich hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hzero (Pi.single i 1 / k₀)
  · rw [paramPartial_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ i]
    exact neg_altEqBlock_mem_range_iff CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hsolv _

/-- Lemma `\label{lemB3}`: `SatisfiesB3By` and `SatisfiesB3` equivalences. -/
theorem lemB3 (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0) :
    (∀ i : Fin m,
      SatisfiesB3By (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) i ↔
        SatisfiesB3By (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i) ∧
    (SatisfiesB3 (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) ↔
      SatisfiesB3 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)) := by
  have hby : ∀ i : Fin m,
      SatisfiesB3By (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) i ↔
        SatisfiesB3By (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i := fun i ↦ by
    have h := lemB3_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero i
    rw [satisfiesB3By_iff, satisfiesB3By_iff]; exact not_congr (h.1.trans h.2.symm)
  rw [satisfiesB3_iff, satisfiesB3_iff]; exact ⟨hby, exists_congr hby⟩


end FoldBifurcationLemmas

end Papers.arxiv_2609_07265
