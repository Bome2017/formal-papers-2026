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

public import Papers.arxiv_2609_07265.TransferAndFoldLemmas

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cusp Bifurcation Lemmas (`\label{lemB4}` and `\label{lemB5}`)

Formalization of Section 5.3 Lemmas `\label{lemB4}` (Condition B4) and `\label{lemB5}`
(Condition B5) of Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action
networks via dual equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`.

## Main declarations
- `lemB4_equiv`, `lemB4`: Condition B4 equivalence.
- `lemB5_fst`, `lemB5_snd`, `lemB5`: Condition B5 equivalence.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 5.3 (lines
  1010–1128).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

section CuspBifurcationLemmas

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

/-! ### Lemma `\label{lemB4}` (Condition B4) -/

/-- Lemma `\label{lemB4}`, three-way equivalence for fixed preimages $\hat{h}$ and $h$. -/
theorem lemB4_equiv (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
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
    {hHat : Fin n → ℝ} (hhHat_im : hHat ∈ M.stoichiometricSubspace ℝ)
    (hhHat : stateJac (massActionMap M) (equilibriumParam CS G Q (α₀, μ₀) k₀, k₀) hHat =
      quadForm (massActionMap M) (equilibriumParam CS G Q (α₀, μ₀) k₀, k₀)
        (fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q)
        (fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q))
    {h : (Fin dα → ℝ) × (Fin dQ → ℝ)}
    (hh : stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) h =
      quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q q) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    let vHat := vHatOf M x₀ qHat
    let phiHat := (2 : ℝ) • (vHat ^ 3 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 3)) +
      (3 : ℝ) • (vHat * (vHatOf M x₀ hHat - vHat ^ 2 +
        exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2))) -
      (3 : ℝ) • (exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat / x₀)))
    (cubicForm (massActionMap M) (x₀, k₀) qHat qHat qHat -
        (3 : ℝ) • quadForm (massActionMap M) (x₀, k₀) qHat hHat ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) ↔
      phiHat ∈ subspaceM M P CS x₀ α₀) ∧
    (cubicForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q q q -
        (3 : ℝ) • quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      phiHat ∈ subspaceM M P CS x₀ α₀) := by
  intro x₀ qHat vHat phiHat
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  have hsolv := ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  set v := vOf CS α₀ q.1; set vh := vOf CS α₀ h.1
  set w := wOf μ₀ q.2; set wh := wOf μ₀ h.2
  set c₀ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
  have hq_div := qHat_div_eq CS G Q hα₀ hμ₀ hk₀ q
  have hhHat_eq : M.stoichiometricMatrixRing ℝ *ᵥ
      (c₀ * (vHatOf M x₀ hHat - v ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2))) = 0 := by
    have hs : M.stoichiometricMatrixRing ℝ *ᵥ
        (c₀ * (vHatOf M x₀ hHat - vHat ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2))) = 0 := by
      have heq : c₀ * (vHatOf M x₀ hHat - vHat ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) =
          c₀ * exponentMatrixReal M *ᵥ (hHat / x₀) -
            c₀ * (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) := by
        ext j; simp [vHat, vHatOf_def]; ring
      rw [heq, mulVec_sub, show M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * exponentMatrixReal M *ᵥ
            (hHat / x₀)) = stateJac (massActionMap M) (x₀, k₀) hHat from by
          rw [stateJac_massActionMap M hx₀_pos k₀ hHat, mul_assoc]]
      dsimp only [vHat, vHatOf_def]
      rw [← quadForm_massActionMap_diag M hx₀_pos k₀ qHat, hhHat, sub_self]
    obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := exists_flux_ray_at_zero CS hW hQ hG hα₀ hμ₀ hk₀ hsolv
    have h1 := (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mp hs
    have hsq := (vHat_sq_sub_v_sq_mem_sup hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker).1
    have h2 : vHatOf M x₀ hHat - v ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) =
        (vHatOf M x₀ hHat - vHat ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) +
          (vHat ^ 2 - v ^ 2) := by abel
    exact (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mpr (h2 ▸ add_mem h1 hsq)
  have h13 : cubicForm (massActionMap M) (x₀, k₀) qHat qHat qHat -
        (3 : ℝ) • quadForm (massActionMap M) (x₀, k₀) qHat hHat ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) ↔
      phiHat ∈ subspaceM M P CS x₀ α₀ := by
    have heq : cubicForm (massActionMap M) (x₀, k₀) qHat qHat qHat -
        (3 : ℝ) • quadForm (massActionMap M) (x₀, k₀) qHat hHat =
        M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * (-phiHat)) := by
      rw [cubicForm_massActionMap_diag M hx₀_pos k₀ qHat,
        quadForm_massActionMap M hx₀_pos k₀ qHat hHat]
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_sum,
        ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [phiHat, vHat, vHatOf_def, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        Pi.smul_apply, Pi.pow_apply, Pi.neg_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, c₀]
      have h3 : ((3 : Fin m → ℝ) j) = 3 := rfl
      have h2 : ((2 : Fin m → ℝ) j) = 2 := rfl
      dsimp only [x₀, qHat] at *; rw [h3, h2]; ring
    rw [heq]
    exact (lembasic_stoich hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hzero (-phiHat)).trans neg_mem_iff
  have h23 : cubicForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q q q -
        (3 : ℝ) • quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      phiHat ∈ subspaceM M P CS x₀ α₀ := by
    have hhh := hh
    rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ h,
      quadForm_altEqBlockMap_diag CS W G Q Z K hα₀ hμ₀ hk₀ hsolv hq_ker, Prod.mk.injEq] at hhh
    have hW_v : W *ᵥ (vh + v ^ 2) = 0 := by
      rw [mulVec_add, add_eq_zero_iff_eq_neg]; ext r
      have hr := congrFun hhh.1 r
      change (vecMatPow (CS.toFun α₀) W * (W *ᵥ vh)) r =
        (-(vecMatPow k₀ W * (W *ᵥ v ^ 2))) r at hr
      rw [hsolv, Pi.neg_apply, Pi.mul_apply, Pi.mul_apply, ← mul_neg] at hr
      rw [Pi.neg_apply, mul_left_cancel₀ (vecMatPow_ne_zero hk₀ W r) hr]
    set yStar := topGenInverse G *ᵥ (vh + v ^ 2) + topSourceKernel Q *ᵥ (wh + w ^ 2) -
      (qHat / x₀) ^ 2
    have hyStar_Z : Z *ᵥ (x₀ * yStar) = 0 := by
      have hr2 : Z *ᵥ (x₀ * (topGenInverse G *ᵥ vh + topSourceKernel Q *ᵥ wh)) -
          Z *ᵥ (x₀ * ((qHat / x₀) ^ 2 - topGenInverse G *ᵥ (v ^ 2) -
            topSourceKernel Q *ᵥ (w ^ 2))) = 0 := by
        rw [sub_eq_zero]; have h2 := hhh.2
        change Z *ᵥ (x₀ * (topGenInverse G *ᵥ vh + topSourceKernel Q *ᵥ wh)) =
          Z *ᵥ (x₀ * ((topGenInverse G *ᵥ v + topSourceKernel Q *ᵥ w) ^ 2 -
            topGenInverse G *ᵥ (v ^ 2) - topSourceKernel Q *ᵥ (w ^ 2))) at h2
        rwa [← hq_div] at h2
      rw [← mulVec_sub] at hr2; convert hr2 using 2; ext i
      simp only [yStar, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, mulVec_add, w, wh]; ring
    have hhHat_eq' : M.stoichiometricMatrixRing ℝ *ᵥ
        (c₀ * (vHatOf M x₀ hHat - v ^ 2 - exponentMatrixReal M *ᵥ (-((qHat / x₀) ^ 2)))) = 0 := by
      rwa [mulVec_neg, sub_neg_eq_add]
    obtain ⟨t, z, hzZ, hyStar_eq, hvh_eq⟩ := lemtransfer hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero
      hB0 hq_ker hq_ne hhHat_im (vOf_mem_subspaceY CS α₀ h.1) ((hW.mulVec_eq_zero_iff _).mp hW_v)
      hhHat_eq' (by simpa [yStar, sub_eq_add_neg] using hyStar_Z)
    have hyStar_eq' : yStar = hHat / x₀ + t • (qHat / x₀) := by
      simpa [yStar, sub_eq_add_neg] using hyStar_eq
    have hvh_eq' : vh = -v ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) +
        vHatOf M x₀ hHat + t • vHat + z := by
      change vh = _ at hvh_eq; rw [hvh_eq, mulVec_neg]; ext j; simp [vHat]; ring
    have hlemb := lembasic_altEq CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hsolv
      ((2 : ℝ) • v ^ 3 + (3 : ℝ) • (v * vh)) ((2 : ℝ) • w ^ 3 + (3 : ℝ) • (w * wh))
      (-((2 : ℝ) • (qHat / x₀) ^ 3 + (3 : ℝ) • ((qHat / x₀) * yStar)))
    have hlhs : (vecMatPow k₀ W * (W *ᵥ ((2 : ℝ) • v ^ 3 + (3 : ℝ) • (v * vh))),
        Z *ᵥ (x₀ * (topGenInverse G *ᵥ ((2 : ℝ) • v ^ 3 + (3 : ℝ) • (v * vh)) +
          topSourceKernel Q *ᵥ ((2 : ℝ) • w ^ 3 + (3 : ℝ) • (w * wh)) +
          -((2 : ℝ) • (qHat / x₀) ^ 3 + (3 : ℝ) • ((qHat / x₀) * yStar))))) =
        cubicForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q q q -
          (3 : ℝ) • quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h := by
      rw [cubicForm_altEqBlockMap_diag CS W G Q Z K hα₀ hμ₀ hk₀ hsolv hq_ker,
        quadForm_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ hsolv hq_ker]
      refine Prod.ext ?_ ?_
      · rw [mulVec_add, mulVec_smul, mulVec_smul]
        ext r; rw [Prod.fst_sub, Prod.smul_fst]; simp only [Pi.sub_apply, Pi.add_apply,
          Pi.mul_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, v, vh, vOf_def]; ring
      · ext j; rw [Prod.snd_sub, Prod.smul_snd]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_sum,
          ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        have hq' := congrFun hq_div i
        simp only [yStar, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply,
          Pi.smul_apply, smul_eq_mul, mulVec_add, mulVec_smul, v, vh, w, wh, vOf_def,
          wOf_def] at hq' ⊢
        rw [← hq']; ring
    set phiPrime := (2 : ℝ) • v ^ 3 + (3 : ℝ) • (v * vh) -
      (2 : ℝ) • (exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 3)) -
      (3 : ℝ) • (exponentMatrixReal M *ᵥ ((qHat / x₀) * yStar))
    have hphiPrime_eq : ((2 : ℝ) • v ^ 3 + (3 : ℝ) • (v * vh)) +
        exponentMatrixReal M *ᵥ (-((2 : ℝ) • (qHat / x₀) ^ 3 +
          (3 : ℝ) • ((qHat / x₀) * yStar))) = phiPrime := by
      simp [phiPrime, mulVec_neg, mulVec_add, mulVec_smul]; abel
    dsimp only at hlemb; rw [hlhs, hphiPrime_eq] at hlemb
    set phi := -v ^ 3 - (2 : ℝ) • (exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 3)) +
      (3 : ℝ) • (v * (exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2))) +
      (3 : ℝ) • (v * vHatOf M x₀ hHat - exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat / x₀)))
    have hdiff1 : phiPrime - phi = (3 : ℝ) • (v * z) +
        ((3 : ℝ) • t) • (v * vHat - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) := by
      dsimp only [phiPrime]; rw [hvh_eq', hyStar_eq']
      have hqt : exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat / x₀ + t • (qHat / x₀))) =
          exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat / x₀)) +
            t • (exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) := by
        rw [← mulVec_smul, ← mulVec_add]; congr 1; ext i; simp; ring
      rw [hqt]; ext j
      simp only [phi, vHat, vHatOf_def, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
        Pi.pow_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hdiff1_mem : phiPrime - phi ∈ subspaceM M P CS x₀ α₀ := by
      rw [hdiff1]
      have hz1 : v * z ∈ subspaceM M P CS x₀ α₀ := subspaceY_le_subspaceM M P CS x₀ α₀ (by
        rw [mul_comm]
        exact mul_mem_subspaceY_of_mem_subspaceZ CS α₀ hzZ (vOf_mem_subspaceY _ _ _))
      have hdiff_v := vHat_sub_v_mem_subspaceZ CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker
      have hqHat_im := (qHat_spec hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker).2.1
      have hB2v : v ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀ := by
        refine (lemB2_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker).2.2.1.mp <|
          (lemB2_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker).2.1.mp ?_
        have hmem := (mem_range_stateJac_stoichRestrictedMap_iff M x₀ k₀
          (quadForm (stoichRestrictedMap M x₀) (0, k₀) ⟨qHat, hqHat_im⟩ ⟨qHat, hqHat_im⟩)).mp
          ⟨⟨hHat, hhHat_im⟩, Subtype.ext <| by
            change ((stateJac (stoichRestrictedMap M x₀) (0, k₀) ⟨hHat, hhHat_im⟩ :
                M.stoichiometricSubspace ℝ) : Fin n → ℝ) = _
            rw [coe_stateJac_stoichRestrictedMap, hhHat, coe_quadForm_stoichRestrictedMap]⟩
        rwa [coe_quadForm_stoichRestrictedMap] at hmem
      have hvv_mem : v * vHat - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈
          subspaceM M P CS x₀ α₀ := by
        rw [show v * vHat - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) =
            (v ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) + v * (vHat - v) from by
          ext j; simp; ring]
        exact add_mem hB2v (subspaceY_le_subspaceM M P CS x₀ α₀ (by
          rw [mul_comm]; exact mul_mem_subspaceY_of_mem_subspaceZ CS α₀ hdiff_v
            (vOf_mem_subspaceY CS α₀ q.1)))
      exact add_mem (Submodule.smul_mem _ _ hz1) (Submodule.smul_mem _ _ hvv_mem)
    have hdiff2 : phiHat - phi =
        (3 : ℝ) • ((vHatOf M x₀ hHat - vHat ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) *
          (vHat - v)) + (3 : ℝ) • (v * ((vHat - v) ^ 2)) + (2 : ℝ) • ((vHat - v) ^ 3) := by
      ext j; simp only [phiHat, phi, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
        Pi.pow_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hdiff2_mem : phiHat - phi ∈ subspaceM M P CS x₀ α₀ := by
      rw [hdiff2]
      have hz_v := vHat_sub_v_mem_subspaceZ CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker
      obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := exists_flux_ray_at_zero CS hW hQ hG hα₀ hμ₀ hk₀ hsolv
      have hsup_h := (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mp hhHat_eq
      have hsq := (vHat_sq_sub_v_sq_mem_sup hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker).1
      have h1_sup : vHatOf M x₀ hHat - vHat ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈
          subspaceY CS α₀ ⊔ subspaceZ P := by
        rw [show vHatOf M x₀ hHat - vHat ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) =
            (vHatOf M x₀ hHat - v ^ 2 + exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) -
              (vHat ^ 2 - v ^ 2) from by abel]
        exact sub_mem hsup_h hsq
      exact add_mem (add_mem
        (Submodule.smul_mem _ _ (subspaceY_sup_subspaceZ_le_subspaceM M P CS x₀ α₀ (by
          rw [mul_comm]; exact mul_mem_sup_of_mem_subspaceZ CS α₀ hz_v h1_sup)))
        (Submodule.smul_mem _ _ (subspaceY_le_subspaceM M P CS x₀ α₀ (by
          rw [mul_comm]; exact mul_mem_subspaceY_of_mem_subspaceZ CS α₀
            (pow_mem_subspaceZ hz_v 2) (vOf_mem_subspaceY CS α₀ q.1)))))
        (Submodule.smul_mem _ _ (subspaceZ_le_subspaceM M P CS x₀ α₀ (pow_mem_subspaceZ hz_v 3)))
    have hmem_p : phiPrime ∈ subspaceM M P CS x₀ α₀ ↔ phi ∈ subspaceM M P CS x₀ α₀ :=
      ⟨fun hp ↦ by simpa using sub_mem hp hdiff1_mem,
       fun hp ↦ by simpa using add_mem hdiff1_mem hp⟩
    have hmem_h : phiHat ∈ subspaceM M P CS x₀ α₀ ↔ phi ∈ subspaceM M P CS x₀ α₀ :=
      ⟨fun hp ↦ by simpa using sub_mem hp hdiff2_mem,
       fun hp ↦ by simpa using add_mem hdiff2_mem hp⟩
    exact hlemb.trans (hmem_p.trans hmem_h.symm)
  exact ⟨h13, h23⟩

/-- Lemma `\label{lemB4}`: under B0 and B2, Condition B4 holds for `stoichRestrictedMap M x₀`
at `(0, k₀)` iff it holds for `altEqBlockMap` at `((α₀, μ₀), k₀)`. -/
theorem lemB4 (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    (hB2 : SatisfiesB2 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)) :
    SatisfiesB4 (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) ↔
      SatisfiesB4 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) := by
  set x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
  obtain ⟨q, hq_ker, hq_ne, hB0g, hqHat_im, hqRes_ker, hqRes_ne⟩ :=
    qHat_res_spec hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0
  have hB2g := (lemB2 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0).mpr hB2
  set qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
  obtain ⟨h, hh⟩ := satisfiesB2_iff.mp hB2 q hq_ker hq_ne
  obtain ⟨hHat, hhHat⟩ := satisfiesB2_iff.mp hB2g ⟨qHat, hqHat_im⟩ hqRes_ker hqRes_ne
  have hhHat_val : stateJac (massActionMap M) (x₀, k₀) hHat.1 =
      quadForm (massActionMap M) (x₀, k₀) qHat qHat := by
    have hcoe := congrArg Subtype.val hhHat
    change ((stateJac (stoichRestrictedMap M x₀) (0, k₀) hHat :
        M.stoichiometricSubspace ℝ) : Fin n → ℝ) = _ at hcoe
    rwa [coe_stateJac_stoichRestrictedMap, coe_quadForm_stoichRestrictedMap] at hcoe
  rw [satisfiesB4_iff_of_ne_zero hB0g hB2g hqRes_ker hqRes_ne hhHat,
    satisfiesB4_iff_of_ne_zero hB0 hB2 hq_ker hq_ne hh,
    mem_range_stateJac_stoichRestrictedMap_iff]
  have hsub_val : ((cubicForm (stoichRestrictedMap M x₀) (0, k₀) ⟨qHat, hqHat_im⟩
        ⟨qHat, hqHat_im⟩ ⟨qHat, hqHat_im⟩ -
      3 • quadForm (stoichRestrictedMap M x₀) (0, k₀) ⟨qHat, hqHat_im⟩ hHat :
        M.stoichiometricSubspace ℝ) : Fin n → ℝ) =
      cubicForm (massActionMap M) (x₀, k₀) qHat qHat qHat -
        (3 : ℝ) • quadForm (massActionMap M) (x₀, k₀) qHat hHat.1 := by
    change ((cubicForm (stoichRestrictedMap M x₀) (0, k₀) ⟨qHat, hqHat_im⟩
        ⟨qHat, hqHat_im⟩ ⟨qHat, hqHat_im⟩ : M.stoichiometricSubspace ℝ) : Fin n → ℝ) -
      (3 : ℕ) • ((quadForm (stoichRestrictedMap M x₀) (0, k₀) ⟨qHat, hqHat_im⟩ hHat :
        M.stoichiometricSubspace ℝ) : Fin n → ℝ) = _
    rw [coe_cubicForm_stoichRestrictedMap, coe_quadForm_stoichRestrictedMap,
      ← Nat.cast_smul_eq_nsmul ℝ 3, Nat.cast_ofNat]
  rw [hsub_val]
  have heq := lemB4_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 hq_ker hq_ne
    hHat.2 hhHat_val hh
  rw [show (3 : ℕ) • quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h =
    (3 : ℝ) • quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h from by
    rw [← Nat.cast_smul_eq_nsmul ℝ 3, Nat.cast_ofNat]]
  exact not_congr (heq.1.trans heq.2.symm)


/-! ### Lemma `\label{lemB5}` (Condition B5) -/

/-- Lemma `\label{lemB5}`(i): directional parameter derivatives lie in the respective Jacobian
ranges iff $\theta = (K_1 e_i + K_2 e_j) / \kappa_0 \in \mathcal{M}$. -/
theorem lemB5_fst (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (i j : Fin m) (K₁ K₂ : ℝ) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let theta := (K₁ • Pi.single i (1 : ℝ) + K₂ • Pi.single j 1) / k₀
    (dirParamDeriv (massActionMap M) (x₀, k₀) i j K₁ K₂ ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) ↔
      theta ∈ subspaceM M P CS x₀ α₀) ∧
    (dirParamDeriv (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j K₁ K₂ ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      theta ∈ subspaceM M P CS x₀ α₀) := by
  intro x₀ theta
  have hsolv := ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  refine ⟨?_, ?_⟩
  · rw [dirParamDeriv_massActionMap M x₀ hk₀ i j K₁ K₂]
    exact lembasic_stoich hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hzero theta
  · rw [dirParamDeriv_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ i j K₁ K₂]
    exact neg_altEqBlock_mem_range_iff CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hsolv theta

/-- Lemma `\label{lemB5}`(ii): under `(i)`, the mixed transversality conditions for chosen
preimages $\hat{h}, h$ are equivalent to $\hat{v} \circ \theta - \hat{v} \circ \hat{v}_{\hat{h}} +
A(\hat{q}^* \circ \hat{h}^*) \in \mathcal{M}$. -/
theorem lemB5_snd (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    (hB2 : SatisfiesB2 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)} (hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap)
    (hq_ne : q ≠ 0) (i j : Fin m) (K₁ K₂ : ℝ)
    {hHat : Fin n → ℝ} (hhHat_im : hHat ∈ M.stoichiometricSubspace ℝ)
    (hhHat : stateJac (massActionMap M) (equilibriumParam CS G Q (α₀, μ₀) k₀, k₀) hHat =
      dirParamDeriv (massActionMap M) (equilibriumParam CS G Q (α₀, μ₀) k₀, k₀) i j K₁ K₂)
    {h : (Fin dα → ℝ) × (Fin dQ → ℝ)}
    (hh : stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) h =
      dirParamDeriv (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j K₁ K₂) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
    let vHat := vHatOf M x₀ qHat
    let theta := (K₁ • Pi.single i (1 : ℝ) + K₂ • Pi.single j 1) / k₀
    let psi := vHat * theta - vHat * vHatOf M x₀ hHat +
      exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat / x₀))
    (dirParamStateJac (massActionMap M) (x₀, k₀) i j K₁ K₂ qHat -
        quadForm (massActionMap M) (x₀, k₀) qHat hHat ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) ↔
      psi ∈ subspaceM M P CS x₀ α₀) ∧
    (dirParamStateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j K₁ K₂ q -
        quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      psi ∈ subspaceM M P CS x₀ α₀) := by
  intro x₀ qHat vHat theta psi
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  have hsolv := ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  set v := vOf CS α₀ q.1; set vh := vOf CS α₀ h.1
  set w := wOf μ₀ q.2; set wh := wOf μ₀ h.2
  set c₀ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
  have hq_div := qHat_div_eq CS G Q hα₀ hμ₀ hk₀ q
  have h13 : dirParamStateJac (massActionMap M) (x₀, k₀) i j K₁ K₂ qHat -
        quadForm (massActionMap M) (x₀, k₀) qHat hHat ∈
        LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) ↔
      psi ∈ subspaceM M P CS x₀ α₀ := by
    have heq : dirParamStateJac (massActionMap M) (x₀, k₀) i j K₁ K₂ qHat -
        quadForm (massActionMap M) (x₀, k₀) qHat hHat =
        M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * psi) := by
      rw [dirParamStateJac_massActionMap M hx₀_pos hk₀ i j K₁ K₂ qHat,
        quadForm_massActionMap M hx₀_pos k₀ qHat hHat, ← mulVec_sub]
      congr 1; ext l
      simp only [psi, theta, vHat, vHatOf_def, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, c₀]
      ring
    rw [heq]; exact lembasic_stoich hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hzero psi
  have h23 : dirParamStateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j K₁ K₂ q -
        quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h ∈
        LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap ↔
      psi ∈ subspaceM M P CS x₀ α₀ := by
    have hhHat_eq : M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * (vHatOf M x₀ hHat - theta)) = 0 := by
      have hh' := hhHat
      rw [stateJac_massActionMap M hx₀_pos k₀ hHat,
        dirParamDeriv_massActionMap M x₀ hk₀ i j K₁ K₂] at hh'
      rw [mul_sub, mulVec_sub, sub_eq_zero]; simpa [c₀, vHatOf_def, theta] using hh'
    have hhh := hh
    rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ h,
      dirParamDeriv_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ i j K₁ K₂, Prod.mk.injEq] at hhh
    have hW_v : W *ᵥ (vh + theta) = 0 := by
      rw [mulVec_add, add_eq_zero_iff_eq_neg]; ext r
      have hr := congrFun hhh.1 r
      change (vecMatPow (CS.toFun α₀) W * (W *ᵥ vh)) r = (-(vecMatPow k₀ W * (W *ᵥ theta))) r
        at hr
      rw [hsolv, Pi.neg_apply, Pi.mul_apply, Pi.mul_apply, ← mul_neg] at hr
      rw [Pi.neg_apply, mul_left_cancel₀ (vecMatPow_ne_zero hk₀ W r) hr]
    have hyZ : Z *ᵥ (x₀ * (topGenInverse G *ᵥ (vh + theta) + topSourceKernel Q *ᵥ wh)) = 0 := by
      have h2 := hhh.2
      change Z *ᵥ (x₀ * (topGenInverse G *ᵥ vh + topSourceKernel Q *ᵥ wh)) =
        -(Z *ᵥ (x₀ * (topGenInverse G *ᵥ theta))) at h2
      rw [← sub_eq_zero, sub_neg_eq_add, ← mulVec_add] at h2
      convert h2 using 2; ext l; simp only [Pi.mul_apply, Pi.add_apply, mulVec_add]; ring
    have hhHat_eq' : M.stoichiometricMatrixRing ℝ *ᵥ
        (c₀ * (vHatOf M x₀ hHat - theta - exponentMatrixReal M *ᵥ 0)) = 0 := by
      simpa [mulVec_zero, sub_zero] using hhHat_eq
    obtain ⟨t, z, hzZ, hy_eq, hvh_eq⟩ := lemtransfer hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero
      hB0 hq_ker hq_ne hhHat_im (vOf_mem_subspaceY CS α₀ h.1) ((hW.mulVec_eq_zero_iff _).mp hW_v)
      hhHat_eq' (by simpa using hyZ)
    have hy_eq' : topGenInverse G *ᵥ (vh + theta) + topSourceKernel Q *ᵥ wh =
        hHat / x₀ + t • (qHat / x₀) := by simpa using hy_eq
    have hvh_eq' : vh = -theta + vHatOf M x₀ hHat + t • vHat + z := by
      change vh = _ at hvh_eq; rw [hvh_eq, mulVec_zero, sub_zero]; ext l; simp [vHat]; ring
    have hlemb := lembasic_altEq CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hsolv (v * vh) (w * wh)
      (-((qHat / x₀) * (topGenInverse G *ᵥ (vh + theta) + topSourceKernel Q *ᵥ wh)))
    have hlhs : (vecMatPow k₀ W * (W *ᵥ (v * vh)),
        Z *ᵥ (x₀ * (topGenInverse G *ᵥ (v * vh) + topSourceKernel Q *ᵥ (w * wh) +
          -((qHat / x₀) * (topGenInverse G *ᵥ (vh + theta) + topSourceKernel Q *ᵥ wh))))) =
        dirParamStateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j K₁ K₂ q -
          quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h := by
      rw [dirParamStateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ i j K₁ K₂ q,
        quadForm_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ hsolv hq_ker]
      refine Prod.ext (by rw [Prod.fst_sub, zero_sub, neg_neg]; rfl) ?_
      rw [Prod.snd_sub, ← mulVec_neg, ← mulVec_sub]; refine congrArg (Z *ᵥ ·) (funext fun s ↦ ?_)
      have hq' := congrFun hq_div s
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, mulVec_add, v, vh, w, wh,
        theta, vOf_def, wOf_def] at hq' ⊢
      rw [← hq']; ring
    set psiPrime := v * vh + exponentMatrixReal M *ᵥ
      (-((qHat / x₀) * (topGenInverse G *ᵥ (vh + theta) + topSourceKernel Q *ᵥ wh)))
    dsimp only at hlemb; rw [hlhs] at hlemb
    have hdiff1 : psiPrime - (vHat * vh - exponentMatrixReal M *ᵥ
        ((qHat / x₀) * (topGenInverse G *ᵥ (vh + theta) + topSourceKernel Q *ᵥ wh))) =
        -(vHat - v) * vh := by dsimp only [psiPrime]; rw [mulVec_neg]; ext l; simp; ring
    have hdiff1_mem : -(vHat - v) * vh ∈ subspaceM M P CS x₀ α₀ := by
      have hz := vHat_sub_v_mem_subspaceZ CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker
      rw [show -(vHat - v) * vh = -((vHat - v) * vh) from by ext l; simp; ring]
      exact neg_mem (subspaceY_le_subspaceM M P CS x₀ α₀
        (mul_mem_subspaceY_of_mem_subspaceZ CS α₀ hz (vOf_mem_subspaceY CS α₀ h.1)))
    have hpsiPrime_sub : vHat * vh - exponentMatrixReal M *ᵥ
        ((qHat / x₀) * (topGenInverse G *ᵥ (vh + theta) + topSourceKernel Q *ᵥ wh)) =
        -psi + vHat * z + t • (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) := by
      rw [hy_eq', hvh_eq']
      have hqt : exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat / x₀ + t • (qHat / x₀))) =
          exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat / x₀)) +
            t • (exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) := by
        rw [← mulVec_smul, ← mulVec_add]; congr 1; ext l; simp; ring
      rw [hqt]; ext l
      simp only [psi, vHat, vHatOf_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
        Pi.pow_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hvz_mem : vHat * z ∈ subspaceM M P CS x₀ α₀ := by
      have hsub := vHat_sub_v_mem_subspaceZ CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker
      rw [show vHat * z = (vHat - v) * z + z * v from by ext l; simp; ring]
      exact add_mem (subspaceZ_le_subspaceM M P CS x₀ α₀ (mul_mem_subspaceZ hsub hzZ))
        (subspaceY_le_subspaceM M P CS x₀ α₀
          (mul_mem_subspaceY_of_mem_subspaceZ CS α₀ hzZ (vOf_mem_subspaceY CS α₀ q.1)))
    have hB2_mem : vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈
        subspaceM M P CS x₀ α₀ :=
      (lemB2_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker).2.1.mp <|
        (lemB2_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker).1.mp
          (satisfiesB2_iff.mp hB2 q hq_ker hq_ne)
    have hsum_mem : psiPrime + psi ∈ subspaceM M P CS x₀ α₀ := by
      have htot : psiPrime + psi = -(vHat - v) * vh + vHat * z +
          t • (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) := by
        ext l; have h1 := congrFun hdiff1 l; have h2 := congrFun hpsiPrime_sub l
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul] at h1 h2 ⊢
        linarith
      rw [htot]; exact add_mem (add_mem hdiff1_mem hvz_mem) (Submodule.smul_mem _ _ hB2_mem)
    refine hlemb.trans ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · have := sub_mem hsum_mem hp; rwa [add_sub_cancel_left] at this
    · have := sub_mem hsum_mem hp; rwa [add_sub_cancel_right] at this
  exact ⟨h13, h23⟩

/-- Lemma `\label{lemB5}`: under B0 and B2, `SatisfiesB5By` and `SatisfiesB5` hold for
`stoichRestrictedMap M x₀` at `(0, k₀)` iff they hold for `altEqBlockMap` at `((α₀, μ₀), k₀)`. -/
theorem lemB5 (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    (hB2 : SatisfiesB2 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)) :
    (∀ i j : Fin m,
      SatisfiesB5By (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) i j ↔
        SatisfiesB5By (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j) ∧
    (SatisfiesB5 (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) ↔
      SatisfiesB5 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)) := by
  set x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  obtain ⟨q, hq_ker, hq_ne, hB0g, hqHat_im, hqRes_ker, hqRes_ne⟩ :=
    qHat_res_spec hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0
  have hB2g := (lemB2 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0).mpr hB2
  set qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
  have hby : ∀ i j : Fin m,
      SatisfiesB5By (stoichRestrictedMap M x₀) (0, k₀) i j ↔
        SatisfiesB5By (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j := fun i j ↦ by
    rw [satisfiesB5By_iff_of_ne_zero hB0g hB2g hqRes_ker hqRes_ne i j,
      satisfiesB5By_iff_of_ne_zero hB0 hB2 hq_ker hq_ne i j]
    refine forall_congr' fun K₁ ↦ forall_congr' fun K₂ ↦ imp_congr_right fun _ ↦ ?_
    have h1 := lemB5_fst hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero i j K₁ K₂
    have hrange_g : (dirParamDeriv (stoichRestrictedMap M x₀) (0, k₀) i j K₁ K₂ ∈
          LinearMap.range (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap) ↔
        (dirParamDeriv (massActionMap M) (x₀, k₀) i j K₁ K₂ ∈
          LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
            (M.stoichiometricMatrixRing ℝ).mulVecLin)) := by
      rw [mem_range_stateJac_stoichRestrictedMap_iff, coe_dirParamDeriv_stoichRestrictedMap]
    have hval {hHat : M.stoichiometricSubspace ℝ}
        (hh : stateJac (stoichRestrictedMap M x₀) (0, k₀) hHat =
          dirParamDeriv (stoichRestrictedMap M x₀) (0, k₀) i j K₁ K₂) :
        stateJac (massActionMap M) (x₀, k₀) hHat.1 =
          dirParamDeriv (massActionMap M) (x₀, k₀) i j K₁ K₂ := by
      have hcoe := congrArg Subtype.val hh
      change ((stateJac (stoichRestrictedMap M x₀) (0, k₀) hHat :
          M.stoichiometricSubspace ℝ) : Fin n → ℝ) =
        ((dirParamDeriv (stoichRestrictedMap M x₀) (0, k₀) i j K₁ K₂ :
          M.stoichiometricSubspace ℝ) : Fin n → ℝ) at hcoe
      rwa [coe_stateJac_stoichRestrictedMap, coe_dirParamDeriv_stoichRestrictedMap] at hcoe
    have hmem_g {hHat : M.stoichiometricSubspace ℝ} :
        (dirParamStateJac (stoichRestrictedMap M x₀) (0, k₀) i j K₁ K₂ ⟨qHat, hqHat_im⟩ -
          quadForm (stoichRestrictedMap M x₀) (0, k₀) ⟨qHat, hqHat_im⟩ hHat ∈
            LinearMap.range (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap) ↔
        (dirParamStateJac (massActionMap M) (x₀, k₀) i j K₁ K₂ qHat -
          quadForm (massActionMap M) (x₀, k₀) qHat hHat.1 ∈
            LinearMap.range ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
              (M.stoichiometricMatrixRing ℝ).mulVecLin)) := by
      rw [mem_range_stateJac_stoichRestrictedMap_iff]
      change (((dirParamStateJac (stoichRestrictedMap M x₀) (0, k₀) i j K₁ K₂
          ⟨qHat, hqHat_im⟩ : M.stoichiometricSubspace ℝ) : Fin n → ℝ) -
        ((quadForm (stoichRestrictedMap M x₀) (0, k₀) ⟨qHat, hqHat_im⟩ hHat :
          M.stoichiometricSubspace ℝ) : Fin n → ℝ) ∈ _) ↔ _
      rw [coe_dirParamStateJac_stoichRestrictedMap M hx₀_pos, coe_quadForm_stoichRestrictedMap]
    constructor
    · rintro (hnot_g | ⟨hHat, hhHat, hnot⟩)
      · by_cases hmem : dirParamDeriv (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j K₁ K₂ ∈
            LinearMap.range (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap
        · exact False.elim (hnot_g (hrange_g.mpr (h1.1.mpr (h1.2.mp hmem))))
        · exact Or.inl hmem
      · obtain ⟨h, hh⟩ := h1.2.mpr (h1.1.mp (hrange_g.mp ⟨hHat, hhHat⟩))
        have h2 := lemB5_snd hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 hB2 hq_ker hq_ne
          i j K₁ K₂ hHat.2 (hval hhHat) hh
        exact Or.inr ⟨h, hh, fun hm ↦ hnot (hmem_g.mpr (h2.1.mpr (h2.2.mp hm)))⟩
    · rintro (hnot | ⟨h, hh, hnot⟩)
      · by_cases hmem_g : dirParamDeriv (stoichRestrictedMap M x₀) (0, k₀) i j K₁ K₂ ∈
            LinearMap.range (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap
        · exact False.elim (hnot (h1.2.mpr (h1.1.mp (hrange_g.mp hmem_g))))
        · exact Or.inl hmem_g
      · obtain ⟨hHat, hhHat⟩ := hrange_g.mpr (h1.1.mpr (h1.2.mp ⟨h, hh⟩))
        have h2 := lemB5_snd hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 hB2 hq_ker hq_ne
          i j K₁ K₂ hHat.2 (hval hhHat) hh
        exact Or.inr ⟨hHat, hhHat, fun hm ↦ hnot (h2.2.mpr (h2.1.mp (hmem_g.mp hm)))⟩
  rw [satisfiesB5_iff, satisfiesB5_iff]
  exact ⟨hby, exists_congr fun i ↦ exists_congr fun j ↦ hby i j⟩


end CuspBifurcationLemmas

end Papers.arxiv_2609_07265
