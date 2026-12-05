module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasanta Chatterjee, Nanda Kanan Pal, Dipan
   Saha, Santanu Raut, "Exact solution of the (2+1)-dimensional damping forcing coupled Burgers
   equation by using Darboux transformation", arXiv:2601.13634 (v1),
   https://arxiv.org/abs/2601.13634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13634.SpatialWronskian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# N-Fold Darboux Covariance and Two-Soliton Witness for the (2+1)-Dimensional DFCB System

This module builds on `Papers.arxiv_2601_13634.SpatialWronskian` to prove finite-order
one-fold covariance, `N`-fold Lax pair covariance, `N`-fold `(2+1)`-dimensional damping forcing
coupled Burgers (DFCB) solution invariance, and a globally smooth, nowhere-singular 2-soliton
witness on `ℝ³` in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2601_13634.isLaxPairSolutionAt_nFoldDarboux`,
  `Papers.arxiv_2601_13634.isLaxPairSolution_nFoldDarboux`: pointwise and global `N`-fold
  Darboux covariance of the Lax pair.
- `Papers.arxiv_2601_13634.isDfcbSolutionAt_nFoldDarboux`,
  `Papers.arxiv_2601_13634.isDfcbSolution_nFoldDarboux`,
  `Papers.arxiv_2601_13634.isDfcbSolution_nFoldDarboux_of_smooth`: pointwise and global `N`-fold
  Darboux invariance of classical DFCB solutions and smoothness preservation.
- `Papers.arxiv_2601_13634.twoSolitonModes`, `Papers.arxiv_2601_13634.twoSolitonWitness_spec`:
  global smooth nowhere-singular 2-soliton DFCB solution witness on `ℝ³`.

## Source correspondence

- `Damping_FC_Burger..tex`, Section 3 (Theorem 2, lines 176–274):
  `isLaxPairSolutionAt_nFoldDarboux`, `isLaxPairSolution_nFoldDarboux`,
  `isDfcbSolutionAt_nFoldDarboux`, `isDfcbSolution_nFoldDarboux`,
  `isDfcbSolution_nFoldDarboux_of_smooth`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_13634

open Filter
open scoped ContDiff Topology



/-! ### Finite-Order One-Fold Core and N-Fold Darboux Covariance -/

section NFoldDarbouxCovariance

private lemma hasDerivAt_sliceX {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun x' ↦ f x' y t) (partialX f x y t) x :=
  ((contDiffAt_sliceX hf).differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_sliceY {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun y' ↦ f x y' t) (partialY f x y t) y :=
  ((contDiffAt_sliceY hf).differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_sliceT {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun t' ↦ f x y t') (partialT f x y t) t :=
  ((contDiffAt_sliceT hf).differentiableAt (by simp)).hasDerivAt

private lemma eventually_hasDerivAt_sliceX {k : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) (uncurry3 f) (x, y, t)) :
    ∀ᶠ x' in 𝓝 x, HasDerivAt (fun z ↦ f z y t) (partialX f x' y t) x' :=
  (((contDiffAt_sliceX hf).of_le (m := 1) (by norm_cast; omega)).eventually (by simp)).mono
    fun _ hx ↦ (hx.differentiableAt one_ne_zero).hasDerivAt

private lemma hasFDerivAt_dirDeriv_two {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (w : ℝ × ℝ × ℝ)
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    HasFDerivAt (fun p ↦ fderiv ℝ (uncurry3 f) p w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t)))
      (x, y, t) :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (x, y, t)
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private lemma partialX_partialY_comm_two {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialX (partialY f) x y t = partialY (partialX f) x y t := by
  obtain ⟨hevX, hevY, _⟩ := eventuallyEq_partial_fderiv_nat (hf.of_le (by norm_num))
  rw [partialX_congr_nhds (g := fun x' y' t' ↦ fderiv ℝ (uncurry3 f) (x', y', t') (0, 1, 0)) hevY,
    partialY_congr_nhds (g := fun x' y' t' ↦ fderiv ℝ (uncurry3 f) (x', y', t') (1, 0, 0)) hevX,
    partialX_apply, partialY_apply]
  exact (((hasFDerivAt_dirDeriv_two (0, 1, 0) hf).comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (y, t)))).deriv.trans
      ((hf.isSymmSndFDerivAt (by simp)).eq (1, 0, 0) (0, 1, 0))).trans
    ((hasFDerivAt_dirDeriv_two (1, 0, 0) hf).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk
        ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t)))).deriv.symm

private lemma partialX_partialT_comm_two {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialX (partialT f) x y t = partialT (partialX f) x y t := by
  obtain ⟨hevX, _, hevT⟩ := eventuallyEq_partial_fderiv_nat (hf.of_le (by norm_num))
  rw [partialX_congr_nhds (g := fun x' y' t' ↦ fderiv ℝ (uncurry3 f) (x', y', t') (0, 0, 1)) hevT,
    partialT_congr_nhds (g := fun x' y' t' ↦ fderiv ℝ (uncurry3 f) (x', y', t') (1, 0, 0)) hevX,
    partialX_apply, partialT_apply]
  exact (((hasFDerivAt_dirDeriv_two (0, 0, 1) hf).comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (y, t)))).deriv.trans
      ((hf.isSymmSndFDerivAt (by simp)).eq (1, 0, 0) (0, 0, 1))).trans
    ((hasFDerivAt_dirDeriv_two (1, 0, 0) hf).comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t)))).deriv.symm

private lemma jet_psi1_eq_darbouxCoeff_three {ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hψ₁ : ContDiffAt ℝ 3 (fun z ↦ ψ₁ z y t) x) (hψ₁_ne : ψ₁ x y t ≠ 0) :
    partialX ψ₁ x y t = -darbouxCoeff ψ₁ x y t * ψ₁ x y t ∧
      partialX (partialX ψ₁) x y t =
        (-partialX (darbouxCoeff ψ₁) x y t + (darbouxCoeff ψ₁ x y t) ^ 2) * ψ₁ x y t ∧
      partialX (partialX (partialX ψ₁)) x y t =
        (-partialX (partialX (darbouxCoeff ψ₁)) x y t +
          3 * darbouxCoeff ψ₁ x y t * partialX (darbouxCoeff ψ₁) x y t -
          (darbouxCoeff ψ₁ x y t) ^ 3) * ψ₁ x y t := by
  have hB : ContDiffAt ℝ 2 (fun z ↦ darbouxCoeff ψ₁ z y t) x :=
    ((hψ₁.log hψ₁_ne).derivWithin (by norm_num)).neg
  have hBx : ContDiffAt ℝ 1 (fun z ↦ partialX (darbouxCoeff ψ₁) z y t) x :=
    hB.derivWithin (m := 1) (by norm_num)
  have h1_ev : (fun z ↦ partialX ψ₁ z y t) =ᶠ[𝓝 x]
      fun z ↦ -darbouxCoeff ψ₁ z y t * ψ₁ z y t := by
    filter_upwards [hψ₁.eventually (by simp),
      hψ₁.continuousAt.tendsto.eventually_ne hψ₁_ne] with z hz hzne
    rw [darbouxCoeff_eq_neg_div (hz.differentiableAt (by simp)) hzne]; field_simp [hzne]
  have h2_ev : (fun z ↦ partialX (partialX ψ₁) z y t) =ᶠ[𝓝 x]
      fun z ↦ (-partialX (darbouxCoeff ψ₁) z y t + (darbouxCoeff ψ₁ z y t) ^ 2) * ψ₁ z y t := by
    filter_upwards [h1_ev.deriv, h1_ev, hψ₁.eventually (by simp),
      hB.eventually (by simp)] with z hdz h1z hψz hBz
    rw [partialX_apply, hdz, ((hBz.differentiableAt (by simp)).hasDerivAt.fun_neg.fun_mul
      (hψz.differentiableAt (by simp)).hasDerivAt).deriv, ← partialX_apply, ← partialX_apply, h1z]
    ring
  refine ⟨h1_ev.self_of_nhds, h2_ev.self_of_nhds, ?_⟩
  rw [partialX_apply, h2_ev.deriv_eq,
    (((hBx.differentiableAt one_ne_zero).hasDerivAt.fun_neg.fun_add
      ((hB.differentiableAt (by simp)).hasDerivAt.fun_pow 2)).fun_mul
        (hψ₁.differentiableAt (by simp)).hasDerivAt).deriv]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ← partialX_apply, h1_ev.self_of_nhds]
  ring

private lemma partialY_and_partialT_darbouxCoeff_zero_one_four {U V ψ₁ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hU : DifferentiableAt ℝ (fun x' ↦ U x' y t) x)
    (hV : DifferentiableAt ℝ (fun x' ↦ V x' y t) x)
    (hψ₁ : ContDiffAt ℝ 4 (uncurry3 ψ₁) (x, y, t)) (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hlax₁ : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V ψ₁ x' y t) :
    let B := darbouxCoeff ψ₁
    partialY B x y t =
      partialX (partialX (partialX B)) x y t - 3 * (partialX B x y t) ^ 2 -
        3 * B x y t * partialX (partialX B) x y t + 3 * (B x y t) ^ 2 * partialX B x y t +
        partialX U x y t * B x y t + U x y t * partialX B x y t - partialX V x y t ∧
    partialT B x y t =
      2 * partialY B x y t +
        (3 / 2 : ℝ) * (partialX (partialX B) x y t - 2 * B x y t * partialX B x y t) -
        partialX U x y t := by
  intro B
  have hlog := contDiffAt_logField hψ₁ hψ₁_ne
  have hB : ContDiffAt ℝ 3 (uncurry3 B) (x, y, t) := (contDiffAt_partialX_nat hlog).neg
  have hBx := contDiffAt_partialX_nat hB
  have hBxx := contDiffAt_partialX_nat hBx
  have hc : ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hnhds : ∀ᶠ x' in 𝓝 x, ContDiffAt ℝ 4 (uncurry3 ψ₁) (x', y, t) ∧ ψ₁ x' y t ≠ 0 :=
    (hc.eventually (hψ₁.eventually (by simp))).and
      ((contDiffAt_sliceX hψ₁).continuousAt.tendsto.eventually_ne hψ₁_ne)
  have hLy_ev : (fun x' ↦ partialY (logField ψ₁) x' y t) =ᶠ[𝓝 x] fun x' ↦
      -partialX (partialX B) x' y t + 3 * B x' y t * partialX B x' y t - (B x' y t) ^ 3 -
        U x' y t * B x' y t + V x' y t := by
    filter_upwards [hlax₁, hnhds] with x' hlx ⟨hψx, hnex⟩
    obtain ⟨hj1, _, hj3⟩ := jet_psi1_eq_darbouxCoeff_three
      ((contDiffAt_sliceX hψx).of_le (by norm_num)) hnex
    rw [partialY_logField ((contDiffAt_sliceY hψx).differentiableAt (by simp)) hnex,
      ← hlx.2.2.2.2.1, laxL_apply, hj1, hj3]
    simp only [B, Pi.zero_apply, sub_zero, div_one]; field_simp [hnex]; ring
  have hLt_ev : (fun x' ↦ partialT (logField ψ₁) x' y t) =ᶠ[𝓝 x] fun x' ↦
      2 * partialY (logField ψ₁) x' y t +
        (3 / 2 : ℝ) * (-partialX B x' y t + (B x' y t) ^ 2) + U x' y t := by
    filter_upwards [hlax₁, hnhds] with x' hlx ⟨hψx, hnex⟩
    obtain ⟨_, hj2, _⟩ := jet_psi1_eq_darbouxCoeff_three
      ((contDiffAt_sliceX hψx).of_le (by norm_num)) hnex
    have hsplit : laxM 0 (fun _ ↦ 1) U V ψ₁ x' y t =
        laxL 0 (fun _ ↦ 1) U V ψ₁ x' y t + (3 / 2 : ℝ) * partialX (partialX ψ₁) x' y t +
          partialY ψ₁ x' y t + U x' y t * ψ₁ x' y t := by
      simp only [laxM_apply, laxL_apply, Pi.zero_apply, sub_zero, div_one]; ring
    rw [partialT_logField ((contDiffAt_sliceT hψx).differentiableAt (by simp)) hnex,
      hlx.2.2.2.2.2, hsplit, hlx.2.2.2.2.1, hj2,
      partialY_logField ((contDiffAt_sliceY hψx).differentiableAt (by simp)) hnex]
    dsimp only [B]; field_simp [hnex]; ring
  have hcommY : partialY B x y t = -partialX (partialY (logField ψ₁)) x y t := by
    rw [partialX_partialY_comm_two (hlog.of_le (by norm_num))]
    simp only [B, darbouxCoeff_def, partialY_apply, deriv.fun_neg']
  have hcommT : partialT B x y t = -partialX (partialT (logField ψ₁)) x y t := by
    rw [partialX_partialT_comm_two (hlog.of_le (by norm_num))]
    simp only [B, darbouxCoeff_def, partialT_apply, deriv.fun_neg']
  have hyB : partialY B x y t =
      partialX (partialX (partialX B)) x y t - 3 * (partialX B x y t) ^ 2 -
        3 * B x y t * partialX (partialX B) x y t + 3 * (B x y t) ^ 2 * partialX B x y t +
        partialX U x y t * B x y t + U x y t * partialX B x y t - partialX V x y t := by
    rw [hcommY, partialX_apply, hLy_ev.deriv_eq,
      ((((((hasDerivAt_sliceX hBxx).fun_neg.fun_add
        (((hasDerivAt_sliceX hB).const_mul 3).fun_mul (hasDerivAt_sliceX hBx))).fun_sub
          ((hasDerivAt_sliceX hB).fun_pow 3)).fun_sub
            (hU.hasDerivAt.fun_mul (hasDerivAt_sliceX hB))).fun_add hV.hasDerivAt)).deriv]
    simp only [partialX_apply, Nat.cast_ofNat, Nat.add_one_sub_one]; ring
  refine ⟨hyB, ?_⟩
  rw [hcommT, partialX_apply, hLt_ev.deriv_eq,
    (((hasDerivAt_sliceX (contDiffAt_partialY_nat hlog) |>.const_mul 2).fun_add
      (((hasDerivAt_sliceX hBx).fun_neg.fun_add
        ((hasDerivAt_sliceX hB).fun_pow 2)).const_mul (3 / 2 : ℝ))).fun_add hU.hasDerivAt).deriv]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ← partialX_apply, hcommY]; ring

private lemma isLaxPairSolutionAt_oneFoldDarboux_zero_one_four {U V ψ₁ ψ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hU : ContDiffAt ℝ 2 (fun x' ↦ U x' y t) x)
    (hV : DifferentiableAt ℝ (fun x' ↦ V x' y t) x)
    (hψ₁ : ContDiffAt ℝ 4 (uncurry3 ψ₁) (x, y, t))
    (hψ : ContDiffAt ℝ 4 (uncurry3 ψ) (x, y, t)) (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hlax₁ : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V ψ₁ x' y t)
    (hlax : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V ψ x' y t) :
    IsLaxPairSolutionAt 0 (fun _ ↦ 1) (oneFoldDarbouxU (fun _ ↦ 1) U ψ₁)
      (oneFoldDarbouxV (fun _ ↦ 1) U V ψ₁) (oneFoldDarbouxEigen ψ₁ ψ) x y t := by
  let B := darbouxCoeff ψ₁
  have hB : ContDiffAt ℝ 3 (uncurry3 B) (x, y, t) :=
    (contDiffAt_partialX_nat (contDiffAt_logField hψ₁ hψ₁_ne)).neg
  have hB₁ := contDiffAt_partialX_nat hB
  have hB₂ := contDiffAt_partialX_nat hB₁
  have hψ₁c := contDiffAt_partialX_nat hψ
  have hψ₂c := contDiffAt_partialX_nat hψ₁c
  have hψ₃c := contDiffAt_partialX_nat hψ₂c
  have hφ_eq : oneFoldDarbouxEigen ψ₁ ψ =
      fun x' y' t' ↦ partialX ψ x' y' t' + B x' y' t' * ψ x' y' t' := by
    ext x' y' t'; exact oneFoldDarbouxEigen_eq_add_darbouxCoeff ψ₁ ψ x' y' t'
  have hφ_cd : ContDiffAt ℝ 3 (uncurry3 (oneFoldDarbouxEigen ψ₁ ψ)) (x, y, t) := by
    rw [hφ_eq]; exact hψ₁c.add (hB.mul (hψ.of_le (by norm_num)))
  have hφ_x_ev : (fun x' ↦ partialX (oneFoldDarbouxEigen ψ₁ ψ) x' y t) =ᶠ[𝓝 x] fun x' ↦
      partialX (partialX ψ) x' y t + partialX B x' y t * ψ x' y t +
        B x' y t * partialX ψ x' y t := by
    filter_upwards [eventually_hasDerivAt_sliceX hψ₁c, eventually_hasDerivAt_sliceX hB,
      eventually_hasDerivAt_sliceX hψ] with x' dψ1 dB dψ
    rw [partialX_apply, hφ_eq, (dψ1.fun_add (dB.fun_mul dψ)).deriv]; ring
  have hφ_xx_ev : (fun x' ↦ partialX (partialX (oneFoldDarbouxEigen ψ₁ ψ)) x' y t) =ᶠ[𝓝 x]
      fun x' ↦ partialX (partialX (partialX ψ)) x' y t +
        partialX (partialX B) x' y t * ψ x' y t + 2 * partialX B x' y t * partialX ψ x' y t +
        B x' y t * partialX (partialX ψ) x' y t := by
    refine hφ_x_ev.deriv.trans ?_
    filter_upwards [eventually_hasDerivAt_sliceX hψ₂c, eventually_hasDerivAt_sliceX hB₁,
      eventually_hasDerivAt_sliceX hB, eventually_hasDerivAt_sliceX hψ₁c,
      eventually_hasDerivAt_sliceX hψ] with x' dψ2 dB1 dB dψ1 dψ
    rw [((dψ2.fun_add (dB1.fun_mul dψ)).fun_add (dB.fun_mul dψ1)).deriv]; ring
  have hφx : partialX (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      partialX (partialX ψ) x y t + partialX B x y t * ψ x y t + B x y t * partialX ψ x y t :=
    hφ_x_ev.self_of_nhds
  have hφxx : partialX (partialX (oneFoldDarbouxEigen ψ₁ ψ)) x y t =
      partialX (partialX (partialX ψ)) x y t + partialX (partialX B) x y t * ψ x y t +
        2 * partialX B x y t * partialX ψ x y t + B x y t * partialX (partialX ψ) x y t :=
    hφ_xx_ev.self_of_nhds
  have hφxxx : partialX (partialX (partialX (oneFoldDarbouxEigen ψ₁ ψ))) x y t =
      partialX (partialX (partialX (partialX ψ))) x y t +
        partialX (partialX (partialX B)) x y t * ψ x y t +
        3 * partialX (partialX B) x y t * partialX ψ x y t +
        3 * partialX B x y t * partialX (partialX ψ) x y t +
        B x y t * partialX (partialX (partialX ψ)) x y t := by
    rw [partialX_apply, hφ_xx_ev.deriv_eq,
      ((((hasDerivAt_sliceX hψ₃c).fun_add ((hasDerivAt_sliceX hB₂).fun_mul
        (hasDerivAt_sliceX hψ))).fun_add
          (((hasDerivAt_sliceX hB₁).const_mul 2).fun_mul (hasDerivAt_sliceX hψ₁c))).fun_add
            ((hasDerivAt_sliceX hB).fun_mul (hasDerivAt_sliceX hψ₂c))).deriv]
    ring
  have hφy : partialY (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      partialX (partialY ψ) x y t + partialY B x y t * ψ x y t + B x y t * partialY ψ x y t := by
    rw [hφ_eq, partialY_apply, ((hasDerivAt_sliceY hψ₁c).fun_add
      ((hasDerivAt_sliceY hB).fun_mul (hasDerivAt_sliceY hψ))).deriv,
      ← partialX_partialY_comm_two (hψ.of_le (by norm_num))]
    ring
  have hφt : partialT (oneFoldDarbouxEigen ψ₁ ψ) x y t =
      partialX (partialT ψ) x y t + partialT B x y t * ψ x y t + B x y t * partialT ψ x y t := by
    rw [hφ_eq, partialT_apply, ((hasDerivAt_sliceT hψ₁c).fun_add
      ((hasDerivAt_sliceT hB).fun_mul (hasDerivAt_sliceT hψ))).deriv,
      ← partialX_partialT_comm_two (hψ.of_le (by norm_num))]
    ring
  obtain ⟨hyB, htB⟩ := partialY_and_partialT_darbouxCoeff_zero_one_four
    (hU.differentiableAt (by simp)) hV hψ₁ hψ₁_ne hlax₁
  have hevY : (fun x' ↦ laxYResidual 0 (fun _ ↦ 1) U V ψ x' y t) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hlax.mono fun _ hx' ↦ ((isLaxPairSolutionAt_iff_residuals_eq_zero _ _ _ _ _ _ _ _).mp
      hx').2.2.2.2.1
  have hevT : (fun x' ↦ laxTResidual 0 (fun _ ↦ 1) U V ψ x' y t) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hlax.mono fun _ hx' ↦ ((isLaxPairSolutionAt_iff_residuals_eq_zero _ _ _ _ _ _ _ _).mp
      hx').2.2.2.2.2
  have hdRY : 0 = partialX (partialY ψ) x y t -
      (partialX (partialX (partialX (partialX ψ))) x y t +
        (partialX U x y t * partialX ψ x y t + U x y t * partialX (partialX ψ) x y t) +
        (partialX V x y t * ψ x y t + V x y t * partialX ψ x y t)) := by
    have h0 : partialX (laxYResidual 0 (fun _ ↦ 1) U V ψ) x y t = 0 := by
      rw [partialX_apply, hevY.deriv_eq, deriv_const]
    have hd := ((hasDerivAt_sliceX (contDiffAt_partialY_nat hψ)).fun_sub
      ((((hasDerivAt_sliceX hψ₃c).fun_add
        ((hU.differentiableAt (by simp)).hasDerivAt.fun_mul (hasDerivAt_sliceX hψ₁c))).fun_add
          (hV.hasDerivAt.fun_mul (hasDerivAt_sliceX hψ))))).deriv
    rw [← h0]; simpa only [partialX_apply, laxYResidual_apply, laxL_apply, Pi.zero_apply,
      sub_zero, div_one] using hd
  have hdRT : 0 = partialX (partialT ψ) x y t -
      (partialX (partialX (partialX (partialX ψ))) x y t +
        (3 / 2 : ℝ) * partialX (partialX (partialX ψ)) x y t +
        (partialX U x y t * partialX ψ x y t + U x y t * partialX (partialX ψ) x y t) +
        partialX (partialY ψ) x y t +
        ((partialX U x y t + partialX V x y t) * ψ x y t +
          (U x y t + V x y t) * partialX ψ x y t)) := by
    have h0 : partialX (laxTResidual 0 (fun _ ↦ 1) U V ψ) x y t = 0 := by
      rw [partialX_apply, hevT.deriv_eq, deriv_const]
    have hU_da := (hU.differentiableAt (by simp)).hasDerivAt
    have hd := ((hasDerivAt_sliceX (contDiffAt_partialT_nat hψ)).fun_sub
      ((((((hasDerivAt_sliceX hψ₃c).fun_add
        ((hasDerivAt_sliceX hψ₂c).const_mul (3 / 2 : ℝ))).fun_add
          (hU_da.fun_mul (hasDerivAt_sliceX hψ₁c))).fun_add
            (hasDerivAt_sliceX (contDiffAt_partialY_nat hψ))).fun_add
              ((hU_da.fun_add hV.hasDerivAt).fun_mul (hasDerivAt_sliceX hψ))))).deriv
    rw [← h0]; dsimp only [partialX_apply, laxTResidual_apply, laxM_apply, Pi.zero_apply] at *
    simpa only [sub_zero, div_one, mul_zero] using hd
  have hL0 := hevY.self_of_nhds
  have hM0 := hevT.self_of_nhds
  simp only [laxYResidual_apply, laxTResidual_apply, laxL_apply, laxM_apply, Pi.zero_apply,
    sub_zero, div_one] at hL0 hM0
  refine ⟨one_ne_zero, (contDiffAt_sliceX hφ_cd).of_le (by simp),
    (contDiffAt_sliceY hφ_cd).differentiableAt (by simp),
    (contDiffAt_sliceT hφ_cd).differentiableAt (by simp), ?_, ?_⟩
  · simp only [laxL_apply, Pi.zero_apply, sub_zero, div_one, oneFoldDarbouxU_eq_sub_darbouxCoeff,
      oneFoldDarbouxV_eq_darbouxCoeff, mul_one]
    rw [hφxxx, hφx, hφy, show oneFoldDarbouxEigen ψ₁ ψ x y t =
      partialX ψ x y t + B x y t * ψ x y t from congrFun (congrFun (congrFun hφ_eq x) y) t]
    rw [hyB]; dsimp only [B] at *
    linear_combination hdRY - darbouxCoeff ψ₁ x y t * hL0
  · simp only [laxM_apply, Pi.zero_apply, sub_zero, div_one, oneFoldDarbouxU_eq_sub_darbouxCoeff,
      oneFoldDarbouxV_eq_darbouxCoeff, mul_one]
    rw [hφt, hφxxx, hφxx, hφx, hφy, show oneFoldDarbouxEigen ψ₁ ψ x y t =
      partialX ψ x y t + B x y t * ψ x y t from congrFun (congrFun (congrFun hφ_eq x) y) t]
    rw [htB, hyB]; dsimp only [B] at *
    linear_combination -hdRT + darbouxCoeff ψ₁ x y t * hM0

private lemma isDfcbSolutionAt_oneFoldDarboux_zero_one_five {U V ψ₁ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ContDiffAt ℝ 3 (uncurry3 U) (x, y, t))
    (hV : ContDiffAt ℝ 2 (uncurry3 V) (x, y, t))
    (hψ₁ : ContDiffAt ℝ 5 (uncurry3 ψ₁) (x, y, t)) (hψ₁_ne : ψ₁ x y t ≠ 0)
    (hdfcb : ∀ᶠ x' in 𝓝 x, IsDfcbSolutionAt 0 (fun _ ↦ 1) U V x' y t)
    (hlax₁ : ∀ᶠ p in 𝓝 (x, y, t), IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V ψ₁ p.1 p.2.1 p.2.2) :
    IsDfcbSolutionAt 0 (fun _ ↦ 1) (oneFoldDarbouxU (fun _ ↦ 1) U ψ₁)
      (oneFoldDarbouxV (fun _ ↦ 1) U V ψ₁) x y t := by
  let B := darbouxCoeff ψ₁; let B₁ := partialX B; let B₂ := partialX B₁
  let B₃ := partialX B₂; let B₄ := partialX B₃
  let U₁ := oneFoldDarbouxU (fun _ ↦ 1) U ψ₁; let V₁ := oneFoldDarbouxV (fun _ ↦ 1) U V ψ₁
  have hB : ContDiffAt ℝ 4 (uncurry3 B) (x, y, t) :=
    (contDiffAt_partialX_nat (contDiffAt_logField hψ₁ hψ₁_ne)).neg
  have hB₁ := contDiffAt_partialX_nat hB; have hB₂ := contDiffAt_partialX_nat hB₁
  have hB₃ := contDiffAt_partialX_nat hB₂; have hUx := contDiffAt_partialX_nat hU
  have hUxx := contDiffAt_partialX_nat hUx; have hVx := contDiffAt_partialX_nat hV
  have hU₁_eq : U₁ = fun x' y' t' ↦ U x' y' t' - 3 * B₁ x' y' t' := by
    ext x' y' t'; simp only [U₁, oneFoldDarbouxU_eq_sub_darbouxCoeff, B₁, B]; ring
  have hV₁_eq : V₁ = fun x' y' t' ↦
      V x' y' t' + partialX U x' y' t' + 3 * (B x' y' t' * B₁ x' y' t' - B₂ x' y' t') := by
    ext x' y' t'; simp only [V₁, oneFoldDarbouxV_eq_darbouxCoeff, B₂, B₁, B]; ring
  have hU₁_cd : ContDiffAt ℝ 3 (uncurry3 U₁) (x, y, t) := by
    rw [hU₁_eq]; exact hU.sub (contDiffAt_const.mul hB₁)
  have hV₁_cd : ContDiffAt ℝ 2 (uncurry3 V₁) (x, y, t) := by
    rw [hV₁_eq]; exact (hV.add hUx).add
      (contDiffAt_const.mul (((hB.of_le (by norm_num)).mul (hB₁.of_le (by norm_num))).sub hB₂))
  have hc : ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hB_ev : ∀ᶠ x' in 𝓝 x,
      partialY B x' y t =
        B₃ x' y t - 3 * (B₁ x' y t) ^ 2 - 3 * B x' y t * B₂ x' y t +
          3 * (B x' y t) ^ 2 * B₁ x' y t + partialX U x' y t * B x' y t +
          U x' y t * B₁ x' y t - partialX V x' y t ∧
      partialT B x' y t =
        2 * partialY B x' y t +
          (3 / 2 : ℝ) * (B₂ x' y t - 2 * B x' y t * B₁ x' y t) - partialX U x' y t := by
    filter_upwards [eventually_hasDerivAt_sliceX hU, eventually_hasDerivAt_sliceX hV,
      hc.eventually ((hψ₁.of_le (m := 4) (by norm_num)).eventually (by simp)),
      (contDiffAt_sliceX hψ₁).continuousAt.tendsto.eventually_ne hψ₁_ne,
      hc.eventually hlax₁.eventually_nhds] with x' hUx' hVx' hψx' hnex' hlax'
    exact partialY_and_partialT_darbouxCoeff_zero_one_four hUx'.differentiableAt
      hVx'.differentiableAt hψx' hnex' ((continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun z : ℝ ↦ (z, y, t)) x').eventually hlax')
  have hD_ev : (fun x' ↦ partialT B x' y t - 2 * partialY B x' y t) =ᶠ[𝓝 x] fun x' ↦
      (3 / 2 : ℝ) * (B₂ x' y t - 2 * B x' y t * B₁ x' y t) - partialX U x' y t :=
    hB_ev.mono fun _ h ↦ by linarith [h.2]
  have hD1_ev : (fun x' ↦ partialT B₁ x' y t - 2 * partialY B₁ x' y t) =ᶠ[𝓝 x] fun x' ↦
      (3 / 2 : ℝ) * (B₃ x' y t - 2 * (B₁ x' y t ^ 2 + B x' y t * B₂ x' y t)) -
        partialX (partialX U) x' y t := by
    have hlhs : (fun x' ↦ deriv (fun z ↦ partialT B z y t - 2 * partialY B z y t) x') =ᶠ[𝓝 x]
        fun x' ↦ partialT B₁ x' y t - 2 * partialY B₁ x' y t := by
      filter_upwards [eventually_hasDerivAt_sliceX (contDiffAt_partialT_nat hB),
        eventually_hasDerivAt_sliceX (contDiffAt_partialY_nat hB),
        hc.eventually ((hB.of_le (m := 2) (by norm_num)).eventually (by simp))] with
          x' h1 h2 hB2
      rw [(h1.fun_sub (h2.const_mul 2)).deriv, partialX_partialT_comm_two hB2,
        partialX_partialY_comm_two hB2]
    have hrhs : (fun x' ↦ deriv (fun z ↦
          (3 / 2 : ℝ) * (B₂ z y t - 2 * B z y t * B₁ z y t) - partialX U z y t) x') =ᶠ[𝓝 x]
        fun x' ↦ (3 / 2 : ℝ) * (B₃ x' y t - 2 * (B₁ x' y t ^ 2 + B x' y t * B₂ x' y t)) -
          partialX (partialX U) x' y t := by
      filter_upwards [eventually_hasDerivAt_sliceX hB, eventually_hasDerivAt_sliceX hB₁,
        eventually_hasDerivAt_sliceX hB₂, eventually_hasDerivAt_sliceX hUx] with
          x' aB aB1 aB2 aUx
      rw [((aB2.fun_sub ((aB.const_mul 2).fun_mul aB1)).const_mul (3 / 2 : ℝ)).fun_sub aUx
        |>.deriv]
      ring
    exact hlhs.symm.trans (hD_ev.deriv.trans hrhs)
  have hD0 : partialT B x y t - 2 * partialY B x y t =
      (3 / 2 : ℝ) * (B₂ x y t - 2 * B x y t * B₁ x y t) - partialX U x y t :=
    hD_ev.self_of_nhds
  have hD1 : partialT B₁ x y t - 2 * partialY B₁ x y t =
      (3 / 2 : ℝ) * (B₃ x y t - 2 * (B₁ x y t ^ 2 + B x y t * B₂ x y t)) -
        partialX (partialX U) x y t := hD1_ev.self_of_nhds
  have hD2 : partialT B₂ x y t - 2 * partialY B₂ x y t =
      (3 / 2 : ℝ) * (B₄ x y t - 2 * (3 * B₁ x y t * B₂ x y t + B x y t * B₃ x y t)) -
        partialX (partialX (partialX U)) x y t := by
    have hlhs : deriv (fun x' ↦ partialT B₁ x' y t - 2 * partialY B₁ x' y t) x =
        partialT B₂ x y t - 2 * partialY B₂ x y t := by
      rw [((hasDerivAt_sliceX (contDiffAt_partialT_nat hB₁)).fun_sub
        ((hasDerivAt_sliceX (contDiffAt_partialY_nat hB₁)).const_mul 2)).deriv,
        partialX_partialT_comm_two (hB₁.of_le (by norm_num)),
        partialX_partialY_comm_two (hB₁.of_le (by norm_num))]
    rw [← hlhs, hD1_ev.deriv_eq, (((hasDerivAt_sliceX hB₃).fun_sub
      ((((hasDerivAt_sliceX hB₁).fun_pow 2).fun_add
        ((hasDerivAt_sliceX hB).fun_mul (hasDerivAt_sliceX hB₂))).const_mul 2)).const_mul
          (3 / 2 : ℝ)).fun_sub (hasDerivAt_sliceX hUxx) |>.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hyB1 : partialY B₁ x y t =
      B₄ x y t - 9 * B₁ x y t * B₂ x y t - 3 * B x y t * B₃ x y t +
        6 * B x y t * B₁ x y t ^ 2 + 3 * B x y t ^ 2 * B₂ x y t +
        partialX (partialX U) x y t * B x y t + 2 * partialX U x y t * B₁ x y t +
        U x y t * B₂ x y t - partialX (partialX V) x y t := by
    have hyB_ev : (fun x' ↦ partialY B x' y t) =ᶠ[𝓝 x] fun x' ↦
        B₃ x' y t - 3 * (B₁ x' y t) ^ 2 - 3 * B x' y t * B₂ x' y t +
          3 * (B x' y t) ^ 2 * B₁ x' y t + partialX U x' y t * B x' y t +
          U x' y t * B₁ x' y t - partialX V x' y t := hB_ev.mono fun _ h ↦ h.1
    rw [← partialX_partialY_comm_two (hB.of_le (by norm_num)), partialX_apply, hyB_ev.deriv_eq,
      (((((((hasDerivAt_sliceX hB₃).fun_sub
        (((hasDerivAt_sliceX hB₁).fun_pow 2).const_mul 3)).fun_sub
          (((hasDerivAt_sliceX hB).const_mul 3).fun_mul (hasDerivAt_sliceX hB₂))).fun_add
            ((((hasDerivAt_sliceX hB).fun_pow 2).const_mul 3).fun_mul
              (hasDerivAt_sliceX hB₁))).fun_add
                ((hasDerivAt_sliceX hUx).fun_mul (hasDerivAt_sliceX hB))).fun_add
                  ((hasDerivAt_sliceX hU).fun_mul (hasDerivAt_sliceX hB₁))).fun_sub
                    (hasDerivAt_sliceX hVx)).deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hR1_ev : (fun x' ↦ partialT U x' y t - 2 * partialY U x' y t) =ᶠ[𝓝 x] fun x' ↦
      -(3 / 2 : ℝ) * partialX (partialX U) x' y t + 3 * partialX V x' y t := by
    filter_upwards [hdfcb] with x' hx'
    have h1 := hx'.2.2.2.2.2.2.2.2.2.1
    simp only [dfcbEq1Residual_apply, coeffS_apply, coeffT_apply, Pi.zero_apply, deriv_const,
      deriv_zero, zero_div, zero_mul, sub_zero] at h1
    linarith
  have hR1_0 : partialT U x y t - 2 * partialY U x y t =
      -(3 / 2 : ℝ) * partialX (partialX U) x y t + 3 * partialX V x y t := hR1_ev.self_of_nhds
  have hR1_1 : partialT (partialX U) x y t - 2 * partialY (partialX U) x y t =
      -(3 / 2 : ℝ) * partialX (partialX (partialX U)) x y t + 3 * partialX (partialX V) x y t := by
    have hlhs : deriv (fun x' ↦ partialT U x' y t - 2 * partialY U x' y t) x =
        partialT (partialX U) x y t - 2 * partialY (partialX U) x y t := by
      rw [((hasDerivAt_sliceX (contDiffAt_partialT_nat hU)).fun_sub
        ((hasDerivAt_sliceX (contDiffAt_partialY_nat hU)).const_mul 2)).deriv,
        partialX_partialT_comm_two (hU.of_le (by norm_num)),
        partialX_partialY_comm_two (hU.of_le (by norm_num))]
    rw [← hlhs, hR1_ev.deriv_eq, (((hasDerivAt_sliceX hUxx).const_mul (-(3 / 2 : ℝ))).fun_add
      ((hasDerivAt_sliceX hVx).const_mul 3)).deriv]
  have hR2_0 : partialT V x y t - 2 * partialY V x y t =
      partialY U x y t - partialX (partialX (partialX U)) x y t -
        U x y t * partialX U x y t + (3 / 2 : ℝ) * partialX (partialX V) x y t := by
    have h2 := hdfcb.self_of_nhds.2.2.2.2.2.2.2.2.2.2
    simp only [dfcbEq2Residual_apply, coeffP_apply, coeffR_apply, coeffS_apply, coeffT_apply,
      Pi.zero_apply, deriv_const, deriv_zero, neg_zero, div_one, one_mul, zero_mul, add_zero,
      sub_zero] at h2
    linarith
  have hU₁t : partialT U₁ x y t = partialT U x y t - 3 * partialT B₁ x y t := by
    rw [hU₁_eq, partialT_apply,
      ((hasDerivAt_sliceT hU).fun_sub ((hasDerivAt_sliceT hB₁).const_mul 3)).deriv]
  have hU₁y : partialY U₁ x y t = partialY U x y t - 3 * partialY B₁ x y t := by
    rw [hU₁_eq, partialY_apply,
      ((hasDerivAt_sliceY hU).fun_sub ((hasDerivAt_sliceY hB₁).const_mul 3)).deriv]
  have hU₁_x_ev : (fun x' ↦ partialX U₁ x' y t) =ᶠ[𝓝 x]
      fun x' ↦ partialX U x' y t - 3 * B₂ x' y t := by
    filter_upwards [eventually_hasDerivAt_sliceX hU, eventually_hasDerivAt_sliceX hB₁] with
      x' dU dB1
    rw [partialX_apply, hU₁_eq, (dU.fun_sub (dB1.const_mul 3)).deriv]
  have hU₁_xx_ev : (fun x' ↦ partialX (partialX U₁) x' y t) =ᶠ[𝓝 x]
      fun x' ↦ partialX (partialX U) x' y t - 3 * B₃ x' y t := by
    refine hU₁_x_ev.deriv.trans ?_
    filter_upwards [eventually_hasDerivAt_sliceX hUx, eventually_hasDerivAt_sliceX hB₂] with
      x' dUx dB2
    rw [(dUx.fun_sub (dB2.const_mul 3)).deriv]
  have hU₁x : partialX U₁ x y t = partialX U x y t - 3 * B₂ x y t := hU₁_x_ev.self_of_nhds
  have hU₁xx : partialX (partialX U₁) x y t = partialX (partialX U) x y t - 3 * B₃ x y t :=
    hU₁_xx_ev.self_of_nhds
  have hU₁xxx : partialX (partialX (partialX U₁)) x y t =
      partialX (partialX (partialX U)) x y t - 3 * B₄ x y t := by
    rw [partialX_apply, hU₁_xx_ev.deriv_eq,
      ((hasDerivAt_sliceX hUxx).fun_sub ((hasDerivAt_sliceX hB₃).const_mul 3)).deriv]
  have hV₁t : partialT V₁ x y t =
      partialT V x y t + partialT (partialX U) x y t +
        3 * (partialT B x y t * B₁ x y t + B x y t * partialT B₁ x y t - partialT B₂ x y t) := by
    rw [hV₁_eq, partialT_apply,
      (((hasDerivAt_sliceT hV).fun_add (hasDerivAt_sliceT hUx)).fun_add
        ((((hasDerivAt_sliceT hB).fun_mul (hasDerivAt_sliceT hB₁)).fun_sub
          (hasDerivAt_sliceT hB₂)).const_mul 3)).deriv]
  have hV₁y : partialY V₁ x y t =
      partialY V x y t + partialY (partialX U) x y t +
        3 * (partialY B x y t * B₁ x y t + B x y t * partialY B₁ x y t - partialY B₂ x y t) := by
    rw [hV₁_eq, partialY_apply,
      (((hasDerivAt_sliceY hV).fun_add (hasDerivAt_sliceY hUx)).fun_add
        ((((hasDerivAt_sliceY hB).fun_mul (hasDerivAt_sliceY hB₁)).fun_sub
          (hasDerivAt_sliceY hB₂)).const_mul 3)).deriv]
  have hV₁_x_ev : (fun x' ↦ partialX V₁ x' y t) =ᶠ[𝓝 x] fun x' ↦
      partialX V x' y t + partialX (partialX U) x' y t +
        3 * (B₁ x' y t ^ 2 + B x' y t * B₂ x' y t - B₃ x' y t) := by
    filter_upwards [eventually_hasDerivAt_sliceX hV, eventually_hasDerivAt_sliceX hUx,
      eventually_hasDerivAt_sliceX hB, eventually_hasDerivAt_sliceX hB₁,
      eventually_hasDerivAt_sliceX hB₂] with x' dV dUx dB dB1 dB2
    rw [partialX_apply, hV₁_eq,
      ((dV.fun_add dUx).fun_add (((dB.fun_mul dB1).fun_sub dB2).const_mul 3)).deriv]; ring
  have hV₁x : partialX V₁ x y t = partialX V x y t + partialX (partialX U) x y t +
      3 * (B₁ x y t ^ 2 + B x y t * B₂ x y t - B₃ x y t) := hV₁_x_ev.self_of_nhds
  have hV₁xx : partialX (partialX V₁) x y t =
      partialX (partialX V) x y t + partialX (partialX (partialX U)) x y t +
        3 * (3 * B₁ x y t * B₂ x y t + B x y t * B₃ x y t - B₄ x y t) := by
    rw [partialX_apply, hV₁_x_ev.deriv_eq,
      (((hasDerivAt_sliceX hVx).fun_add (hasDerivAt_sliceX hUxx)).fun_add
        (((((hasDerivAt_sliceX hB₁).fun_pow 2).fun_add
          ((hasDerivAt_sliceX hB).fun_mul (hasDerivAt_sliceX hB₂))).fun_sub
            (hasDerivAt_sliceX hB₃)).const_mul 3)).deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  refine ⟨one_ne_zero, differentiableAt_const _, differentiableAt_const _,
    (hasDerivAt_sliceT hU₁_cd).differentiableAt, (hasDerivAt_sliceY hU₁_cd).differentiableAt,
    contDiffAt_sliceX hU₁_cd, (hasDerivAt_sliceT hV₁_cd).differentiableAt,
    (hasDerivAt_sliceY hV₁_cd).differentiableAt, contDiffAt_sliceX hV₁_cd, ?_, ?_⟩
  · dsimp only [U₁, V₁] at hU₁t hU₁y hU₁xx hV₁x ⊢
    rw [dfcbEq1Residual_apply, hU₁t, hU₁y, hU₁xx, hV₁x]
    simp only [coeffS_apply, coeffT_apply, Pi.zero_apply, deriv_const, deriv_zero, zero_div,
      zero_mul, sub_zero]
    linear_combination hR1_0 - 3 * hD1
  · dsimp only [U₁, V₁] at hV₁t hV₁y hU₁y hU₁xxx hU₁x hV₁xx ⊢
    rw [dfcbEq2Residual_apply, hV₁t, hV₁y, hU₁y, hU₁xxx, hU₁x, hV₁xx,
      show oneFoldDarbouxU (fun _ ↦ 1) U ψ₁ x y t = U x y t - 3 * B₁ x y t from
        congrFun (congrFun (congrFun hU₁_eq x) y) t]
    simp only [coeffP_apply, coeffR_apply, coeffS_apply, coeffT_apply, Pi.zero_apply, deriv_const,
      deriv_zero, neg_zero, div_one, one_mul, zero_mul, add_zero, sub_zero]
    linear_combination hR2_0 + hR1_1 + 3 * (B₁ x y t * hD0 + B x y t * hD1 - hD2 + hyB1)

private lemma isLaxPairSolutionAt_congr {H Λ : ℝ → ℝ} {u₁ u₂ v₁ v₂ ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hu : u₁ x y t = u₂ x y t) (hv : v₁ x y t = v₂ x y t)
    (hψ : uncurry3 ψ₁ =ᶠ[𝓝 (x, y, t)] uncurry3 ψ₂)
    (h : IsLaxPairSolutionAt H Λ u₁ v₁ ψ₁ x y t) :
    IsLaxPairSolutionAt H Λ u₂ v₂ ψ₂ x y t := by
  rcases h with ⟨hΛ0, hψx, hψy, hψt, heqY, heqT⟩
  have h0 : ψ₁ x y t = ψ₂ x y t := hψ.self_of_nhds
  have h1 : partialX ψ₁ x y t = partialX ψ₂ x y t := partialX_congr_nhds hψ
  have h2 : partialX (partialX ψ₁) x y t = partialX (partialX ψ₂) x y t :=
    partialX_iterate_congr_nhds 2 hψ
  have h3 : partialX (partialX (partialX ψ₁)) x y t = partialX (partialX (partialX ψ₂)) x y t :=
    partialX_iterate_congr_nhds 3 hψ
  refine ⟨hΛ0, hψx.congr_of_eventuallyEq (eventuallyEq_sliceX hψ.symm),
    hψy.congr_of_eventuallyEq (eventuallyEq_sliceY hψ.symm),
    hψt.congr_of_eventuallyEq (eventuallyEq_sliceT hψ.symm), ?_, ?_⟩
  · rw [← partialY_congr_nhds hψ, ← heqY, laxL_apply, laxL_apply, hu, hv, h0, h1, h3]
  · rw [← partialT_congr_nhds hψ, heqT, laxM_apply, laxM_apply, hu, hv, h0, h1, h2, h3,
      partialY_congr_nhds hψ]

private lemma contDiffAt_eventually_nat {m n : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ (n : ℕ) (uncurry3 f) p) (h : m ≤ n) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ (m : ℕ) (uncurry3 f) q :=
  (hf.of_le (m := (m : ℕ)) (by exact_mod_cast h)).eventually (by simp)

private lemma contDiffAt_sliceX_partialX_iterate {k n : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ (k + n : ℕ) (fun x' ↦ f x' y t) x) :
    ContDiffAt ℝ k (fun x' ↦ (partialX^[n] f) x' y t) x := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hf.derivWithin (by norm_cast))

private lemma contDiffAt_nFoldDarbouxU_sliceX_nat {K : ℕ} {U : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ContDiffAt ℝ 2 (fun x' ↦ U x' y t) x)
    (hψs : ∀ j, ContDiffAt ℝ (K + 4 : ℕ) (fun x' ↦ ψs j x' y t) x)
    (hW : spatialWronskian ψs x y t ≠ 0) :
    ContDiffAt ℝ 2 (fun x' ↦ nFoldDarbouxU (fun _ ↦ 1) U ψs x' y t) x := by
  rcases K with _ | K
  · have heq : (fun x' ↦ nFoldDarbouxU (fun _ ↦ 1) U ψs x' y t) = fun x' ↦ U x' y t :=
      funext fun x' ↦ nFoldDarbouxU_zero (fun _ ↦ 1) U ψs x' y t
    rw [heq]; exact hU
  · have hW_5 : ContDiffAt ℝ (5 : ℕ) (fun x' ↦ spatialWronskian ψs x' y t) x :=
      contDiffAt_sliceX_spatialWronskian_nat (n := 5) fun j ↦
        (hψs j).of_le (by exact_mod_cast (by omega : 5 + (K + 1 - 1) ≤ K + 1 + 4))
    have h2 := contDiffAt_sliceX_partialX_iterate (k := 2) (n := 2)
      (f := logField (spatialWronskian ψs)) ((hW_5.log hW).of_le (m := (4 : ℕ)) (by norm_num))
    exact hU.add (contDiffAt_const.mul h2)

private lemma contDiffAt_nFoldDarbouxV_sliceX_nat {K : ℕ} {U V : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ContDiffAt ℝ 2 (fun x' ↦ U x' y t) x) (hV : ContDiffAt ℝ 1 (fun x' ↦ V x' y t) x)
    (hψs : ∀ j, ContDiffAt ℝ (K + 4 : ℕ) (fun x' ↦ ψs j x' y t) x)
    (hW : HasNonzeroPrefixWronskiansAt ψs x y t) :
    ContDiffAt ℝ 1 (fun x' ↦ nFoldDarbouxV (fun _ ↦ 1) U V ψs x' y t) x := by
  refine (hV.add (contDiffAt_const.mul (hU.derivWithin (m := 1) (by norm_num)))).add
    (contDiffAt_const.mul (ContDiffAt.sum fun r _ ↦ ?_))
  have hr := r.isLt
  have hW1 : ContDiffAt ℝ (5 : ℕ)
      (fun x' ↦ spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt hr)) x' y t) x :=
    contDiffAt_sliceX_spatialWronskian_nat (n := 5) fun j ↦
      (hψs _).of_le (by exact_mod_cast (by omega : 5 + (r.val + 1 - 1) ≤ K + 4))
  have hW0 : ContDiffAt ℝ (5 : ℕ)
      (fun x' ↦ spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt hr)) x' y t) x :=
    contDiffAt_sliceX_spatialWronskian_nat (n := 5) fun j ↦
      (hψs _).of_le (by exact_mod_cast (by omega : 5 + (r.val - 1) ≤ K + 4))
  have hne1 := hW (r.val + 1) (Nat.succ_le_of_lt hr)
  have hne0 := hW r.val (Nat.le_of_lt hr)
  let q : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦
    spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt hr)) x' y' t' /
      spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt hr)) x' y' t'
  have hq : ContDiffAt ℝ (5 : ℕ) (fun x' ↦ logField q x' y t) x :=
    (hW1.div hW0 hne0).log (div_ne_zero hne1 hne0)
  have h1 := contDiffAt_sliceX_partialX_iterate (k := 1) (n := 1) (f := logField q)
    (hq.of_le (m := (2 : ℕ)) (by norm_num))
  have h2 := contDiffAt_sliceX_partialX_iterate (k := 1) (n := 2) (f := logField q)
    (hq.of_le (m := (3 : ℕ)) (by norm_num))
  have h3 := contDiffAt_sliceX_partialX_iterate (k := 1) (n := 3)
    (f := logField (spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt hr))))
    ((hW1.log hne1).of_le (m := (4 : ℕ)) (by norm_num))
  exact (h1.mul h2).add h3

private lemma contDiffAt_nFoldDarbouxU_const_nat {K : ℕ} {U : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ContDiffAt ℝ 3 (uncurry3 U) (x, y, t))
    (hψs : ∀ j, ContDiffAt ℝ (K + 4 : ℕ) (uncurry3 (ψs j)) (x, y, t))
    (hW : spatialWronskian ψs x y t ≠ 0) :
    ContDiffAt ℝ 3 (uncurry3 (nFoldDarbouxU (fun _ ↦ 1) U ψs)) (x, y, t) := by
  rcases K with _ | K
  · have heq : uncurry3 (nFoldDarbouxU (fun _ ↦ 1) U ψs) = uncurry3 U :=
      funext fun p ↦ nFoldDarbouxU_zero (fun _ ↦ 1) U ψs p.1 p.2.1 p.2.2
    rw [heq]; exact hU
  · have hW5 : ContDiffAt ℝ (5 : ℕ) (uncurry3 (spatialWronskian ψs)) (x, y, t) :=
      contDiffAt_spatialWronskian_nat (n := 5) fun j ↦
        (hψs j).of_le (by exact_mod_cast (by omega : 5 + (K + 1 - 1) ≤ K + 1 + 4))
    exact hU.add (contDiffAt_const.mul
      (contDiffAt_partialX_iterate_nat_real (k := 3) (n := 2)
        (f := logField (spatialWronskian ψs)) (hW5.log hW)))

private lemma contDiffAt_nFoldDarbouxV_const_nat {K : ℕ} {U V : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin K → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ContDiffAt ℝ 3 (uncurry3 U) (x, y, t)) (hV : ContDiffAt ℝ 2 (uncurry3 V) (x, y, t))
    (hψs : ∀ j, ContDiffAt ℝ (K + 4 : ℕ) (uncurry3 (ψs j)) (x, y, t))
    (hW : HasNonzeroPrefixWronskiansAt ψs x y t) :
    ContDiffAt ℝ 2 (uncurry3 (nFoldDarbouxV (fun _ ↦ 1) U V ψs)) (x, y, t) := by
  refine (hV.add (contDiffAt_const.mul (contDiffAt_partialX_nat hU))).add
    (contDiffAt_const.mul (ContDiffAt.sum fun r _ ↦ ?_))
  have hr := r.isLt
  have hW1 : ContDiffAt ℝ (5 : ℕ)
      (uncurry3 (spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt hr)))) (x, y, t) :=
    contDiffAt_spatialWronskian_nat (n := 5) fun j ↦
      (hψs _).of_le (by exact_mod_cast (by omega : 5 + (r.val + 1 - 1) ≤ K + 4))
  have hW0 : ContDiffAt ℝ (5 : ℕ)
      (uncurry3 (spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt hr)))) (x, y, t) :=
    contDiffAt_spatialWronskian_nat (n := 5) fun j ↦
      (hψs _).of_le (by exact_mod_cast (by omega : 5 + (r.val - 1) ≤ K + 4))
  have hne1 := hW (r.val + 1) (Nat.succ_le_of_lt hr)
  have hne0 := hW r.val (Nat.le_of_lt hr)
  let q : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦
    spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt hr)) x' y' t' /
      spatialWronskian (prefixEigenTuple ψs (Nat.le_of_lt hr)) x' y' t'
  have hq : ContDiffAt ℝ (5 : ℕ) (uncurry3 (logField q)) (x, y, t) :=
    (hW1.div hW0 hne0).log (div_ne_zero hne1 hne0)
  exact ((contDiffAt_partialX_iterate_nat_real (k := 2) (n := 1) (f := logField q)
      (hq.of_le (m := (3 : ℕ)) (by norm_num))).mul
    (contDiffAt_partialX_iterate_nat_real (k := 2) (n := 2) (f := logField q)
      (hq.of_le (m := (4 : ℕ)) (by norm_num)))).add
      (contDiffAt_partialX_iterate_nat_real (k := 2) (n := 3)
        (f := logField (spatialWronskian (prefixEigenTuple ψs (Nat.succ_le_of_lt hr))))
        (hW1.log hne1))

private lemma isLaxPairSolutionAt_nFoldDarboux_zero_one_nat : ∀ (N : ℕ)
    {U V : ℝ → ℝ → ℝ → ℝ} {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (_hU : ContDiffAt ℝ 2 (fun x' ↦ U x' y t) x)
    (_hV : ContDiffAt ℝ 1 (fun x' ↦ V x' y t) x)
    (_hψs : ∀ j, ContDiffAt ℝ (N + 3 : ℕ) (uncurry3 (ψs j)) (x, y, t))
    (_hψ : ContDiffAt ℝ (N + 3 : ℕ) (uncurry3 ψ) (x, y, t))
    (_hW : HasNonzeroPrefixWronskiansAt ψs x y t)
    (_hlax_s : ∀ j, ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V (ψs j) x' y t)
    (_hlax : ∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V ψ x' y t),
    IsLaxPairSolutionAt 0 (fun _ ↦ 1) (nFoldDarbouxU (fun _ ↦ 1) U ψs)
      (nFoldDarbouxV (fun _ ↦ 1) U V ψs) (nFoldDarbouxEigen ψs ψ) x y t
  | 0, U, V, ψs, ψ, x, y, t, _, _, _, _, _, _, hlax => by
    refine isLaxPairSolutionAt_congr (nFoldDarbouxU_zero (fun _ ↦ 1) U ψs x y t).symm
      (nFoldDarbouxV_zero (fun _ ↦ 1) U V ψs x y t).symm ?_ hlax.self_of_nhds
    exact Filter.EventuallyEq.of_eq
      (funext fun p ↦ (nFoldDarbouxEigen_zero ψs ψ p.1 p.2.1 p.2.2).symm)
  | K + 1, U, V, ψs, ψ, x, y, t, hU, hV, hψs, hψ, hW, hlax_s, hlax => by
    let ψ₀ := Fin.init ψs; let ψK := ψs (Fin.last K)
    let UK := nFoldDarbouxU (fun _ ↦ 1) U ψ₀
    let VK := nFoldDarbouxV (fun _ ↦ 1) U V ψ₀
    let φK := nFoldDarbouxEigen ψ₀ ψK
    let χK := nFoldDarbouxEigen ψ₀ ψ
    have hsn : Fin.snoc ψ₀ ψK = ψs := snoc_init_last ψs
    have hc : ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hW0_nhds : ∀ᶠ p in 𝓝 (x, y, t), HasNonzeroPrefixWronskiansAt ψ₀ p.1 p.2.1 p.2.2 :=
      hasNonzeroPrefixWronskiansAt_eventually_nhds_nat
        (fun j ↦ (hψs j.castSucc).of_le (by exact_mod_cast (by omega : K - 1 ≤ K + 4))) hW.init
    have hW_nhds : ∀ᶠ p in 𝓝 (x, y, t), HasNonzeroPrefixWronskiansAt ψs p.1 p.2.1 p.2.2 :=
      hasNonzeroPrefixWronskiansAt_eventually_nhds_nat
        (fun j ↦ (hψs j).of_le (by exact_mod_cast (by omega : K + 1 - 1 ≤ K + 4))) hW
    have hψ₀_ev : ∀ j : Fin K, ∀ᶠ x' in 𝓝 x,
        ContDiffAt ℝ (K + 3 : ℕ) (uncurry3 (ψ₀ j)) (x', y, t) :=
      fun j ↦ hc.eventually (contDiffAt_eventually_nat (hψs j.castSucc) (by omega))
    have hih : ∀ (χ : ℝ → ℝ → ℝ → ℝ),
        ContDiffAt ℝ (K + 3 : ℕ) (uncurry3 χ) (x, y, t) →
        (∀ᶠ x' in 𝓝 x, IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V χ x' y t) →
        ∀ᶠ x' in 𝓝 x,
          IsLaxPairSolutionAt 0 (fun _ ↦ 1) UK VK (nFoldDarbouxEigen ψ₀ χ) x' y t := by
      intro χ hχ hlx
      filter_upwards [hU.eventually (by simp), hV.eventually (by simp),
        Filter.eventually_all.mpr hψ₀_ev,
        hc.eventually (contDiffAt_eventually_nat hχ le_rfl), hc.eventually hW0_nhds,
        Filter.eventually_all.mpr fun j : Fin K ↦ (hlax_s j.castSucc).eventually_nhds,
        hlx.eventually_nhds] with x' hUx' hVx' hψ₀x' hχx' hWx' hlxs' hlx'
      exact isLaxPairSolutionAt_nFoldDarboux_zero_one_nat K hUx' hVx' hψ₀x' hχx' hWx' hlxs' hlx'
    have hφK_lax := hih ψK ((hψs (Fin.last K)).of_le (by exact_mod_cast (by omega : K + 3 ≤ K + 4)))
      (hlax_s (Fin.last K))
    have hχK_lax := hih ψ (hψ.of_le (by exact_mod_cast (by omega : K + 3 ≤ K + 4))) hlax
    have hW0_4 : ContDiffAt ℝ 4 (uncurry3 (spatialWronskian ψ₀)) (x, y, t) :=
      contDiffAt_spatialWronskian_nat fun j ↦
        (hψs j.castSucc).of_le (by exact_mod_cast (by omega : 4 + (K - 1) ≤ K + 4))
    have hW1_4 : ContDiffAt ℝ 4 (uncurry3 (spatialWronskian ψs)) (x, y, t) :=
      contDiffAt_spatialWronskian_nat fun j ↦
        (hψs j).of_le (by exact_mod_cast (by omega : 4 + (K + 1 - 1) ≤ K + 4))
    have hWχ_4 : ContDiffAt ℝ 4 (uncurry3 (spatialWronskian (Fin.snoc ψ₀ ψ))) (x, y, t) :=
      contDiffAt_spatialWronskian_nat fun j ↦
        (contDiffAt_snoc_uncurry3 (fun i ↦ hψs i.castSucc) hψ j).of_le
          (by exact_mod_cast (by omega : 4 + (K + 1 - 1) ≤ K + 4))
    have hφK_4 : ContDiffAt ℝ 4 (uncurry3 φK) (x, y, t) := by
      have heq : φK = fun x' y' t' ↦
          spatialWronskian ψs x' y' t' / spatialWronskian ψ₀ x' y' t' := by
        ext x' y' t'; simp only [φK, nFoldDarbouxEigen_apply, hsn]
      rw [heq]; exact hW1_4.div hW0_4 hW.init.self
    have hχK_4 : ContDiffAt ℝ 4 (uncurry3 χK) (x, y, t) := hWχ_4.div hW0_4 hW.init.self
    have hφK_ne : φK x y t ≠ 0 := by
      simp only [φK, nFoldDarbouxEigen_apply, hsn]; exact div_ne_zero hW.self hW.init.self
    have h1 := isLaxPairSolutionAt_oneFoldDarboux_zero_one_four
      (contDiffAt_nFoldDarbouxU_sliceX_nat hU (fun j ↦ contDiffAt_sliceX (hψs j.castSucc))
        hW.init.self)
      ((contDiffAt_nFoldDarbouxV_sliceX_nat hU hV (fun j ↦ contDiffAt_sliceX (hψs j.castSucc))
        hW.init).differentiableAt (by simp))
      hφK_4 hχK_4 hφK_ne hφK_lax hχK_lax
    have hUeq := (nFoldDarbouxU_succ_eq_oneFoldDarbouxU_nat (fun _ ↦ 1) U
      (fun j ↦ (hψs j).of_le (by exact_mod_cast (by omega : K + 3 ≤ K + 4)))
      hW.init.self hW.self).symm
    have hVeq := (nFoldDarbouxV_succ_eq_oneFoldDarbouxV_nat (fun _ ↦ 1) U V
      (hU.differentiableAt (by simp))
      (fun j ↦ (hψs j).of_le (by exact_mod_cast (by omega : K + 3 ≤ K + 4)))
      hW.init.self hW.self).symm
    have hφev : uncurry3 (oneFoldDarbouxEigen φK χK) =ᶠ[𝓝 (x, y, t)]
        uncurry3 (nFoldDarbouxEigen ψs ψ) := by
      filter_upwards [Filter.eventually_all.mpr fun j : Fin (K + 1) ↦
          contDiffAt_eventually_nat (hψs j) (by omega : K + 2 ≤ K + 1 + 3),
        contDiffAt_eventually_nat hψ (by omega : K + 2 ≤ K + 1 + 3),
        hW0_nhds, hW_nhds] with ⟨x', y', t'⟩ hψs' hψ' hW0' hW1'
      exact (nFoldDarbouxEigen_succ_eq_oneFoldDarbouxEigen_nat
        hψs' hψ' hW0'.self hW1'.self).symm
    exact isLaxPairSolutionAt_congr hUeq hVeq hφev h1

/-- **Pointwise `N`-fold Darboux covariance of the Lax pair**. -/
theorem isLaxPairSolutionAt_nFoldDarboux {N : ℕ} {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hU : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ u)) (x, y, t))
    (hV : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ v)) (x, y, t))
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hψ : ContDiffAt ℝ ∞ (uncurry3 ψ) (x, y, t))
    (hW : HasNonzeroPrefixWronskiansAt ψs x y t)
    (hlax_s : ∀ j, ∀ᶠ p in 𝓝 (x, y, t), IsLaxPairSolutionAt H Λ u v (ψs j) p.1 p.2.1 p.2.2)
    (hlax : ∀ᶠ p in 𝓝 (x, y, t), IsLaxPairSolutionAt H Λ u v ψ p.1 p.2.1 p.2.2) :
    IsLaxPairSolutionAt H Λ (nFoldDarbouxU Λ u ψs) (nFoldDarbouxV Λ u v ψs)
      (nFoldDarbouxEigen ψs ψ) x y t := by
  have hΛ0 : Λ t ≠ 0 := hlax.self_of_nhds.1
  have hc : ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x := continuousAt_id.prodMk continuousAt_const
  have h01 := isLaxPairSolutionAt_nFoldDarboux_zero_one_nat N
    ((contDiffAt_sliceX hU).of_le (by simp)) ((contDiffAt_sliceX hV).of_le (by simp))
    (fun j ↦ (hψs j).of_le (by simp)) (hψ.of_le (by simp)) hW
    (fun j ↦ (hc.eventually (hlax_s j)).mono fun _ hp ↦ hp.to_normPotential)
    ((hc.eventually hlax).mono fun _ hp ↦ hp.to_normPotential)
  refine (isLaxPairSolutionAt_iff_normPotential hΛ0).mpr ?_
  exact isLaxPairSolutionAt_congr (normPotential_nFoldDarbouxU hΛ0).symm
    (normPotential_nFoldDarbouxV hΛ0).symm (EventuallyEq.refl _ _) h01

/-- **Global `N`-fold Darboux covariance of the Lax pair**. -/
theorem isLaxPairSolution_nFoldDarboux {N : ℕ} {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ u)))
    (hV : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ v)))
    (hψs : ∀ j, ContDiff ℝ ∞ (uncurry3 (ψs j)))
    (hψ : ContDiff ℝ ∞ (uncurry3 ψ))
    (hW : HasNonzeroPrefixWronskians ψs)
    (hlax_s : ∀ j, IsLaxPairSolution H Λ u v (ψs j))
    (hlax : IsLaxPairSolution H Λ u v ψ) :
    IsLaxPairSolution H Λ (nFoldDarbouxU Λ u ψs) (nFoldDarbouxV Λ u v ψs)
      (nFoldDarbouxEigen ψs ψ) :=
  fun x y t ↦ isLaxPairSolutionAt_nFoldDarboux hU.contDiffAt hV.contDiffAt
    (fun j ↦ (hψs j).contDiffAt) hψ.contDiffAt (hW x y t)
    (fun j ↦ Eventually.of_forall fun p ↦ hlax_s j p.1 p.2.1 p.2.2)
    (Eventually.of_forall fun p ↦ hlax p.1 p.2.1 p.2.2)

private lemma isDfcbSolutionAt_nFoldDarboux_zero_one_nat : ∀ (N : ℕ)
    {U V : ℝ → ℝ → ℝ → ℝ} {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (_hU : ContDiffAt ℝ (N + 3 : ℕ) (uncurry3 U) (x, y, t))
    (_hV : ContDiffAt ℝ (N + 2 : ℕ) (uncurry3 V) (x, y, t))
    (_hψs : ∀ j, ContDiffAt ℝ (N + 4 : ℕ) (uncurry3 (ψs j)) (x, y, t))
    (_hW : HasNonzeroPrefixWronskiansAt ψs x y t)
    (_hdfcb : ∀ᶠ x' in 𝓝 x, IsDfcbSolutionAt 0 (fun _ ↦ 1) U V x' y t)
    (_hlax_s : ∀ j, ∀ᶠ p in 𝓝 (x, y, t),
      IsLaxPairSolutionAt 0 (fun _ ↦ 1) U V (ψs j) p.1 p.2.1 p.2.2),
    IsDfcbSolutionAt 0 (fun _ ↦ 1) (nFoldDarbouxU (fun _ ↦ 1) U ψs)
      (nFoldDarbouxV (fun _ ↦ 1) U V ψs) x y t
  | 0, U, V, ψs, x, y, t, _, _, _, _, hdfcb, _ =>
    hdfcb.self_of_nhds.congr_nhds
      (EventuallyEq.of_eq
        (funext fun p ↦ (nFoldDarbouxU_zero (fun _ ↦ 1) U ψs p.1 p.2.1 p.2.2).symm))
      (EventuallyEq.of_eq
        (funext fun p ↦ (nFoldDarbouxV_zero (fun _ ↦ 1) U V ψs p.1 p.2.1 p.2.2).symm))
  | K + 1, U, V, ψs, x, y, t, hU, hV, hψs, hW, hdfcb, hlax_s => by
    let ψ₀ := Fin.init ψs; let ψK := ψs (Fin.last K)
    let UK := nFoldDarbouxU (fun _ ↦ 1) U ψ₀
    let VK := nFoldDarbouxV (fun _ ↦ 1) U V ψ₀
    let φK := nFoldDarbouxEigen ψ₀ ψK
    have hsn : Fin.snoc ψ₀ ψK = ψs := snoc_init_last ψs
    have hc : ContinuousAt (fun x' : ℝ ↦ (x', y, t)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hW0_nhds : ∀ᶠ p in 𝓝 (x, y, t), HasNonzeroPrefixWronskiansAt ψ₀ p.1 p.2.1 p.2.2 :=
      hasNonzeroPrefixWronskiansAt_eventually_nhds_nat
        (fun j ↦ (hψs j.castSucc).of_le (by exact_mod_cast (by omega : K - 1 ≤ K + 5))) hW.init
    have hW_nhds : ∀ᶠ p in 𝓝 (x, y, t), HasNonzeroPrefixWronskiansAt ψs p.1 p.2.1 p.2.2 :=
      hasNonzeroPrefixWronskiansAt_eventually_nhds_nat
        (fun j ↦ (hψs j).of_le (by exact_mod_cast (by omega : K + 1 - 1 ≤ K + 5))) hW
    have hUK_dfcb : ∀ᶠ x' in 𝓝 x, IsDfcbSolutionAt 0 (fun _ ↦ 1) UK VK x' y t := by
      filter_upwards [hc.eventually (contDiffAt_eventually_nat hU (by omega : K + 3 ≤ K + 1 + 3)),
        hc.eventually (contDiffAt_eventually_nat hV (by omega : K + 2 ≤ K + 1 + 2)),
        Filter.eventually_all.mpr fun j : Fin K ↦
          hc.eventually (contDiffAt_eventually_nat (hψs j.castSucc) (by omega : K + 4 ≤ K + 1 + 4)),
        hc.eventually hW0_nhds, hdfcb.eventually_nhds,
        Filter.eventually_all.mpr fun j : Fin K ↦
          hc.eventually (hlax_s j.castSucc).eventually_nhds] with
          x' hUx' hVx' hψ₀' hWx' hdf' hlx'
      exact isDfcbSolutionAt_nFoldDarboux_zero_one_nat K hUx' hVx' hψ₀' hWx' hdf' hlx'
    have hφK_lax : ∀ᶠ p in 𝓝 (x, y, t),
        IsLaxPairSolutionAt 0 (fun _ ↦ 1) UK VK φK p.1 p.2.1 p.2.2 := by
      filter_upwards [contDiffAt_eventually_nat hU (by omega : 2 ≤ K + 1 + 3),
        contDiffAt_eventually_nat hV (by omega : 1 ≤ K + 1 + 2),
        Filter.eventually_all.mpr fun j : Fin K ↦
          contDiffAt_eventually_nat (hψs j.castSucc) (by omega : K + 3 ≤ K + 1 + 4),
        contDiffAt_eventually_nat (hψs (Fin.last K)) (by omega : K + 3 ≤ K + 1 + 4),
        hW0_nhds, Filter.eventually_all.mpr fun j : Fin K ↦ (hlax_s j.castSucc).eventually_nhds,
        (hlax_s (Fin.last K)).eventually_nhds] with ⟨x', y', t'⟩ hUp hVp hψ₀p hψKp hWp hlxp hKp
      exact isLaxPairSolutionAt_nFoldDarboux_zero_one_nat K (contDiffAt_sliceX hUp)
        (contDiffAt_sliceX hVp) hψ₀p hψKp hWp
        (fun j ↦ (continuousAt_id.prodMk continuousAt_const :
          ContinuousAt (fun z : ℝ ↦ (z, y', t')) x').eventually (hlxp j))
        ((continuousAt_id.prodMk continuousAt_const :
          ContinuousAt (fun z : ℝ ↦ (z, y', t')) x').eventually hKp)
    have hUK_3 : ContDiffAt ℝ 3 (uncurry3 UK) (x, y, t) :=
      contDiffAt_nFoldDarbouxU_const_nat (hU.of_le (by exact_mod_cast (by omega : 3 ≤ K + 4)))
        (fun j ↦ (hψs j.castSucc).of_le (by exact_mod_cast (by omega : K + 4 ≤ K + 5))) hW.init.self
    have hVK_2 : ContDiffAt ℝ 2 (uncurry3 VK) (x, y, t) :=
      contDiffAt_nFoldDarbouxV_const_nat (hU.of_le (by exact_mod_cast (by omega : 3 ≤ K + 4)))
        (hV.of_le (by exact_mod_cast (by omega : 2 ≤ K + 3)))
        (fun j ↦ (hψs j.castSucc).of_le (by exact_mod_cast (by omega : K + 4 ≤ K + 5))) hW.init
    have hW0_5 : ContDiffAt ℝ 5 (uncurry3 (spatialWronskian ψ₀)) (x, y, t) :=
      contDiffAt_spatialWronskian_nat fun j ↦
        (hψs j.castSucc).of_le (by exact_mod_cast (by omega : 5 + (K - 1) ≤ K + 5))
    have hW1_5 : ContDiffAt ℝ 5 (uncurry3 (spatialWronskian ψs)) (x, y, t) :=
      contDiffAt_spatialWronskian_nat fun j ↦
        (hψs j).of_le (by exact_mod_cast (by omega : 5 + (K + 1 - 1) ≤ K + 5))
    have hφK_5 : ContDiffAt ℝ 5 (uncurry3 φK) (x, y, t) := by
      have heq : φK = fun x' y' t' ↦
          spatialWronskian ψs x' y' t' / spatialWronskian ψ₀ x' y' t' := by
        ext x' y' t'; simp only [φK, nFoldDarbouxEigen_apply, hsn]
      rw [heq]; exact hW1_5.div hW0_5 hW.init.self
    have hφK_ne : φK x y t ≠ 0 := by
      simp only [φK, nFoldDarbouxEigen_apply, hsn]; exact div_ne_zero hW.self hW.init.self
    have h1 := isDfcbSolutionAt_oneFoldDarboux_zero_one_five
      hUK_3 hVK_2 hφK_5 hφK_ne hUK_dfcb hφK_lax
    refine h1.congr_nhds ?_ ?_
    · filter_upwards [Filter.eventually_all.mpr fun j : Fin (K + 1) ↦
          contDiffAt_eventually_nat (hψs j) (by omega : K + 3 ≤ K + 1 + 4),
        hW0_nhds, hW_nhds] with ⟨x', y', t'⟩ hψ' hW0' hW1'
      exact (nFoldDarbouxU_succ_eq_oneFoldDarbouxU_nat (fun _ ↦ 1) U
        hψ' hW0'.self hW1'.self).symm
    · filter_upwards [contDiffAt_eventually_nat hU (by omega : 1 ≤ K + 1 + 3),
        Filter.eventually_all.mpr fun j : Fin (K + 1) ↦
          contDiffAt_eventually_nat (hψs j) (by omega : K + 3 ≤ K + 1 + 4),
        hW0_nhds, hW_nhds] with ⟨x', y', t'⟩ hUp hψ' hW0' hW1'
      exact (nFoldDarbouxV_succ_eq_oneFoldDarbouxV_nat (fun _ ↦ 1) U V
        ((contDiffAt_sliceX hUp).differentiableAt one_ne_zero) hψ' hW0'.self hW1'.self).symm

/-- **Pointwise `N`-fold Darboux invariance of the `(2+1)`-dimensional DFCB system**. -/
theorem isDfcbSolutionAt_nFoldDarboux {N : ℕ} {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hH : DifferentiableAt ℝ H t) (hΛ : DifferentiableAt ℝ Λ t)
    (hU : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ u)) (x, y, t))
    (hV : ContDiffAt ℝ ∞ (uncurry3 (normPotential H Λ v)) (x, y, t))
    (hψs : ∀ j, ContDiffAt ℝ ∞ (uncurry3 (ψs j)) (x, y, t))
    (hW : HasNonzeroPrefixWronskiansAt ψs x y t)
    (hdfcb : ∀ᶠ x' in 𝓝 x, IsDfcbSolutionAt H Λ u v x' y t)
    (hlax_s : ∀ j, ∀ᶠ p in 𝓝 (x, y, t), IsLaxPairSolutionAt H Λ u v (ψs j) p.1 p.2.1 p.2.2) :
    IsDfcbSolutionAt H Λ (nFoldDarbouxU Λ u ψs) (nFoldDarbouxV Λ u v ψs) x y t := by
  have hΛ0 : Λ t ≠ 0 := hdfcb.self_of_nhds.1
  have h01 := isDfcbSolutionAt_nFoldDarboux_zero_one_nat N (hU.of_le (by simp)) (hV.of_le (by simp))
    (fun j ↦ (hψs j).of_le (by simp)) hW
    (hdfcb.mono fun _ h ↦ (isDfcbSolutionAt_iff_normPotential hH hΛ hΛ0).mp h)
    (fun j ↦ (hlax_s j).mono fun _ hp ↦ hp.to_normPotential)
  have ht_ne : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (x, y, t), Λ p.2.2 ≠ 0 :=
    (continuousAt_snd.snd : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (x, y, t)).eventually
      (hΛ.continuousAt.tendsto.eventually_ne hΛ0)
  exact (isDfcbSolutionAt_iff_normPotential hH hΛ hΛ0).mpr (h01.congr_nhds
    (ht_ne.mono fun _ hp ↦ (normPotential_nFoldDarbouxU hp).symm)
    (ht_ne.mono fun _ hp ↦ (normPotential_nFoldDarbouxV hp).symm))

/-- **Global `N`-fold Darboux invariance of the `(2+1)`-dimensional DFCB system**. -/
theorem isDfcbSolution_nFoldDarboux {N : ℕ} {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ}
    (hH : Differentiable ℝ H) (hΛ : Differentiable ℝ Λ)
    (hU : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ u)))
    (hV : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ v)))
    (hψs : ∀ j, ContDiff ℝ ∞ (uncurry3 (ψs j)))
    (hW : HasNonzeroPrefixWronskians ψs)
    (hdfcb : IsDfcbSolution H Λ u v)
    (hlax_s : ∀ j, IsLaxPairSolution H Λ u v (ψs j)) :
    IsDfcbSolution H Λ (nFoldDarbouxU Λ u ψs) (nFoldDarbouxV Λ u v ψs) :=
  fun x y t ↦ isDfcbSolutionAt_nFoldDarboux (hH t) (hΛ t) hU.contDiffAt hV.contDiffAt
    (fun j ↦ (hψs j).contDiffAt) (hW x y t) (Eventually.of_forall fun x' ↦ hdfcb x' y t)
    fun j ↦ Eventually.of_forall fun p ↦ hlax_s j p.1 p.2.1 p.2.2

/-- **Global `N`-fold Darboux invariance bundled with `C^∞` gauge-normalized smoothness**. -/
theorem isDfcbSolution_nFoldDarboux_of_smooth {N : ℕ} {H Λ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    {ψs : Fin N → ℝ → ℝ → ℝ → ℝ}
    (hH : Differentiable ℝ H) (hΛ : Differentiable ℝ Λ)
    (hU : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ u)))
    (hV : ContDiff ℝ ∞ (uncurry3 (normPotential H Λ v)))
    (hψs : ∀ j, ContDiff ℝ ∞ (uncurry3 (ψs j)))
    (hW : HasNonzeroPrefixWronskians ψs)
    (hdfcb : IsDfcbSolution H Λ u v)
    (hlax_s : ∀ j, IsLaxPairSolution H Λ u v (ψs j)) :
    IsDfcbSolution H Λ (nFoldDarbouxU Λ u ψs) (nFoldDarbouxV Λ u v ψs) ∧
      ContDiff ℝ ∞ (uncurry3 (normPotential H Λ (nFoldDarbouxU Λ u ψs))) ∧
      ContDiff ℝ ∞ (uncurry3 (normPotential H Λ (nFoldDarbouxV Λ u v ψs))) :=
  ⟨isDfcbSolution_nFoldDarboux hH hΛ hU hV hψs hW hdfcb hlax_s,
    contDiff_normPotential_nFoldDarbouxU (fun t ↦ (hdfcb 0 0 t).1) hU hψs
      (fun x y t ↦ (hW x y t).self),
    contDiff_normPotential_nFoldDarbouxV (fun t ↦ (hdfcb 0 0 t).1) hU hV hψs hW⟩

end NFoldDarbouxCovariance

/-! ### Global 2-Soliton Witness -/

section TwoSolitonWitness

private lemma contDiff_expMode (k : ℝ) : ContDiff ℝ ∞ (uncurry3 fun x y t : ℝ ↦
    Real.exp (k * x + k ^ 3 * y + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t)) :=
  Real.contDiff_exp.comp
    (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd.fst)).add
      (contDiff_const.mul contDiff_snd.snd))

private lemma isLaxPairSolution_expMode (k : ℝ) :
    IsLaxPairSolution (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      fun x y t ↦ Real.exp (k * x + k ^ 3 * y + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t) := by
  let ψ : ℝ → ℝ → ℝ → ℝ :=
    fun x y t ↦ Real.exp (k * x + k ^ 3 * y + (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t)
  have hx : ∀ x y t, partialX ψ x y t = k * ψ x y t := fun x y t ↦ by
    rw [partialX_apply]
    exact (((((hasDerivAt_id' x).const_mul k).add_const (k ^ 3 * y)).add_const
      ((2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t)).exp).deriv.trans (by simp [ψ]; ring)
  have hxx : ∀ x y t, partialX (partialX ψ) x y t = k ^ 2 * ψ x y t := fun x y t ↦ by
    have heq : (fun x' ↦ partialX ψ x' y t) = fun x' ↦ k * ψ x' y t := funext fun x' ↦ hx x' y t
    rw [partialX_apply, heq, deriv_const_mul_field, ← partialX_apply, hx]; ring
  have hxxx : ∀ x y t, partialX (partialX (partialX ψ)) x y t = k ^ 3 * ψ x y t := fun x y t ↦ by
    have heq : (fun x' ↦ partialX (partialX ψ) x' y t) = fun x' ↦ k ^ 2 * ψ x' y t :=
      funext fun x' ↦ hxx x' y t
    rw [partialX_apply, heq, deriv_const_mul_field, ← partialX_apply, hx]; ring
  have hy : ∀ x y t, partialY ψ x y t = k ^ 3 * ψ x y t := fun x y t ↦ by
    rw [partialY_apply]
    exact ((((((hasDerivAt_id' y).const_mul (k ^ 3)).const_add (k * x)).add_const
      ((2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * t))).exp).deriv.trans (by simp [ψ]; ring)
  have ht : ∀ x y t, partialT ψ x y t = (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2) * ψ x y t :=
    fun x y t ↦ by
      rw [partialT_apply]
      exact ((((hasDerivAt_id' t).const_mul (2 * k ^ 3 + (3 / 2 : ℝ) * k ^ 2)).const_add
        (k * x + k ^ 3 * y)).exp).deriv.trans (by simp [ψ]; ring)
  intro x y t
  change IsLaxPairSolutionAt (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) ψ x y t
  refine ⟨one_ne_zero, (contDiffAt_sliceX (contDiff_expMode k).contDiffAt).of_le (by simp),
    differentiableAt_sliceY (contDiff_expMode k).contDiffAt,
    differentiableAt_sliceT (contDiff_expMode k).contDiffAt, ?_, ?_⟩
  · rw [laxL_apply, hxxx, hx, hy]; simp
  · rw [laxM_apply, ht, hxxx, hxx, hx, hy]; simp; ring

/-- Two-soliton Darboux seed eigenfunctions `(ψ₁, ψ₂)` on `ℝ³` constructed from four plane-wave
modes `(k = ±1, ±2)` of the zero-potential Lax pair at `(H, Λ) = (0, 1)`. -/
noncomputable def twoSolitonModes : Fin 2 → ℝ → ℝ → ℝ → ℝ :=
  ![fun x y t ↦ Real.exp (x + y + (7 / 2 : ℝ) * t) + Real.exp (-x - y - (1 / 2 : ℝ) * t),
    fun x y t ↦ Real.exp (2 * x + 8 * y + 22 * t) - Real.exp (-2 * x - 8 * y - 10 * t)]

private lemma twoSolitonModes_wronskian (x y t : ℝ) :
    spatialWronskian twoSolitonModes x y t =
      Real.exp (3 * x + 9 * y + (51 / 2 : ℝ) * t) +
        3 * Real.exp (-x - 7 * y - (13 / 2 : ℝ) * t) +
        3 * Real.exp (x + 7 * y + (43 / 2 : ℝ) * t) +
        Real.exp (-3 * x - 9 * y - (21 / 2 : ℝ) * t) := by
  have d0 : partialX (twoSolitonModes 0) x y t =
      Real.exp (x + y + (7 / 2 : ℝ) * t) - Real.exp (-x - y - (1 / 2 : ℝ) * t) := by
    rw [partialX_apply]
    have h1 := ((((hasDerivAt_id' x).add_const y).add_const ((7 / 2 : ℝ) * t)).exp)
    have h2 := (((((hasDerivAt_id' x).neg).sub_const y).sub_const ((1 / 2 : ℝ) * t)).exp)
    exact (h1.fun_add h2).deriv.trans (by simp; ring)
  have d1 : partialX (twoSolitonModes 1) x y t =
      2 * Real.exp (2 * x + 8 * y + 22 * t) + 2 * Real.exp (-2 * x - 8 * y - 10 * t) := by
    rw [partialX_apply]
    have h1 := (((((hasDerivAt_id' x).const_mul 2).add_const (8 * y)).add_const (22 * t)).exp)
    have h2 := (((((hasDerivAt_id' x).const_mul (-2)).sub_const (8 * y)).sub_const
      (10 * t)).exp)
    have heq : (fun x' ↦ twoSolitonModes 1 x' y t) = fun x' ↦
        Real.exp (2 * x' + 8 * y + 22 * t) - Real.exp ((-2) * x' - 8 * y - 10 * t) := by
      ext x'; simp [twoSolitonModes]
    rw [heq]; exact (h1.fun_sub h2).deriv.trans (by ring)
  rw [spatialWronskian_two, d0, d1]
  have e1 : Real.exp (x + y + (7 / 2 : ℝ) * t) * Real.exp (2 * x + 8 * y + 22 * t) =
      Real.exp (3 * x + 9 * y + (51 / 2 : ℝ) * t) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (x + y + (7 / 2 : ℝ) * t) * Real.exp (-2 * x - 8 * y - 10 * t) =
      Real.exp (-x - 7 * y - (13 / 2 : ℝ) * t) := by rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-x - y - (1 / 2 : ℝ) * t) * Real.exp (2 * x + 8 * y + 22 * t) =
      Real.exp (x + 7 * y + (43 / 2 : ℝ) * t) := by rw [← Real.exp_add]; ring_nf
  have e4 : Real.exp (-x - y - (1 / 2 : ℝ) * t) * Real.exp (-2 * x - 8 * y - 10 * t) =
      Real.exp (-3 * x - 9 * y - (21 / 2 : ℝ) * t) := by rw [← Real.exp_add]; ring_nf
  change (Real.exp _ + Real.exp _) * _ - _ * (Real.exp _ - Real.exp _) = _
  linear_combination e1 + 3 * e2 + 3 * e3 + e4

/-- Global smooth nonvanishing 2-soliton witness for the DFCB system via 2-fold Darboux dressing
of the zero background `(H, Λ, u, v) = (0, 1, 0, 0)` with `u[2](0, 0, 0) = 9 ≠ 0`. -/
theorem twoSolitonWitness_spec :
    let u₂ := nFoldDarbouxU (fun _ ↦ 1) (fun _ _ _ ↦ 0) twoSolitonModes
    let v₂ := nFoldDarbouxV (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) twoSolitonModes
    IsDfcbSolution (fun _ ↦ 0) (fun _ ↦ 1) u₂ v₂ ∧
      ContDiff ℝ ∞ (uncurry3 u₂) ∧ ContDiff ℝ ∞ (uncurry3 v₂) ∧
      HasNonzeroPrefixWronskians twoSolitonModes ∧ u₂ 0 0 0 = 9 := by
  have hm0 : twoSolitonModes 0 = fun x y t ↦
      Real.exp ((1 : ℝ) * x + 1 ^ 3 * y + (2 * 1 ^ 3 + (3 / 2 : ℝ) * 1 ^ 2) * t) +
        Real.exp ((-1 : ℝ) * x + (-1) ^ 3 * y + (2 * (-1) ^ 3 + (3 / 2 : ℝ) * (-1) ^ 2) * t) := by
    ext x y t; simp [twoSolitonModes]; ring_nf
  have hm1 : twoSolitonModes 1 = fun x y t ↦
      Real.exp ((2 : ℝ) * x + 2 ^ 3 * y + (2 * 2 ^ 3 + (3 / 2 : ℝ) * 2 ^ 2) * t) +
        (-1 : ℝ) * Real.exp ((-2 : ℝ) * x + (-2) ^ 3 * y +
          (2 * (-2) ^ 3 + (3 / 2 : ℝ) * (-2) ^ 2) * t) := by
    ext x y t; simp [twoSolitonModes]; ring_nf
  have hψs : ∀ j, ContDiff ℝ ∞ (uncurry3 (twoSolitonModes j)) := fun j ↦ by
    fin_cases j
    · change ContDiff ℝ ∞ (uncurry3 (twoSolitonModes 0))
      rw [hm0]; exact (contDiff_expMode 1).add (contDiff_expMode (-1))
    · change ContDiff ℝ ∞ (uncurry3 (twoSolitonModes 1))
      rw [hm1]; exact (contDiff_expMode 2).add (contDiff_const.mul (contDiff_expMode (-2)))
  have hlax_s : ∀ j, IsLaxPairSolution (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (twoSolitonModes j) := fun j ↦ by
    fin_cases j
    · change IsLaxPairSolution (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (twoSolitonModes 0)
      rw [hm0]; exact (isLaxPairSolution_expMode 1).add (isLaxPairSolution_expMode (-1))
    · change IsLaxPairSolution (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (twoSolitonModes 1)
      rw [hm1]
      exact (isLaxPairSolution_expMode 2).add ((isLaxPairSolution_expMode (-2)).const_mul (-1))
  have hW : HasNonzeroPrefixWronskians twoSolitonModes := fun x y t r hr ↦ by
    rcases Nat.le_of_lt_succ (Nat.lt_succ_of_le hr) with h2
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [spatialWronskian_zero]; exact one_ne_zero
    · rw [spatialWronskian_one]; change twoSolitonModes 0 x y t ≠ 0
      simp only [twoSolitonModes, Matrix.cons_val_zero]; positivity
    · have heq : prefixEigenTuple twoSolitonModes hr = twoSolitonModes := by ext i a b c; rfl
      rw [heq, twoSolitonModes_wronskian]; positivity
  have hnp0 : normPotential (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ _ ↦ 0 := by
    ext x y t; simp [normPotential_apply]
  have hres := isDfcbSolution_nFoldDarboux_of_smooth (differentiable_const 0)
    (differentiable_const 1) (by rw [hnp0]; exact contDiff_const)
    (by rw [hnp0]; exact contDiff_const)
    hψs hW (isDfcbSolution_seed (fun _ ↦ one_ne_zero) (differentiable_const 0)
      (differentiable_const 1)) hlax_s
  have hu2_np : normPotential (fun _ ↦ 0) (fun _ ↦ 1)
      (nFoldDarbouxU (fun _ ↦ 1) (fun _ _ _ ↦ 0) twoSolitonModes) =
      nFoldDarbouxU (fun _ ↦ 1) (fun _ _ _ ↦ 0) twoSolitonModes := by
    ext x y t; simp [normPotential_apply]
  have hv2_np : normPotential (fun _ ↦ 0) (fun _ ↦ 1)
      (nFoldDarbouxV (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) twoSolitonModes) =
      nFoldDarbouxV (fun _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) twoSolitonModes := by
    ext x y t; simp [normPotential_apply]
  refine ⟨hres.1, by rw [← hu2_np]; exact hres.2.1, by rw [← hv2_np]; exact hres.2.2, hW, ?_⟩
  let W : ℝ → ℝ := fun x ↦ spatialWronskian twoSolitonModes x 0 0
  have hW_eq : W = fun x ↦ Real.exp (3 * x) + 3 * Real.exp ((-1) * x) + 3 * Real.exp x +
      Real.exp ((-3) * x) := by
    ext x; dsimp only [W]; rw [twoSolitonModes_wronskian]; ring_nf
  have hW0 : W 0 = 8 := by rw [hW_eq]; norm_num
  have hW_ne : W 0 ≠ 0 := by rw [hW0]; norm_num
  have hW_cd : ContDiff ℝ 2 W := by
    rw [hW_eq]
    exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).add
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_id))).add
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hW1_ev : deriv W =ᶠ[𝓝 0] fun x ↦
      3 * Real.exp (3 * x) - 3 * Real.exp ((-1) * x) + 3 * Real.exp x -
        3 * Real.exp ((-3) * x) := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [hW_eq]
    have h1 := ((hasDerivAt_id' x).const_mul 3).exp
    have h2 := (((hasDerivAt_id' x).const_mul (-1)).exp).const_mul 3
    have h3 := ((hasDerivAt_id' x).exp).const_mul 3
    have h4 := ((hasDerivAt_id' x).const_mul (-3)).exp
    exact (((h1.fun_add h2).fun_add h3).fun_add h4).deriv.trans (by ring)
  have hW1_0 : deriv W 0 = 0 := by rw [hW1_ev.self_of_nhds]; norm_num
  have hW2_0 : deriv (deriv W) 0 = 24 := by
    rw [hW1_ev.deriv_eq]
    have h1 := ((((hasDerivAt_id' (0 : ℝ)).const_mul 3).exp).const_mul 3)
    have h2 := ((((hasDerivAt_id' (0 : ℝ)).const_mul (-1)).exp).const_mul 3)
    have h3 := (((hasDerivAt_id' (0 : ℝ)).exp).const_mul 3)
    have h4 := ((((hasDerivAt_id' (0 : ℝ)).const_mul (-3)).exp).const_mul 3)
    exact ((((h1.fun_sub h2).fun_add h3).fun_sub h4).deriv).trans (by norm_num)
  have hlog_ev : (fun x ↦ deriv (fun z ↦ Real.log (W z)) x) =ᶠ[𝓝 0]
      fun x ↦ deriv W x / W x := by
    filter_upwards [hW_cd.continuous.continuousAt.tendsto.eventually_ne hW_ne] with x hne
    exact deriv.log ((hW_cd.differentiable (by norm_num)).differentiableAt) hne
  have hlog2 : partialX (partialX (logField (spatialWronskian twoSolitonModes))) 0 0 0 = 3 := by
    change deriv (fun x ↦ deriv (fun z ↦ Real.log (W z)) x) 0 = 3
    rw [hlog_ev.deriv_eq, (((hW_cd.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt.fun_div
        ((hW_cd.differentiable (by norm_num)).differentiableAt).hasDerivAt hW_ne).deriv,
      hW0, hW1_0, hW2_0]
    norm_num
  rw [nFoldDarbouxU_apply, hlog2]; norm_num

end TwoSolitonWitness

end Papers.arxiv_2601_13634
