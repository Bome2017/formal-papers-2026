module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar A. Abuloha, Marwan Aloqeili, Ahmad Y.
   Al-Dweik, F. M. Mahomed, "Linearization Problem for Third-Order ODEs with Four- and
   Five-Dimensional Lie Symmetry Algebras under Contact Transformations", arXiv:2605.06704 (v1),
   https://arxiv.org/abs/2605.06704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06704.BianchiIntegrability

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pullback Invariance of Cartan Relative Invariants and Necessity of Theorems 3.1–3.2

This module establishes the local invariant evaluations on $L_{4;1}$, the unified coframe
pullback theorem under contact equivalence (`coframeEquiv_target_pullback`), and the necessity
directions of `Theorem 3.1` and `Theorem 3.2` of Abuloha, Aloqeili, Al-Dweik, and Mahomed
(`arXiv:2605.06704v1`):

1. **Local `L_{4;1}` invariants**: `contDiffAt_canonicalL41_of_contDiffAt`,
   `invK_canonicalL41_at`, `vanishing_invariants_canonicalL41_at`, and
   `totalDeriv_invK_canonicalL41_at`, assuming only `ContDiffAt ℝ ∞ a (xCoord z)` and
   `a (xCoord z) ≠ 0`.
2. **Unified pullback under contact equivalence (`coframeEquiv_target_pullback`)**: if
   $u''' = f$ is locally contact equivalent on an open set `U` to $\bar{u}''' = \bar{f}$ whose
   relative invariants satisfy $I_3 \neq 0$ and $I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$ near
   $\Phi(U)$, then `f` inherits $I_3 \neq 0$, $I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$,
   $K(f, z) = K(\bar{f}, \Phi(z))$, and $\Phi^* \bar{\theta}_0^4 = \theta_0^4$ on `U`.
3. **Necessity of Theorems 3.1 and 3.2**: `theorem_3_1_necessary` and `theorem_3_2_necessary`.

## Main declarations

- `Papers.arxiv_2605_06704.contDiffAt_canonicalL41_of_contDiffAt`
- `Papers.arxiv_2605_06704.invK_canonicalL41_at`
- `Papers.arxiv_2605_06704.vanishing_invariants_canonicalL41_at`
- `Papers.arxiv_2605_06704.totalDeriv_invK_canonicalL41_at`
- `Papers.arxiv_2605_06704.coframeEquiv_target_pullback`
- `Papers.arxiv_2605_06704.theorem_3_1_necessary`
- `Papers.arxiv_2605_06704.theorem_3_2_necessary`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Section 2.1, equations `(2.35)`–`(2.46)`, Section 3 (`Theorem 3.1`, `Theorem 3.2`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Topology

/-! ### 1. Local invariants on `canonicalL41` from `ContDiffAt` -/

/-- Local smoothness of `canonicalL41 a` at `z` whenever `a` is `C^∞` at `xCoord z`. -/
theorem contDiffAt_canonicalL41_of_contDiffAt {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ ∞ a (xCoord z)) :
    ContDiffAt ℝ ∞ (canonicalL41 a) z := by
  have heq : canonicalL41 a = fun y ↦ a (xCoord y) ^ 3 * uCoord y := by
    funext y; rw [canonicalL41_def]
  rw [heq]
  have hx : ContDiffAt ℝ ∞ (fun y ↦ a (xCoord y)) z :=
    ha.comp z (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).contDiffAt
  exact (hx.pow 3).mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).contDiffAt

private theorem canonicalL41_local_open {a : ℝ → ℝ} {x₀ : ℝ}
    (ha : ContDiffAt ℝ (3 : ℕ) a x₀) :
    ∃ V : Set ℝ, IsOpen V ∧ x₀ ∈ V ∧
      (∀ x ∈ V, DifferentiableAt ℝ a x) ∧
      (∀ x ∈ V, DifferentiableAt ℝ (deriv a) x) ∧
      (∀ x ∈ V, DifferentiableAt ℝ (deriv (deriv a)) x) := by
  obtain ⟨s, hs_nhds, hs_cd⟩ := ha.contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
  obtain ⟨V, hVs, hVopen, hxV⟩ := mem_nhds_iff.mp hs_nhds
  have hV3 : ContDiffOn ℝ (3 : ℕ) a V := hs_cd.mono hVs
  have hV2 : ContDiffOn ℝ (2 : ℕ) (deriv a) V := hV3.deriv_of_isOpen hVopen (by norm_num)
  have hV1 : ContDiffOn ℝ (1 : ℕ) (deriv (deriv a)) V :=
    hV2.deriv_of_isOpen hVopen (by norm_num)
  refine ⟨V, hVopen, hxV, ?_, ?_, ?_⟩
  · intro x hx
    exact ((hV3.differentiableOn (by decide)).differentiableAt (hVopen.mem_nhds hx))
  · intro x hx
    exact ((hV2.differentiableOn (by decide)).differentiableAt (hVopen.mem_nhds hx))
  · intro x hx
    exact ((hV1.differentiableOn (by decide)).differentiableAt (hVopen.mem_nhds hx))

private theorem canonicalL41_nhds_open {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ (3 : ℕ) a (xCoord z)) (hane : a (xCoord z) ≠ 0) :
    ∃ V : Set ℝ, IsOpen V ∧ ContDiffOn ℝ (3 : ℕ) a V ∧
      ∀ᶠ y in 𝓝 z, xCoord y ∈ V ∧ a (xCoord y) ≠ 0 := by
  obtain ⟨s, hs_nhds, hs_cd⟩ := ha.contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
  obtain ⟨V, hVs, hVopen, hxV⟩ := mem_nhds_iff.mp hs_nhds
  have hV3 : ContDiffOn ℝ (3 : ℕ) a V := hs_cd.mono hVs
  have hda : DifferentiableAt ℝ a (xCoord z) :=
    (hV3.differentiableOn (by decide)).differentiableAt (hVopen.mem_nhds hxV)
  have hx_cont : ContinuousAt xCoord z := (continuous_apply 0).continuousAt
  refine ⟨V, hVopen, hV3, Filter.inter_mem
    (hx_cont.preimage_mem_nhds (hVopen.mem_nhds hxV))
    (hx_cont.preimage_mem_nhds (hda.continuousAt.eventually_ne hane))⟩

private theorem invI5_canonicalL41_nhds {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ (3 : ℕ) a (xCoord z)) (hane : a (xCoord z) ≠ 0) :
    invI5 (canonicalL41 a) =ᶠ[𝓝 z] fun y ↦ -deriv a (xCoord y) / a (xCoord y) ^ 2 := by
  obtain ⟨V, hVopen, hxV, hda, _, _⟩ := canonicalL41_local_open ha
  have hx_cont : ContinuousAt xCoord z := (continuous_apply 0).continuousAt
  have hne_nhds : ∀ᶠ x in 𝓝 (xCoord z), a x ≠ 0 :=
    (hda (xCoord z) hxV).continuousAt.eventually_ne hane
  filter_upwards [hx_cont.preimage_mem_nhds (hVopen.mem_nhds hxV),
    hx_cont.preimage_mem_nhds hne_nhds] with y hyV hyne
  exact invI5_canonicalL41 (hda (xCoord y) hyV) hyne

private theorem invK_canonicalL41_of_three {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ (3 : ℕ) a (xCoord z)) (hane : a (xCoord z) ≠ 0) :
    invK (canonicalL41 a) z =
      (2 * a (xCoord z) * deriv (deriv a) (xCoord z) - 3 * deriv a (xCoord z) ^ 2) /
        a (xCoord z) ^ 4 := by
  obtain ⟨V, _, hxV, hda, hda', _⟩ := canonicalL41_local_open ha
  have ha1 := hda (xCoord z) hxV
  have ha2 := hda' (xCoord z) hxV
  have hi5_ev := invI5_canonicalL41_nhds ha hane
  have htd5 : totalDeriv (canonicalL41 a) (invI5 (canonicalL41 a)) z =
      deriv (fun x ↦ -deriv a x / a x ^ 2) (xCoord z) := by
    rw [totalDeriv_congr_nhds hi5_ev]
    exact totalDeriv_of_depends_x (canonicalL41 a)
      (ha2.neg.fun_div (ha1.fun_pow 2) (pow_ne_zero 2 hane))
  have hderiv_quot : deriv (fun x ↦ -deriv a x / a x ^ 2) (xCoord z) =
      (-deriv (deriv a) (xCoord z) * a (xCoord z) + 2 * deriv a (xCoord z) ^ 2) /
        a (xCoord z) ^ 3 := by
    have hd1 : HasDerivAt (fun x ↦ -deriv a x) (-deriv (deriv a) (xCoord z)) (xCoord z) :=
      ha2.hasDerivAt.neg
    have hd2 : HasDerivAt (fun x ↦ a x ^ 2) (2 * a (xCoord z) * deriv a (xCoord z)) (xCoord z) := by
      simpa [mul_comm] using ha1.hasDerivAt.fun_pow 2
    rw [(hd1.fun_div hd2 (pow_ne_zero 2 hane)).deriv]
    field_simp; ring
  rw [invK_def, invI9_def, htd5, hderiv_quot, invI2_canonicalL41, invJ3_canonicalL41,
    invI5_canonicalL41 ha1 hane]
  field_simp; ring

private theorem invK_canonicalL41_nhds {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ (3 : ℕ) a (xCoord z)) (hane : a (xCoord z) ≠ 0) :
    invK (canonicalL41 a) =ᶠ[𝓝 z]
      fun y ↦ (2 * a (xCoord y) * deriv (deriv a) (xCoord y) - 3 * deriv a (xCoord y) ^ 2) /
        a (xCoord y) ^ 4 := by
  obtain ⟨V, hVopen, hV3, hz_nhds⟩ := canonicalL41_nhds_open ha hane
  filter_upwards [hz_nhds] with y ⟨hyV, hyne⟩
  exact invK_canonicalL41_of_three
    ((hV3.contDiffWithinAt hyV).contDiffAt (hVopen.mem_nhds hyV)) hyne

private theorem vanishing_invariants_canonicalL41_of_three {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ (3 : ℕ) a (xCoord z)) (hane : a (xCoord z) ≠ 0) :
    invI3 (canonicalL41 a) z ≠ 0 ∧
    invI6 (canonicalL41 a) z = 0 ∧
    invI8 (canonicalL41 a) z = 0 ∧
    invI10 (canonicalL41 a) z = 0 ∧
    invI11 (canonicalL41 a) z = 0 ∧
    invI12 (canonicalL41 a) z = 0 ∧
    invI13 (canonicalL41 a) z = 0 ∧
    invI14 (canonicalL41 a) z = 0 ∧
    invI15 (canonicalL41 a) z = 0 := by
  obtain ⟨V, hVopen, hV3, hz_nhds⟩ := canonicalL41_nhds_open ha hane
  have hi5_ev := invI5_canonicalL41_nhds ha hane
  have hi7_ev : invI7 (canonicalL41 a) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hz_nhds] with y ⟨hyV, hyne⟩
    have hi5_y := invI5_canonicalL41_nhds
      ((hV3.contDiffWithinAt hyV).contDiffAt (hVopen.mem_nhds hyV)) hyne
    rw [invI7_def, partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hi5_y,
      jet2Partial_of_depends_x (by decide) (fun x ↦ -deriv a x / a x ^ 2) y]
    simp
  have hi7_z : invI7 (canonicalL41 a) z = 0 := hi7_ev.self_of_nhds
  have htd7 : totalDeriv (canonicalL41 a) (invI7 (canonicalL41 a)) z = 0 := by
    rw [totalDeriv_congr_nhds hi7_ev, totalDeriv_zero]
  have hpp7 : partialP (invI7 (canonicalL41 a)) z = 0 := by
    rw [partialP_def, jet2Partial_congr_nhds_jet (i := 2) hi7_ev, jet2Partial_zero]
  let κ : ℝ → ℝ := fun x ↦ (2 * a x * deriv (deriv a) x - 3 * deriv a x ^ 2) / a x ^ 4
  have hk_ev := invK_canonicalL41_nhds ha hane
  have hpk_u : partialU (invK (canonicalL41 a)) z = 0 := by
    rw [partialU_def, jet2Partial_congr_nhds_jet (i := 1) hk_ev]
    exact jet2Partial_of_depends_x (by decide) κ z
  have hpk_p : partialP (invK (canonicalL41 a)) z = 0 := by
    rw [partialP_def, jet2Partial_congr_nhds_jet (i := 2) hk_ev]
    exact jet2Partial_of_depends_x (by decide) κ z
  have hpk_q : partialQ (invK (canonicalL41 a)) z = 0 := by
    rw [partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hk_ev]
    exact jet2Partial_of_depends_x (by decide) κ z
  have h1 : invI1 (canonicalL41 a) = 0 := funext (invI1_canonicalL41 a)
  have h2 : invI2 (canonicalL41 a) = 0 := funext (invI2_canonicalL41 a)
  have h4 : invI4 (canonicalL41 a) = 0 := funext (invI4_canonicalL41 a)
  have hj : invJ3 (canonicalL41 a) = fun y ↦ -a (xCoord y) := funext (invJ3_canonicalL41 a)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [invI3_canonicalL41]; exact neg_ne_zero.mpr (pow_ne_zero 3 hane)
  · have hpj : partialP (invJ3 (canonicalL41 a)) z = 0 := by
      rw [partialP_def, hj]; exact jet2Partial_of_depends_x (by decide) (fun x ↦ -a x) z
    rw [invI6_def, invI4_canonicalL41, h1, partialQ_zero, hpj]; ring
  · simp [invI8_def, h4]
  · rw [invI10_def, h4, hpp7, htd7]; simp
  · have huj : partialU (invJ3 (canonicalL41 a)) z = 0 := by
      rw [partialU_def, hj]; exact jet2Partial_of_depends_x (by decide) (fun x ↦ -a x) z
    rw [invI11_def, huj, htd7]; ring
  · have hpu5 : partialU (invI5 (canonicalL41 a)) z = 0 := by
      rw [partialU_def, jet2Partial_congr_nhds_jet (i := 1) hi5_ev]
      exact jet2Partial_of_depends_x (by decide) (fun x ↦ -deriv a x / a x ^ 2) z
    rw [invI12_def, h1, h2, h4, hi7_z, hpu5]; simp
  · rw [invI13_def, invI4_canonicalL41, hi7_z, hpk_u, hpk_p]; ring
  · exact hpk_q
  · rw [invI15_def, invI4_canonicalL41, hpk_p]; ring

/-- Local evaluation of `invK (canonicalL41 a) z` when `a` is `C^∞` at `xCoord z` and nonzero. -/
theorem invK_canonicalL41_at {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ ∞ a (xCoord z)) (hane : a (xCoord z) ≠ 0) :
    invK (canonicalL41 a) z =
      (2 * a (xCoord z) * deriv (deriv a) (xCoord z) - 3 * deriv a (xCoord z) ^ 2) /
        a (xCoord z) ^ 4 :=
  invK_canonicalL41_of_three (contDiffAt_infty.mp ha 3) hane

/-- Local vanishing of Cartan invariants on `canonicalL41 a` when `a` is `C^∞` at `xCoord z`
and `a (xCoord z) ≠ 0`. -/
theorem vanishing_invariants_canonicalL41_at {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ ∞ a (xCoord z)) (hane : a (xCoord z) ≠ 0) :
    invI3 (canonicalL41 a) z ≠ 0 ∧
    invI6 (canonicalL41 a) z = 0 ∧
    invI8 (canonicalL41 a) z = 0 ∧
    invI10 (canonicalL41 a) z = 0 ∧
    invI11 (canonicalL41 a) z = 0 ∧
    invI12 (canonicalL41 a) z = 0 ∧
    invI13 (canonicalL41 a) z = 0 ∧
    invI14 (canonicalL41 a) z = 0 ∧
    invI15 (canonicalL41 a) z = 0 :=
  vanishing_invariants_canonicalL41_of_three (contDiffAt_infty.mp ha 3) hane

/-- Local total derivative of `invK` on `canonicalL41 a` when `a` is `C^∞` at `xCoord z` and
`a (xCoord z) ≠ 0`. -/
theorem totalDeriv_invK_canonicalL41_at {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ ∞ a (xCoord z)) (hane : a (xCoord z) ≠ 0) :
    totalDeriv (canonicalL41 a) (invK (canonicalL41 a)) z =
      deriv (fun t ↦ (2 * a t * deriv (deriv a) t - 3 * deriv a t ^ 2) / a t ^ 4) (xCoord z) := by
  have hk_ev := invK_canonicalL41_nhds (contDiffAt_infty.mp ha 3) hane
  rw [totalDeriv_congr_nhds hk_ev]
  obtain ⟨V, _, hxV, hda, hda', hda''⟩ := canonicalL41_local_open (contDiffAt_infty.mp ha 3)
  have hd_num : DifferentiableAt ℝ
      (fun t ↦ 2 * a t * deriv (deriv a) t - 3 * deriv a t ^ 2) (xCoord z) :=
    (((hda (xCoord z) hxV).const_mul 2).mul (hda'' (xCoord z) hxV)).sub
      (((hda' (xCoord z) hxV).fun_pow 2).const_mul 3)
  exact totalDeriv_of_depends_x (canonicalL41 a)
    (hd_num.fun_div ((hda (xCoord z) hxV).fun_pow 4) (pow_ne_zero 4 hane))

private theorem canonicalL41_nhds_vanishing {a : ℝ → ℝ} {z : Jet2}
    (ha : ContDiffAt ℝ ∞ a (xCoord z)) (hane : a (xCoord z) ≠ 0) :
    (invI6 (canonicalL41 a) =ᶠ[𝓝 z] 0) ∧ (invI8 (canonicalL41 a) =ᶠ[𝓝 z] 0) := by
  obtain ⟨V, hVopen, hV3, hz_nhds⟩ := canonicalL41_nhds_open (contDiffAt_infty.mp ha 3) hane
  refine ⟨?_, ?_⟩ <;> filter_upwards [hz_nhds] with y ⟨hyV, hyne⟩
  · exact (vanishing_invariants_canonicalL41_of_three
      ((hV3.contDiffWithinAt hyV).contDiffAt (hVopen.mem_nhds hyV)) hyne).2.1
  · exact (vanishing_invariants_canonicalL41_of_three
      ((hV3.contDiffWithinAt hyV).contDiffAt (hVopen.mem_nhds hyV)) hyne).2.2.1

/-! ### 2. Pullback coframe matrix, dual extraction, and `coframeEquiv_target_pullback` -/

private theorem fin1_const_vec (a : Jet2) : (fun _ : Fin 1 ↦ a) = ![a] := by
  ext i; fin_cases i; rfl

private theorem comp_vec2 (L : Jet2 →L[ℝ] Jet2) (v w : Jet2) :
    (L ∘ ![v, w]) = ![L v, L w] := by
  ext i; fin_cases i <;> rfl

private theorem ofSubsingleton_apply_eq (L : Jet2 →L[ℝ] ℝ) (v : Fin 1 → Jet2) :
    ContinuousAlternatingMap.ofSubsingleton ℝ Jet2 ℝ (0 : Fin 1) L v = L (v 0) := rfl

private def targetThetaMat (fbar : Jet2 → ℝ) (ybar : Jet2) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     invI5 fbar ybar, 1 / invJ3 fbar ybar, 0, 0;
     invI5 fbar ybar ^ 2 / 2 + invI2 fbar ybar / (2 * invJ3 fbar ybar ^ 2),
       invI5 fbar ybar / invJ3 fbar ybar + invI1 fbar ybar / (3 * invJ3 fbar ybar ^ 2),
       1 / invJ3 fbar ybar ^ 2, 0;
     invI7 fbar ybar, invI4 fbar ybar, 0, invJ3 fbar ybar]

private def baseThetaFin (f : Jet2 → ℝ) (k : Fin 4) : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
  match k with
  | 0 => baseTheta1 f
  | 1 => baseTheta2 f
  | 2 => baseTheta3 f
  | 3 => baseTheta4 f

private theorem baseThetaFin_0 (f : Jet2 → ℝ) : baseThetaFin f 0 = baseTheta1 f := rfl
private theorem baseThetaFin_1 (f : Jet2 → ℝ) : baseThetaFin f 1 = baseTheta2 f := rfl
private theorem baseThetaFin_2 (f : Jet2 → ℝ) : baseThetaFin f 2 = baseTheta3 f := rfl
private theorem baseThetaFin_3 (f : Jet2 → ℝ) : baseThetaFin f 3 = baseTheta4 f := rfl

private theorem baseThetaFin_eq_omegaForm (f : Jet2 → ℝ) (k : Fin 4) (y : Jet2) :
    baseThetaFin f k y = omegaForm f (fun j w ↦ targetThetaMat f w k j) y := by
  fin_cases k <;> dsimp
  · rw [baseThetaFin_0, baseTheta1_def]
    congr 1; funext j w; fin_cases j <;> simp [targetThetaMat]
  · rw [baseThetaFin_1, baseTheta2_def]
    congr 1; funext j w; fin_cases j <;> simp [targetThetaMat]
  · rw [baseThetaFin_2, baseTheta3_def]
    congr 1; funext j w; fin_cases j <;> simp [targetThetaMat]
  · rw [baseThetaFin_3, baseTheta4_def]
    congr 1; funext j w; fin_cases j <;> simp [targetThetaMat]

private theorem pullback_baseThetaFin_eq_omegaForm {f fbar : Jet2 → ℝ} {y ybar : Jet2}
    {L : Jet2 →L[ℝ] Jet2} {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hpull : ∀ l : Fin 4, ∀ v : Jet2,
      baseCoframe fbar l ybar (fun _ ↦ L v) = ∑ j : Fin 4, S l j * baseCoframe f j y (fun _ ↦ v))
    (k : Fin 4) :
    (baseThetaFin fbar k ybar).compContinuousLinearMap L =
      omegaForm f (fun j _ ↦ (targetThetaMat fbar ybar * S) k j) y := by
  ext v
  have hv : v = fun _ ↦ v 0 := by ext i; fin_cases i; rfl
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change baseThetaFin fbar k ybar (fun _ ↦ L (v 0)) =
    omegaForm f (fun j _ ↦ (targetThetaMat fbar ybar * S) k j) y (fun _ ↦ v 0)
  rw [baseThetaFin_eq_omegaForm, omegaForm_apply, omegaForm_apply]
  simp_rw [hpull, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private theorem targetThetaMat_mul_inG (fbar : Jet2 → ℝ) {ybar : Jet2}
    (hj3 : invJ3 fbar ybar ≠ 0) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : inStructureGroupG S) :
    let M := targetThetaMat fbar ybar * S
    M 0 0 = S 0 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧
    M 1 2 = 0 ∧ M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 2 = 0 ∧
    M 0 0 * M 1 1 * M 2 2 * M 3 3 ≠ 0 := by
  rcases hS with ⟨h01, h02, h03, h12, h13, h23, h32, hprod⟩
  have hmul : ∀ i j : Fin 4, (targetThetaMat fbar ybar * S) i j =
      targetThetaMat fbar ybar i 0 * S 0 j + targetThetaMat fbar ybar i 1 * S 1 j +
      targetThetaMat fbar ybar i 2 * S 2 j + targetThetaMat fbar ybar i 3 * S 3 j := by
    intro i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  have h00 : (targetThetaMat fbar ybar * S) 0 0 = S 0 0 := by
    rw [hmul]; simp [targetThetaMat]
  have h01' : (targetThetaMat fbar ybar * S) 0 1 = 0 := by
    rw [hmul]; simp [targetThetaMat, h01]
  have h02' : (targetThetaMat fbar ybar * S) 0 2 = 0 := by
    rw [hmul]; simp [targetThetaMat, h02]
  have h03' : (targetThetaMat fbar ybar * S) 0 3 = 0 := by
    rw [hmul]; simp [targetThetaMat, h03]
  have h12' : (targetThetaMat fbar ybar * S) 1 2 = 0 := by
    rw [hmul]; simp [targetThetaMat, h02, h12]
  have h13' : (targetThetaMat fbar ybar * S) 1 3 = 0 := by
    rw [hmul]; simp [targetThetaMat, h03, h13]
  have h23' : (targetThetaMat fbar ybar * S) 2 3 = 0 := by
    rw [hmul]; simp [targetThetaMat, h03, h13, h23]
  have h32' : (targetThetaMat fbar ybar * S) 3 2 = 0 := by
    rw [hmul]; simp [targetThetaMat, h02, h12, h32]
  have h11 : (targetThetaMat fbar ybar * S) 1 1 = S 1 1 / invJ3 fbar ybar := by
    rw [hmul]; simp [targetThetaMat, h01, div_eq_mul_inv, mul_comm]
  have h22 : (targetThetaMat fbar ybar * S) 2 2 = S 2 2 / invJ3 fbar ybar ^ 2 := by
    rw [hmul]; simp [targetThetaMat, h02, h12, div_eq_mul_inv, mul_comm]
  have h33 : (targetThetaMat fbar ybar * S) 3 3 = invJ3 fbar ybar * S 3 3 := by
    rw [hmul]; simp [targetThetaMat, h03, h13]
  refine ⟨h00, h01', h02', h03', h12', h13', h23', h32', ?_⟩
  rw [h00, h11, h22, h33]
  have h_eq : S 0 0 * (S 1 1 / invJ3 fbar ybar) * (S 2 2 / invJ3 fbar ybar ^ 2) *
      (invJ3 fbar ybar * S 3 3) =
      (S 0 0 * S 1 1 * S 2 2 * S 3 3) / invJ3 fbar ybar ^ 2 := by
    field_simp
  rw [h_eq]
  exact div_ne_zero hprod (pow_ne_zero 2 hj3)

private theorem contDiffAt_targetThetaMat {fbar : Jet2 → ℝ} {ybar : Jet2}
    (hfbar : ContDiffAt ℝ ∞ fbar ybar) (hi3 : invI3 fbar ybar ≠ 0) (k l : Fin 4) :
    ContDiffAt ℝ ∞ (fun w ↦ targetThetaMat fbar w k l) ybar := by
  obtain ⟨h1, h2, _, hj3, h4, h5, _, h7, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne hfbar hi3
  have hj3ne : invJ3 fbar ybar ≠ 0 := (invJ3_ne_zero_iff fbar ybar).mpr hi3
  fin_cases k <;> fin_cases l <;> dsimp only [targetThetaMat] <;> try exact contDiffAt_const
  · exact h5
  · exact contDiffAt_const.div hj3 hj3ne
  · exact ((h5.pow 2).div contDiffAt_const (by norm_num)).add
      (h2.div (contDiffAt_const.mul (hj3.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)))
  · exact (h5.div hj3 hj3ne).add
      (h1.div (contDiffAt_const.mul (hj3.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)))
  · exact contDiffAt_const.div (hj3.pow 2) (pow_ne_zero 2 hj3ne)
  · exact h7
  · exact h4
  · exact hj3

private theorem contDiffAt_invI12_of_f {f : Jet2 → ℝ} {z : Jet2} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (invI1 f) z ∧ ContDiffAt ℝ ∞ (invI2 f) z := by
  have h1 : ContDiffAt ℝ ∞ (invI1 f) z := by
    have heq : invI1 f = fun y ↦ -jet2Partial 3 f y := by
      funext y; rw [invI1_def, partialQ_def]
    rw [heq]; exact (contDiffAt_jet2Partial_of_contDiffAt hf 3).neg
  have h2 : ContDiffAt ℝ ∞ (invI2 f) z := by
    have heq : invI2 f = fun y ↦ -(2 / 9) * invI1 f y ^ 2 - jet2Partial 2 f y -
        (1 / 3) * totalDeriv f (invI1 f) y := by
      funext y; rw [invI2_def, partialP_def]
    rw [heq]
    exact ((contDiffAt_const.mul (h1.pow 2)).sub
      (contDiffAt_jet2Partial_of_contDiffAt hf 2)).sub
      (contDiffAt_const.mul (contDiffAt_totalDeriv_of_contDiffAt hf h1))
  exact ⟨h1, h2⟩

private theorem partialQ_comp_projJet1 (h : Jet1 → ℝ) (z : Jet2) :
    partialQ (fun y ↦ h (projJet1 y)) z = 0 := by
  rw [partialQ_def, jet2Partial_def]
  have hf : (fun t : ℝ ↦ h (projJet1 (Function.update z 3 (z 3 + t)))) =
      fun _ ↦ h (projJet1 z) := by
    funext t
    have hp : projJet1 (Function.update z 3 (z 3 + t)) = projJet1 z := by
      funext k; fin_cases k <;> rfl
    rw [hp]
  rw [hf]; simp

private theorem diag_ne_zero_of_M {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hprod : M 0 0 * M 1 1 * M 2 2 * M 3 3 ≠ 0) :
    M 0 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧ M 2 2 ≠ 0 ∧ M 3 3 ≠ 0 :=
  ⟨fun h ↦ hprod (by simp [h]), fun h ↦ hprod (by simp [h]),
   fun h ↦ hprod (by simp [h]), fun h ↦ hprod (by simp [h])⟩

private theorem extDeriv_omegaForm_dual {f : Jet2 → ℝ} {A : Fin 4 → Jet2 → ℝ} {z : Jet2}
    (hf : DifferentiableAt ℝ f z) (hA : ∀ m : Fin 4, DifferentiableAt ℝ (A m) z) :
    let E := baseDualVec f z
    extDeriv (omegaForm f A) z ![E 0, E 1] = partialU (A 1) z - partialP (A 0) z ∧
    extDeriv (omegaForm f A) z ![E 0, E 2] = partialU (A 2) z - partialQ (A 0) z ∧
    extDeriv (omegaForm f A) z ![E 1, E 2] = partialP (A 2) z - partialQ (A 1) z ∧
    extDeriv (omegaForm f A) z ![E 0, E 3] =
      partialU (A 3) z - totalDeriv f (A 0) z - A 2 z * partialU f z ∧
    extDeriv (omegaForm f A) z ![E 1, E 3] =
      partialP (A 3) z - totalDeriv f (A 1) z - A 0 z - A 2 z * partialP f z ∧
    extDeriv (omegaForm f A) z ![E 2, E 3] =
      partialQ (A 3) z - totalDeriv f (A 2) z - A 1 z - A 2 z * partialQ f z := by
  have hb (i j : Fin 4) :
      baseCoframe f i z (fun _ ↦ baseDualVec f z j) = if i = j then 1 else 0 :=
    baseCoframe_baseDualVec f i j z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [extDeriv_omegaForm_apply hf hA] <;>
    simp only [wedge11_def, hb, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    ring

private theorem wedge11_compCLM {α β : Jet2 [⋀^Fin 1]→L[ℝ] ℝ} (L : Jet2 →L[ℝ] Jet2) (v w : Jet2) :
    wedge11 α β (L v) (L w) =
      wedge11 (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) v w := by
  simp only [wedge11_def, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

private theorem pullbackTheta_extDeriv_eq {U : Set Jet2} {f fbar : Jet2 → ℝ}
    {Φ : Jet2 → Jet2} {M : Jet2 → Matrix (Fin 4) (Fin 4) ℝ} {z : Jet2}
    (hU : IsOpen U) (hz : z ∈ U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hfbar : ContDiffAt ℝ ∞ fbar (Φ z)) (hi3bar : invI3 fbar (Φ z) ≠ 0)
    (hpull : ∀ y ∈ U, ∀ k : Fin 4,
      (baseThetaFin fbar k (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) =
        omegaForm f (fun j _ ↦ M y k j) y) (k : Fin 4) (v w : Jet2) :
    extDeriv (omegaForm f (fun j w ↦ M w k j)) z ![v, w] =
      extDeriv (baseThetaFin fbar k) (Φ z) ![fderiv ℝ Φ z v, fderiv ℝ Φ z w] := by
  have hev : (fun y ↦ (baseThetaFin fbar k (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      omegaForm f (fun j w ↦ M w k j) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [hpull y hy k]
    ext u
    have hu : u = fun _ ↦ u 0 := by ext i; fin_cases i; rfl
    rw [hu, omegaForm_apply, omegaForm_apply]
  have ⟨ht1, ht2, ht3, ht4, _⟩ := contDiffAt_baseTheta_and_pi0 hfbar hi3bar
  have hθd : DifferentiableAt ℝ (baseThetaFin fbar k) (Φ z) := by
    fin_cases k
    · exact ht1.differentiableAt (by decide)
    · exact ht2.differentiableAt (by decide)
    · exact ht3.differentiableAt (by decide)
    · exact ht4.differentiableAt (by decide)
  have hΦ2 : ContDiffAt ℝ (2 : ℕ) Φ z :=
    contDiffAt_infty.mp (hΦ.contDiffAt (hU.mem_nhds hz)) 2
  have hr2 : minSmoothness ℝ 2 ≤ ((2 : ℕ) : ℕ∞ω) := by norm_num
  rw [← hev.extDeriv_eq, extDeriv_pullback hθd hΦ2 hr2,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_vec2]

private theorem extDeriv_pullback_M_rel {U : Set Jet2} {f fbar : Jet2 → ℝ}
    {Φ : Jet2 → Jet2} {M : Jet2 → Matrix (Fin 4) (Fin 4) ℝ} {z : Jet2}
    (hU : IsOpen U) (hz : z ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hM_diff : ∀ k j : Fin 4, DifferentiableAt ℝ (fun w ↦ M w k j) z)
    (hM_G : ∀ y ∈ U, M y 0 1 = 0 ∧ M y 0 2 = 0 ∧ M y 0 3 = 0 ∧ M y 1 2 = 0 ∧
      M y 1 3 = 0 ∧ M y 2 3 = 0 ∧ M y 3 2 = 0)
    (hfbar : ContDiffAt ℝ ∞ fbar (Φ z) ∧ invI3 fbar (Φ z) ≠ 0 ∧
      (invI6 fbar =ᶠ[𝓝 (Φ z)] 0) ∧ (invI8 fbar =ᶠ[𝓝 (Φ z)] 0) ∧
      invI10 fbar (Φ z) = 0 ∧ invI11 fbar (Φ z) = 0 ∧ invI12 fbar (Φ z) = 0)
    (hpull : ∀ y ∈ U, ∀ k : Fin 4,
      (baseThetaFin fbar k (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) =
        omegaForm f (fun j _ ↦ M y k j) y) :
    let E := baseDualVec f z
    let p := fun j ↦ (basePi0 fbar (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z) ![E j]
    let m := M z
    (partialQ (fun w ↦ M w 3 3) z - m 3 1 = 0) ∧
    (0 = -p 2 * m 0 0 + partialQ (fun w ↦ M w 0 0) z) ∧
    (-m 0 0 = -m 1 1 * m 3 3) ∧
    (-totalDeriv f (fun w ↦ M w 0 0) z = -p 3 * m 0 0 - m 1 0 * m 3 3) ∧
    (-m 1 1 = -m 2 2 * m 3 3) ∧
    (-totalDeriv f (fun w ↦ M w 1 1) z - m 1 0 = -p 3 * m 1 1 - m 2 1 * m 3 3) ∧
    (-totalDeriv f (fun w ↦ M w 1 0) z =
      -p 3 * m 1 0 - (invK fbar (Φ z) / 2) * (m 0 0 * m 3 3) - m 2 0 * m 3 3) ∧
    (-partialQ (fun w ↦ M w 1 0) z = -p 2 * m 1 0 + m 2 2 * m 3 0) ∧
    (-totalDeriv f (fun w ↦ M w 2 2) z - m 2 1 - m 2 2 * partialQ f z = -p 3 * m 2 2) ∧
    (-totalDeriv f (fun w ↦ M w 2 1) z - m 2 0 - m 2 2 * partialP f z =
      -p 3 * m 2 1 - (invK fbar (Φ z) / 2) * (m 1 1 * m 3 3)) ∧
    (-totalDeriv f (fun w ↦ M w 2 0) z - m 2 2 * partialU f z =
      -p 3 * m 2 0 + m 0 0 * m 3 3 - (invK fbar (Φ z) / 2) * (m 1 0 * m 3 3)) := by
  rcases hfbar with ⟨hfbar_cd, hi3_bar, hi6_bar, hi8_bar, hi10_bar, hi11_bar, hi12_bar⟩
  have hfz_d : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
  have hM0_nhds {k j : Fin 4} (h : ∀ y ∈ U, M y k j = 0) :
      (fun w ↦ M w k j) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hU.mem_nhds hz] with y hy; exact h y hy
  have hM0_v {k j : Fin 4} (h : ∀ y ∈ U, M y k j = 0) : M z k j = 0 := h z hz
  have hM0_u {k j : Fin 4} (h : ∀ y ∈ U, M y k j = 0) :
      partialU (fun w ↦ M w k j) z = 0 := by
    rw [partialU_def, jet2Partial_congr_nhds_jet (i := 1) (hM0_nhds h), jet2Partial_zero]
  have hM0_p {k j : Fin 4} (h : ∀ y ∈ U, M y k j = 0) :
      partialP (fun w ↦ M w k j) z = 0 := by
    rw [partialP_def, jet2Partial_congr_nhds_jet (i := 2) (hM0_nhds h), jet2Partial_zero]
  have hM0_q {k j : Fin 4} (h : ∀ y ∈ U, M y k j = 0) :
      partialQ (fun w ↦ M w k j) z = 0 := by
    rw [partialQ_def, jet2Partial_congr_nhds_jet (i := 3) (hM0_nhds h), jet2Partial_zero]
  have hM0_td {k j : Fin 4} (h : ∀ y ∈ U, M y k j = 0) :
      totalDeriv f (fun w ↦ M w k j) z = 0 := by
    rw [totalDeriv_congr_nhds (hM0_nhds h), totalDeriv_zero]
  have hz01 : ∀ y ∈ U, M y 0 1 = 0 := fun y hy ↦ (hM_G y hy).1
  have hz02 : ∀ y ∈ U, M y 0 2 = 0 := fun y hy ↦ (hM_G y hy).2.1
  have hz03 : ∀ y ∈ U, M y 0 3 = 0 := fun y hy ↦ (hM_G y hy).2.2.1
  have hz12 : ∀ y ∈ U, M y 1 2 = 0 := fun y hy ↦ (hM_G y hy).2.2.2.1
  have hz13 : ∀ y ∈ U, M y 1 3 = 0 := fun y hy ↦ (hM_G y hy).2.2.2.2.1
  have hz23 : ∀ y ∈ U, M y 2 3 = 0 := fun y hy ↦ (hM_G y hy).2.2.2.2.2.1
  have hz32 : ∀ y ∈ U, M y 3 2 = 0 := fun y hy ↦ (hM_G y hy).2.2.2.2.2.2
  have hM_ev (k j : Fin 4) :
      (omegaForm f (fun j' _ ↦ M z k j') z) ![baseDualVec f z j] = M z k j := by
    rw [← fin1_const_vec, omegaForm_apply]
    simp only [baseCoframe_baseDualVec, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hθ_ev (k j : Fin 4) :
      (baseThetaFin fbar k (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z j] =
        M z k j := by
    rw [hpull z hz k]; exact hM_ev k j
  have hed (k a b : Fin 4) :
      extDeriv (omegaForm f (fun j w ↦ M w k j)) z ![baseDualVec f z a, baseDualVec f z b] =
        extDeriv (baseThetaFin fbar k) (Φ z)
          ![fderiv ℝ Φ z (baseDualVec f z a), fderiv ℝ Φ z (baseDualVec f z b)] :=
    pullbackTheta_extDeriv_eq hU hz hΦ hfbar_cd hi3_bar hpull k _ _
  have hd0 := extDeriv_omegaForm_dual hfz_d (hM_diff 0)
  have hd1 := extDeriv_omegaForm_dual hfz_d (hM_diff 1)
  have hd2 := extDeriv_omegaForm_dual hfz_d (hM_diff 2)
  have hd3 := extDeriv_omegaForm_dual hfz_d (hM_diff 3)
  have hw_comp (α β : Jet2 [⋀^Fin 1]→L[ℝ] ℝ) (a b : Fin 4) :
      wedge11 α β (fderiv ℝ Φ z (baseDualVec f z a)) (fderiv ℝ Φ z (baseDualVec f z b)) =
        α.compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z a] *
          β.compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z b] -
        α.compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z b] *
          β.compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z a] := by
    rw [wedge11_compCLM, wedge11_def, fin1_const_vec, fin1_const_vec]
  have hmc0 (a b : Fin 4) :
      extDeriv (omegaForm f (fun j w ↦ M w 0 j)) z ![baseDualVec f z a, baseDualVec f z b] =
        ((basePi0 fbar (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z a] *
          M z 0 b -
        (basePi0 fbar (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z b] *
          M z 0 a) - (M z 1 a * M z 3 b - M z 1 b * M z 3 a) := by
    rw [hed 0 a b, baseThetaFin_0, extDeriv_baseTheta1 hfbar_cd hi3_bar, hw_comp, hw_comp,
      ← baseThetaFin_0, ← baseThetaFin_1, ← baseThetaFin_3,
      hθ_ev 0 a, hθ_ev 0 b, hθ_ev 1 a, hθ_ev 1 b, hθ_ev 3 a, hθ_ev 3 b]
  have hmc1 (a b : Fin 4) :
      extDeriv (omegaForm f (fun j w ↦ M w 1 j)) z ![baseDualVec f z a, baseDualVec f z b] =
        ((basePi0 fbar (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z a] *
          M z 1 b -
        (basePi0 fbar (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z b] *
          M z 1 a) -
        (invK fbar (Φ z) / 2) * (M z 0 a * M z 3 b - M z 0 b * M z 3 a) -
        (M z 2 a * M z 3 b - M z 2 b * M z 3 a) := by
    rw [hed 1 a b, baseThetaFin_1, extDeriv_baseTheta2 hfbar_cd hi3_bar, hw_comp, hw_comp, hw_comp,
      ← baseThetaFin_1, ← baseThetaFin_0, ← baseThetaFin_2, ← baseThetaFin_3,
      hθ_ev 1 a, hθ_ev 1 b, hθ_ev 0 a, hθ_ev 0 b, hθ_ev 2 a, hθ_ev 2 b, hθ_ev 3 a, hθ_ev 3 b]
  have hmc2 (a b : Fin 4) :
      extDeriv (omegaForm f (fun j w ↦ M w 2 j)) z ![baseDualVec f z a, baseDualVec f z b] =
        ((basePi0 fbar (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z a] *
          M z 2 b -
        (basePi0 fbar (Φ z)).compContinuousLinearMap (fderiv ℝ Φ z) ![baseDualVec f z b] *
          M z 2 a) +
        (M z 0 a * M z 3 b - M z 0 b * M z 3 a) -
        (invK fbar (Φ z) / 2) * (M z 1 a * M z 3 b - M z 1 b * M z 3 a) := by
    rw [hed 2 a b, baseThetaFin_2, extDeriv_baseTheta3 hfbar_cd hi3_bar hi6_bar hi12_bar,
      hw_comp, hw_comp, hw_comp,
      ← baseThetaFin_2, ← baseThetaFin_0, ← baseThetaFin_1, ← baseThetaFin_3,
      hθ_ev 2 a, hθ_ev 2 b, hθ_ev 0 a, hθ_ev 0 b, hθ_ev 1 a, hθ_ev 1 b, hθ_ev 3 a, hθ_ev 3 b]
  have hmc3 (a b : Fin 4) :
      extDeriv (omegaForm f (fun j w ↦ M w 3 j)) z ![baseDualVec f z a, baseDualVec f z b] = 0 := by
    rw [hed 3 a b, baseThetaFin_3,
      extDeriv_baseTheta4 hfbar_cd hi3_bar hi6_bar hi8_bar hi10_bar hi11_bar]
    rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hmc3 2 3; rw [hd3.2.2.2.2.2, hM0_td hz32, hM0_v hz32] at h; linarith
  · have h := hmc0 0 2
    rw [hd0.2.1, hM0_u hz02, hM0_v hz02, hM0_v hz12, hM0_v hz32] at h; linarith
  · have h := hmc0 1 3
    rw [hd0.2.2.2.2.1, hM0_p hz03, hM0_td hz01, hM0_v hz01, hM0_v hz02, hM0_v hz03, hM0_v hz13]
      at h
    linarith
  · have h := hmc0 0 3
    rw [hd0.2.2.2.1, hM0_u hz03, hM0_v hz03, hM0_v hz02, hM0_v hz13] at h; linarith
  · have h := hmc1 2 3
    rw [hd1.2.2.2.2.2, hM0_q hz13, hM0_td hz12, hM0_v hz12, hM0_v hz13, hM0_v hz02, hM0_v hz03,
      hM0_v hz23, hM0_v hz32] at h
    linarith
  · have h := hmc1 1 3
    rw [hd1.2.2.2.2.1, hM0_p hz13, hM0_v hz13, hM0_v hz12, hM0_v hz01, hM0_v hz03, hM0_v hz23]
      at h
    linarith
  · have h := hmc1 0 3
    rw [hd1.2.2.2.1, hM0_u hz13, hM0_v hz13, hM0_v hz12, hM0_v hz03, hM0_v hz23] at h; linarith
  · have h := hmc1 0 2
    rw [hd1.2.1, hM0_u hz12, hM0_v hz12, hM0_v hz02, hM0_v hz32] at h; linarith
  · have h := hmc2 2 3
    rw [hd2.2.2.2.2.2, hM0_q hz23, hM0_v hz23, hM0_v hz02, hM0_v hz03, hM0_v hz12, hM0_v hz13]
      at h
    linarith
  · have h := hmc2 1 3
    rw [hd2.2.2.2.2.1, hM0_p hz23, hM0_v hz23, hM0_v hz01, hM0_v hz03, hM0_v hz13] at h; linarith
  · have h := hmc2 0 3
    rw [hd2.2.2.2.1, hM0_u hz23, hM0_v hz23, hM0_v hz03, hM0_v hz13] at h; linarith

private theorem coframeEquiv_stage1 {U : Set Jet2} {f fbar : Jet2 → ℝ}
    {Φ : Jet2 → Jet2} {M : Jet2 → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hM_cd : ∀ y ∈ U, ∀ k j : Fin 4, ContDiffAt ℝ ∞ (fun w ↦ M w k j) y)
    (hM_G : ∀ y ∈ U, M y 0 1 = 0 ∧ M y 0 2 = 0 ∧ M y 0 3 = 0 ∧ M y 1 2 = 0 ∧
      M y 1 3 = 0 ∧ M y 2 3 = 0 ∧ M y 3 2 = 0 ∧ M y 0 0 * M y 1 1 * M y 2 2 * M y 3 3 ≠ 0)
    (hfbar : ∀ y ∈ U, ContDiffAt ℝ ∞ fbar (Φ y) ∧ invI3 fbar (Φ y) ≠ 0 ∧
      (invI6 fbar =ᶠ[𝓝 (Φ y)] 0) ∧ (invI8 fbar =ᶠ[𝓝 (Φ y)] 0) ∧
      invI10 fbar (Φ y) = 0 ∧ invI11 fbar (Φ y) = 0 ∧ invI12 fbar (Φ y) = 0)
    (hpull : ∀ y ∈ U, ∀ k : Fin 4,
      (baseThetaFin fbar k (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) =
        omegaForm f (fun j _ ↦ M y k j) y) :
    ∀ y ∈ U,
      invI3 f y ≠ 0 ∧
      M y 1 1 = M y 0 0 / invJ3 f y ∧
      M y 2 2 = M y 0 0 / invJ3 f y ^ 2 ∧
      M y 3 3 = invJ3 f y ∧
      M y 1 0 = M y 0 0 * invI5 f y ∧
      M y 2 1 = M y 0 0 * (invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2)) ∧
      M y 2 0 = M y 0 0 * (invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) ∧
      M y 3 1 = invI4 f y ∧
      invK f y = invK fbar (Φ y) := by
  have hrel (y : Jet2) (hy : y ∈ U) :=
    extDeriv_pullback_M_rel hU hy hf hΦ
      (fun k j ↦ (hM_cd y hy k j).differentiableAt (by decide))
      (fun w hw ↦ ⟨(hM_G w hw).1, (hM_G w hw).2.1, (hM_G w hw).2.2.1, (hM_G w hw).2.2.2.1,
        (hM_G w hw).2.2.2.2.1, (hM_G w hw).2.2.2.2.2.1, (hM_G w hw).2.2.2.2.2.2.1⟩)
      (hfbar y hy) hpull
  have hdiag : ∀ y ∈ U, M y 0 0 = M y 1 1 * M y 3 3 ∧ M y 1 1 = M y 2 2 * M y 3 3 ∧
      M y 2 2 = M y 1 1 ^ 2 / M y 0 0 ∧ M y 3 3 = M y 0 0 / M y 1 1 := by
    intro y hy
    obtain ⟨hm00, hm11, _, _⟩ := diag_ne_zero_of_M (hM_G y hy).2.2.2.2.2.2.2
    obtain ⟨_, _, h0_13, _, h1_23, _⟩ := hrel y hy
    have he1 : M y 0 0 = M y 1 1 * M y 3 3 := by linarith
    have he2 : M y 1 1 = M y 2 2 * M y 3 3 := by linarith
    have hm22_mul : M y 2 2 * M y 0 0 = M y 1 1 ^ 2 := by
      calc M y 2 2 * M y 0 0 = M y 2 2 * (M y 1 1 * M y 3 3) := by rw [he1]
        _ = (M y 2 2 * M y 3 3) * M y 1 1 := by ring
        _ = M y 1 1 ^ 2 := by rw [← he2]; ring
    refine ⟨he1, he2, ?_, ?_⟩
    · rw [← hm22_mul]; field_simp
    · rw [he1]; field_simp
  have hp3_all : ∀ y ∈ U,
      (basePi0 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) ![baseDualVec f y 3] =
        (totalDeriv f (fun w ↦ M w 0 0) y * M y 1 1 - M y 1 0 * M y 0 0) /
          (M y 0 0 * M y 1 1) := by
    intro y hy
    obtain ⟨hm00, hm11, _, _⟩ := diag_ne_zero_of_M (hM_G y hy).2.2.2.2.2.2.2
    obtain ⟨_, _, _, h0_03, _⟩ := hrel y hy
    have he33 := (hdiag y hy).2.2.2
    dsimp only at h0_03
    rw [he33, ← sub_eq_zero] at h0_03
    have hdiv : ((basePi0 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)
        ![baseDualVec f y 3] * (M y 0 0 * M y 1 1) -
        (totalDeriv f (fun w ↦ M w 0 0) y * M y 1 1 - M y 1 0 * M y 0 0)) / M y 1 1 = 0 := by
      calc _ = (-totalDeriv f (fun w ↦ M w 0 0) y -
            (-((basePi0 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)
              ![baseDualVec f y 3]) * M y 0 0 - M y 1 0 * (M y 0 0 / M y 1 1))) := by
            field_simp; ring
        _ = 0 := h0_03
    have hmul := (div_eq_zero_iff.mp hdiv).resolve_right hm11
    field_simp; linarith
  have hm21_all : ∀ y ∈ U,
      M y 2 1 = M y 1 0 * M y 1 1 / M y 0 0 + M y 1 1 ^ 2 * invI1 f y / (3 * M y 0 0) ∧
      totalDeriv f (fun w ↦ M w 1 1) y =
        (M y 1 1 / M y 0 0) * totalDeriv f (fun w ↦ M w 0 0) y - M y 1 0 +
          (M y 1 1 / 3) * invI1 f y := by
    intro y hy
    obtain ⟨hm00, hm11, _, _⟩ := diag_ne_zero_of_M (hM_G y hy).2.2.2.2.2.2.2
    obtain ⟨_, _, _, _, _, h1_13, _, _, h2_23, _⟩ := hrel y hy
    have ⟨_, _, hm22, he33⟩ := hdiag y hy
    have hp3 := hp3_all y hy
    have hm22_ev : (fun w ↦ M w 2 2) =ᶠ[𝓝 y] fun w ↦ M w 1 1 ^ 2 / M w 0 0 := by
      filter_upwards [hU.mem_nhds hy] with w hw; exact (hdiag w hw).2.2.1
    have hd00 := (hM_cd y hy 0 0).differentiableAt (by decide)
    have hd11 := (hM_cd y hy 1 1).differentiableAt (by decide)
    have htd22 : totalDeriv f (fun w ↦ M w 2 2) y =
        (2 * M y 1 1 * totalDeriv f (fun w ↦ M w 1 1) y * M y 0 0 -
          M y 1 1 ^ 2 * totalDeriv f (fun w ↦ M w 0 0) y) / M y 0 0 ^ 2 := by
      rw [totalDeriv_congr_nhds hm22_ev, totalDeriv_div_at (hd11.fun_pow 2) hd00 hm00,
        totalDeriv_pow_at hd11 2]
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    dsimp only at h1_13 h2_23
    rw [he33, hp3] at h1_13
    rw [htd22, partialQ_invI1_fderiv, hm22, hp3] at h2_23
    have h1 : M y 0 0 * M y 1 1 * totalDeriv f (fun w ↦ M w 1 1) y -
        M y 1 1 ^ 2 * totalDeriv f (fun w ↦ M w 0 0) y + 2 * M y 0 0 * M y 1 0 * M y 1 1 -
        M y 0 0 ^ 2 * M y 2 1 = 0 := by
      suffices h' : _ = -(M y 0 0 * M y 1 1) * 0 by simpa using h'
      rw [← sub_eq_zero.mpr h1_13]; field_simp; ring
    have h2 : 2 * M y 0 0 * M y 1 1 * totalDeriv f (fun w ↦ M w 1 1) y -
        2 * M y 1 1 ^ 2 * totalDeriv f (fun w ↦ M w 0 0) y + M y 0 0 * M y 1 0 * M y 1 1 +
        M y 0 0 ^ 2 * M y 2 1 - M y 0 0 * M y 1 1 ^ 2 * invI1 f y = 0 := by
      suffices h' : _ = -(M y 0 0 ^ 2) * 0 by simpa using h'
      rw [← sub_eq_zero.mpr h2_23]; field_simp; ring
    have hm21_p : 3 * M y 0 0 * M y 2 1 - 3 * M y 1 0 * M y 1 1 -
        M y 1 1 ^ 2 * invI1 f y = 0 :=
      (mul_eq_zero.mp (by linear_combination h2 - 2 * h1 :
        M y 0 0 * (3 * M y 0 0 * M y 2 1 - 3 * M y 1 0 * M y 1 1 -
          M y 1 1 ^ 2 * invI1 f y) = 0)).resolve_left hm00
    have htd11_p : 3 * M y 0 0 * totalDeriv f (fun w ↦ M w 1 1) y -
        3 * M y 1 1 * totalDeriv f (fun w ↦ M w 0 0) y + 3 * M y 0 0 * M y 1 0 -
        M y 0 0 * M y 1 1 * invI1 f y = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 + h2 :
        M y 1 1 * (3 * M y 0 0 * totalDeriv f (fun w ↦ M w 1 1) y -
          3 * M y 1 1 * totalDeriv f (fun w ↦ M w 0 0) y + 3 * M y 0 0 * M y 1 0 -
          M y 0 0 * M y 1 1 * invI1 f y) = 0)).resolve_left hm11
    refine ⟨?_, ?_⟩
    · field_simp; linear_combination hm21_p
    · field_simp; linear_combination htd11_p
  have hm20_all : ∀ y ∈ U,
      M y 2 0 = M y 1 0 ^ 2 / (2 * M y 0 0) + M y 1 1 ^ 2 * invI2 f y / (2 * M y 0 0) ∧
      invK fbar (Φ y) * M y 0 0 ^ 2 =
        2 * M y 1 1 * totalDeriv f (fun w ↦ M w 1 0) y -
        2 * M y 1 1 * (M y 1 0 / M y 0 0) * totalDeriv f (fun w ↦ M w 0 0) y +
        M y 1 0 ^ 2 - M y 1 1 ^ 2 * invI2 f y := by
    intro y hy
    obtain ⟨hm00, hm11, _, _⟩ := diag_ne_zero_of_M (hM_G y hy).2.2.2.2.2.2.2
    obtain ⟨_, _, _, _, _, _, h1_03, _, _, h2_13, _⟩ := hrel y hy
    have ⟨he1, _, he22, he33⟩ := hdiag y hy
    have hp3 := hp3_all y hy
    have ⟨hm21, htd11⟩ := hm21_all y hy
    have hm21_ev : (fun w ↦ M w 2 1) =ᶠ[𝓝 y]
        fun w ↦ M w 1 0 * M w 1 1 / M w 0 0 + M w 1 1 ^ 2 * invI1 f w / (3 * M w 0 0) := by
      filter_upwards [hU.mem_nhds hy] with w hw; exact (hm21_all w hw).1
    have hd00 := (hM_cd y hy 0 0).differentiableAt (by decide)
    have hd10 := (hM_cd y hy 1 0).differentiableAt (by decide)
    have hd11 := (hM_cd y hy 1 1).differentiableAt (by decide)
    have hi1_d : DifferentiableAt ℝ (invI1 f) y :=
      (contDiffAt_invI12_of_f (hf.contDiffAt (hU.mem_nhds hy))).1.differentiableAt (by decide)
    have htd21 : totalDeriv f (fun w ↦ M w 2 1) y =
        ((totalDeriv f (fun w ↦ M w 1 0) y * M y 1 1 +
          M y 1 0 * totalDeriv f (fun w ↦ M w 1 1) y) * M y 0 0 -
          M y 1 0 * M y 1 1 * totalDeriv f (fun w ↦ M w 0 0) y) / M y 0 0 ^ 2 +
        ((2 * M y 1 1 * totalDeriv f (fun w ↦ M w 1 1) y * invI1 f y +
          M y 1 1 ^ 2 * totalDeriv f (invI1 f) y) * (3 * M y 0 0) -
          M y 1 1 ^ 2 * invI1 f y * (3 * totalDeriv f (fun w ↦ M w 0 0) y)) /
          (3 * M y 0 0) ^ 2 := by
      have h3m0 : 3 * M y 0 0 ≠ 0 := mul_ne_zero (by norm_num) hm00
      rw [totalDeriv_congr_nhds hm21_ev,
        totalDeriv_add_at (diffAt_div (hd10.fun_mul hd11) hd00 hm00)
          (diffAt_div ((hd11.fun_pow 2).fun_mul hi1_d) (hd00.const_mul 3) h3m0),
        totalDeriv_div_at (hd10.fun_mul hd11) hd00 hm00, totalDeriv_mul_at hd10 hd11,
        totalDeriv_div_at ((hd11.fun_pow 2).fun_mul hi1_d) (hd00.const_mul 3) h3m0,
        totalDeriv_mul_at (hd11.fun_pow 2) hi1_d, totalDeriv_pow_at hd11 2,
        totalDeriv_const_mul_at]
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    dsimp only at h1_03 h2_13
    rw [he33, hp3] at h1_03
    rw [he33, htd21, htd11, partialP_f_eq, he22, hm21, hp3] at h2_13
    have hA : M y 0 0 * M y 1 1 * totalDeriv f (fun w ↦ M w 1 0) y -
        M y 1 0 * M y 1 1 * totalDeriv f (fun w ↦ M w 0 0) y + M y 0 0 * M y 1 0 ^ 2 -
        invK fbar (Φ y) / 2 * M y 0 0 ^ 3 - M y 0 0 ^ 2 * M y 2 0 = 0 := by
      suffices h' : _ = -(M y 0 0 * M y 1 1) * 0 by simpa using h'
      rw [← sub_eq_zero.mpr h1_03]; field_simp; ring
    have hB : M y 0 0 * M y 1 1 * totalDeriv f (fun w ↦ M w 1 0) y -
        M y 1 0 * M y 1 1 * totalDeriv f (fun w ↦ M w 0 0) y -
        invK fbar (Φ y) / 2 * M y 0 0 ^ 3 + M y 0 0 ^ 2 * M y 2 0 -
        M y 0 0 * M y 1 1 ^ 2 * invI2 f y = 0 := by
      suffices h' : _ = -(M y 0 0 ^ 2) * 0 by simpa using h'
      rw [← sub_eq_zero.mpr h2_13]; field_simp; ring
    have hm20_p : 2 * M y 0 0 * M y 2 0 - M y 1 0 ^ 2 - M y 1 1 ^ 2 * invI2 f y = 0 :=
      (mul_eq_zero.mp (by linear_combination hB - hA :
        M y 0 0 * (2 * M y 0 0 * M y 2 0 - M y 1 0 ^ 2 -
          M y 1 1 ^ 2 * invI2 f y) = 0)).resolve_left hm00
    refine ⟨?_, ?_⟩
    · field_simp; linear_combination hm20_p
    · field_simp; linear_combination -(hA + hB)
  have hi3_all : ∀ y ∈ U,
      invI3 f y = (M y 0 0 / M y 1 1) ^ 3 ∧ invI3 f y ≠ 0 ∧ invJ3 f y = M y 0 0 / M y 1 1 ∧
      M y 3 3 = invJ3 f y ∧ M y 1 1 = M y 0 0 / invJ3 f y ∧ M y 2 2 = M y 0 0 / invJ3 f y ^ 2 := by
    intro y hy
    obtain ⟨hm00, hm11, _, _⟩ := diag_ne_zero_of_M (hM_G y hy).2.2.2.2.2.2.2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h2_03⟩ := hrel y hy
    have ⟨_, _, he22, he33⟩ := hdiag y hy
    have hp3 := hp3_all y hy
    have ⟨_, htd11⟩ := hm21_all y hy
    have ⟨hm20, hKbar⟩ := hm20_all y hy
    have hm20_ev : (fun w ↦ M w 2 0) =ᶠ[𝓝 y]
        fun w ↦ M w 1 0 ^ 2 / (2 * M w 0 0) + M w 1 1 ^ 2 * invI2 f w / (2 * M w 0 0) := by
      filter_upwards [hU.mem_nhds hy] with w hw; exact (hm20_all w hw).1
    have hd00 := (hM_cd y hy 0 0).differentiableAt (by decide)
    have hd10 := (hM_cd y hy 1 0).differentiableAt (by decide)
    have hd11 := (hM_cd y hy 1 1).differentiableAt (by decide)
    have hi2_d : DifferentiableAt ℝ (invI2 f) y :=
      (contDiffAt_invI12_of_f (hf.contDiffAt (hU.mem_nhds hy))).2.differentiableAt (by decide)
    have htd20 : totalDeriv f (fun w ↦ M w 2 0) y =
        (2 * M y 1 0 * totalDeriv f (fun w ↦ M w 1 0) y * (2 * M y 0 0) -
          M y 1 0 ^ 2 * (2 * totalDeriv f (fun w ↦ M w 0 0) y)) / (2 * M y 0 0) ^ 2 +
        ((2 * M y 1 1 * totalDeriv f (fun w ↦ M w 1 1) y * invI2 f y +
          M y 1 1 ^ 2 * totalDeriv f (invI2 f) y) * (2 * M y 0 0) -
          M y 1 1 ^ 2 * invI2 f y * (2 * totalDeriv f (fun w ↦ M w 0 0) y)) /
          (2 * M y 0 0) ^ 2 := by
      have h2m0 : 2 * M y 0 0 ≠ 0 := mul_ne_zero (by norm_num) hm00
      rw [totalDeriv_congr_nhds hm20_ev,
        totalDeriv_add_at (diffAt_div (hd10.fun_pow 2) (hd00.const_mul 2) h2m0)
          (diffAt_div ((hd11.fun_pow 2).fun_mul hi2_d) (hd00.const_mul 2) h2m0),
        totalDeriv_div_at (hd10.fun_pow 2) (hd00.const_mul 2) h2m0,
        totalDeriv_pow_at hd10 2, totalDeriv_const_mul_at,
        totalDeriv_div_at ((hd11.fun_pow 2).fun_mul hi2_d) (hd00.const_mul 2) h2m0,
        totalDeriv_mul_at (hd11.fun_pow 2) hi2_d, totalDeriv_pow_at hd11 2,
        totalDeriv_const_mul_at]
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    have hKbar_eq : invK fbar (Φ y) =
        (2 * M y 1 1 * totalDeriv f (fun w ↦ M w 1 0) y -
          2 * M y 1 1 * (M y 1 0 / M y 0 0) * totalDeriv f (fun w ↦ M w 0 0) y +
          M y 1 0 ^ 2 - M y 1 1 ^ 2 * invI2 f y) / M y 0 0 ^ 2 := by
      rw [← hKbar]; field_simp
    dsimp only at h2_03
    rw [htd20, htd11, partialU_f_eq, invJ3_pow_three, he22, hm20, he33, hp3, hKbar_eq] at h2_03
    have hi3_mul : (invI3 f y - (M y 0 0 / M y 1 1) ^ 3) * (M y 1 1 ^ 2 / M y 0 0) = 0 := by
      rw [← sub_eq_zero.mpr h2_03]; field_simp; ring
    have hi3_eq : invI3 f y = (M y 0 0 / M y 1 1) ^ 3 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hi3_mul).resolve_right
        (div_ne_zero (pow_ne_zero 2 hm11) hm00))
    have hi3_ne : invI3 f y ≠ 0 := by rw [hi3_eq]; exact pow_ne_zero 3 (div_ne_zero hm00 hm11)
    have hj3_eq : invJ3 f y = M y 0 0 / M y 1 1 := by
      rw [invJ3_def, hi3_eq, realCbrt_pow_three_left]
    refine ⟨hi3_eq, hi3_ne, hj3_eq, by rw [he33, hj3_eq], ?_, ?_⟩
    · rw [hj3_eq]; field_simp
    · rw [he22, hj3_eq]; field_simp
  intro y hy
  obtain ⟨hm00, _, _, _⟩ := diag_ne_zero_of_M (hM_G y hy).2.2.2.2.2.2.2
  obtain ⟨_, hi3_ne, _, hm33, hm11_eq, hm22_eq⟩ := hi3_all y hy
  have hj3ne : invJ3 f y ≠ 0 := (invJ3_ne_zero_iff f y).mpr hi3_ne
  have hfz : ContDiffAt ℝ ∞ f y := hf.contDiffAt (hU.mem_nhds hy)
  obtain ⟨_, _, _, _, _, h5_cd, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne hfz hi3_ne
  have hd00 := (hM_cd y hy 0 0).differentiableAt (by decide)
  have hd5 := h5_cd.differentiableAt (by decide)
  have hm10_all : ∀ w ∈ U, M w 1 0 = M w 0 0 * invI5 f w := by
    intro w hw
    obtain ⟨hm00w, _, _, _⟩ := diag_ne_zero_of_M (hM_G w hw).2.2.2.2.2.2.2
    obtain ⟨_, hi3w, _, _, hm11w, _⟩ := hi3_all w hw
    have hj3wne : invJ3 f w ≠ 0 := (invJ3_ne_zero_iff f w).mpr hi3w
    obtain ⟨_, _, _, hj3_cdw, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      contDiffAt_invariants_of_ne (hf.contDiffAt (hU.mem_nhds hw)) hi3w
    have hm11_evw : (fun t ↦ M t 1 1) =ᶠ[𝓝 w] fun t ↦ M t 0 0 / invJ3 f t := by
      filter_upwards [hU.mem_nhds hw] with t ht; exact (hi3_all t ht).2.2.2.2.1
    have htd_w := (hm21_all w hw).2
    rw [totalDeriv_congr_nhds hm11_evw,
      totalDeriv_div_at ((hM_cd w hw 0 0).differentiableAt (by decide))
        (hj3_cdw.differentiableAt (by decide)) hj3wne,
      totalDeriv_invJ3_eq hj3wne, hm11w] at htd_w
    have htd_lhs :
        (totalDeriv f (fun w ↦ M w 0 0) w * invJ3 f w -
          M w 0 0 * (invJ3 f w ^ 2 * invI5 f w - 1 / 3 * invI1 f w * invJ3 f w)) /
          invJ3 f w ^ 2 =
        totalDeriv f (fun w ↦ M w 0 0) w / invJ3 f w - M w 0 0 * invI5 f w +
          M w 0 0 / invJ3 f w / 3 * invI1 f w := by
      field_simp; ring
    have htd_rhs :
        M w 0 0 / invJ3 f w / M w 0 0 * totalDeriv f (fun w ↦ M w 0 0) w - M w 1 0 +
          M w 0 0 / invJ3 f w / 3 * invI1 f w =
        totalDeriv f (fun w ↦ M w 0 0) w / invJ3 f w - M w 1 0 +
          M w 0 0 / invJ3 f w / 3 * invI1 f w := by
      field_simp
    rw [htd_lhs, htd_rhs] at htd_w
    linarith
  have hm10_y := hm10_all y hy
  have hm10_ev : (fun w ↦ M w 1 0) =ᶠ[𝓝 y] fun w ↦ M w 0 0 * invI5 f w := by
    filter_upwards [hU.mem_nhds hy] with w hw; exact hm10_all w hw
  have htd10 : totalDeriv f (fun w ↦ M w 1 0) y =
      totalDeriv f (fun w ↦ M w 0 0) y * invI5 f y + M y 0 0 * totalDeriv f (invI5 f) y := by
    rw [totalDeriv_congr_nhds hm10_ev, totalDeriv_mul_at hd00 hd5]
  have ⟨hm21_y, _⟩ := hm21_all y hy
  have ⟨hm20_y, hKbar⟩ := hm20_all y hy
  have hK_eq : invK f y = invK fbar (Φ y) := by
    have hK_rhs :
        2 * (M y 0 0 / invJ3 f y) *
            (totalDeriv f (fun w ↦ M w 0 0) y * invI5 f y + M y 0 0 * totalDeriv f (invI5 f) y) -
          2 * (M y 0 0 / invJ3 f y) * (M y 0 0 * invI5 f y / M y 0 0) *
            totalDeriv f (fun w ↦ M w 0 0) y +
          (M y 0 0 * invI5 f y) ^ 2 - (M y 0 0 / invJ3 f y) ^ 2 * invI2 f y =
        invK f y * M y 0 0 ^ 2 := by
      rw [invK_def, invI9_def]; field_simp; ring
    rw [htd10, hm10_y, hm11_eq, hK_rhs] at hKbar
    exact (mul_right_cancel₀ (pow_ne_zero 2 hm00) hKbar).symm
  have hm33_ev : (fun w ↦ M w 3 3) =ᶠ[𝓝 y] invJ3 f := by
    filter_upwards [hU.mem_nhds hy] with w hw; exact (hi3_all w hw).2.2.2.1
  have hm31_y : M y 3 1 = invI4 f y := by
    obtain ⟨h3_23, _⟩ := hrel y hy
    rw [partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hm33_ev, ← partialQ_def, ← invI4_def]
      at h3_23
    linarith
  refine ⟨hi3_ne, hm11_eq, hm22_eq, hm33, hm10_y, ?_, ?_, hm31_y, hK_eq⟩
  · rw [hm21_y, hm10_y, hm11_eq]; field_simp
  · rw [hm20_y, hm10_y, hm11_eq]; field_simp

private theorem coframeEquiv_pi_and_i12 {U : Set Jet2} {f fbar : Jet2 → ℝ}
    {Φ : Jet2 → Jet2} {z : Jet2} {a₁ : Jet2 → ℝ}
    (hU : IsOpen U) (hz : z ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (ha₁ : ContDiffAt ℝ ∞ a₁ z) (ha₁_ne : a₁ z ≠ 0) (hi3 : invI3 f z ≠ 0)
    (hK : invK f z = invK fbar (Φ z))
    (hfbar : ContDiffAt ℝ ∞ fbar (Φ z) ∧ invI3 fbar (Φ z) ≠ 0 ∧
      (invI6 fbar =ᶠ[𝓝 (Φ z)] 0) ∧ invI12 fbar (Φ z) = 0)
    (hpb0 : (fun y ↦ (baseTheta1 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      fun y ↦ a₁ y • baseTheta1 f y)
    (hpb1 : (fun y ↦ (baseTheta2 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      fun y ↦ a₁ y • baseTheta2 f y)
    (hpb2 : (fun y ↦ (baseTheta3 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      fun y ↦ a₁ y • baseTheta3 f y)
    (hpb3 : (fun y ↦ (baseTheta4 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      baseTheta4 f)
    (hi6 : invI6 f z = 0) :
    invI12 f z = 0 := by
  rcases hfbar with ⟨hfbar_cd, hi3_bar, hi6_bar, hi12_bar⟩
  have hfz : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hU.mem_nhds hz)
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  obtain ⟨ht1_f, ht2_f, ht3_f, _, _⟩ := contDiffAt_baseTheta_and_pi0 hfz hi3
  obtain ⟨ht1_b, ht2_b, ht3_b, _, _⟩ := contDiffAt_baseTheta_and_pi0 hfbar_cd hi3_bar
  have hΦ2 : ContDiffAt ℝ (2 : ℕ) Φ z :=
    contDiffAt_infty.mp (hΦ.contDiffAt (hU.mem_nhds hz)) 2
  have hr2 : minSmoothness ℝ 2 ≤ ((2 : ℕ) : ℕ∞ω) := by norm_num
  have ha₁_d : DifferentiableAt ℝ a₁ z := ha₁.differentiableAt (by decide)
  let L := fderiv ℝ Φ z
  let π_bar := (basePi0 fbar (Φ z)).compContinuousLinearMap L
  let da₁ : Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ Jet2 ℝ (0 : Fin 1) (fderiv ℝ a₁ z)
  let γ : Jet2 [⋀^Fin 1]→L[ℝ] ℝ := (1 / a₁ z) • da₁ + basePi0 f z - π_bar
  have hp0_z : (baseTheta1 fbar (Φ z)).compContinuousLinearMap L = a₁ z • baseTheta1 f z :=
    hpb0.self_of_nhds
  have hp1_z : (baseTheta2 fbar (Φ z)).compContinuousLinearMap L = a₁ z • baseTheta2 f z :=
    hpb1.self_of_nhds
  have hp2_z : (baseTheta3 fbar (Φ z)).compContinuousLinearMap L = a₁ z • baseTheta3 f z :=
    hpb2.self_of_nhds
  have hp3_z : (baseTheta4 fbar (Φ z)).compContinuousLinearMap L = baseTheta4 f z :=
    hpb3.self_of_nhds
  have h0_eq : ∀ v w : Jet2, wedge11 γ (baseTheta1 f z) v w = 0 := by
    intro v w
    have hlhs : extDeriv (fun y ↦ (baseTheta1 fbar (Φ y)).compContinuousLinearMap
        (fderiv ℝ Φ y)) z ![v, w] =
        a₁ z * (wedge11 π_bar (baseTheta1 f z) v w -
          wedge11 (baseTheta2 f z) (baseTheta4 f z) v w) := by
      rw [extDeriv_pullback (ht1_b.differentiableAt (by decide)) hΦ2 hr2,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_vec2]
      change extDeriv (baseTheta1 fbar) (Φ z) ![L v, L w] = _
      rw [extDeriv_baseTheta1 hfbar_cd hi3_bar, wedge11_compCLM, wedge11_compCLM,
        hp0_z, hp1_z, hp3_z]
      simp only [wedge11_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring
    have hrhs : extDeriv (fun y ↦ a₁ y • baseTheta1 f y) z ![v, w] =
        a₁ z * (wedge11 ((1 / a₁ z) • da₁ + basePi0 f z) (baseTheta1 f z) v w -
          wedge11 (baseTheta2 f z) (baseTheta4 f z) v w) := by
      rw [extDeriv_smul_oneForm_apply ha₁_d (ht1_f.differentiableAt (by decide)),
        extDeriv_baseTheta1 hfz hi3]
      simp only [wedge11_def, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, da₁, ofSubsingleton_apply_eq]
      simp only [fin1_const_vec]
      field_simp; ring
    have hdiff : a₁ z * wedge11 γ (baseTheta1 f z) v w = 0 := by
      have h' : extDeriv (fun y ↦ (baseTheta1 fbar (Φ y)).compContinuousLinearMap
          (fderiv ℝ Φ y)) z ![v, w] = extDeriv (fun y ↦ a₁ y • baseTheta1 f y) z ![v, w] := by
        rw [hpb0.extDeriv_eq]
      rw [hlhs, hrhs] at h'
      simp only [γ, wedge11_def, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        at h' ⊢
      linear_combination -h'
    exact (mul_eq_zero.mp hdiff).resolve_left ha₁_ne
  have h1_eq : ∀ v w : Jet2, wedge11 γ (baseTheta2 f z) v w = 0 := by
    intro v w
    have hlhs : extDeriv (fun y ↦ (baseTheta2 fbar (Φ y)).compContinuousLinearMap
        (fderiv ℝ Φ y)) z ![v, w] =
        a₁ z * (wedge11 π_bar (baseTheta2 f z) v w -
          (invK f z / 2) * wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
          wedge11 (baseTheta3 f z) (baseTheta4 f z) v w) := by
      rw [extDeriv_pullback (ht2_b.differentiableAt (by decide)) hΦ2 hr2,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_vec2]
      change extDeriv (baseTheta2 fbar) (Φ z) ![L v, L w] = _
      rw [extDeriv_baseTheta2 hfbar_cd hi3_bar, ← hK, wedge11_compCLM, wedge11_compCLM,
        wedge11_compCLM, hp0_z, hp1_z, hp2_z, hp3_z]
      simp only [wedge11_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring
    have hrhs : extDeriv (fun y ↦ a₁ y • baseTheta2 f y) z ![v, w] =
        a₁ z * (wedge11 ((1 / a₁ z) • da₁ + basePi0 f z) (baseTheta2 f z) v w -
          (invK f z / 2) * wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
          wedge11 (baseTheta3 f z) (baseTheta4 f z) v w) := by
      rw [extDeriv_smul_oneForm_apply ha₁_d (ht2_f.differentiableAt (by decide)),
        extDeriv_baseTheta2 hfz hi3]
      simp only [wedge11_def, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, da₁, ofSubsingleton_apply_eq]
      simp only [fin1_const_vec]
      field_simp; ring
    have hdiff : a₁ z * wedge11 γ (baseTheta2 f z) v w = 0 := by
      have h' : extDeriv (fun y ↦ (baseTheta2 fbar (Φ y)).compContinuousLinearMap
          (fderiv ℝ Φ y)) z ![v, w] = extDeriv (fun y ↦ a₁ y • baseTheta2 f y) z ![v, w] := by
        rw [hpb1.extDeriv_eq]
      rw [hlhs, hrhs] at h'
      simp only [γ, wedge11_def, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        at h' ⊢
      linear_combination -h'
    exact (mul_eq_zero.mp hdiff).resolve_left ha₁_ne
  let td0 := thetaDualVec f z 0
  let td1 := thetaDualVec f z 1
  let td2 := thetaDualVec f z 2
  let td3 := thetaDualVec f z 3
  have hd0 := baseTheta_thetaDualVec hj3ne 0
  have hd1 := baseTheta_thetaDualVec hj3ne 1
  have hd2 := baseTheta_thetaDualVec hj3ne 2
  have hd3 := baseTheta_thetaDualVec hj3ne 3
  have hg1 : γ (fun _ ↦ td1) = 0 := by
    have h := h0_eq td1 td0; dsimp only [td0, td1] at h ⊢
    simp only [wedge11_def, fin1_const_vec, hd0, hd1, ↓reduceIte, Fin.reduceEq] at h
    rw [fin1_const_vec]; linarith
  have hg2 : γ (fun _ ↦ td2) = 0 := by
    have h := h0_eq td2 td0; dsimp only [td0, td2] at h ⊢
    simp only [wedge11_def, fin1_const_vec, hd0, hd2, ↓reduceIte, Fin.reduceEq] at h
    rw [fin1_const_vec]; linarith
  have hg3 : γ (fun _ ↦ td3) = 0 := by
    have h := h0_eq td3 td0; dsimp only [td0, td3] at h ⊢
    simp only [wedge11_def, fin1_const_vec, hd0, hd3, ↓reduceIte, Fin.reduceEq] at h
    rw [fin1_const_vec]; linarith
  have hg0 : γ (fun _ ↦ td0) = 0 := by
    have h := h1_eq td0 td1; dsimp only [td0, td1] at h ⊢
    simp only [wedge11_def, fin1_const_vec, hd0, hd1, ↓reduceIte, Fin.reduceEq] at h
    rw [fin1_const_vec]; linarith
  have hpi_eq : ∀ v : Jet2, π_bar (fun _ ↦ v) =
      ((1 / a₁ z) • da₁ + basePi0 f z) (fun _ ↦ v) := by
    intro v
    have hv : v = baseTheta1 f z ![v] • td0 + baseTheta2 f z ![v] • td1 +
        baseTheta3 f z ![v] • td2 + baseTheta4 f z ![v] • td3 :=
      jet2_eq_sum_thetaDualVec hj3ne v
    let γL := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Jet2) (F := ℝ)
      (0 : Fin 1)).symm γ
    have hγ0 : γ (fun _ ↦ v) = 0 := by
      change γL v = 0
      rw [hv]
      simp only [map_add, map_smul, smul_eq_mul]
      change baseTheta1 f z ![v] * γ (fun _ ↦ td0) + baseTheta2 f z ![v] * γ (fun _ ↦ td1) +
        baseTheta3 f z ![v] * γ (fun _ ↦ td2) + baseTheta4 f z ![v] * γ (fun _ ↦ td3) = 0
      rw [hg0, hg1, hg2, hg3]; ring
    simp only [γ, ContinuousAlternatingMap.sub_apply] at hγ0
    linarith
  let E0 := baseDualVec f z 0
  let E1 := baseDualVec f z 1
  have hlhs3 : extDeriv (fun y ↦ (baseTheta3 fbar (Φ y)).compContinuousLinearMap
      (fderiv ℝ Φ y)) z ![E0, E1] =
      (fderiv ℝ a₁ z E0 * baseTheta3 f z ![E1] - fderiv ℝ a₁ z E1 * baseTheta3 f z ![E0]) +
      a₁ z * (wedge11 (basePi0 f z) (baseTheta3 f z) E0 E1 +
        wedge11 (baseTheta1 f z) (baseTheta4 f z) E0 E1 -
        (invK f z / 2) * wedge11 (baseTheta2 f z) (baseTheta4 f z) E0 E1) := by
    rw [extDeriv_pullback (ht3_b.differentiableAt (by decide)) hΦ2 hr2,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_vec2]
    change extDeriv (baseTheta3 fbar) (Φ z) ![L E0, L E1] = _
    rw [extDeriv_baseTheta3 hfbar_cd hi3_bar hi6_bar hi12_bar, ← hK,
      wedge11_compCLM, wedge11_compCLM, wedge11_compCLM, hp0_z, hp1_z, hp2_z, hp3_z]
    simp only [wedge11_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [hpi_eq E0, hpi_eq E1]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, da₁, ofSubsingleton_apply_eq]
    simp only [fin1_const_vec]
    field_simp; ring
  have hrhs3 : extDeriv (fun y ↦ a₁ y • baseTheta3 f y) z ![E0, E1] =
      (fderiv ℝ a₁ z E0 * baseTheta3 f z ![E1] - fderiv ℝ a₁ z E1 * baseTheta3 f z ![E0]) +
      a₁ z * extDeriv (baseTheta3 f) z ![E0, E1] :=
    extDeriv_smul_oneForm_apply ha₁_d (ht3_f.differentiableAt (by decide)) E0 E1
  have hmc3_diff : extDeriv (baseTheta3 f) z ![E0, E1] -
      (wedge11 (basePi0 f z) (baseTheta3 f z) E0 E1 +
        wedge11 (baseTheta1 f z) (baseTheta4 f z) E0 E1 -
        (invK f z / 2) * wedge11 (baseTheta2 f z) (baseTheta4 f z) E0 E1) = 0 := by
    have h' : extDeriv (fun y ↦ (baseTheta3 fbar (Φ y)).compContinuousLinearMap
        (fderiv ℝ Φ y)) z ![E0, E1] = extDeriv (fun y ↦ a₁ y • baseTheta3 f y) z ![E0, E1] := by
      rw [hpb2.extDeriv_eq]
    rw [hlhs3, hrhs3] at h'
    exact (mul_eq_zero.mp (by linear_combination -h')).resolve_left ha₁_ne
  rw [extDeriv_baseTheta3_dual01_of_hi6 (contDiffAt_infty.mp hfz 7) hi3 hi6] at hmc3_diff
  exact (div_eq_zero_iff.mp hmc3_diff).resolve_right
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hj3ne))

/-- **Unified pullback theorem under contact equivalence**: if $u''' = f$ is locally contact
equivalent on `U` to $\bar{u}''' = \bar{f}$ whose invariants satisfy $I_3 \neq 0$ and
$I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$ near $\Phi(U)$, then on `U`, $f$ satisfies
$I_3 \neq 0$, $I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$, $K(f, z) = K(\bar{f}, \Phi(z))$,
and $\Phi^* \bar{\theta}_0^4 = \theta_0^4$. -/
theorem coframeEquiv_target_pullback {U : Set Jet2} {f fbar : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {φ ψ χ : Jet1 → ℝ}
    (heq : IsContactEquivOn U f fbar φ ψ χ)
    (hfbar :
      let Φ := prolongContact f (fun w ↦ φ (projJet1 w)) (fun w ↦ ψ (projJet1 w))
        (fun w ↦ χ (projJet1 w))
      ∀ y ∈ U, ContDiffAt ℝ ∞ fbar (Φ y) ∧ invI3 fbar (Φ y) ≠ 0 ∧
        (invI6 fbar =ᶠ[𝓝 (Φ y)] 0) ∧ (invI8 fbar =ᶠ[𝓝 (Φ y)] 0) ∧
        invI10 fbar (Φ y) = 0 ∧ invI11 fbar (Φ y) = 0 ∧ invI12 fbar (Φ y) = 0) :
    let Φ := prolongContact f (fun w ↦ φ (projJet1 w)) (fun w ↦ ψ (projJet1 w))
      (fun w ↦ χ (projJet1 w))
    ∀ z ∈ U,
      invI3 f z ≠ 0 ∧ invI6 f z = 0 ∧ invI8 f z = 0 ∧ invI10 f z = 0 ∧
      invI11 f z = 0 ∧ invI12 f z = 0 ∧ invK f z = invK fbar (Φ z) ∧
      ∀ v : Jet2, baseTheta4 fbar (Φ z) ![fderiv ℝ Φ z v] = baseTheta4 f z ![v] := by
  obtain ⟨U₁, lam, S, hct, hproj, _, hU, hΦ_on, hS_cd, hS_G, _, hpull⟩ := heq
  let φt : Jet2 → ℝ := fun w ↦ φ (projJet1 w)
  let ψt : Jet2 → ℝ := fun w ↦ ψ (projJet1 w)
  let χt : Jet2 → ℝ := fun w ↦ χ (projJet1 w)
  let Φ : Jet2 → Jet2 := prolongContact f φt ψt χt
  let M : Jet2 → Matrix (Fin 4) (Fin 4) ℝ := fun y ↦ targetThetaMat fbar (Φ y) * S y
  have hM_cd : ∀ y ∈ U, ∀ k j : Fin 4, ContDiffAt ℝ ∞ (fun w ↦ M w k j) y := by
    intro y hy k j
    have heqM : (fun w ↦ M w k j) =
        fun w ↦ ∑ l : Fin 4, targetThetaMat fbar (Φ w) k l * S w l j := by
      funext w; dsimp only [M]; rw [Matrix.mul_apply]
    rw [heqM]
    refine ContDiffAt.sum fun l _ ↦ ?_
    have hΦy : ContDiffAt ℝ ∞ Φ y := hΦ_on.contDiffAt (hU.mem_nhds hy)
    exact ((contDiffAt_targetThetaMat (hfbar y hy).1 (hfbar y hy).2.1 k l).comp y hΦy).mul
      (hS_cd y hy l j)
  have hM_G : ∀ y ∈ U, M y 0 1 = 0 ∧ M y 0 2 = 0 ∧ M y 0 3 = 0 ∧ M y 1 2 = 0 ∧
      M y 1 3 = 0 ∧ M y 2 3 = 0 ∧ M y 3 2 = 0 ∧ M y 0 0 * M y 1 1 * M y 2 2 * M y 3 3 ≠ 0 := by
    intro y hy
    have hj3bar : invJ3 fbar (Φ y) ≠ 0 := (invJ3_ne_zero_iff fbar (Φ y)).mpr (hfbar y hy).2.1
    exact (targetThetaMat_mul_inG fbar hj3bar (hS_G y hy)).2
  have hM00_lam : ∀ y ∈ U, M y 0 0 = lam (projJet1 y) := by
    intro y hy
    have hj3bar : invJ3 fbar (Φ y) ≠ 0 := (invJ3_ne_zero_iff fbar (Φ y)).mpr (hfbar y hy).2.1
    have h00 := (targetThetaMat_mul_inG fbar hj3bar (hS_G y hy)).1
    have hΦd : DifferentiableAt ℝ Φ y :=
      (hΦ_on.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide)
    have h0d : DifferentiableAt ℝ φt y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt.comp y
        hΦd
    have h1d : DifferentiableAt ℝ ψt y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt.comp y
        hΦd
    have hcomp (k : Fin 4) (v : Jet2) : fderiv ℝ Φ y v k = fderiv ℝ (fun w ↦ Φ w k) y v := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.comp
        y hΦd.hasFDerivAt
      change _ = fderiv ℝ
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k) ∘ Φ) y v
      rw [hp.fderiv]; rfl
    have hp0 := hpull y hy 0 (Pi.single 1 1)
    have hbc (j : Fin 4) :
        baseCoframe f j y (fun _ ↦ Pi.single 1 1) = if j = 0 then 1 else 0 := by
      fin_cases j <;> simp [baseCoframe_apply_vec]
    simp only [hbc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      at hp0
    rw [baseCoframe_apply_vec, hcomp 1, hcomp 0] at hp0
    have hφ0 : (fun w ↦ Φ w 0) = φt := rfl
    have hψ1 : (fun w ↦ Φ w 1) = ψt := rfl
    have hχp : pCoord (Φ y) = χ (projJet1 y) := rfl
    rw [hφ0, hψ1, hχp, ← jet2Partial_eq_fderiv_pt h0d 1, ← jet2Partial_eq_fderiv_pt h1d 1]
      at hp0
    have hj1 (h : Jet1 → ℝ) :
        jet1Partial 1 h (projJet1 y) =
          deriv (fun t : ℝ ↦ h (Function.update (projJet1 y) 1 (projJet1 y 1 + t))) 0 := rfl
    have hu_comp (h : Jet1 → ℝ) : jet2Partial 1 (fun w ↦ h (projJet1 w)) y =
        jet1Partial 1 h (projJet1 y) := by
      rw [jet2Partial_def, hj1]
      congr 1; funext t; congr 1; funext k; fin_cases k <;> rfl
    rw [hu_comp φ, hu_comp ψ] at hp0
    dsimp only [M]
    rw [h00, ← hp0]
    exact hct.contact_du (projJet1 y) (hproj y hy)
  have hpQ0 : ∀ y ∈ U, partialQ (fun w ↦ M w 0 0) y = 0 := by
    intro y hy
    have hev : (fun w ↦ M w 0 0) =ᶠ[𝓝 y] fun w ↦ lam (projJet1 w) := by
      filter_upwards [hU.mem_nhds hy] with w hw; exact hM00_lam w hw
    rw [partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hev, ← partialQ_def]
    exact partialQ_comp_projJet1 lam y
  have hpull_M : ∀ y ∈ U, ∀ k : Fin 4,
      (baseThetaFin fbar k (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) =
        omegaForm f (fun j _ ↦ M y k j) y :=
    fun y hy k ↦ pullback_baseThetaFin_eq_omegaForm (hpull y hy) k
  have hstage1 := coframeEquiv_stage1 hU hf hΦ_on hM_cd hM_G hfbar hpull_M
  have hm30_all : ∀ y ∈ U, M y 3 0 = invI7 f y := by
    intro y hy
    obtain ⟨hi3y, _, hm22_y, _, _, _, _, _, _⟩ := hstage1 y hy
    have hm00_ne := (diag_ne_zero_of_M (hM_G y hy).2.2.2.2.2.2.2).1
    have hj3ne : invJ3 f y ≠ 0 := (invJ3_ne_zero_iff f y).mpr hi3y
    have hrel := extDeriv_pullback_M_rel hU hy hf hΦ_on
      (fun k j ↦ (hM_cd y hy k j).differentiableAt (by decide))
      (fun w hw ↦ ⟨(hM_G w hw).1, (hM_G w hw).2.1, (hM_G w hw).2.2.1, (hM_G w hw).2.2.2.1,
        (hM_G w hw).2.2.2.2.1, (hM_G w hw).2.2.2.2.2.1, (hM_G w hw).2.2.2.2.2.2.1⟩)
      (hfbar y hy) hpull_M
    obtain ⟨_, h0_02, _, _, _, _, _, h1_02, _⟩ := hrel
    have hp2 :
        (basePi0 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) ![baseDualVec f y 2] = 0 := by
      dsimp only at h0_02
      rw [hpQ0 y hy] at h0_02
      have hmul :
          (basePi0 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) ![baseDualVec f y 2] *
            M y 0 0 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hm00_ne
    dsimp only at h1_02
    rw [hp2, neg_zero, zero_mul, zero_add] at h1_02
    have hm10_ev : (fun w ↦ M w 1 0) =ᶠ[𝓝 y] fun w ↦ M w 0 0 * invI5 f w := by
      filter_upwards [hU.mem_nhds hy] with w hw; exact (hstage1 w hw).2.2.2.2.1
    obtain ⟨_, _, _, _, _, h5_cd, _, _, _, _, _, _, _, _, _⟩ :=
      contDiffAt_invariants_of_ne (hf.contDiffAt (hU.mem_nhds hy)) hi3y
    have hq10 : partialQ (fun w ↦ M w 1 0) y = M y 0 0 * (-invI7 f y / invJ3 f y ^ 2) := by
      rw [partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hm10_ev,
        jet2Partial_mul (diffAt_partial ((hM_cd y hy 0 0).differentiableAt (by decide)) 3)
          (diffAt_partial (h5_cd.differentiableAt (by decide)) 3),
        ← partialQ_def, ← partialQ_def, hpQ0 y hy, partialQ_invI5_eq hj3ne]
      ring
    rw [hq10, hm22_y] at h1_02
    have hdiff : (M y 0 0 / invJ3 f y ^ 2) * (M y 3 0 - invI7 f y) = 0 := by
      linear_combination -h1_02
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hdiff).resolve_left (div_ne_zero hm00_ne (pow_ne_zero 2 hj3ne)))
  have hpb_all (y : Jet2) (hy : y ∈ U) :
      ((baseThetaFin fbar 0 (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) =
        M y 0 0 • baseTheta1 f y) ∧
      ((baseThetaFin fbar 1 (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) =
        M y 0 0 • baseTheta2 f y) ∧
      ((baseThetaFin fbar 2 (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) =
        M y 0 0 • baseTheta3 f y) ∧
      ((baseThetaFin fbar 3 (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) = baseTheta4 f y) := by
    obtain ⟨_, hm11, hm22, hm33, hm10, hm21, hm20, hm31, _⟩ := hstage1 y hy
    obtain ⟨hm01, hm02, hm03, hm12, hm13, hm23, hm32, _⟩ := hM_G y hy
    have hm30 := hm30_all y hy
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext v <;>
      have hv : v = fun _ ↦ v 0 := by ext i; fin_cases i; rfl
    · rw [hv, hpull_M y hy 0, ContinuousAlternatingMap.smul_apply, smul_eq_mul, baseTheta1_def,
        omegaForm_apply, omegaForm_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [hm01, hm02, hm03]
    · rw [hv, hpull_M y hy 1, ContinuousAlternatingMap.smul_apply, smul_eq_mul, baseTheta2_def,
        omegaForm_apply, omegaForm_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [hm10, hm11, hm12, hm13]; ring
    · rw [hv, hpull_M y hy 2, ContinuousAlternatingMap.smul_apply, smul_eq_mul, baseTheta3_def,
        omegaForm_apply, omegaForm_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [hm20, hm21, hm22, hm23]; ring
    · rw [hv, hpull_M y hy 3, baseTheta4_def, omegaForm_apply, omegaForm_apply,
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp [hm30, hm31, hm32, hm33]
  have hi6_all : ∀ y ∈ U, invI6 f y = 0 ∧ invI8 f y = 0 ∧ invI10 f y = 0 ∧ invI11 f y = 0 := by
    intro y hy
    obtain ⟨hi3y, _, _, _, _, _, _, _, _⟩ := hstage1 y hy
    have hj3ne : invJ3 f y ≠ 0 := (invJ3_ne_zero_iff f y).mpr hi3y
    have hfy := hf.contDiffAt (hU.mem_nhds hy)
    have hpb3_ev : (fun w ↦ (baseTheta4 fbar (Φ w)).compContinuousLinearMap (fderiv ℝ Φ w)) =ᶠ[𝓝 y]
        baseTheta4 f := by
      filter_upwards [hU.mem_nhds hy] with w hw; exact (hpb_all w hw).2.2.2
    have hd4_z : extDeriv (baseTheta4 f) y = 0 := by
      have ⟨_, _, _, ht4_b, _⟩ := contDiffAt_baseTheta_and_pi0 (hfbar y hy).1 (hfbar y hy).2.1
      have hΦ2 : ContDiffAt ℝ (2 : ℕ) Φ y :=
        contDiffAt_infty.mp (hΦ_on.contDiffAt (hU.mem_nhds hy)) 2
      have hr2 : minSmoothness ℝ 2 ≤ ((2 : ℕ) : ℕ∞ω) := by norm_num
      rw [← hpb3_ev.extDeriv_eq, extDeriv_pullback (ht4_b.differentiableAt (by decide)) hΦ2 hr2,
        extDeriv_baseTheta4 (hfbar y hy).1 (hfbar y hy).2.1 (hfbar y hy).2.2.1 (hfbar y hy).2.2.2.1
          (hfbar y hy).2.2.2.2.1 (hfbar y hy).2.2.2.2.2.1]
      ext u; rfl
    obtain ⟨_, _, _, hj3, h4, _, _, h7, _, _, _, _, _, _, _⟩ := contDiffAt_invariants_of_ne hfy hi3y
    have hd_om := extDeriv_omegaForm_dual (f := f) (A := ![invI7 f, invI4 f, 0, invJ3 f])
      (hfy.differentiableAt (by decide)) (fun m ↦ by
        fin_cases m
        · exact h7.differentiableAt (by decide)
        · exact h4.differentiableAt (by decide)
        · exact differentiableAt_const (𝕜 := ℝ) (E := Jet2) (F := ℝ) _
        · exact hj3.differentiableAt (by decide))
    have heval (a b : Fin 4) :
        extDeriv (baseTheta4 f) y ![baseDualVec f y a, baseDualVec f y b] = 0 := by
      rw [hd4_z]; rfl
    have hth4_eq : baseTheta4 f = omegaForm f ![invI7 f, invI4 f, 0, invJ3 f] :=
      funext (baseTheta4_def f)
    have he12 := heval 1 2; rw [hth4_eq, hd_om.2.2.1] at he12
    have he03 := heval 0 3; rw [hth4_eq, hd_om.2.2.2.1] at he03
    have he13 := heval 1 3; rw [hth4_eq, hd_om.2.2.2.2.1] at he13
    have he01 := heval 0 1; rw [hth4_eq, hd_om.1] at he01
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, partialP_zero,
      Pi.zero_apply, zero_mul, sub_zero, zero_sub, neg_eq_zero] at he12 he03 he13 he01
    have hi8 : invI8 f y = 0 := by rwa [invI8_def]
    have hi11 : invI11 f y = 0 := by rwa [invI11_def]
    have hi6 : invI6 f y = 0 := by
      have he7 := invI7_eq_invI6_add hfy hi3y
      linarith
    have hi10 : invI10 f y = 0 := by
      rw [invI10_eq hfy hi3y, hi11, mul_zero, zero_add]
      have h01' : partialU (invI4 f) y - partialP (invI7 f) y = 0 := by linarith
      rw [h01', mul_zero]
    exact ⟨hi6, hi8, hi10, hi11⟩
  dsimp only
  intro z hz
  obtain ⟨hi3z, _, _, _, _, _, _, _, hKz⟩ := hstage1 z hz
  obtain ⟨hi6z, hi8z, hi10z, hi11z⟩ := hi6_all z hz
  have hm00_ne := (diag_ne_zero_of_M (hM_G z hz).2.2.2.2.2.2.2).1
  have hpb0 : (fun y ↦ (baseTheta1 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      fun y ↦ M y 0 0 • baseTheta1 f y :=
    Filter.Eventually.mono (hU.mem_nhds hz) fun y hy ↦ (hpb_all y hy).1
  have hpb1 : (fun y ↦ (baseTheta2 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      fun y ↦ M y 0 0 • baseTheta2 f y :=
    Filter.Eventually.mono (hU.mem_nhds hz) fun y hy ↦ (hpb_all y hy).2.1
  have hpb2 : (fun y ↦ (baseTheta3 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      fun y ↦ M y 0 0 • baseTheta3 f y :=
    Filter.Eventually.mono (hU.mem_nhds hz) fun y hy ↦ (hpb_all y hy).2.2.1
  have hpb3 : (fun y ↦ (baseTheta4 fbar (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) =ᶠ[𝓝 z]
      baseTheta4 f :=
    Filter.Eventually.mono (hU.mem_nhds hz) fun y hy ↦ (hpb_all y hy).2.2.2
  have hi12z : invI12 f z = 0 := coframeEquiv_pi_and_i12 hU hz hf hΦ_on (hM_cd z hz 0 0) hm00_ne
    hi3z hKz ⟨(hfbar z hz).1, (hfbar z hz).2.1, (hfbar z hz).2.2.1, (hfbar z hz).2.2.2.2.2.2⟩
    hpb0 hpb1 hpb2 hpb3 hi6z
  refine ⟨hi3z, hi6z, hi8z, hi10z, hi11z, hi12z, hKz, fun v ↦ ?_⟩
  have h4 := congrArg (fun α : Jet2 [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![v]) (hpb_all z hz).2.2.2
  have hcomp1 : (⇑(fderiv ℝ Φ z) ∘ ![v]) = ![fderiv ℝ Φ z v] := by ext i; fin_cases i; rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp1, baseThetaFin_3] at h4
  exact h4

/-! ### 3. Necessity directions of Theorems 3.1 and 3.2 -/

/-- **Theorem 3.1 (Necessity)**: if a smooth third-order ODE $u''' = f(x, u, p, q)$ is locally
contact equivalent on `U` to $L_{5;1}: \bar{u}''' = s\bar{u}' + \bar{u}$, then all Cartan
invariant conditions `(3.1)`–`(3.2)` of `SatisfiesTheorem31InvariantsOn U f s` hold on `U`. -/
theorem theorem_3_1_necessary {U : Set Jet2} {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {s : ℝ} {φ ψ χ : Jet1 → ℝ}
    (heq : IsContactEquivOn U f (canonicalL51 s) φ ψ χ) :
    SatisfiesTheorem31InvariantsOn U f s := by
  have hU : IsOpen U := by
    have ⟨_, _, _, _, _, _, hco⟩ := heq
    exact hco.1
  have hL51_cd : ContDiff ℝ ∞ (canonicalL51 s) := by
    have heq' : canonicalL51 s = fun y ↦ s * y 2 + y 1 := by
      funext y; rw [canonicalL51_def, pCoord_def, uCoord_def]
    rw [heq']
    exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2)).add
      (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1)
  have hfbar :
      let Φ := prolongContact f (fun w ↦ φ (projJet1 w)) (fun w ↦ ψ (projJet1 w))
        (fun w ↦ χ (projJet1 w))
      ∀ y ∈ U, ContDiffAt ℝ ∞ (canonicalL51 s) (Φ y) ∧ invI3 (canonicalL51 s) (Φ y) ≠ 0 ∧
        (invI6 (canonicalL51 s) =ᶠ[𝓝 (Φ y)] 0) ∧ (invI8 (canonicalL51 s) =ᶠ[𝓝 (Φ y)] 0) ∧
        invI10 (canonicalL51 s) (Φ y) = 0 ∧ invI11 (canonicalL51 s) (Φ y) = 0 ∧
        invI12 (canonicalL51 s) (Φ y) = 0 := by
    dsimp only; intro y _
    exact ⟨hL51_cd.contDiffAt, by simp, Eventually.of_forall (invI6_canonicalL51 s),
      Eventually.of_forall (invI8_canonicalL51 s), by simp, by simp, by simp⟩
  have hpb := coframeEquiv_target_pullback hf heq hfbar
  rw [satisfiesTheorem31InvariantsOn_iff]
  intro z hz
  obtain ⟨hi3, hi6, hi8, hi10, hi11, hi12, hK, _⟩ := hpb z hz
  have hKs : invK f z = s := by rw [hK, invK_canonicalL51]
  have hK_ev : invK f =ᶠ[𝓝 z] fun _ ↦ s := by
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [(hpb y hy).2.2.2.2.2.2.1, invK_canonicalL51]
  have hpx : partialX (invK f) z = 0 := by
    rw [partialX_def, jet2Partial_congr_nhds_jet (i := 0) hK_ev, jet2Partial_const]
  have hpu : partialU (invK f) z = 0 := by
    rw [partialU_def, jet2Partial_congr_nhds_jet (i := 1) hK_ev, jet2Partial_const]
  have hpp : partialP (invK f) z = 0 := by
    rw [partialP_def, jet2Partial_congr_nhds_jet (i := 2) hK_ev, jet2Partial_const]
  have hpq : partialQ (invK f) z = 0 := by
    rw [partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hK_ev, jet2Partial_const]
  exact ⟨hi3, hi6, hi8, hi10, hi11, hi12, hpx, hpu, hpp, hpq, hKs⟩

/-- **Theorem 3.2 (Necessity)**: if a smooth third-order ODE $u''' = f(x, u, p, q)$ is locally
contact equivalent on `U` to an admissible canonical form
$L_{4;1}: \bar{u}''' = \bar{a}(\bar{x})^3 \bar{u}$, then all Cartan invariant conditions
`(3.1)`–`(3.2)` of `SatisfiesTheorem32InvariantsOn U f` hold on `U`. -/
theorem theorem_3_2_necessary {U : Set Jet2} {f : Jet2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {abar : ℝ → ℝ} {φ ψ χ : Jet1 → ℝ}
    (heq : IsContactEquivOn U f (canonicalL41 abar) φ ψ χ)
    (ha : ∀ z ∈ U, ContDiffAt ℝ ∞ abar (φ (projJet1 z)) ∧
      IsAdmissibleL41Coeff abar (φ (projJet1 z))) :
    SatisfiesTheorem32InvariantsOn U f := by
  have heq' := heq
  obtain ⟨_, _, _, _, _, _, hco⟩ := heq'
  obtain ⟨hU, hΦ_on, _, _, _, _⟩ := hco
  let φt : Jet2 → ℝ := fun w ↦ φ (projJet1 w)
  let ψt : Jet2 → ℝ := fun w ↦ ψ (projJet1 w)
  let χt : Jet2 → ℝ := fun w ↦ χ (projJet1 w)
  let Φ : Jet2 → Jet2 := prolongContact f φt ψt χt
  have hxΦ (y : Jet2) : xCoord (Φ y) = φ (projJet1 y) := rfl
  have hfbar : ∀ y ∈ U, ContDiffAt ℝ ∞ (canonicalL41 abar) (Φ y) ∧
      invI3 (canonicalL41 abar) (Φ y) ≠ 0 ∧
      (invI6 (canonicalL41 abar) =ᶠ[𝓝 (Φ y)] 0) ∧
      (invI8 (canonicalL41 abar) =ᶠ[𝓝 (Φ y)] 0) ∧
      invI10 (canonicalL41 abar) (Φ y) = 0 ∧
      invI11 (canonicalL41 abar) (Φ y) = 0 ∧
      invI12 (canonicalL41 abar) (Φ y) = 0 := by
    intro y hy
    have ha_y := (ha y hy).1
    have hne_y : abar (xCoord (Φ y)) ≠ 0 := by rw [hxΦ]; exact (ha y hy).2.1
    rw [← hxΦ y] at ha_y
    obtain ⟨hi3, _, _, hi10, hi11, hi12, _, _, _⟩ :=
      vanishing_invariants_canonicalL41_at ha_y hne_y
    obtain ⟨hi6_ev, hi8_ev⟩ := canonicalL41_nhds_vanishing ha_y hne_y
    exact ⟨contDiffAt_canonicalL41_of_contDiffAt ha_y, hi3, hi6_ev, hi8_ev, hi10, hi11, hi12⟩
  have hpb := coframeEquiv_target_pullback hf heq hfbar
  rw [satisfiesTheorem32InvariantsOn_iff]
  intro z hz
  obtain ⟨hi3, hi6, hi8, hi10, hi11, hi12, _, hth4⟩ := hpb z hz
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have ha_z : ContDiffAt ℝ ∞ abar (xCoord (Φ z)) := by rw [hxΦ]; exact (ha z hz).1
  have hne_z : abar (xCoord (Φ z)) ≠ 0 := by rw [hxΦ]; exact (ha z hz).2.1
  have hL41_cd := contDiffAt_canonicalL41_of_contDiffAt ha_z
  have hvan := vanishing_invariants_canonicalL41_at ha_z hne_z
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hK_f, _⟩ :=
    contDiffAt_invariants_of_ne (hf.contDiffAt (hU.mem_nhds hz)) hi3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hK_bar, _⟩ :=
    contDiffAt_invariants_of_ne hL41_cd hvan.1
  have hK_ev : invK f =ᶠ[𝓝 z] invK (canonicalL41 abar) ∘ Φ := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact (hpb y hy).2.2.2.2.2.2.1
  have hΦ_d : DifferentiableAt ℝ Φ z :=
    (hΦ_on.contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
  have hK_bar_d : DifferentiableAt ℝ (invK (canonicalL41 abar)) (Φ z) :=
    hK_bar.differentiableAt (by decide)
  have hK_fd (v : Jet2) :
      fderiv ℝ (invK f) z v =
        (totalDeriv (canonicalL41 abar) (invK (canonicalL41 abar)) (Φ z) /
          (-abar (φ (projJet1 z)))) * baseTheta4 f z ![v] := by
    rw [hK_ev.fderiv_eq, fderiv_comp z hK_bar_d hΦ_d, ContinuousLinearMap.comp_apply,
      fderiv_invK_eq_theta4 hL41_cd hvan.1 hvan.2.2.2.2.2.2.1 hvan.2.2.2.2.2.2.2.1
        hvan.2.2.2.2.2.2.2.2,
      invJ3_canonicalL41, hxΦ, hth4 v]
  obtain ⟨hK_v2, hK_v1, hK_v0, hK_v3⟩ :=
    fderiv_invK_thetaDualVec hj3ne (hK_f.differentiableAt (by decide))
  have hd0 := baseTheta_thetaDualVec hj3ne 0
  have hd1 := baseTheta_thetaDualVec hj3ne 1
  have hd2 := baseTheta_thetaDualVec hj3ne 2
  have hd3 := baseTheta_thetaDualVec hj3ne 3
  have hi14 : invI14 f z = 0 := by
    have h := hK_fd (thetaDualVec f z 2)
    rw [hK_v2, hd2.2.2.2] at h
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hj3ne)
  have hi15 : invI15 f z = 0 := by
    have h := hK_fd (thetaDualVec f z 1)
    rw [hK_v1, hi14, mul_zero, sub_zero, hd1.2.2.2] at h
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero] at h
    linarith
  have hi13 : invI13 f z = 0 := by
    have h := hK_fd (thetaDualVec f z 0)
    rw [hK_v0, hi14, mul_zero, add_zero, hd0.2.2.2] at h
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero] at h
    exact (div_eq_zero_iff.mp h).resolve_right hj3ne
  have htdK_ne : totalDeriv f (invK f) z ≠ 0 := by
    have h := hK_fd (thetaDualVec f z 3)
    rw [hK_v3, hd3.2.2.2] at h
    simp only [↓reduceIte, mul_one] at h
    have hrhs_ne : totalDeriv (canonicalL41 abar) (invK (canonicalL41 abar)) (Φ z) /
        (-abar (φ (projJet1 z))) ≠ 0 := by
      rw [totalDeriv_invK_canonicalL41_at ha_z hne_z, hxΦ]
      exact div_ne_zero (ha z hz).2.2 (neg_ne_zero.mpr (ha z hz).2.1)
    intro h0
    rw [h0, mul_zero] at h
    exact hrhs_ne h.symm
  exact ⟨hi3, hi6, hi8, hi10, hi11, hi12, hi13, hi14, hi15, htdK_ne⟩

end Papers.arxiv_2605_06704
