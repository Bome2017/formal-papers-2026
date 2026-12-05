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

public import Papers.arxiv_2605_06704.CartanEquivalence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Jet-Space Smoothness, Derivative Rules, and Invariant Identities

This module develops the finite-order and $C^\infty$ partial/total derivative calculus on `Jet2`
(`ℝ⁴`) together with arbitrary-$f$ algebraic identities relating the Cartan relative invariants
$I_1, \dots, I_{12}, J_3, K, Q$ of Abuloha, Aloqeili, Al-Dweik, and Mahomed (`arXiv:2605.06704v1`):

1. **Smoothness propagation**: `contDiffAt_jet2Partial_nat`,
   `contDiffAt_jet2Partial_of_contDiffAt`, `contDiffAt_totalDeriv_nat`,
   `contDiffAt_totalDeriv_of_contDiffAt`, and `contDiffAt_invariants_of_ne`.
2. **Mixed-partial symmetry and commutators**: `jet2Partial_commute` (from
   `ContDiffAt.isSymmSndFDerivAt`), `partialP_totalDeriv`, and `partialQ_totalDeriv`.
3. **Arbitrary-`f` invariant identities**: `invI7_eq_invI6_add`, `partialQ_invI2`, `invI10_eq`,
   and `partialQ_invI7_eq`.

## Main declarations

- `Papers.arxiv_2605_06704.contDiffAt_jet2Partial_of_contDiffAt`,
  `Papers.arxiv_2605_06704.contDiffAt_totalDeriv_of_contDiffAt`,
  `Papers.arxiv_2605_06704.contDiffAt_invariants_of_ne`,
  `Papers.arxiv_2605_06704.jet2Partial_commute`
- `Papers.arxiv_2605_06704.partialP_totalDeriv`,
  `Papers.arxiv_2605_06704.partialQ_totalDeriv`
- `Papers.arxiv_2605_06704.invI7_eq_invI6_add`,
  `Papers.arxiv_2605_06704.partialQ_invI2`,
  `Papers.arxiv_2605_06704.invI10_eq`,
  `Papers.arxiv_2605_06704.partialQ_invI7_eq`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Section 2.1, equations `(2.11)`–`(2.37)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Topology

/-! ### 1. Smoothness propagation and partial/total derivative rules -/

private theorem jet2Line_eq_single (z : Jet2) (i : Fin 4) (t : ℝ) :
    jet2Line z i t = z + t • Pi.single i (1 : ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [Pi.single_eq_same]
  · simp [hji, Pi.single_eq_of_ne]

/-- Express coordinate partial derivative `jet2Partial i g z` as directional `fderiv`. -/
theorem jet2Partial_eq_fderiv_pt {g : Jet2 → ℝ} {z : Jet2}
    (hg : DifferentiableAt ℝ g z) (i : Fin 4) :
    jet2Partial i g z = fderiv ℝ g z (Pi.single i 1) := by
  have hline : (fun t : ℝ ↦ g (jet2Line z i t)) =
      g ∘ (fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ)) := by
    funext t; rw [jet2Line_eq_single]; rfl
  have hd1 : HasDerivAt (fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add z
  have hgz : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using hg.hasFDerivAt
  rw [jet2Partial_eq_deriv, hline, (hgz.comp_hasDerivAt 0 hd1).deriv]

/-- Any `C^(k+1)` function at `z` on `Jet2` has `C^k` coordinate partials at `z`. -/
theorem contDiffAt_jet2Partial_nat {k : ℕ} {g : Jet2 → ℝ} {z : Jet2}
    (hg : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) g z) (i : Fin 4) :
    ContDiffAt ℝ (k : ℕ∞ω) (jet2Partial i g) z := by
  obtain ⟨U, hU, hgon⟩ := hg.contDiffOn (m := ((k + 1 : ℕ) : ℕ∞ω)) le_rfl (by simp)
  obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp hU
  have hgonV : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) g V := hgon.mono hVsub
  have hev : (fun y ↦ fderiv ℝ g y (Pi.single i 1)) =ᶠ[𝓝 z] jet2Partial i g := by
    filter_upwards [hVopen.mem_nhds hzV] with y hy
    have hd : DifferentiableAt ℝ g y :=
      (hgonV.differentiableOn (by norm_cast)).differentiableAt (hVopen.mem_nhds hy)
    exact (jet2Partial_eq_fderiv_pt hd i).symm
  have hfd : ContDiffOn ℝ (k : ℕ∞ω) (fderiv ℝ g) V :=
    hgonV.fderiv_of_isOpen hVopen (m := k) (by norm_cast)
  have hcomp : ContDiffAt ℝ (k : ℕ∞ω) (fun y ↦ fderiv ℝ g y (Pi.single i 1)) z :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Jet2)).contDiff.comp_contDiffOn
      hfd).contDiffAt (hVopen.mem_nhds hzV)
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Any `ContDiffAt ℝ ∞` function on `Jet2` has `ContDiffAt ℝ ∞` coordinate partials. -/
theorem contDiffAt_jet2Partial_of_contDiffAt {g : Jet2 → ℝ} {z : Jet2}
    (hg : ContDiffAt ℝ ∞ g z) (i : Fin 4) :
    ContDiffAt ℝ ∞ (jet2Partial i g) z :=
  contDiffAt_infty.mpr fun k ↦ contDiffAt_jet2Partial_nat (contDiffAt_infty.mp hg (k + 1)) i

/-- Finite-order smoothness of `totalDeriv f g` at `z`. -/
theorem contDiffAt_totalDeriv_nat {k : ℕ} {f g : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (k : ℕ∞ω) f z) (hg : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) g z) :
    ContDiffAt ℝ (k : ℕ∞ω) (totalDeriv f g) z := by
  have heq : totalDeriv f g = fun y ↦
      jet2Partial 0 g y + y 2 * jet2Partial 1 g y + y 3 * jet2Partial 2 g y +
        f y * jet2Partial 3 g y := by
    funext y
    rw [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def, pCoord_def,
      qCoord_def]
  rw [heq]
  have h2 : ContDiffAt ℝ (k : ℕ∞ω) (fun y : Jet2 ↦ y 2) z := (contDiff_apply ℝ _ 2).contDiffAt
  have h3 : ContDiffAt ℝ (k : ℕ∞ω) (fun y : Jet2 ↦ y 3) z := (contDiff_apply ℝ _ 3).contDiffAt
  exact (((contDiffAt_jet2Partial_nat hg 0).add
    (h2.mul (contDiffAt_jet2Partial_nat hg 1))).add
    (h3.mul (contDiffAt_jet2Partial_nat hg 2))).add
    (hf.mul (contDiffAt_jet2Partial_nat hg 3))

/-- Any `ContDiffAt ℝ ∞` function has `ContDiffAt ℝ ∞` total derivative along smooth `f`. -/
theorem contDiffAt_totalDeriv_of_contDiffAt {f g : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (totalDeriv f g) z :=
  contDiffAt_infty.mpr fun k ↦
    contDiffAt_totalDeriv_nat (contDiffAt_infty.mp hf k) (contDiffAt_infty.mp hg (k + 1))

private theorem contDiffAt_realCbrt_of_ne {n : ℕ∞ω} {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ n realCbrt x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : realCbrt =ᶠ[𝓝 x] fun t ↦ -((-t) ^ ((1 : ℝ) / 3)) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      rw [realCbrt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]
    exact (((Real.contDiffAt_rpow_const_of_ne (neg_ne_zero.mpr hx)).comp x
      contDiffAt_id.neg).neg).congr_of_eventuallyEq hev
  · have hev : realCbrt =ᶠ[𝓝 x] fun t ↦ t ^ ((1 : ℝ) / 3) := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      rw [realCbrt_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht.le h)]
    exact (Real.contDiffAt_rpow_const_of_ne hx).congr_of_eventuallyEq hev

/-- Finite-order smoothness (`C^(k+2)`) at `z` of all relative invariants `I₁..I₁₂, J₃, K, Q`
when `f` is `C^(k+7)` at `z` and `I₃(f, z) ≠ 0`. -/
theorem contDiffAt_invariants_of_ne_nat {k : ℕ} {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ((k + 7 : ℕ) : ℕ∞ω) f z) (hi3 : invI3 f z ≠ 0) :
    ContDiffAt ℝ ((k + 6 : ℕ) : ℕ∞ω) (invI1 f) z ∧
    ContDiffAt ℝ ((k + 5 : ℕ) : ℕ∞ω) (invI2 f) z ∧
    ContDiffAt ℝ ((k + 4 : ℕ) : ℕ∞ω) (invI3 f) z ∧
    ContDiffAt ℝ ((k + 4 : ℕ) : ℕ∞ω) (invJ3 f) z ∧
    ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) (invI4 f) z ∧
    ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) (invI5 f) z ∧
    ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) (invI6 f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI7 f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI8 f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI9 f) z ∧
    ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (invI10 f) z ∧
    ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (invI11 f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI12 f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invK f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invQ f) z := by
  have le_m {a b : ℕ} (hab : a ≤ b) : ((a : ℕ) : ℕ∞ω) ≤ ((b : ℕ) : ℕ∞ω) := by exact_mod_cast hab
  have hf6 : ContDiffAt ℝ ((k + 6 : ℕ) : ℕ∞ω) f z := hf.of_le (le_m (by omega))
  have hf5 : ContDiffAt ℝ ((k + 5 : ℕ) : ℕ∞ω) f z := hf.of_le (le_m (by omega))
  have hf4 : ContDiffAt ℝ ((k + 4 : ℕ) : ℕ∞ω) f z := hf.of_le (le_m (by omega))
  have hf3 : ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) f z := hf.of_le (le_m (by omega))
  have hf2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) f z := hf.of_le (le_m (by omega))
  have hf1 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f z := hf.of_le (le_m (by omega))
  have h1 : ContDiffAt ℝ ((k + 6 : ℕ) : ℕ∞ω) (invI1 f) z := by
    have heq : invI1 f = fun y ↦ -jet2Partial 3 f y := by
      funext y; rw [invI1_def, partialQ_def]
    rw [heq]; exact (contDiffAt_jet2Partial_nat (k := k + 6) hf 3).neg
  have h1_5 : ContDiffAt ℝ ((k + 5 : ℕ) : ℕ∞ω) (invI1 f) z := h1.of_le (le_m (by omega))
  have h1_4 : ContDiffAt ℝ ((k + 4 : ℕ) : ℕ∞ω) (invI1 f) z := h1.of_le (le_m (by omega))
  have h1_3 : ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) (invI1 f) z := h1.of_le (le_m (by omega))
  have h1_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI1 f) z := h1.of_le (le_m (by omega))
  have h2 : ContDiffAt ℝ ((k + 5 : ℕ) : ℕ∞ω) (invI2 f) z := by
    have heq : invI2 f = fun y ↦ -(2 / 9) * invI1 f y ^ 2 - jet2Partial 2 f y -
        (1 / 3) * totalDeriv f (invI1 f) y := by
      funext y; rw [invI2_def, partialP_def]
    rw [heq]
    have htd1 := contDiffAt_totalDeriv_nat (k := k + 5) hf5 h1
    exact ((contDiffAt_const.mul (h1_5.pow 2)).sub
      ((contDiffAt_jet2Partial_nat (k := k + 6) hf 2).of_le (le_m (by omega)))).sub
      (contDiffAt_const.mul htd1)
  have h2_4 : ContDiffAt ℝ ((k + 4 : ℕ) : ℕ∞ω) (invI2 f) z := h2.of_le (le_m (by omega))
  have h2_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI2 f) z := h2.of_le (le_m (by omega))
  have h3 : ContDiffAt ℝ ((k + 4 : ℕ) : ℕ∞ω) (invI3 f) z := by
    have heq : invI3 f = fun y ↦ -(1 / 3) * invI1 f y * invI2 f y - jet2Partial 1 f y -
        (1 / 2) * totalDeriv f (invI2 f) y := by
      funext y; rw [invI3_def, partialU_def]
    rw [heq]
    have htd2 := contDiffAt_totalDeriv_nat (k := k + 4) hf4 h2
    exact (((contDiffAt_const.mul h1_4).mul h2_4).sub
      ((contDiffAt_jet2Partial_nat (k := k + 6) hf 1).of_le (le_m (by omega)))).sub
      (contDiffAt_const.mul htd2)
  have hj3 : ContDiffAt ℝ ((k + 4 : ℕ) : ℕ∞ω) (invJ3 f) z := by
    have hev : invJ3 f = realCbrt ∘ invI3 f := by funext y; simp [invJ3_def]
    rw [hev]; exact (contDiffAt_realCbrt_of_ne hi3).comp z h3
  have hj3_3 : ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) (invJ3 f) z := hj3.of_le (le_m (by omega))
  have hj3_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invJ3 f) z := hj3.of_le (le_m (by omega))
  have hj3_1 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (invJ3 f) z := hj3.of_le (le_m (by omega))
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have h4 : ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) (invI4 f) z := by
    have heq : invI4 f = jet2Partial 3 (invJ3 f) := by funext y; rw [invI4_def, partialQ_def]
    rw [heq]; exact contDiffAt_jet2Partial_nat (k := k + 3) hj3 3
  have h4_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI4 f) z := h4.of_le (le_m (by omega))
  have h4_1 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (invI4 f) z := h4.of_le (le_m (by omega))
  have h5 : ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) (invI5 f) z := by
    have heq : invI5 f = fun y ↦
        (invI1 f y * invJ3 f y + 3 * totalDeriv f (invJ3 f) y) / (3 * invJ3 f y ^ 2) := by
      funext y; rw [invI5_def]
    rw [heq]
    have htdj := contDiffAt_totalDeriv_nat (k := k + 3) hf3 hj3
    exact ((h1_3.mul hj3_3).add (contDiffAt_const.mul htdj)).div
      (contDiffAt_const.mul (hj3_3.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne))
  have h5_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI5 f) z := h5.of_le (le_m (by omega))
  have h6 : ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) (invI6 f) z := by
    have heq : invI6 f = fun y ↦ (2 / 3) * invI4 f y * invI1 f y -
        (1 / 3) * jet2Partial 3 (invI1 f) y * invJ3 f y - 2 * jet2Partial 2 (invJ3 f) y +
        2 * invJ3 f y * invI4 f y * invI5 f y := by
      funext y; rw [invI6_def, partialQ_def, partialP_def]
    rw [heq]
    have hq1 : ContDiffAt ℝ ((k + 3 : ℕ) : ℕ∞ω) (jet2Partial 3 (invI1 f)) z :=
      (contDiffAt_jet2Partial_nat (k := k + 5) h1 3).of_le (le_m (by omega))
    have hpj := contDiffAt_jet2Partial_nat (k := k + 3) hj3 2
    exact ((((contDiffAt_const.mul h4).mul h1_3).sub
      ((contDiffAt_const.mul hq1).mul hj3_3)).sub (contDiffAt_const.mul hpj)).add
      (((contDiffAt_const.mul hj3_3).mul h4).mul h5)
  have h7 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI7 f) z := by
    have heq : invI7 f = fun y ↦ -jet2Partial 3 (invI5 f) y * invJ3 f y ^ 2 := by
      funext y; rw [invI7_def, partialQ_def]
    rw [heq]; exact (contDiffAt_jet2Partial_nat (k := k + 2) h5 3).neg.mul (hj3_2.pow 2)
  have h7_1 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (invI7 f) z := h7.of_le (le_m (by omega))
  have h8 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI8 f) z := by
    have heq : invI8 f = jet2Partial 3 (invI4 f) := by funext y; rw [invI8_def, partialQ_def]
    rw [heq]; exact contDiffAt_jet2Partial_nat (k := k + 2) h4 3
  have htd5_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (totalDeriv f (invI5 f)) z :=
    contDiffAt_totalDeriv_nat (k := k + 2) hf2 h5
  have h9 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI9 f) z := by
    have heq : invI9 f = fun y ↦
        2 * invJ3 f y * totalDeriv f (invI5 f) y - invI2 f y + invJ3 f y ^ 2 * invI5 f y ^ 2 := by
      funext y; rw [invI9_def]
    rw [heq]
    exact (((contDiffAt_const.mul hj3_2).mul htd5_2).sub h2_2).add
      ((hj3_2.pow 2).mul (h5_2.pow 2))
  have h10 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (invI10 f) z := by
    have heq : invI10 f = fun y ↦ invI4 f y * totalDeriv f (invI7 f) y -
        invJ3 f y * jet2Partial 2 (invI7 f) y +
        invJ3 f y ^ 2 * jet2Partial 1 (fun w ↦ invI4 f w / invJ3 f w) y := by
      funext y; rw [invI10_def, partialP_def, partialU_def]
    rw [heq]
    have htd7 := contDiffAt_totalDeriv_nat (k := k + 1) hf1 h7
    have hp7 := contDiffAt_jet2Partial_nat (k := k + 1) h7 2
    have hu43 := contDiffAt_jet2Partial_nat (k := k + 2) (h4.div hj3_3 hj3ne) 1
    exact ((h4_1.mul htd7).sub (hj3_1.mul hp7)).add
      ((hj3_1.pow 2).mul (hu43.of_le (le_m (by omega))))
  have h11 : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (invI11 f) z := by
    have heq : invI11 f = fun y ↦ jet2Partial 1 (invJ3 f) y - totalDeriv f (invI7 f) y := by
      funext y; rw [invI11_def, partialU_def]
    rw [heq]
    have huj : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) (jet2Partial 1 (invJ3 f)) z :=
      (contDiffAt_jet2Partial_nat (k := k + 3) hj3 1).of_le (le_m (by omega))
    exact huj.sub (contDiffAt_totalDeriv_nat (k := k + 1) hf1 h7)
  have h12 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI12 f) z := by
    have heq : invI12 f = fun y ↦
        6 * invI1 f y * invJ3 f y * (invI5 f y * invI7 f y - invI4 f y * totalDeriv f (invI5 f) y) -
        18 * invJ3 f y ^ 3 * invI4 f y +
        6 * jet2Partial 2 (invI5 f) y * invI1 f y * invJ3 f y ^ 2 -
        18 * invI2 f y * invJ3 f y * invI4 f y * invI5 f y -
        18 * invJ3 f y * invI7 f y * totalDeriv f (invI5 f) y +
        18 * invJ3 f y ^ 2 * jet2Partial 1 (invI5 f) y +
        18 * invI2 f y * totalDeriv f (invI4 f) y +
        2 * invI1 f y ^ 2 * invI7 f y -
        9 * jet2Partial 2 (invI2 f) y * invJ3 f y +
        6 * invJ3 f y ^ 2 * jet2Partial 1 (fun w ↦ invI1 f w / invJ3 f w) y +
        36 * invI2 f y * invI7 f y := by
      funext y; simp only [invI12_def, partialP_def, partialU_def]
    rw [heq]
    have htd4 := contDiffAt_totalDeriv_nat (k := k + 2) hf2 h4
    have hp5 := contDiffAt_jet2Partial_nat (k := k + 2) h5 2
    have hu5 := contDiffAt_jet2Partial_nat (k := k + 2) h5 1
    have hp2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (jet2Partial 2 (invI2 f)) z :=
      (contDiffAt_jet2Partial_nat (k := k + 4) h2 2).of_le (le_m (by omega))
    have hu13 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω)
        (jet2Partial 1 fun w ↦ invI1 f w / invJ3 f w) z :=
      (contDiffAt_jet2Partial_nat (k := k + 3) (h1_4.div hj3 hj3ne) 1).of_le (le_m (by omega))
    have ha := ((contDiffAt_const (c := (6 : ℝ))).mul h1_2 |>.mul hj3_2).mul
      ((h5_2.mul h7).sub (h4_2.mul htd5_2))
    have hb := (contDiffAt_const (c := (18 : ℝ))).mul (hj3_2.pow 3) |>.mul h4_2
    have hc := ((contDiffAt_const (c := (6 : ℝ))).mul hp5 |>.mul h1_2).mul (hj3_2.pow 2)
    have hd := (((contDiffAt_const (c := (18 : ℝ))).mul h2_2 |>.mul hj3_2).mul h4_2).mul h5_2
    have he := ((contDiffAt_const (c := (18 : ℝ))).mul hj3_2 |>.mul h7).mul htd5_2
    have hf' := (contDiffAt_const (c := (18 : ℝ))).mul (hj3_2.pow 2) |>.mul hu5
    have hg' := (contDiffAt_const (c := (18 : ℝ))).mul h2_2 |>.mul htd4
    have hh := (contDiffAt_const (c := (2 : ℝ))).mul (h1_2.pow 2) |>.mul h7
    have hi := (contDiffAt_const (c := (9 : ℝ))).mul hp2 |>.mul hj3_2
    have hj' := (contDiffAt_const (c := (6 : ℝ))).mul (hj3_2.pow 2) |>.mul hu13
    have hk' := (contDiffAt_const (c := (36 : ℝ))).mul h2_2 |>.mul h7
    exact (((((((((ha.sub hb).add hc).sub hd).sub he).add hf').add hg').add hh).sub hi).add
      hj').add hk'
  have hK : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invK f) z := by
    have heq : invK f = fun y ↦ invI9 f y / invJ3 f y ^ 2 := by funext y; rw [invK_def]
    rw [heq]; exact h9.div (hj3_2.pow 2) (pow_ne_zero 2 hj3ne)
  have hQ : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invQ f) z := by
    have heq : invQ f = fun y ↦ -(invI1 f y * invI7 f y +
        3 * invJ3 f y ^ 2 * jet2Partial 2 (invI5 f) y + 3 * jet2Partial 1 (invJ3 f) y -
        3 * invJ3 f y * invI4 f y * totalDeriv f (invI5 f) y) / (3 * invJ3 f y) := by
      funext y; rw [invQ_def, partialP_def, partialU_def]
    rw [heq]
    have hp5 := contDiffAt_jet2Partial_nat (k := k + 2) h5 2
    have huj : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (jet2Partial 1 (invJ3 f)) z :=
      (contDiffAt_jet2Partial_nat (k := k + 3) hj3 1).of_le (le_m (by omega))
    have hnum := (((h1_2.mul h7).add (((contDiffAt_const (c := (3 : ℝ))).mul
      (hj3_2.pow 2)).mul hp5)).add ((contDiffAt_const (c := (3 : ℝ))).mul huj)).sub
      ((((contDiffAt_const (c := (3 : ℝ))).mul hj3_2).mul h4_2).mul htd5_2)
    exact hnum.neg.div ((contDiffAt_const (c := (3 : ℝ))).mul hj3_2)
      (mul_ne_zero (by norm_num) hj3ne)
  exact ⟨h1, h2, h3, hj3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hK, hQ⟩

/-- Smoothness at `z` of all relative invariants `I₁..I₁₂, J₃, K, Q` when `f` is `ContDiffAt ℝ ∞`
and `I₃(f, z) ≠ 0`. -/
theorem contDiffAt_invariants_of_ne {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0) :
    ContDiffAt ℝ ∞ (invI1 f) z ∧ ContDiffAt ℝ ∞ (invI2 f) z ∧
    ContDiffAt ℝ ∞ (invI3 f) z ∧ ContDiffAt ℝ ∞ (invJ3 f) z ∧
    ContDiffAt ℝ ∞ (invI4 f) z ∧ ContDiffAt ℝ ∞ (invI5 f) z ∧
    ContDiffAt ℝ ∞ (invI6 f) z ∧ ContDiffAt ℝ ∞ (invI7 f) z ∧
    ContDiffAt ℝ ∞ (invI8 f) z ∧ ContDiffAt ℝ ∞ (invI9 f) z ∧
    ContDiffAt ℝ ∞ (invI10 f) z ∧ ContDiffAt ℝ ∞ (invI11 f) z ∧
    ContDiffAt ℝ ∞ (invI12 f) z ∧ ContDiffAt ℝ ∞ (invK f) z ∧
    ContDiffAt ℝ ∞ (invQ f) z := by
  have hall := fun k : ℕ ↦ contDiffAt_invariants_of_ne_nat (contDiffAt_infty.mp hf (k + 7)) hi3
  have hof : ∀ {g : Jet2 → ℝ} {d : ℕ},
      (∀ k : ℕ, ContDiffAt ℝ ((k + d : ℕ) : ℕ∞ω) g z) → ContDiffAt ℝ ∞ g z := by
    intro g d hg
    rw [contDiffAt_infty]
    intro m
    exact (hg m).of_le (by exact_mod_cast Nat.le_add_right m d)
  exact ⟨hof fun k ↦ (hall k).1,
    hof fun k ↦ (hall k).2.1,
    hof fun k ↦ (hall k).2.2.1,
    hof fun k ↦ (hall k).2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.2.2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.2.2.2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.2.2.2.2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hof fun k ↦ (hall k).2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Pointwise differentiability of `g` on `Jet2` implies directional differentiability along
coordinate line `i`. -/
theorem diffAt_partial {g : Jet2 → ℝ} {z : Jet2}
    (hg : DifferentiableAt ℝ g z) (i : Fin 4) : Jet2PartialDiffAt i g z := by
  have hline : (fun t : ℝ ↦ g (jet2Line z i t)) =
      g ∘ (fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ)) := by
    funext t; rw [jet2Line_eq_single]; rfl
  change DifferentiableAt ℝ (fun t : ℝ ↦ g (jet2Line z i t)) 0
  rw [hline]
  have hgz : DifferentiableAt ℝ g (z + (0 : ℝ) • Pi.single i (1 : ℝ)) := by simpa using hg
  refine hgz.comp 0 ?_
  exact ((differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ))).smul_const
    (Pi.single i (1 : ℝ))).const_add z

/-- Quotient differentiability for functions `Jet2 → ℝ` at a nonzero denominator. -/
theorem diffAt_div {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) (hne : g₂ z ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ g₁ y / g₂ y) z := by
  simpa only [div_eq_mul_inv] using h₁.fun_mul (h₂.fun_inv hne)

/-- Quotient rule for `jet2Partial i` assuming pointwise differentiability at `z`. -/
theorem jet2Partial_div_at {i : Fin 4} {g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) (hne : g₂ z ≠ 0) :
    jet2Partial i (fun y ↦ g₁ y / g₂ y) z =
      (jet2Partial i g₁ z * g₂ z - g₁ z * jet2Partial i g₂ z) / g₂ z ^ 2 := by
  rw [jet2Partial_eq_deriv, jet2Partial_eq_deriv, jet2Partial_eq_deriv]
  have hne0 : g₂ (jet2Line z i 0) ≠ 0 := by simpa only [jet2Line_zero] using hne
  simpa only [jet2Line_zero] using
    ((diffAt_partial h₁ i).hasDerivAt.fun_div (diffAt_partial h₂ i).hasDerivAt hne0).deriv

/-- Power rule for `jet2Partial i` assuming pointwise differentiability at `z`. -/
theorem jet2Partial_pow_at {i : Fin 4} {g : Jet2 → ℝ} {z : Jet2}
    (hg : DifferentiableAt ℝ g z) (n : ℕ) :
    jet2Partial i (fun y ↦ g y ^ n) z = n * g z ^ (n - 1) * jet2Partial i g z := by
  rw [jet2Partial_eq_deriv, jet2Partial_eq_deriv]
  simpa only [jet2Line_zero] using ((diffAt_partial hg i).hasDerivAt.fun_pow n).deriv

/-- Additivity of `totalDeriv f` at `z`. -/
theorem totalDeriv_add_at {f g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    totalDeriv f (fun y ↦ g₁ y + g₂ y) z = totalDeriv f g₁ z + totalDeriv f g₂ z := by
  simp only [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
    jet2Partial_add (diffAt_partial h₁ _) (diffAt_partial h₂ _)]
  ring

/-- Subtraction rule for `totalDeriv f` at `z`. -/
theorem totalDeriv_sub_at {f g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    totalDeriv f (fun y ↦ g₁ y - g₂ y) z = totalDeriv f g₁ z - totalDeriv f g₂ z := by
  simp only [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
    jet2Partial_sub (diffAt_partial h₁ _) (diffAt_partial h₂ _)]
  ring

/-- Scalar multiplication rule for `totalDeriv f` at `z`. -/
theorem totalDeriv_const_mul_at (f : Jet2 → ℝ) (c : ℝ) (g : Jet2 → ℝ) (z : Jet2) :
    totalDeriv f (fun y ↦ c * g y) z = c * totalDeriv f g z := by
  simp only [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
    jet2Partial_const_mul]
  ring

/-- Product rule for `totalDeriv f` at `z`. -/
theorem totalDeriv_mul_at {f g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) :
    totalDeriv f (fun y ↦ g₁ y * g₂ y) z =
      totalDeriv f g₁ z * g₂ z + g₁ z * totalDeriv f g₂ z := by
  simp only [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
    jet2Partial_mul (diffAt_partial h₁ _) (diffAt_partial h₂ _)]
  ring

/-- Quotient rule for `totalDeriv f` at `z`. -/
theorem totalDeriv_div_at {f g₁ g₂ : Jet2 → ℝ} {z : Jet2}
    (h₁ : DifferentiableAt ℝ g₁ z) (h₂ : DifferentiableAt ℝ g₂ z) (hne : g₂ z ≠ 0) :
    totalDeriv f (fun y ↦ g₁ y / g₂ y) z =
      (totalDeriv f g₁ z * g₂ z - g₁ z * totalDeriv f g₂ z) / g₂ z ^ 2 := by
  simp only [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
    jet2Partial_div_at h₁ h₂ hne]
  ring

/-- Power rule for `totalDeriv f` at `z`. -/
theorem totalDeriv_pow_at {f g : Jet2 → ℝ} {z : Jet2}
    (hg : DifferentiableAt ℝ g z) (n : ℕ) :
    totalDeriv f (fun y ↦ g y ^ n) z = n * g z ^ (n - 1) * totalDeriv f g z := by
  simp only [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
    jet2Partial_pow_at hg n]
  ring

/-- Equality of mixed second coordinate partial derivatives for `C^2` functions on `Jet2`. -/
theorem jet2Partial_commute_two {g : Jet2 → ℝ} {z : Jet2}
    (hg : ContDiffAt ℝ (2 : ℕ) g z) (i j : Fin 4) :
    jet2Partial i (jet2Partial j g) z = jet2Partial j (jet2Partial i g) z := by
  have step : ∀ a b : Fin 4, jet2Partial a (jet2Partial b g) z =
      (fderiv ℝ (fderiv ℝ g) z (Pi.single a 1)) (Pi.single b 1) := by
    intro a b
    have hcd_b : ContDiffAt ℝ (1 : ℕ) (jet2Partial b g) z :=
      contDiffAt_jet2Partial_nat (k := 1) hg b
    have hd_b : DifferentiableAt ℝ (jet2Partial b g) z := hcd_b.differentiableAt (by decide)
    rw [jet2Partial_eq_fderiv_pt hd_b a]
    obtain ⟨U, hU, hgon⟩ := hg.contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
    obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp hU
    have hev : jet2Partial b g =ᶠ[𝓝 z] fun y ↦ fderiv ℝ g y (Pi.single b 1) := by
      filter_upwards [hVopen.mem_nhds hzV] with y hy
      exact jet2Partial_eq_fderiv_pt
        (((hgon.mono hVsub).contDiffAt (hVopen.mem_nhds hy)).differentiableAt (by decide)) b
    rw [hev.fderiv_eq]
    have hfd_d : DifferentiableAt ℝ (fderiv ℝ g) z :=
      (hg.fderiv_right_succ (n := (1 : ℕ))).differentiableAt (by decide)
    let ev : (Jet2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)
    have hcomp : fderiv ℝ (⇑ev ∘ fderiv ℝ g) z = ev.comp (fderiv ℝ (fderiv ℝ g) z) :=
      (ev.hasFDerivAt.comp z hfd_d.hasFDerivAt).fderiv
    change (fderiv ℝ (⇑ev ∘ fderiv ℝ g) z) (Pi.single a 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply]
    rfl
  rw [step i j, step j i]
  exact (hg.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-- Equality of mixed second coordinate partial derivatives on `Jet2`. -/
theorem jet2Partial_commute {g : Jet2 → ℝ} {z : Jet2} (hg : ContDiffAt ℝ ∞ g z) (i j : Fin 4) :
    jet2Partial i (jet2Partial j g) z = jet2Partial j (jet2Partial i g) z :=
  jet2Partial_commute_two (contDiffAt_infty.mp hg 2) i j

private theorem jet2Partial_totalDeriv_two {f g : Jet2 → ℝ} {z : Jet2}
    (hf : DifferentiableAt ℝ f z) (hg : ContDiffAt ℝ (2 : ℕ) g z) (i : Fin 4) :
    jet2Partial i (totalDeriv f g) z =
      totalDeriv f (jet2Partial i g) z +
      (if i = 2 then partialU g z else 0) +
      (if i = 3 then partialP g z else 0) +
      jet2Partial i f z * partialQ g z := by
  have hpart : ∀ k : Fin 4, DifferentiableAt ℝ (jet2Partial k g) z :=
    fun k ↦ (contDiffAt_jet2Partial_nat (k := 1) hg k).differentiableAt (by decide)
  have heq : totalDeriv f g = fun y ↦
      jet2Partial 0 g y + y 2 * jet2Partial 1 g y + y 3 * jet2Partial 2 g y +
        f y * jet2Partial 3 g y := by
    funext y
    rw [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def, pCoord_def,
      qCoord_def]
  have hp2 : DifferentiableAt ℝ (fun y : Jet2 ↦ y 2) z := (differentiable_apply 2).differentiableAt
  have hp3 : DifferentiableAt ℝ (fun y : Jet2 ↦ y 3) z := (differentiable_apply 3).differentiableAt
  rw [heq,
    jet2Partial_add (diffAt_partial (((hpart 0).fun_add (hp2.fun_mul (hpart 1))).fun_add
      (hp3.fun_mul (hpart 2))) i) (diffAt_partial (hf.fun_mul (hpart 3)) i),
    jet2Partial_add (diffAt_partial ((hpart 0).fun_add (hp2.fun_mul (hpart 1))) i)
      (diffAt_partial (hp3.fun_mul (hpart 2)) i),
    jet2Partial_add (diffAt_partial (hpart 0) i) (diffAt_partial (hp2.fun_mul (hpart 1)) i),
    jet2Partial_mul (diffAt_partial hp2 i) (diffAt_partial (hpart 1) i),
    jet2Partial_mul (diffAt_partial hp3 i) (diffAt_partial (hpart 2) i),
    jet2Partial_mul (diffAt_partial hf i) (diffAt_partial (hpart 3) i)]
  have h2coord : jet2Partial i (fun y : Jet2 ↦ y 2) z = if i = 2 then 1 else 0 := by
    by_cases hi : i = 2
    · subst hi; simp
    · simp [hi, jet2Partial_coord_of_ne (Ne.symm hi)]
  have h3coord : jet2Partial i (fun y : Jet2 ↦ y 3) z = if i = 3 then 1 else 0 := by
    by_cases hi : i = 3
    · subst hi; simp
    · simp [hi, jet2Partial_coord_of_ne (Ne.symm hi)]
  rw [h2coord, h3coord, jet2Partial_commute_two hg i 0, jet2Partial_commute_two hg i 1,
    jet2Partial_commute_two hg i 2, jet2Partial_commute_two hg i 3]
  simp only [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def, pCoord_def,
    qCoord_def]
  by_cases hi2 : i = 2 <;> by_cases hi3 : i = 3 <;> simp [hi2, hi3] <;> ring

/-- Finite-order commutator `[∂_p, D̂_x] g = ∂_u g + f_p ∂_q g`. -/
theorem partialP_totalDeriv_two {f g : Jet2 → ℝ} {z : Jet2}
    (hf : DifferentiableAt ℝ f z) (hg : ContDiffAt ℝ (2 : ℕ) g z) :
    partialP (totalDeriv f g) z =
      totalDeriv f (partialP g) z + partialU g z + partialP f z * partialQ g z := by
  have hp : jet2Partial 2 g = partialP g := by funext y; rw [partialP_def]
  have hpf : jet2Partial 2 f z = partialP f z := by rw [partialP_def]
  rw [partialP_def, jet2Partial_totalDeriv_two hf hg 2, hp, hpf]
  simp

/-- Finite-order commutator `[∂_q, D̂_x] g = ∂_p g + f_q ∂_q g`. -/
theorem partialQ_totalDeriv_two {f g : Jet2 → ℝ} {z : Jet2}
    (hf : DifferentiableAt ℝ f z) (hg : ContDiffAt ℝ (2 : ℕ) g z) :
    partialQ (totalDeriv f g) z =
      totalDeriv f (partialQ g) z + partialP g z + partialQ f z * partialQ g z := by
  have hq : jet2Partial 3 g = partialQ g := by funext y; rw [partialQ_def]
  have hqf : jet2Partial 3 f z = partialQ f z := by rw [partialQ_def]
  rw [partialQ_def, jet2Partial_totalDeriv_two hf hg 3, hq, hqf]
  simp

/-- Commutator `[∂_p, D̂_x] g = ∂_u g + f_p ∂_q g`. -/
theorem partialP_totalDeriv {f g : Jet2 → ℝ} {z : Jet2}
    (hf : DifferentiableAt ℝ f z) (hg : ContDiffAt ℝ ∞ g z) :
    partialP (totalDeriv f g) z =
      totalDeriv f (partialP g) z + partialU g z + partialP f z * partialQ g z :=
  partialP_totalDeriv_two hf (contDiffAt_infty.mp hg 2)

/-- Commutator `[∂_q, D̂_x] g = ∂_p g + f_q ∂_q g`. -/
theorem partialQ_totalDeriv {f g : Jet2 → ℝ} {z : Jet2}
    (hf : DifferentiableAt ℝ f z) (hg : ContDiffAt ℝ ∞ g z) :
    partialQ (totalDeriv f g) z =
      totalDeriv f (partialQ g) z + partialP g z + partialQ f z * partialQ g z :=
  partialQ_totalDeriv_two hf (contDiffAt_infty.mp hg 2)

/-! ### 2. Arbitrary-`f` relative invariant identities -/

/-- Exact identity $\hat{D}_x J_3 = J_3^2 I_5 - \frac{1}{3} I_1 J_3$ when $J_3 \neq 0$. -/
theorem totalDeriv_invJ3_eq {f : Jet2 → ℝ} {z : Jet2} (hj3 : invJ3 f z ≠ 0) :
    totalDeriv f (invJ3 f) z = invJ3 f z ^ 2 * invI5 f z - (1 / 3) * invI1 f z * invJ3 f z := by
  rw [invI5_def]; field_simp; ring

/-- Exact identity $f_q = -I_1$. -/
theorem partialQ_invI1_fderiv {f : Jet2 → ℝ} {z : Jet2} :
    partialQ f z = -invI1 f z := by
  rw [invI1_def]; ring

/-- Exact identity $f_p = -I_2 - \frac{2}{9} I_1^2 - \frac{1}{3} \hat{D}_x I_1$. -/
theorem partialP_f_eq {f : Jet2 → ℝ} {z : Jet2} :
    partialP f z = -invI2 f z - (2 / 9) * invI1 f z ^ 2 - (1 / 3) * totalDeriv f (invI1 f) z := by
  rw [invI2_def]; ring

/-- Exact identity $f_u = -J_3^3 - \frac{1}{3} I_1 I_2 - \frac{1}{2} \hat{D}_x I_2$. -/
theorem partialU_f_eq {f : Jet2 → ℝ} {z : Jet2} :
    partialU f z = -invJ3 f z ^ 3 - (1 / 3) * invI1 f z * invI2 f z -
      (1 / 2) * totalDeriv f (invI2 f) z := by
  rw [invJ3_pow_three, invI3_def]; ring

/-- Exact identity $I_{5_q} = -I_7 / J_3^2$ when $J_3 \neq 0$. -/
theorem partialQ_invI5_eq {f : Jet2 → ℝ} {z : Jet2} (hj3 : invJ3 f z ≠ 0) :
    partialQ (invI5 f) z = -invI7 f z / invJ3 f z ^ 2 := by
  rw [invI7_def]; field_simp

/-- Finite-order arbitrary-`f` identity $I_7 = I_6 + J_{3_p} - \hat{D}_x I_4$. -/
theorem invI7_eq_invI6_add_nat {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) :
    invI7 f z = invI6 f z + partialP (invJ3 f) z - totalDeriv f (invI4 f) z := by
  obtain ⟨h1, _, _, hj3, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  have h1_d : DifferentiableAt ℝ (invI1 f) z := h1.differentiableAt (by decide)
  have hj3_d : DifferentiableAt ℝ (invJ3 f) z := hj3.differentiableAt (by decide)
  have htdj_d : DifferentiableAt ℝ (totalDeriv f (invJ3 f)) z :=
    (contDiffAt_totalDeriv_nat (k := 3) (hf.of_le (by decide)) hj3).differentiableAt (by decide)
  have h5_eq : invI5 f = fun y ↦
      (invI1 f y * invJ3 f y + 3 * totalDeriv f (invJ3 f) y) / (3 * invJ3 f y ^ 2) := by
    funext y; rw [invI5_def]
  have h4_eq : partialQ (invJ3 f) = invI4 f := by funext y; rw [invI4_def]
  have hq_tdj : partialQ (totalDeriv f (invJ3 f)) z =
      totalDeriv f (invI4 f) z + partialP (invJ3 f) z - invI1 f z * invI4 f z := by
    rw [partialQ_totalDeriv_two hf_d (hj3.of_le (by decide)), h4_eq,
      partialQ_invI1_fderiv (f := f) (z := z)]
    ring
  have hnum_d : DifferentiableAt ℝ (fun y ↦ invI1 f y * invJ3 f y +
      3 * totalDeriv f (invJ3 f) y) z :=
    (h1_d.fun_mul hj3_d).fun_add (htdj_d.const_mul 3)
  have hden_d : DifferentiableAt ℝ (fun y ↦ 3 * invJ3 f y ^ 2) z := (hj3_d.fun_pow 2).const_mul 3
  have hq5 : partialQ (invI5 f) z =
      (((partialQ (invI1 f) z * invJ3 f z + invI1 f z * invI4 f z +
        3 * partialQ (totalDeriv f (invJ3 f)) z) * (3 * invJ3 f z ^ 2) -
        (invI1 f z * invJ3 f z + 3 * totalDeriv f (invJ3 f) z) *
        (3 * (2 * invJ3 f z * invI4 f z))) / (3 * invJ3 f z ^ 2) ^ 2) := by
    rw [h5_eq, partialQ_def,
      jet2Partial_div_at hnum_d hden_d (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)),
      jet2Partial_add (diffAt_partial (h1_d.fun_mul hj3_d) 3)
        (diffAt_partial (htdj_d.const_mul 3) 3),
      jet2Partial_mul (diffAt_partial h1_d 3) (diffAt_partial hj3_d 3),
      jet2Partial_const_mul, jet2Partial_const_mul, jet2Partial_pow_at hj3_d 2,
      ← partialQ_def, ← partialQ_def, ← partialQ_def, ← invI4_def]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [invI7_def, hq5, hq_tdj, totalDeriv_invJ3_eq hj3ne, invI6_def]
  field_simp
  ring

/-- Exact arbitrary-`f` identity $I_7 = I_6 + J_{3_p} - \hat{D}_x I_4$ when $I_3 \neq 0$. -/
theorem invI7_eq_invI6_add {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0) :
    invI7 f z = invI6 f z + partialP (invJ3 f) z - totalDeriv f (invI4 f) z :=
  invI7_eq_invI6_add_nat (contDiffAt_infty.mp hf 7) hi3

/-- Finite-order arbitrary-`f` identity $I_{2_q} = \frac{2}{3} I_{1_p} -
\frac{1}{3} \hat{D}_x I_{1_q} - \frac{1}{9} I_1 I_{1_q}$. -/
theorem partialQ_invI2_nat {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) :
    partialQ (invI2 f) z =
      (2 / 3) * partialP (invI1 f) z - (1 / 3) * totalDeriv f (partialQ (invI1 f)) z -
        (1 / 9) * invI1 f z * partialQ (invI1 f) z := by
  obtain ⟨h1, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  have h1_d : DifferentiableAt ℝ (invI1 f) z := h1.differentiableAt (by decide)
  have htd1_d : DifferentiableAt ℝ (totalDeriv f (invI1 f)) z :=
    (contDiffAt_totalDeriv_nat (k := 5) (hf.of_le (by decide)) h1).differentiableAt (by decide)
  have h2_eq : invI2 f = fun y ↦ -(2 / 9) * invI1 f y ^ 2 - partialP f y -
      (1 / 3) * totalDeriv f (invI1 f) y := by
    funext y; rw [invI2_def]
  have hp_d : DifferentiableAt ℝ (partialP f) z :=
    (contDiffAt_jet2Partial_nat (k := 6) hf 2).differentiableAt (by decide)
  have hqp : partialQ (partialP f) z = -partialP (invI1 f) z := by
    have hp_eq : partialP f = jet2Partial 2 f := by funext y; rw [partialP_def]
    rw [partialQ_def, hp_eq, jet2Partial_commute_two (hf.of_le (by decide)) 3 2]
    have hneg : invI1 f = fun y ↦ -jet2Partial 3 f y := by
      funext y; rw [invI1_def, partialQ_def]
    rw [partialP_def, hneg, jet2Partial_neg]
    ring
  rw [h2_eq, partialQ_def,
    jet2Partial_sub (diffAt_partial (((h1_d.fun_pow 2).const_mul (-(2 / 9))).fun_sub hp_d) 3)
      (diffAt_partial (htd1_d.const_mul (1 / 3)) 3),
    jet2Partial_sub (diffAt_partial ((h1_d.fun_pow 2).const_mul (-(2 / 9))) 3)
      (diffAt_partial hp_d 3),
    jet2Partial_const_mul, jet2Partial_const_mul, jet2Partial_pow_at h1_d 2,
    ← partialQ_def, ← partialQ_def, ← partialQ_def, hqp,
    partialQ_totalDeriv_two hf_d (h1.of_le (by decide)),
    partialQ_invI1_fderiv (f := f) (z := z)]
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

/-- Exact arbitrary-`f` identity $I_{2_q} = \frac{2}{3} I_{1_p} - \frac{1}{3} \hat{D}_x I_{1_q}
- \frac{1}{9} I_1 I_{1_q}$. -/
theorem partialQ_invI2 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0) :
    partialQ (invI2 f) z =
      (2 / 3) * partialP (invI1 f) z - (1 / 3) * totalDeriv f (partialQ (invI1 f)) z -
        (1 / 9) * invI1 f z * partialQ (invI1 f) z :=
  partialQ_invI2_nat (contDiffAt_infty.mp hf 7) hi3

/-- Finite-order arbitrary-`f` identity $I_{10} = -I_4 I_{11} + J_3 (I_{4_u} - I_{7_p})$. -/
theorem invI10_eq_nat {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) :
    invI10 f z =
      -invI4 f z * invI11 f z + invJ3 f z * (partialU (invI4 f) z - partialP (invI7 f) z) := by
  obtain ⟨_, _, _, hj3, h4, _, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hu43 : partialU (fun y ↦ invI4 f y / invJ3 f y) z =
      (partialU (invI4 f) z * invJ3 f z - invI4 f z * partialU (invJ3 f) z) / invJ3 f z ^ 2 := by
    rw [partialU_def, jet2Partial_div_at (h4.differentiableAt (by decide))
      (hj3.differentiableAt (by decide)) hj3ne, partialU_def, partialU_def]
  rw [invI10_def, hu43, invI11_def]
  field_simp
  ring

/-- Exact arbitrary-`f` identity $I_{10} = -I_4 I_{11} + J_3 (I_{4_u} - I_{7_p})$. -/
theorem invI10_eq {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0) :
    invI10 f z =
      -invI4 f z * invI11 f z + invJ3 f z * (partialU (invI4 f) z - partialP (invI7 f) z) :=
  invI10_eq_nat (contDiffAt_infty.mp hf 7) hi3

/-- Finite-order arbitrary-`f` identity $I_{7_q} = I_{6_q} - \hat{D}_x I_8 + I_1 I_8$. -/
theorem partialQ_invI7_eq_nat {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) :
    partialQ (invI7 f) z =
      partialQ (invI6 f) z - totalDeriv f (invI8 f) z + invI1 f z * invI8 f z := by
  obtain ⟨_, _, h3, hj3, h4, _, h6, _, h8, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  have h3_c : ContinuousAt (invI3 f) z := h3.continuousAt
  have hev : invI7 f =ᶠ[𝓝 z] fun y ↦
      invI6 f y + partialP (invJ3 f) y - totalDeriv f (invI4 f) y := by
    have hfev := hf.eventually (by simp)
    filter_upwards [hfev, h3_c.eventually_ne hi3] with y hyf hy3
    exact invI7_eq_invI6_add_nat hyf hy3
  have hpj3 : ContDiffAt ℝ (3 : ℕ) (partialP (invJ3 f)) z :=
    contDiffAt_jet2Partial_nat (k := 3) hj3 2
  have htd4 : ContDiffAt ℝ (2 : ℕ) (totalDeriv f (invI4 f)) z :=
    contDiffAt_totalDeriv_nat (k := 2) (hf.of_le (by decide)) h4
  have hqpj : partialQ (partialP (invJ3 f)) z = partialP (invI4 f) z := by
    have hp_eq : partialP (invJ3 f) = jet2Partial 2 (invJ3 f) := by
      funext y; rw [partialP_def]
    have hq_eq : jet2Partial 3 (invJ3 f) = invI4 f := by
      funext y; rw [invI4_def, partialQ_def]
    rw [partialQ_def, hp_eq, jet2Partial_commute_two (hj3.of_le (by decide)) 3 2,
      hq_eq, partialP_def]
  have h8_eq : partialQ (invI4 f) = invI8 f := by funext y; rw [invI8_def]
  rw [partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hev,
    jet2Partial_sub (diffAt_partial ((h6.differentiableAt (by decide)).fun_add
      (hpj3.differentiableAt (by decide))) 3)
      (diffAt_partial (htd4.differentiableAt (by decide)) 3),
    jet2Partial_add (diffAt_partial (h6.differentiableAt (by decide)) 3)
      (diffAt_partial (hpj3.differentiableAt (by decide)) 3),
    ← partialQ_def, ← partialQ_def, ← partialQ_def, hqpj,
    partialQ_totalDeriv_two hf_d (h4.of_le (by decide)), h8_eq,
    partialQ_invI1_fderiv (f := f) (z := z)]
  ring

/-- Exact arbitrary-`f` identity $I_{7_q} = I_{6_q} - \hat{D}_x I_8 + I_1 I_8$. -/
theorem partialQ_invI7_eq {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0) :
    partialQ (invI7 f) z =
      partialQ (invI6 f) z - totalDeriv f (invI8 f) z + invI1 f z * invI8 f z :=
  partialQ_invI7_eq_nat (contDiffAt_infty.mp hf 7) hi3

end Papers.arxiv_2605_06704
