module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Teplinsky, "Linear-fractional
   rotational interval exchange transformations", arXiv:2609.40261,
   https://arxiv.org/abs/2609.40261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40261.NodalDuality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Break Verification and Khanin–Teplinsky Duality ($N = 1$)

This module formalizes Section 6.1 of Teplinsky (`arXiv:2609.40261`), verifying that for $N = 1$ on
`Fin 2` (`0 = α`, `1 = ω`) with rotational scheme `fin2ExchangeScheme` and stationary break label
`1`, the nodal-array commuting-collection duality of Section 4 coincides with the Khanin–Teplinsky
parameter-space involution up to linear coordinate renormalization and fixed-endpoint transfer under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.singleBreakNu`,
  `Papers.arxiv_2609_40261.IsAdmissibleSingleBreakParams`,
  `Papers.arxiv_2609_40261.singleBreakPair`,
  `Papers.arxiv_2609_40261.singleBreakPair_commutation`,
  `Papers.arxiv_2609_40261.isCommutingCollection_singleBreakPair`.
* Nodal evaluations `nodalArray_singleBreakPair_{one_c1,zero_c2,zero_c1,one_c4,one_c2,zero_c3}`,
  `nodalArray_singleBreakPair_{one_c3,zero_c4}`,
  `Papers.arxiv_2609_40261.dualCommutingCollection_singleBreakPair_zero_eq_transpose_inv`,
  `Papers.arxiv_2609_40261.dualCommutingCollection_singleBreakPair_one_eq_transpose`,
  `Papers.arxiv_2609_40261.dualCommutingCollection_singleBreakPair_zero`,
  `Papers.arxiv_2609_40261.dualCommutingCollection_singleBreakPair_one`,
  `Papers.arxiv_2609_40261.dual_singleBreakPair_commutation`.
* `Papers.arxiv_2609_40261.khaninTeplinskyInv`,
  `Papers.arxiv_2609_40261.khaninTeplinskyInv_involutive`,
  `Papers.arxiv_2609_40261.IsAdmissibleSingleBreakParams.khaninTeplinskyInv`,
  `Papers.arxiv_2609_40261.khaninTeplinskyDualPair`,
  `Papers.arxiv_2609_40261.khaninTeplinskyDualPair_eq_singleBreakPair_inv`,
  `Papers.arxiv_2609_40261.khaninTeplinskyDualPair_commutation`,
  `Papers.arxiv_2609_40261.khaninTeplinskyDualPair_zero_eq_conj`,
  `Papers.arxiv_2609_40261.khaninTeplinskyDualPair_one_eq_conj`,
  `Papers.arxiv_2609_40261.toPGL_khaninTeplinskyDualPair_zero`,
  `Papers.arxiv_2609_40261.toPGL_khaninTeplinskyDualPair_one`.
* `Papers.arxiv_2609_40261.isStationaryLFRealization_singleBreakBenchmark`,
  `Papers.arxiv_2609_40261.singleBreakBenchmark_nonAffine_and_inv`.

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Section 6, Subsection 6.1
  (`\label{sect:verification}`, lines 1635--1706), `\eqref{eq:N=1}`, `\eqref{eq:N=1:commuting}`,
  and `\eqref{eq:N=1:Inv}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics Matrix
open scoped MatrixGroups OnePoint

/-! ### 1. Single-break parameters, break size, and commuting pair (`\eqref{eq:N=1}`) -/

section SingleBreakPair

/-- Constant break-size assignment `ν ≡ c ^ 2` on the two-letter alphabet `Fin 2`. -/
@[expose] def singleBreakNu (c : ℝ) : Fin 2 → ℝ := fun _ ↦ c ^ 2

theorem singleBreakNu_def (c : ℝ) : singleBreakNu c = fun _ ↦ c ^ 2 := rfl
@[simp] theorem singleBreakNu_apply (c : ℝ) (i : Fin 2) : singleBreakNu c i = c ^ 2 := rfl
@[simp] theorem singleBreakNu_inv (c : ℝ) : singleBreakNu c⁻¹ = fun _ ↦ (c ^ 2)⁻¹ := by
  funext _; simp [inv_pow]
theorem singleBreakNu_one_div (c : ℝ) : singleBreakNu (1 / c) = fun _ ↦ (c ^ 2)⁻¹ := by simp

theorem isPositiveBreakSizes_singleBreakNu {c : ℝ} (hc : c ≠ 0) :
    IsPositiveBreakSizes ({1} : Set (Fin 2)) (singleBreakNu c) := fun _ _ ↦ sq_pos_of_ne_zero hc

private lemma isCommutingCollection_fin2_of_mul {c : ℝ} (hc : c ≠ 0) {F : Fin 2 → PSL(2, ℝ)}
    (hmul : F 0 * (F 1 * ProjectiveSpecialLinearGroup.scaleDiag (c ^ 2) (sq_pos_of_ne_zero hc)) =
      F 1 * F 0) :
    IsCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c) F := by
  refine ⟨isPositiveBreakSizes_singleBreakNu hc, fun z ↦ ?_⟩
  have hz : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin2ExchangeScheme)) (1, .b) =
      z := (congrArg (fun ω ↦ Quotient.mk _ (ω, IRSide.b)) (Set.mem_singleton_iff.mp
        (dualCycleStationary_mem isSpecialRotationalScheme_fin2ExchangeScheme z))).symm.trans
      (dualCycleStationary_mk isSpecialRotationalScheme_fin2ExchangeScheme z)
  have hbot : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin2ExchangeScheme)) (0, .e) =
      z := (Quotient.sound (⟨1, rfl⟩ :
        (dualIRScheme fin2ExchangeScheme).SameCycle (0, .e) (1, .b))).trans hz
  have hzc := isTwoArcIRScheme_dual_fin2ExchangeScheme z
  rw [cycleTopArc_eq_pair (β := 0) hzc hz rfl rfl rfl,
    cycleBotArc_eq_pair (β := 1) hzc hbot rfl rfl rfl, chainComp_pair, chainComp_pair,
    adjustedFunc_of_notMem F (by simp), adjustedFunc_of_mem F (by simp) (sq_pos_of_ne_zero hc)]
  exact hmul

/-- Admissibility conditions on real single-break parameters `(a, v, c)` ensuring `c ≠ 0`, `c ≠ 1`
and positive determinants in `GL(2, ℝ)⁺` for `\eqref{eq:N=1}`. -/
@[expose] def IsAdmissibleSingleBreakParams (a v c : ℝ) : Prop :=
  c ≠ 0 ∧ c ≠ 1 ∧ 0 < c + a * v ∧ 0 < a * c * (a + v + 1 - c)

theorem isAdmissibleSingleBreakParams_def (a v c : ℝ) :
    IsAdmissibleSingleBreakParams a v c =
      (c ≠ 0 ∧ c ≠ 1 ∧ 0 < c + a * v ∧ 0 < a * c * (a + v + 1 - c)) := rfl
theorem isAdmissibleSingleBreakParams_iff (a v c : ℝ) :
    IsAdmissibleSingleBreakParams a v c ↔
      c ≠ 0 ∧ c ≠ 1 ∧ 0 < c + a * v ∧ 0 < a * c * (a + v + 1 - c) := Iff.rfl

section ParamProjections
variable {a v c : ℝ}

theorem IsAdmissibleSingleBreakParams.c_ne_zero (hp : IsAdmissibleSingleBreakParams a v c) :
    c ≠ 0 := hp.1
theorem IsAdmissibleSingleBreakParams.c_ne_one (hp : IsAdmissibleSingleBreakParams a v c) :
    c ≠ 1 := hp.2.1
theorem IsAdmissibleSingleBreakParams.add_mul_pos (hp : IsAdmissibleSingleBreakParams a v c) :
    0 < c + a * v := hp.2.2.1
theorem IsAdmissibleSingleBreakParams.mul_pos_omega (hp : IsAdmissibleSingleBreakParams a v c) :
    0 < a * c * (a + v + 1 - c) := hp.2.2.2
theorem IsAdmissibleSingleBreakParams.sq_c_pos (hp : IsAdmissibleSingleBreakParams a v c) :
    0 < c ^ 2 := sq_pos_of_ne_zero hp.1
theorem IsAdmissibleSingleBreakParams.a_ne_zero (hp : IsAdmissibleSingleBreakParams a v c) :
    a ≠ 0 := fun ha ↦ by have h := hp.2.2.2; simp [ha] at h
theorem IsAdmissibleSingleBreakParams.det_alpha_pos (hp : IsAdmissibleSingleBreakParams a v c) :
    0 < c * 1 - a * (-v) := by linarith [hp.2.2.1]
theorem IsAdmissibleSingleBreakParams.det_omega_pos (hp : IsAdmissibleSingleBreakParams a v c) :
    0 < a * (a * c) - (-a * c) * (v + 1 - c) := by
  linarith [hp.2.2.2, show a * (a * c) - (-a * c) * (v + 1 - c) = a * c * (a + v + 1 - c) by ring]
theorem IsAdmissibleSingleBreakParams.det_dual_alpha_pos
    (hp : IsAdmissibleSingleBreakParams a v c) : 0 < a * (a * c) - c * (c - v - 1) * a := by
  linarith [hp.2.2.2, show a * (a * c) - c * (c - v - 1) * a = a * c * (a + v + 1 - c) by ring]
theorem IsAdmissibleSingleBreakParams.det_dual_omega_pos
    (hp : IsAdmissibleSingleBreakParams a v c) : 0 < c * c ^ 2 - (-v * c ^ 2) * a := by
  linarith [mul_pos hp.sq_c_pos hp.2.2.1,
    show c * c ^ 2 - (-v * c ^ 2) * a = c ^ 2 * (c + a * v) by ring]
theorem IsAdmissibleSingleBreakParams.det_kt_alpha_pos
    (hp : IsAdmissibleSingleBreakParams a v c) (hv : v ≠ 0) :
    0 < a * v * (a * v * c) - c * (c - v - 1) * (a * v ^ 2) := by
  linarith [mul_pos (sq_pos_of_ne_zero hv) hp.2.2.2,
    show a * v * (a * v * c) - c * (c - v - 1) * (a * v ^ 2) =
      v ^ 2 * (a * c * (a + v + 1 - c)) by ring]
theorem IsAdmissibleSingleBreakParams.det_kt_omega_pos (hp : IsAdmissibleSingleBreakParams a v c) :
    0 < c * 1 - (-1) * (a * v) := by linarith [hp.2.2.1]

end ParamProjections

/-- The single-break linear-fractional commuting pair $(F_\alpha, F_\omega)$ of `\eqref{eq:N=1}` on
`Fin 2` (`0 = α`, `1 = ω`). -/
@[expose] noncomputable def singleBreakPair (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) : Fin 2 → PSL(2, ℝ)
  | 0 => glPosToPSL2R (GeneralLinearGroup.ofEntries c a (-v) 1 hp.det_alpha_pos)
  | 1 => glPosToPSL2R
      (GeneralLinearGroup.ofEntries a (-a * c) (v + 1 - c) (a * c) hp.det_omega_pos)

theorem singleBreakPair_def (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) (i : Fin 2) :
    singleBreakPair a v c hp i = match i with
      | 0 => glPosToPSL2R (GeneralLinearGroup.ofEntries c a (-v) 1 hp.det_alpha_pos)
      | 1 => glPosToPSL2R
          (GeneralLinearGroup.ofEntries a (-a * c) (v + 1 - c) (a * c) hp.det_omega_pos) := rfl
@[simp] theorem singleBreakPair_zero (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    singleBreakPair a v c hp 0 =
      glPosToPSL2R (GeneralLinearGroup.ofEntries c a (-v) 1 hp.det_alpha_pos) := rfl
@[simp] theorem singleBreakPair_one (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    singleBreakPair a v c hp 1 = glPosToPSL2R
      (GeneralLinearGroup.ofEntries a (-a * c) (v + 1 - c) (a * c) hp.det_omega_pos) := rfl

/-- **Commutation relation `\eqref{eq:N=1:commuting}`:**
$F_\alpha \circ F_\omega \circ c^2 \mathrm{Id} = F_\omega \circ F_\alpha$ in $\mathrm{PSL}(2,
\mathbb{R})$. -/
theorem singleBreakPair_commutation (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    singleBreakPair a v c hp 0 *
        (singleBreakPair a v c hp 1 * ProjectiveSpecialLinearGroup.scaleDiag (c ^ 2) hp.sq_c_pos) =
      singleBreakPair a v c hp 1 * singleBreakPair a v c hp 0 := by
  rw [singleBreakPair_zero, singleBreakPair_one, ProjectiveSpecialLinearGroup.scaleDiag_def,
    ← map_mul, ← map_mul, ← map_mul]
  refine glPosToPSL2R_eq_of_coe_eq_smul hp.c_ne_zero ?_
  ext i j
  simp only [Subgroup.coe_mul, Units.val_mul, GeneralLinearGroup.glPosScaleDiag_def,
    GeneralLinearGroup.coe_ofEntries, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> (dsimp; ring)

/-- `singleBreakPair a v c hp` is a commuting collection for `(fin2ExchangeScheme, {1})` with break
size `singleBreakNu c`. -/
theorem isCommutingCollection_singleBreakPair (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) :
    IsCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) :=
  isCommutingCollection_fin2_of_mul hp.c_ne_zero (singleBreakPair_commutation a v c hp)

end SingleBreakPair

/-! ### 2. Explicit 8 nodal functions and dual commuting pair (`LF_eng.tex:1659–1677`) -/

section NodalAndDualPair

private lemma isNodalArray_singleBreakPair (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    IsNodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c) (singleBreakPair a v c hp)
      (nodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
        (singleBreakPair a v c hp)) :=
  isNodalArray_nodalArray isSpecialRotationalScheme_fin2ExchangeScheme
    (isCommutingCollection_singleBreakPair a v c hp)

/-- Nodal evaluation $\Phi_{1\omega} = c^2 \mathrm{Id}$. -/
theorem nodalArray_singleBreakPair_one_c1 (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    nodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 1 .c1 =
      ProjectiveSpecialLinearGroup.scaleDiag (c ^ 2) hp.sq_c_pos :=
  (isNodalArray_singleBreakPair a v c hp).2.1 1 (Set.mem_singleton 1) hp.sq_c_pos

/-- Nodal evaluation $\Phi_{2\alpha} = \mathrm{Id}$. -/
theorem nodalArray_singleBreakPair_zero_c2 (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    nodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 0 .c2 = 1 :=
  (isNodalArray_singleBreakPair a v c hp).2.2.1 1 (Set.mem_singleton 1)

/-- Nodal evaluation $\Phi_{4\omega} = F_\omega \circ c^2 \mathrm{Id}$. -/
theorem nodalArray_singleBreakPair_one_c4 (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    nodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 1 .c4 =
      singleBreakPair a v c hp 1 * ProjectiveSpecialLinearGroup.scaleDiag (c ^ 2) hp.sq_c_pos := by
  rw [((isNodalArray_singleBreakPair a v c hp).2.2.2.2 1).1, nodalArray_singleBreakPair_one_c1]

/-- Nodal evaluation $\Phi_{1\alpha} = F_\omega \circ c^2 \mathrm{Id}$ ($= \Phi_{4\omega}$). -/
theorem nodalArray_singleBreakPair_zero_c1 (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    nodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 0 .c1 =
      singleBreakPair a v c hp 1 * ProjectiveSpecialLinearGroup.scaleDiag (c ^ 2) hp.sq_c_pos :=
  ((isNodalArray_singleBreakPair a v c hp).2.2.2.1 (0, .c1) (by simp)).symm.trans
    (nodalArray_singleBreakPair_one_c4 a v c hp)

/-- Nodal evaluation $\Phi_{3\alpha} = F_\alpha$. -/
theorem nodalArray_singleBreakPair_zero_c3 (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    nodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 0 .c3 = singleBreakPair a v c hp 0 := by
  rw [((isNodalArray_singleBreakPair a v c hp).2.2.2.2 0).2, nodalArray_singleBreakPair_zero_c2,
    mul_one]

/-- Nodal evaluation $\Phi_{2\omega} = F_\alpha$ ($= \Phi_{3\alpha}$). -/
theorem nodalArray_singleBreakPair_one_c2 (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    nodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 1 .c2 = singleBreakPair a v c hp 0 :=
  ((isNodalArray_singleBreakPair a v c hp).2.2.2.1 (0, .c3)
    (not_isStationaryNode_c3 _ _ 0)).trans (nodalArray_singleBreakPair_zero_c3 a v c hp)

/-- Nodal evaluation $\Phi_{3\omega} = F_\omega \circ F_\alpha$. -/
theorem nodalArray_singleBreakPair_one_c3 (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    nodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 1 .c3 =
      singleBreakPair a v c hp 1 * singleBreakPair a v c hp 0 := by
  rw [((isNodalArray_singleBreakPair a v c hp).2.2.2.2 1).2, nodalArray_singleBreakPair_one_c2]

/-- Nodal evaluation $\Phi_{4\alpha} = F_\alpha \circ F_\omega \circ c^2 \mathrm{Id}$. -/
theorem nodalArray_singleBreakPair_zero_c4 (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    nodalArray fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 0 .c4 =
      singleBreakPair a v c hp 0 *
        (singleBreakPair a v c hp 1 *
          ProjectiveSpecialLinearGroup.scaleDiag (c ^ 2) hp.sq_c_pos) := by
  rw [((isNodalArray_singleBreakPair a v c hp).2.2.2.2 0).1, nodalArray_singleBreakPair_zero_c1]

/-- Structural formula $F^*_\alpha = (F_\omega^\intercal)^{-1} \circ c^{-2} \mathrm{Id}$
(`LF_eng.tex:1665`). -/
theorem dualCommutingCollection_singleBreakPair_zero_eq_transpose_inv (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) :
    dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 0 = ((singleBreakPair a v c hp 1).transpose)⁻¹ *
        ProjectiveSpecialLinearGroup.scaleDiag ((c ^ 2)⁻¹) (inv_pos.mpr hp.sq_c_pos) := by
  rw [dualCommutingCollection_def, collectionOfNodalArray_dualNodalArray_apply,
    nodalArray_singleBreakPair_zero_c1, nodalArray_singleBreakPair_zero_c2, mul_one,
    _root_.mul_inv_rev, ProjectiveSpecialLinearGroup.scaleDiag_inv,
    ProjectiveSpecialLinearGroup.transpose_mul, ProjectiveSpecialLinearGroup.transpose_inv,
    ProjectiveSpecialLinearGroup.scaleDiag_transpose]

/-- Structural formula $F^*_\omega = F_\alpha^\intercal \circ c^{-2} \mathrm{Id}$
(`LF_eng.tex:1665`). -/
theorem dualCommutingCollection_singleBreakPair_one_eq_transpose (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) :
    dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 1 = (singleBreakPair a v c hp 0).transpose *
        ProjectiveSpecialLinearGroup.scaleDiag ((c ^ 2)⁻¹) (inv_pos.mpr hp.sq_c_pos) := by
  rw [dualCommutingCollection_def, collectionOfNodalArray_dualNodalArray_apply,
    nodalArray_singleBreakPair_one_c1, nodalArray_singleBreakPair_one_c2,
    ProjectiveSpecialLinearGroup.scaleDiag_inv, ProjectiveSpecialLinearGroup.transpose_mul,
    ProjectiveSpecialLinearGroup.scaleDiag_transpose]

/-- Explicit matrix formula for $F^*_\alpha$ (`LF_eng.tex:1667–1669`). -/
theorem dualCommutingCollection_singleBreakPair_zero (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) :
    dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 0 = glPosToPSL2R
        (GeneralLinearGroup.ofEntries a (c * (c - v - 1)) a (a * c) hp.det_dual_alpha_pos) := by
  have hc := hp.c_ne_zero
  rw [dualCommutingCollection_singleBreakPair_zero_eq_transpose_inv, singleBreakPair_one,
    GeneralLinearGroup.glPosToPSL2R_ofEntries_transpose, inv_mul_eq_iff_eq_mul,
    ProjectiveSpecialLinearGroup.scaleDiag_def, ← map_mul]
  refine (glPosToPSL2R_eq_of_coe_eq_smul (r := a * c ^ 2 * (a + v + 1 - c)) (by
    rw [show a * c ^ 2 * (a + v + 1 - c) = c * (a * c * (a + v + 1 - c)) by ring]
    exact mul_ne_zero hc hp.mul_pos_omega.ne') ?_).symm
  ext i j
  simp only [Subgroup.coe_mul, Units.val_mul, GeneralLinearGroup.glPosScaleDiag_def,
    GeneralLinearGroup.coe_ofEntries, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> (dsimp; field_simp [hc]; ring)

/-- Explicit matrix formula for $F^*_\omega$ (`LF_eng.tex:1670–1672`). -/
theorem dualCommutingCollection_singleBreakPair_one (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) :
    dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
      (singleBreakPair a v c hp) 1 = glPosToPSL2R
        (GeneralLinearGroup.ofEntries c (-v * c ^ 2) a (c ^ 2) hp.det_dual_omega_pos) := by
  have hc := hp.c_ne_zero
  rw [dualCommutingCollection_singleBreakPair_one_eq_transpose, singleBreakPair_zero,
    GeneralLinearGroup.glPosToPSL2R_ofEntries_transpose, ProjectiveSpecialLinearGroup.scaleDiag_def,
    ← map_mul]
  refine glPosToPSL2R_eq_of_coe_eq_smul (inv_ne_zero (pow_ne_zero 2 hc)) ?_
  ext i j
  simp only [Subgroup.coe_mul, Units.val_mul, GeneralLinearGroup.glPosScaleDiag_def,
    GeneralLinearGroup.coe_ofEntries, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> (dsimp; field_simp [hc]; ring)

/-- The dual pair `F*` is a commuting collection on `dualIRScheme fin2ExchangeScheme` with break
size `singleBreakNu c`. -/
theorem isCommutingCollection_dual_singleBreakPair (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) :
    IsCommutingCollection (dualIRScheme fin2ExchangeScheme) ({1} : Set (Fin 2)) (singleBreakNu c)
      (dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
        (singleBreakPair a v c hp)) :=
  isCommutingCollection_dualCommutingCollection isSpecialRotationalScheme_fin2ExchangeScheme
    (isCommutingCollection_singleBreakPair a v c hp)

/-- **Dual commutation relation (`LF_eng.tex:1676`):**
$F^*_\omega \circ c^2 \mathrm{Id} \circ F^*_\alpha = F^*_\alpha \circ F^*_\omega$. -/
theorem dual_singleBreakPair_commutation (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c) :
    dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
        (singleBreakPair a v c hp) 1 * ProjectiveSpecialLinearGroup.scaleDiag (c ^ 2) hp.sq_c_pos *
      dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
        (singleBreakPair a v c hp) 0 =
    dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
        (singleBreakPair a v c hp) 0 *
      dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
        (singleBreakPair a v c hp) 1 := by
  have hdual := isCommutingCollection_dual_singleBreakPair a v c hp
  rw [isCommutingCollection_iff, dualIRScheme_dualIRScheme] at hdual
  have hcomm := hdual.2 (Quotient.mk (Equiv.Perm.SameCycle.setoid fin2ExchangeScheme) (0, .b))
  have hc := isTwoArcIRScheme_fin2ExchangeScheme
    (Quotient.mk (Equiv.Perm.SameCycle.setoid fin2ExchangeScheme) (0, .b))
  have hbot : Quotient.mk (Equiv.Perm.SameCycle.setoid fin2ExchangeScheme) (1, .e) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid fin2ExchangeScheme) (0, .b) :=
    Quotient.sound (⟨1, rfl⟩ : fin2ExchangeScheme.SameCycle (1, .e) (0, .b))
  rw [cycleTopArc_eq_pair (β := 1) hc rfl rfl rfl rfl,
    cycleBotArc_eq_pair (β := 0) hc hbot rfl rfl rfl, chainComp_pair, chainComp_pair,
    adjustedFunc_of_mem (ν := singleBreakNu c) _ (by simp) hp.sq_c_pos,
    adjustedFunc_of_notMem _ (by simp)] at hcomm
  exact hcomm

end NodalAndDualPair

/-! ### 3. Khanin–Teplinsky involution `\eqref{eq:N=1:Inv}` and coordinate renormalization -/

section KhaninTeplinsky

/-- The Khanin–Teplinsky parameter-space involution `\eqref{eq:N=1:Inv}`:
$\mathrm{Inv}(a, v, c) = \bigl(\frac{c - v - 1}{a v}, -\frac{v}{c}, \frac{1}{c}\bigr)$. -/
@[expose] noncomputable def khaninTeplinskyInv (a v c : ℝ) : ℝ × ℝ × ℝ :=
  ((c - v - 1) / (a * v), -v / c, 1 / c)

theorem khaninTeplinskyInv_def (a v c : ℝ) :
    khaninTeplinskyInv a v c = ((c - v - 1) / (a * v), -v / c, 1 / c) := rfl
@[simp] theorem khaninTeplinskyInv_fst (a v c : ℝ) :
    (khaninTeplinskyInv a v c).1 = (c - v - 1) / (a * v) := rfl
@[simp] theorem khaninTeplinskyInv_snd_fst (a v c : ℝ) :
    (khaninTeplinskyInv a v c).2.1 = -v / c := rfl
@[simp] theorem khaninTeplinskyInv_snd_snd (a v c : ℝ) :
    (khaninTeplinskyInv a v c).2.2 = 1 / c := rfl

/-- Applying `khaninTeplinskyInv` twice returns `(a, v, c)` away from its coordinate hyperplanes. -/
theorem khaninTeplinskyInv_involutive {a v c : ℝ} (ha : a ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (hcv : c - v - 1 ≠ 0) :
    khaninTeplinskyInv (khaninTeplinskyInv a v c).1 (khaninTeplinskyInv a v c).2.1
      (khaninTeplinskyInv a v c).2.2 = (a, v, c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [khaninTeplinskyInv_fst,
    khaninTeplinskyInv_snd_fst, khaninTeplinskyInv_snd_snd]
  · field_simp [ha, hv, hc, hcv]; ring
  · field_simp [hc]
  · exact one_div_one_div c

/-- `IsAdmissibleSingleBreakParams` is preserved under `khaninTeplinskyInv` whenever `v ≠ 0` and
`c - v - 1 ≠ 0`. -/
theorem IsAdmissibleSingleBreakParams.khaninTeplinskyInv {a v c : ℝ}
    (hp : IsAdmissibleSingleBreakParams a v c) (hv : v ≠ 0) (hcv : c - v - 1 ≠ 0) :
    IsAdmissibleSingleBreakParams (khaninTeplinskyInv a v c).1 (khaninTeplinskyInv a v c).2.1
      (khaninTeplinskyInv a v c).2.2 := by
  have ha := hp.a_ne_zero; have hc := hp.c_ne_zero
  refine ⟨one_div_ne_zero hc, fun h1 ↦ hp.c_ne_one (by
    rw [khaninTeplinskyInv_snd_snd, one_div, inv_eq_one] at h1; exact h1), ?_, ?_⟩
  · have heq : 1 / c + (c - v - 1) / (a * v) * (-v / c) =
        a * c * (a + v + 1 - c) / (a * c) ^ 2 := by field_simp [ha, hv, hc]; ring
    simpa only [khaninTeplinskyInv_fst, khaninTeplinskyInv_snd_fst, khaninTeplinskyInv_snd_snd,
      heq] using div_pos hp.mul_pos_omega (sq_pos_of_ne_zero (mul_ne_zero ha hc))
  · have heq : (c - v - 1) / (a * v) * (1 / c) *
          ((c - v - 1) / (a * v) + (-v / c) + 1 - 1 / c) =
        (c - v - 1) ^ 2 * (c + a * v) / (a * v * c) ^ 2 := by field_simp [ha, hv, hc]; ring
    simpa only [khaninTeplinskyInv_fst, khaninTeplinskyInv_snd_fst, khaninTeplinskyInv_snd_snd,
      heq] using div_pos (mul_pos (sq_pos_of_ne_zero hcv) hp.add_mul_pos)
        (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero ha hv) hc))

/-- The Khanin–Teplinsky dual commuting pair $(\check F^*_\alpha, \check F^*_\omega)$ of
`LF_eng.tex:1686–1691` on `Fin 2`. -/
@[expose] noncomputable def khaninTeplinskyDualPair (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) (hv : v ≠ 0) : Fin 2 → PSL(2, ℝ)
  | 0 => glPosToPSL2R (GeneralLinearGroup.ofEntries (a * v) (c * (c - v - 1))
      (a * v ^ 2) (a * v * c) (hp.det_kt_alpha_pos hv))
  | 1 => glPosToPSL2R
      (GeneralLinearGroup.ofEntries c (-1) (a * v) 1 hp.det_kt_omega_pos)

theorem khaninTeplinskyDualPair_def (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c)
    (hv : v ≠ 0) (i : Fin 2) :
    khaninTeplinskyDualPair a v c hp hv i = match i with
      | 0 => glPosToPSL2R (GeneralLinearGroup.ofEntries (a * v) (c * (c - v - 1))
          (a * v ^ 2) (a * v * c) (hp.det_kt_alpha_pos hv))
      | 1 => glPosToPSL2R
          (GeneralLinearGroup.ofEntries c (-1) (a * v) 1 hp.det_kt_omega_pos) := rfl
@[simp] theorem khaninTeplinskyDualPair_zero (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c)
    (hv : v ≠ 0) : khaninTeplinskyDualPair a v c hp hv 0 = glPosToPSL2R
      (GeneralLinearGroup.ofEntries (a * v) (c * (c - v - 1)) (a * v ^ 2) (a * v * c)
        (hp.det_kt_alpha_pos hv)) := rfl
@[simp] theorem khaninTeplinskyDualPair_one (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c)
    (hv : v ≠ 0) : khaninTeplinskyDualPair a v c hp hv 1 = glPosToPSL2R
      (GeneralLinearGroup.ofEntries c (-1) (a * v) 1 hp.det_kt_omega_pos) := rfl

/-- Clearing denominators identifies `khaninTeplinskyDualPair` with `singleBreakPair` evaluated at
`khaninTeplinskyInv a v c` (`LF_eng.tex:1684–1693`). -/
theorem khaninTeplinskyDualPair_eq_singleBreakPair_inv (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) (hv : v ≠ 0) (hcv : c - v - 1 ≠ 0) :
    khaninTeplinskyDualPair a v c hp hv =
      singleBreakPair (khaninTeplinskyInv a v c).1 (khaninTeplinskyInv a v c).2.1
        (khaninTeplinskyInv a v c).2.2 (hp.khaninTeplinskyInv hv hcv) := by
  have ha := hp.a_ne_zero; have hc := hp.c_ne_zero
  funext i; fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [khaninTeplinskyDualPair_zero, singleBreakPair_zero]
    refine glPosToPSL2R_eq_of_coe_eq_smul (r := a * v * c) (mul_ne_zero (mul_ne_zero ha hv) hc) ?_
    ext p q; simp only [GeneralLinearGroup.coe_ofEntries, khaninTeplinskyInv_fst,
      khaninTeplinskyInv_snd_fst, khaninTeplinskyInv_snd_snd, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    fin_cases p <;> fin_cases q <;> (dsimp; field_simp [ha, hv, hc])
  · rw [khaninTeplinskyDualPair_one, singleBreakPair_one]
    refine (glPosToPSL2R_eq_of_coe_eq_smul (r := (c - v - 1) / (a * v * c))
      (div_ne_zero hcv (mul_ne_zero (mul_ne_zero ha hv) hc)) ?_).symm
    ext p q; simp only [GeneralLinearGroup.coe_ofEntries, khaninTeplinskyInv_fst,
      khaninTeplinskyInv_snd_fst, khaninTeplinskyInv_snd_snd, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    (fin_cases p <;> fin_cases q <;> (dsimp; field_simp [ha, hv, hc])); ring

/-- **Khanin–Teplinsky dual commutation relation (`LF_eng.tex:1695`):**
$\check F^*_\alpha \circ \check F^*_\omega \circ c^{-2} \mathrm{Id} =
\check F^*_\omega \circ \check F^*_\alpha$. -/
theorem khaninTeplinskyDualPair_commutation (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c)
    (hv : v ≠ 0) :
    khaninTeplinskyDualPair a v c hp hv 0 *
        (khaninTeplinskyDualPair a v c hp hv 1 *
          ProjectiveSpecialLinearGroup.scaleDiag ((c ^ 2)⁻¹) (inv_pos.mpr hp.sq_c_pos)) =
      khaninTeplinskyDualPair a v c hp hv 1 * khaninTeplinskyDualPair a v c hp hv 0 := by
  have hc := hp.c_ne_zero
  rw [khaninTeplinskyDualPair_zero, khaninTeplinskyDualPair_one,
    ProjectiveSpecialLinearGroup.scaleDiag_def, ← map_mul, ← map_mul, ← map_mul]
  refine glPosToPSL2R_eq_of_coe_eq_smul (inv_ne_zero hc) ?_
  ext p q; simp only [Subgroup.coe_mul, Units.val_mul, GeneralLinearGroup.glPosScaleDiag_def,
    GeneralLinearGroup.coe_ofEntries, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Fin.sum_univ_two]
  fin_cases p <;> fin_cases q <;> (dsimp; field_simp [hc]; ring)

/-- Equivalent transferred commutation form $\check F^*_\omega \circ \check F^*_\alpha \circ c^2
\mathrm{Id} = \check F^*_\alpha \circ \check F^*_\omega$ (`LF_eng.tex:1703`). -/
theorem khaninTeplinskyDualPair_commutation_transfer (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) (hv : v ≠ 0) :
    khaninTeplinskyDualPair a v c hp hv 1 * khaninTeplinskyDualPair a v c hp hv 0 *
        ProjectiveSpecialLinearGroup.scaleDiag (c ^ 2) hp.sq_c_pos =
      khaninTeplinskyDualPair a v c hp hv 0 * khaninTeplinskyDualPair a v c hp hv 1 := by
  have h := khaninTeplinskyDualPair_commutation a v c hp hv
  rw [← ProjectiveSpecialLinearGroup.scaleDiag_inv, ← mul_assoc] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

/-- `khaninTeplinskyDualPair` is a commuting collection on `fin2ExchangeScheme` with inverted break
size `singleBreakNu (1 / c)`. -/
theorem isCommutingCollection_khaninTeplinskyDualPair (a v c : ℝ)
    (hp : IsAdmissibleSingleBreakParams a v c) (hv : v ≠ 0) :
    IsCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu (1 / c))
      (khaninTeplinskyDualPair a v c hp hv) := by
  refine isCommutingCollection_fin2_of_mul (one_div_ne_zero hp.c_ne_zero) ?_
  have h1c : (1 / c) ^ 2 = (c ^ 2)⁻¹ := by simp [one_div, inv_pow]
  simpa only [h1c] using khaninTeplinskyDualPair_commutation a v c hp hv

private lemma toPGL_glPosToPSL2R (g : GL(2, ℝ)⁺) :
    ProjectiveSpecialLinearGroup.toPGL (glPosToPSL2R g) =
      ProjGenLinGroup.mk (g : GL (Fin 2) ℝ) := by
  rw [glPosToPSL2R_apply, ProjectiveSpecialLinearGroup.toPGL_mk,
    ProjGenLinGroup.mk_eq_mk_iff]
  have hs_pos : 0 < Real.sqrt (g : GL (Fin 2) ℝ).det.val := Real.sqrt_pos.mpr g.property
  refine ⟨Units.mk0 (Real.sqrt (g : GL (Fin 2) ℝ).det.val) hs_pos.ne', Units.ext ?_⟩
  rw [Units.val_mul, SpecialLinearGroup.coe_GL_coe_matrix, GeneralLinearGroup.coe_scalar,
    glPosToSL2R_coe_matrix]; ext i j
  have hne : Real.sqrt ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    simpa [GeneralLinearGroup.val_det_apply] using hs_pos.ne'
  simp only [Matrix.scalar_apply, GeneralLinearGroup.val_det_apply, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Units.val_mk0]
  rw [mul_right_comm, inv_mul_cancel₀ hne, one_mul]

/-- **Coordinate renormalization of $\check F^*_\alpha$ in $\mathrm{PGL}(2, \mathbb{R})$
(`LF_eng.tex:1700`):** $\check F^*_\alpha = v^{-1} \mathrm{Id} \circ F^*_\alpha \circ v
\mathrm{Id}$ for all $v \ne 0$ (including $v < 0$). -/
theorem toPGL_khaninTeplinskyDualPair_zero (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c)
    (hv : v ≠ 0) :
    ProjectiveSpecialLinearGroup.toPGL (khaninTeplinskyDualPair a v c hp hv 0) =
      ProjGenLinGroup.scaleDiag v⁻¹ (inv_ne_zero hv) *
        ProjectiveSpecialLinearGroup.toPGL (dualCommutingCollection fin2ExchangeScheme
          ({1} : Set (Fin 2)) (singleBreakNu c) (singleBreakPair a v c hp) 0) *
        ProjGenLinGroup.scaleDiag v hv := by
  rw [khaninTeplinskyDualPair_zero, dualCommutingCollection_singleBreakPair_zero,
    toPGL_glPosToPSL2R, toPGL_glPosToPSL2R, ProjGenLinGroup.scaleDiag_def,
    ProjGenLinGroup.scaleDiag_def, ← map_mul, ← map_mul, ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 v⁻¹ (inv_ne_zero hv), Units.ext ?_⟩; ext i j
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, GeneralLinearGroup.val_mkOfDetNeZero,
    GeneralLinearGroup.coe_ofEntries, Matrix.mul_apply, Matrix.of_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Units.val_mk0, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> (dsimp; field_simp [hv]; ring)

/-- **Coordinate renormalization of $\check F^*_\omega$ in $\mathrm{PGL}(2, \mathbb{R})$
(`LF_eng.tex:1701`):** $\check F^*_\omega = v^{-1} \mathrm{Id} \circ F^*_\omega \circ c^2 v
\mathrm{Id}$ for all $v \ne 0$ (including $v < 0$). -/
theorem toPGL_khaninTeplinskyDualPair_one (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c)
    (hv : v ≠ 0) :
    ProjectiveSpecialLinearGroup.toPGL (khaninTeplinskyDualPair a v c hp hv 1) =
      ProjGenLinGroup.scaleDiag v⁻¹ (inv_ne_zero hv) *
        ProjectiveSpecialLinearGroup.toPGL (dualCommutingCollection fin2ExchangeScheme
          ({1} : Set (Fin 2)) (singleBreakNu c) (singleBreakPair a v c hp) 1) *
        ProjGenLinGroup.scaleDiag (c ^ 2 * v) (mul_ne_zero (pow_ne_zero 2 hp.c_ne_zero) hv) := by
  rw [khaninTeplinskyDualPair_one, dualCommutingCollection_singleBreakPair_one,
    toPGL_glPosToPSL2R, toPGL_glPosToPSL2R, ProjGenLinGroup.scaleDiag_def,
    ProjGenLinGroup.scaleDiag_def, ← map_mul, ← map_mul, ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 (c ^ 2) (pow_ne_zero 2 hp.c_ne_zero), Units.ext ?_⟩; ext i j
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, GeneralLinearGroup.val_mkOfDetNeZero,
    GeneralLinearGroup.coe_ofEntries, Matrix.mul_apply, Matrix.of_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Units.val_mk0, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> (dsimp; field_simp [hv]; ring)

/-- **Coordinate renormalization of $\check F^*_\alpha$ in $\mathrm{PSL}(2, \mathbb{R})$ for $v > 0$
(`LF_eng.tex:1700`):** $\check F^*_\alpha = v^{-1} \mathrm{Id} \circ F^*_\alpha \circ v
\mathrm{Id}$. -/
theorem khaninTeplinskyDualPair_zero_eq_conj (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c)
    (hv : 0 < v) :
    khaninTeplinskyDualPair a v c hp hv.ne' 0 =
      ProjectiveSpecialLinearGroup.scaleDiag v⁻¹ (inv_pos.mpr hv) *
        dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
           (singleBreakPair a v c hp) 0 * ProjectiveSpecialLinearGroup.scaleDiag v hv := by
  apply ProjectiveSpecialLinearGroup.toPGL_injective
  rw [map_mul, map_mul, ProjGenLinGroup.toPGL_scaleDiag, ProjGenLinGroup.toPGL_scaleDiag]
  exact toPGL_khaninTeplinskyDualPair_zero a v c hp hv.ne'

/-- **Coordinate renormalization of $\check F^*_\omega$ in $\mathrm{PSL}(2, \mathbb{R})$ for $v > 0$
(`LF_eng.tex:1701`):** $\check F^*_\omega = v^{-1} \mathrm{Id} \circ F^*_\omega \circ c^2 v
\mathrm{Id}$. -/
theorem khaninTeplinskyDualPair_one_eq_conj (a v c : ℝ) (hp : IsAdmissibleSingleBreakParams a v c)
    (hv : 0 < v) :
    khaninTeplinskyDualPair a v c hp hv.ne' 1 =
      ProjectiveSpecialLinearGroup.scaleDiag v⁻¹ (inv_pos.mpr hv) *
        dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu c)
          (singleBreakPair a v c hp) 1 *
        ProjectiveSpecialLinearGroup.scaleDiag (c ^ 2 * v) (mul_pos hp.sq_c_pos hv) := by
  apply ProjectiveSpecialLinearGroup.toPGL_injective
  rw [map_mul, map_mul, ProjGenLinGroup.toPGL_scaleDiag, ProjGenLinGroup.toPGL_scaleDiag]
  exact toPGL_khaninTeplinskyDualPair_one a v c hp hv.ne'

end KhaninTeplinsky

/-! ### 4. Concrete non-affine single-break benchmark (`a = 1`, `v = 1 / 2`, `c = 2`) -/

section Benchmark

/-- Admissibility of the concrete non-affine parameters `(a, v, c) = (1, 1 / 2, 2)` (`ν = 4`). -/
theorem isAdmissibleSingleBreakParams_benchmark : IsAdmissibleSingleBreakParams 1 (1 / 2) 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Real endpoints realizing `singleBreakPair 1 (1 / 2) 2` on `I_{0b} = [-1, 0)`, `I_{1b} = [0, 1)`.
-/
@[expose] noncomputable def singleBreakBenchmarkEndpoints : IRLabel (Fin 2) → ℝ
  | (0, .b) => -1 | (1, .b) => 0 | (0, .e) => 1 | (1, .e) => -2 / 3

/-- `singleBreakBenchmarkEndpoints` is a genuine pole-free linear-fractional IET realization of
`singleBreakPair 1 (1 / 2) 2` with Khanin–Teplinsky normalization `I_{0b} = [-1, 0)`. -/
theorem isStationaryLFRealization_singleBreakBenchmark :
    IsStationaryLFRealization fin2ExchangeScheme ({1} : Set (Fin 2))
      (singleBreakPair 1 (1 / 2) 2 isAdmissibleSingleBreakParams_benchmark)
      singleBreakBenchmarkEndpoints := by
  refine ⟨fun α ↦ by fin_cases α <;>
      [change (-1 : ℝ) < 0 ∧ (-2 / 3 : ℝ) < 1; change (0 : ℝ) < 1 ∧ (-1 : ℝ) < -2 / 3] <;> norm_num,
    fun ω hω ↦ by rw [Set.mem_singleton_iff.mp hω]; rfl, fun α ↦ ?_⟩
  fin_cases α <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · refine ⟨ProjectiveSpecialLinearGroup.hasNoPoleOn_iff.mpr fun x hx ↦ ?_, ?_, ?_⟩
    · rw [singleBreakPair_zero, ProjectiveSpecialLinearGroup.hasNoPoleAt_glPosToPSL2R_ofEntries_iff]
      change x ∈ Set.Icc (-1 : ℝ) 0 at hx; linarith [hx.2]
    · change ProjectiveSpecialLinearGroup.evalReal _ (-1) = -2 / 3
      rw [singleBreakPair_zero,
        ProjectiveSpecialLinearGroup.evalReal_glPosToPSL2R_ofEntries (by norm_num) (by norm_num)]
      norm_num
    · change ProjectiveSpecialLinearGroup.evalReal _ 0 = 1
      rw [singleBreakPair_zero,
        ProjectiveSpecialLinearGroup.evalReal_glPosToPSL2R_ofEntries (by norm_num) (by norm_num)]
      norm_num
  · refine ⟨ProjectiveSpecialLinearGroup.hasNoPoleOn_iff.mpr fun x hx ↦ ?_, ?_, ?_⟩
    · rw [singleBreakPair_one, ProjectiveSpecialLinearGroup.hasNoPoleAt_glPosToPSL2R_ofEntries_iff]
      change x ∈ Set.Icc (0 : ℝ) 1 at hx; linarith [hx.2]
    · change ProjectiveSpecialLinearGroup.evalReal _ 0 = -1
      rw [singleBreakPair_one,
        ProjectiveSpecialLinearGroup.evalReal_glPosToPSL2R_ofEntries (by norm_num) (by norm_num)]
      norm_num
    · change ProjectiveSpecialLinearGroup.evalReal _ 1 = -2 / 3
      rw [singleBreakPair_one,
        ProjectiveSpecialLinearGroup.evalReal_glPosToPSL2R_ofEntries (by norm_num) (by norm_num)]
      norm_num

/-- Joint non-vacuity and non-affine check at `(a, v, c) = (1, 1 / 2, 2)`: break size `ν = 4 ≠ 1`,
`c - v - 1 = 1 / 2 ≠ 0`, `khaninTeplinskyInv 1 (1 / 2) 2 = (1, -1 / 4, 1 / 2)` (flipping the sign of
`v`), and all six elements of `F`, `F*`, and `checkF*` move `∞` in `OnePoint ℝ`. -/
theorem singleBreakBenchmark_nonAffine_and_inv :
    singleBreakNu 2 1 = 4 ∧ (2 : ℝ) - 1 / 2 - 1 ≠ 0 ∧
      khaninTeplinskyInv 1 (1 / 2) 2 = (1, -1 / 4, 1 / 2) ∧
      (∀ i, singleBreakPair 1 (1 / 2) 2 isAdmissibleSingleBreakParams_benchmark i •
        (∞ : OnePoint ℝ) ≠ ∞) ∧
      (∀ i, dualCommutingCollection fin2ExchangeScheme ({1} : Set (Fin 2)) (singleBreakNu 2)
        (singleBreakPair 1 (1 / 2) 2 isAdmissibleSingleBreakParams_benchmark) i •
        (∞ : OnePoint ℝ) ≠ ∞) ∧
      (∀ i, khaninTeplinskyDualPair 1 (1 / 2) 2 isAdmissibleSingleBreakParams_benchmark
        (by norm_num) i • (∞ : OnePoint ℝ) ≠ ∞) := by
  refine ⟨by norm_num, by norm_num, by ext <;> norm_num [khaninTeplinskyInv],
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> dsimp [singleBreakPair] <;>
      rw [OnePoint.glPosToPSL2R_ofEntries_smul_infty_eq_ite] <;> norm_num
  · fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [dualCommutingCollection_singleBreakPair_zero,
        OnePoint.glPosToPSL2R_ofEntries_smul_infty_eq_ite]; norm_num
    · rw [dualCommutingCollection_singleBreakPair_one,
        OnePoint.glPosToPSL2R_ofEntries_smul_infty_eq_ite]; norm_num
  · fin_cases i <;> dsimp [khaninTeplinskyDualPair] <;>
      rw [OnePoint.glPosToPSL2R_ofEntries_smul_infty_eq_ite] <;> norm_num

end Benchmark

end Papers.arxiv_2609_40261

end
