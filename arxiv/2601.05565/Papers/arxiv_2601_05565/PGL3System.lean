module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2601_05565.Defs
public import Papers.arxiv_2601_05565.BSQQ3

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degenerations and $PGL_3$-Invariant Lattice Boussinesq System

Formalization of the first half of Section 4.2 (`main.tex:1801–1837`) of Sun–Zhang–Nijhoff
(`arXiv:2601.05565v1`): the `δ = 0` degeneration `\eqref{eq:fuvz}|_{δ=0}`, the `r = 0` (`p^3 =
q^3`) degeneration `\eqref{eq:sl3zuv}` (`(4.22a)` and repaired `(4.22b,c)`), its internal and 3D
cube consistency, elimination of `z` to the five-point coupled systems `\eqref{sl3-invar}`
(`(4.23a,b)`), and projective invariance under `PGL(3, K)` (`Matrix.ProjGenLinGroup (Fin 3) K`,
`\eqref{eq:sl3zuv}` / `(4.24)`) acting on the affine chart of `ℙ K (Fin 3 → K)`. The two-component
and lattice-Schwarzian BSQ reductions `(4.25)`–`(4.32)` live in
`Papers/arxiv_2601_05565/SchwarzianBSQ.lean`.

## Main declarations

* `BSQQ3SystemDeltaZero`, `bsqQ3SystemDeltaZero_eq`: the `δ = 0` degeneration of BSQ-Q3.
* `pgl3ZUVSideZT`, `pgl3ZUVSideZH`, `pgl3ZUVDen`, `pgl3ZUVStepU`, `pgl3ZUVStepV`,
  `pgl3ZUVStepULit`, `pgl3ZUVStepVLit`, `PGL3ZUVSystem`: degenerate `(u, v, z)` system `(4.22a)`
  and repaired `(4.22b,c)`.
* `bsqQ3System_r_zero_to_pgl3`, `pgl3ZUV_internal_consistency_z`, `pgl3ZUV_cube_consistency`,
  `pgl3ZUV_cube_nonvacuous`, `literal_4_22bc_counterexample`: reduction from `BSQQ3System` at
  `q^3 = p^3`, internal and 3D cube consistency, and rational counterexample refuting the literal
  printed `(4.22b,c)` denominators.
* `det3Pts`, `PGL3Quad5PtA`, `PGL3Quad5PtB`, `PGL3System5Pt`, `pgl3ZUVSystem_to_5pt`,
  `pgl3_5pt_to_zuv`: five-point coupled `z`-eliminated systems `(4.23a,b)` and equivalence with
  `(4.22a–c)`.
* `pgl3AffineDen`, `pgl3ActU`, `pgl3ActV`, `pgl3Act`, `pgl3Act_scalar`, `pgl3Act_mk_proj`,
  `det3Pts_pgl3Act`, `pgl3Quad5PtA_invariant`, `pgl3Quad5PtB_invariant`,
  `pgl3System5Pt_invariant`: `PGL(3, K)` projective invariance `(4.24)`.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - `δ = 0` degeneration (line 1802): `BSQQ3SystemDeltaZero`, `bsqQ3SystemDeltaZero_eq`.
  - Eqs. `\eqref{eq:sl3zuv}`, `\eqref{eq:zuv}`, `\eqref{eq:sl3u}`, `\eqref{eq:sl3v}` (`(4.22a–c)`,
    lines 1804–1815): `PGL3ZUVSystem`, `bsqQ3System_r_zero_to_pgl3`,
    `pgl3ZUV_internal_consistency_z`, `pgl3ZUV_cube_consistency`.
  - Eqs. `\eqref{sl3-invar}` (`(4.23a,b)`, lines 1816–1832): `PGL3Quad5PtA`, `PGL3Quad5PtB`,
    `PGL3System5Pt`, `pgl3ZUVSystem_to_5pt`, `pgl3_5pt_to_zuv`.
  - Eq. `(4.24)` (lines 1833–1837): `pgl3Act`, `pgl3Act_mk_proj`, `pgl3System5Pt_invariant`.

## Formalization Notes

* `main.tex:1811–1812` (`(4.22b,c)`): the denominator of `\wh{\wt{u}}` prints `-(\beta^3 - p^3)(z)`
  instead of `-(\beta^3 - p^3)(\wh{v} - v + \wh{u} z - u z)`, and the denominator of `\wh{\wt{v}}`
  prints `(\alpha^3 - p^3)(z)` instead of `(\alpha^3 - p^3)(\wt{v} - v + \wt{u} z - u z)`;
  witnessed by `literal_4_22bc_counterexample`.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. Degenerations `δ = 0` and `r = 0` (`\eqref{eq:sl3zuv}`) -/

section Degenerations

variable {K : Type*} [Field K]

/-- The `δ = 0` degeneration `BSQQ3|_{δ=0}` (`main.tex:1802`), where all `Δ` terms vanish. -/
def BSQQ3SystemDeltaZero (p q α β : K) (u v z : ℤ × ℤ → K) : Prop :=
  BSQQ3System p q α β 0 u v z

theorem bsqQ3SystemDeltaZero_def (p q α β : K) (u v z : ℤ × ℤ → K) :
    BSQQ3SystemDeltaZero p q α β u v z = BSQQ3System p q α β 0 u v z := by
  rfl

theorem bsqQ3SystemDeltaZero_eq (p q α β : K) (u v z : ℤ × ℤ → K) :
    BSQQ3SystemDeltaZero p q α β u v z ↔
      ∀ n m : ℤ,
        shift2N (shift2M u) (n, m) = bsqQ3StepU p q α β 0 (u (n, m)) (shift2N u (n, m))
          (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ∧
        shift2N (shift2M v) (n, m) = bsqQ3StepV p q α β 0 (u (n, m)) (shift2N u (n, m))
          (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ∧
        shift2N z (n, m) = bsqQ3SideZT p q α 0 (u (n, m)) (shift2N u (n, m)) (v (n, m))
          (shift2N v (n, m)) (z (n, m)) ∧
        shift2M z (n, m) = bsqQ3SideZH p q β 0 (u (n, m)) (shift2M u (n, m)) (v (n, m))
          (shift2M v (n, m)) (z (n, m)) := by
  rw [bsqQ3SystemDeltaZero_def, bsqQ3System_iff]
  simp only [bsqDelta_def, mul_zero]

/-- Side equation `\wt{z}` in the `r = 0` degeneration `\eqref{eq:zuv}`. -/
def pgl3ZUVSideZT (u ut v vt : K) : K :=
  (v - vt) / (ut - u)

/-- Side equation `\wh{z}` in the `r = 0` degeneration `\eqref{eq:zuv}`. -/
def pgl3ZUVSideZH (u uh v vh : K) : K :=
  (v - vh) / (uh - u)

theorem pgl3ZUVSideZT_def (u ut v vt : K) : pgl3ZUVSideZT u ut v vt = (v - vt) / (ut - u) := by
  rfl

theorem pgl3ZUVSideZH_def (u uh v vh : K) : pgl3ZUVSideZH u uh v vh = (v - vh) / (uh - u) := by
  rfl

/-- Shared denominator of repaired `(4.22b,c)`:
`(\alpha^3 - p^3)(\wt{v} - v + (\wt{u} - u) z) - (\beta^3 - p^3)(\wh{v} - v + (\wh{u} - u) z)`. -/
def pgl3ZUVDen (p α β u ut uh v vt vh z : K) : K :=
  (α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) - (β ^ 3 - p ^ 3) * (vh - v + (uh - u) * z)

theorem pgl3ZUVDen_def (p α β u ut uh v vt vh z : K) :
    pgl3ZUVDen p α β u ut uh v vt vh z =
      (α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) -
        (β ^ 3 - p ^ 3) * (vh - v + (uh - u) * z) := by
  rfl

/-- Repaired evolution map `\wh{\wt{u}}` in `(4.22b)` (`r = 0`). -/
def pgl3ZUVStepU (p α β u ut uh v vt vh z : K) : K :=
  ((α ^ 3 - p ^ 3) * uh * (vt - v + (ut - u) * z) -
    (β ^ 3 - p ^ 3) * ut * (vh - v + (uh - u) * z)) / pgl3ZUVDen p α β u ut uh v vt vh z

/-- Repaired evolution map `\wh{\wt{v}}` in `(4.22c)` (`r = 0`). -/
def pgl3ZUVStepV (p α β u ut uh v vt vh z : K) : K :=
  ((α ^ 3 - p ^ 3) * vh * (vt - v + (ut - u) * z) -
    (β ^ 3 - p ^ 3) * vt * (vh - v + (uh - u) * z)) / pgl3ZUVDen p α β u ut uh v vt vh z

theorem pgl3ZUVStepU_def (p α β u ut uh v vt vh z : K) :
    pgl3ZUVStepU p α β u ut uh v vt vh z =
      ((α ^ 3 - p ^ 3) * uh * (vt - v + (ut - u) * z) -
        (β ^ 3 - p ^ 3) * ut * (vh - v + (uh - u) * z)) /
        pgl3ZUVDen p α β u ut uh v vt vh z := by
  rfl

theorem pgl3ZUVStepV_def (p α β u ut uh v vt vh z : K) :
    pgl3ZUVStepV p α β u ut uh v vt vh z =
      ((α ^ 3 - p ^ 3) * vh * (vt - v + (ut - u) * z) -
        (β ^ 3 - p ^ 3) * vt * (vh - v + (uh - u) * z)) /
        pgl3ZUVDen p α β u ut uh v vt vh z := by
  rfl

/-- Literal (erroneous) printed `(4.22b)` RHS (`main.tex:1811`). -/
def pgl3ZUVStepULit (p α β u ut uh v vt vh z : K) : K :=
  ((α ^ 3 - p ^ 3) * uh * (vt - v + ut * z - u * z) -
    (β ^ 3 - p ^ 3) * ut * (vh - v + uh * z - u * z)) /
    ((α ^ 3 - p ^ 3) * (vt - v + ut * z - u * z) - (β ^ 3 - p ^ 3) * z)

/-- Literal (erroneous) printed `(4.22c)` RHS (`main.tex:1812`). -/
def pgl3ZUVStepVLit (p α β u ut uh v vt vh z : K) : K :=
  ((α ^ 3 - p ^ 3) * vh * (vt - v + ut * z - u * z) -
    (β ^ 3 - p ^ 3) * vt * (vh - v + uh * z - u * z)) /
    ((α ^ 3 - p ^ 3) * z - (β ^ 3 - p ^ 3) * (vh - v + uh * z - u * z))

theorem pgl3ZUVStepULit_def (p α β u ut uh v vt vh z : K) :
    pgl3ZUVStepULit p α β u ut uh v vt vh z =
      ((α ^ 3 - p ^ 3) * uh * (vt - v + ut * z - u * z) -
        (β ^ 3 - p ^ 3) * ut * (vh - v + uh * z - u * z)) /
        ((α ^ 3 - p ^ 3) * (vt - v + ut * z - u * z) - (β ^ 3 - p ^ 3) * z) := by
  rfl

theorem pgl3ZUVStepVLit_def (p α β u ut uh v vt vh z : K) :
    pgl3ZUVStepVLit p α β u ut uh v vt vh z =
      ((α ^ 3 - p ^ 3) * vh * (vt - v + ut * z - u * z) -
        (β ^ 3 - p ^ 3) * vt * (vh - v + uh * z - u * z)) /
        ((α ^ 3 - p ^ 3) * z - (β ^ 3 - p ^ 3) * (vh - v + uh * z - u * z)) := by
  rfl

/-- Repaired degenerate `r = 0` system `\eqref{eq:sl3zuv}` (`(4.22a–c)`) on `ℤ × ℤ`. -/
def PGL3ZUVSystem (p α β : K) (u v z : ℤ × ℤ → K) : Prop :=
  ∀ n m : ℤ,
    shift2N z (n, m) * (shift2N u (n, m) - u (n, m)) = v (n, m) - shift2N v (n, m) ∧
    shift2M z (n, m) * (shift2M u (n, m) - u (n, m)) = v (n, m) - shift2M v (n, m) ∧
    shift2N (shift2M u) (n, m) = pgl3ZUVStepU p α β (u (n, m)) (shift2N u (n, m))
      (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ∧
    shift2N (shift2M v) (n, m) = pgl3ZUVStepV p α β (u (n, m)) (shift2N u (n, m))
      (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m))

theorem pgl3ZUVSystem_def (p α β : K) (u v z : ℤ × ℤ → K) :
    PGL3ZUVSystem p α β u v z =
      ∀ n m : ℤ,
        shift2N z (n, m) * (shift2N u (n, m) - u (n, m)) = v (n, m) - shift2N v (n, m) ∧
        shift2M z (n, m) * (shift2M u (n, m) - u (n, m)) = v (n, m) - shift2M v (n, m) ∧
        shift2N (shift2M u) (n, m) = pgl3ZUVStepU p α β (u (n, m)) (shift2N u (n, m))
          (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ∧
        shift2N (shift2M v) (n, m) = pgl3ZUVStepV p α β (u (n, m)) (shift2N u (n, m))
          (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) := by
  rfl

/-- Reduction of `\eqref{eq:tz}` when `q^3 = p^3` (`r = 0`) to `\eqref{eq:zuv}` `(4.22a)`. -/
theorem bsqQ3SideZT_eq_pgl3_of_r_zero {p q α Δ u ut v vt z : K}
    (hr : q ^ 3 = p ^ 3) (hs : bsqS3 p α ≠ 0) (hu : ut - u ≠ 0)
    (hK : vt - v + (ut - u) * z ≠ 0) :
    bsqQ3SideZT p q α Δ u ut v vt z = pgl3ZUVSideZT u ut v vt := by
  have hsig : bsqSig3 q α = bsqS3 p α := by simp only [bsqSig3_def, bsqS3_def, hr]
  have hr0 : bsqR p q = 0 := by simp only [bsqR_def, hr, sub_self]
  rw [bsqQ3SideZT_def, bsqQ3SideZTVal_def, bsqSideZMap_def, pgl3ZUVSideZT_def, hsig, hr0]
  simp only [bsqFu_def, bsqFv_def, bsqS3_def]
  rw [bsqS3_def] at hs
  have hfac : (-((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut) ^ 2 -
      0 * (u * ((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut) +
        ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt)) - 0 ^ 2 * v) * z -
      ((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut) *
        ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt) -
      0 * u * ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt) - 0 ^ 2 * Δ =
      -(p ^ 3 - α ^ 3) ^ 2 * (ut - u) * (vt - v + (ut - u) * z) := by ring
  have hne : (-((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut) ^ 2 -
      0 * (u * ((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut) +
        ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt)) - 0 ^ 2 * v) * z -
      ((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut) *
        ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt) -
      0 * u * ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt) - 0 ^ 2 * Δ ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hs)) hu) hK
  rw [div_eq_div_iff hne hu]
  ring

/-- Reduction of `\eqref{eq:hz}` when `q^3 = p^3` (`r = 0`) to `\eqref{eq:zuv}` `(4.22a)`. -/
theorem bsqQ3SideZH_eq_pgl3_of_r_zero {p q β Δ u uh v vh z : K}
    (hr : q ^ 3 = p ^ 3) (ht : bsqT3 p β ≠ 0) (hu : uh - u ≠ 0)
    (hK : vh - v + (uh - u) * z ≠ 0) :
    bsqQ3SideZH p q β Δ u uh v vh z = pgl3ZUVSideZH u uh v vh := by
  rw [bsqQ3SideZH_def, bsqQ3SideZHVal_def, bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3,
    bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, ← bsqQ3SideZTVal_def, ← bsqQ3SideZT_def,
    pgl3ZUVSideZH_def, ← pgl3ZUVSideZT_def]
  rw [bsqT3_eq_bsqS3] at ht
  exact bsqQ3SideZT_eq_pgl3_of_r_zero hr ht hu hK

/-- Reduction of `\eqref{eq:thuu}` when `q^3 = p^3` (`r = 0`) to repaired `(4.22b)`. -/
theorem bsqQ3StepU_eq_pgl3_of_r_zero {p q α β Δ u ut uh v vt vh z : K}
    (hr : q ^ 3 = p ^ 3) (hs : bsqS3 p α ≠ 0) (ht : bsqT3 p β ≠ 0)
    (hden : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0) :
    bsqQ3StepU p q α β Δ u ut uh v vt vh z = pgl3ZUVStepU p α β u ut uh v vt vh z := by
  have hsig : bsqSig3 q α = bsqS3 p α := by simp only [bsqSig3_def, bsqS3_def, hr]
  have htau : bsqTau3 q β = bsqT3 p β := by simp only [bsqTau3_def, bsqT3_def, hr]
  have hr0 : bsqR p q = 0 := by simp only [bsqR_def, hr, sub_self]
  rw [bsqQ3StepU_def, bsqQ3StepUVal_def, pgl3ZUVStepU_def, hsig, htau, hr0]
  simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqT3_def] at hs ht ⊢
  rw [pgl3ZUVDen_def] at hden ⊢
  have hd_eq : (p ^ 3 - α ^ 3) * (p ^ 3 - β ^ 3) *
      (((p ^ 3 - β ^ 3) * u - (p ^ 3 - β ^ 3) * uh -
          ((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut)) * z +
        ((p ^ 3 - β ^ 3) * v - (p ^ 3 - β ^ 3) * vh) -
        ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt)) =
      -(p ^ 3 - α ^ 3) * (p ^ 3 - β ^ 3) *
        ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) -
          (β ^ 3 - p ^ 3) * (vh - v + (uh - u) * z)) := by ring
  have hd_ne : (p ^ 3 - α ^ 3) * (p ^ 3 - β ^ 3) *
      (((p ^ 3 - β ^ 3) * u - (p ^ 3 - β ^ 3) * uh -
          ((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut)) * z +
        ((p ^ 3 - β ^ 3) * v - (p ^ 3 - β ^ 3) * vh) -
        ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt)) ≠ 0 := by
    rw [hd_eq]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) ht) hden
  rw [div_eq_div_iff hd_ne hden]; ring

/-- Reduction of `\eqref{eq:thv}` when `q^3 = p^3` (`r = 0`) to repaired `(4.22c)`. -/
theorem bsqQ3StepV_eq_pgl3_of_r_zero {p q α β Δ u ut uh v vt vh z : K}
    (hr : q ^ 3 = p ^ 3) (hs : bsqS3 p α ≠ 0) (ht : bsqT3 p β ≠ 0)
    (hden : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0) :
    bsqQ3StepV p q α β Δ u ut uh v vt vh z = pgl3ZUVStepV p α β u ut uh v vt vh z := by
  have hsig : bsqSig3 q α = bsqS3 p α := by simp only [bsqSig3_def, bsqS3_def, hr]
  have htau : bsqTau3 q β = bsqT3 p β := by simp only [bsqTau3_def, bsqT3_def, hr]
  have hr0 : bsqR p q = 0 := by simp only [bsqR_def, hr, sub_self]
  rw [bsqQ3StepV_def, bsqQ3StepVVal_def, pgl3ZUVStepV_def, hsig, htau, hr0]
  simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqT3_def] at hs ht ⊢
  rw [pgl3ZUVDen_def] at hden ⊢
  have hd_eq : (p ^ 3 - α ^ 3) * (p ^ 3 - β ^ 3) *
      (((p ^ 3 - β ^ 3) * u - (p ^ 3 - β ^ 3) * uh -
          ((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut)) * z +
        ((p ^ 3 - β ^ 3) * v - (p ^ 3 - β ^ 3) * vh) -
        ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt)) =
      -(p ^ 3 - α ^ 3) * (p ^ 3 - β ^ 3) *
        ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) -
          (β ^ 3 - p ^ 3) * (vh - v + (uh - u) * z)) := by ring
  have hd_ne : (p ^ 3 - α ^ 3) * (p ^ 3 - β ^ 3) *
      (((p ^ 3 - β ^ 3) * u - (p ^ 3 - β ^ 3) * uh -
          ((p ^ 3 - α ^ 3) * u - (p ^ 3 - α ^ 3) * ut)) * z +
        ((p ^ 3 - β ^ 3) * v - (p ^ 3 - β ^ 3) * vh) -
        ((p ^ 3 - α ^ 3) * v - (p ^ 3 - α ^ 3) * vt)) ≠ 0 := by
    rw [hd_eq]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) ht) hden
  rw [div_eq_div_iff hd_ne hden]; ring

/-- Any nondegenerate solution of `BSQQ3System` at `q^3 = p^3` (`r = 0`) solves `PGL3ZUVSystem`. -/
theorem bsqQ3System_r_zero_to_pgl3 {p q α β δ : K} {u v z : ℤ × ℤ → K}
    (hr : q ^ 3 = p ^ 3) (hs : bsqS3 p α ≠ 0) (ht : bsqT3 p β ≠ 0)
    (hsys : BSQQ3System p q α β δ u v z)
    (hut : ∀ n m : ℤ, shift2N u (n, m) - u (n, m) ≠ 0)
    (huh : ∀ n m : ℤ, shift2M u (n, m) - u (n, m) ≠ 0)
    (hK1 : ∀ n m : ℤ, shift2N v (n, m) - v (n, m) +
      (shift2N u (n, m) - u (n, m)) * z (n, m) ≠ 0)
    (hK2 : ∀ n m : ℤ, shift2M v (n, m) - v (n, m) +
      (shift2M u (n, m) - u (n, m)) * z (n, m) ≠ 0)
    (hden : ∀ n m : ℤ, pgl3ZUVDen p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
      (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ≠ 0) :
    PGL3ZUVSystem p α β u v z := by
  rw [bsqQ3System_iff] at hsys
  intro n m
  obtain ⟨hu, hv, hzt, hzh⟩ := hsys n m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bsqQ3SideZT_eq_pgl3_of_r_zero hr hs (hut n m) (hK1 n m), pgl3ZUVSideZT_def] at hzt
    rw [hzt, div_mul_cancel₀ _ (hut n m)]
  · rw [bsqQ3SideZH_eq_pgl3_of_r_zero hr ht (huh n m) (hK2 n m), pgl3ZUVSideZH_def] at hzh
    rw [hzh, div_mul_cancel₀ _ (huh n m)]
  · rwa [bsqQ3StepU_eq_pgl3_of_r_zero hr hs ht (hden n m)] at hu
  · rwa [bsqQ3StepV_eq_pgl3_of_r_zero hr hs ht (hden n m)] at hv

/-- Concrete rational counterexample refuting the literal printed denominators of `(4.22b,c)`
(`main.tex:1811–1812`). -/
theorem literal_4_22bc_counterexample :
    let p : ℚ := 1; let α : ℚ := 2; let β : ℚ := 3
    let u : ℚ := 0; let ut : ℚ := 1; let uh : ℚ := 2
    let v : ℚ := 0; let vt : ℚ := 2; let vh : ℚ := 1; let z : ℚ := 2
    let uth_lit := pgl3ZUVStepULit p α β u ut uh v vt vh z
    let vth_lit := pgl3ZUVStepVLit p α β u ut uh v vt vh z
    uth_lit ≠ pgl3ZUVStepU p α β u ut uh v vt vh z ∧
    vth_lit ≠ pgl3ZUVStepV p α β u ut uh v vt vh z ∧
    pgl3ZUVSideZT uh uth_lit vh vth_lit ≠ pgl3ZUVSideZH ut uth_lit vt vth_lit := by
  dsimp only
  simp only [pgl3ZUVStepULit_def, pgl3ZUVStepVLit_def, pgl3ZUVStepU_def, pgl3ZUVStepV_def,
    pgl3ZUVDen_def, pgl3ZUVSideZT_def, pgl3ZUVSideZH_def]
  norm_num

/-- Internal consistency `\wh{\wt{z}} = \wt{\wh{z}}` of `\eqref{eq:sl3zuv}` (`main.tex:1815`):
shifting both equations of `\eqref{eq:zuv}` along `(4.22b,c)` yields `(vh - vt)/(ut - uh)`. -/
theorem pgl3ZUV_internal_consistency_z {p α β u ut uh v vt vh z : K}
    (hden : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0)
    (hut_uh : ut - uh ≠ 0)
    (huth_uh : pgl3ZUVStepU p α β u ut uh v vt vh z - uh ≠ 0)
    (huth_ut : pgl3ZUVStepU p α β u ut uh v vt vh z - ut ≠ 0) :
    let uth := pgl3ZUVStepU p α β u ut uh v vt vh z
    let vth := pgl3ZUVStepV p α β u ut uh v vt vh z
    pgl3ZUVSideZT uh uth vh vth = pgl3ZUVSideZH ut uth vt vth ∧
    pgl3ZUVSideZT uh uth vh vth = (vh - vt) / (ut - uh) := by
  dsimp only
  rw [pgl3ZUVSideZT_def, pgl3ZUVSideZH_def]
  simp only [pgl3ZUVStepU_def, pgl3ZUVStepV_def] at huth_uh huth_ut ⊢
  have hd : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0 := hden
  constructor
  · rw [div_eq_div_iff huth_uh huth_ut]
    have h1 : (vh - ((α ^ 3 - p ^ 3) * vh * (vt - v + (ut - u) * z) -
        (β ^ 3 - p ^ 3) * vt * (vh - v + (uh - u) * z)) / pgl3ZUVDen p α β u ut uh v vt vh z) =
        ((β ^ 3 - p ^ 3) * (vt - vh) * (vh - v + (uh - u) * z)) /
          pgl3ZUVDen p α β u ut uh v vt vh z := by
      field_simp [hd]; rw [pgl3ZUVDen_def]; ring
    have h2 : (((α ^ 3 - p ^ 3) * uh * (vt - v + (ut - u) * z) -
        (β ^ 3 - p ^ 3) * ut * (vh - v + (uh - u) * z)) / pgl3ZUVDen p α β u ut uh v vt vh z - uh) =
        ((β ^ 3 - p ^ 3) * (uh - ut) * (vh - v + (uh - u) * z)) /
          pgl3ZUVDen p α β u ut uh v vt vh z := by
      field_simp [hd]; rw [pgl3ZUVDen_def]; ring
    have h3 : (vt - ((α ^ 3 - p ^ 3) * vh * (vt - v + (ut - u) * z) -
        (β ^ 3 - p ^ 3) * vt * (vh - v + (uh - u) * z)) / pgl3ZUVDen p α β u ut uh v vt vh z) =
        ((α ^ 3 - p ^ 3) * (vt - vh) * (vt - v + (ut - u) * z)) /
          pgl3ZUVDen p α β u ut uh v vt vh z := by
      field_simp [hd]; rw [pgl3ZUVDen_def]; ring
    have h4 : (((α ^ 3 - p ^ 3) * uh * (vt - v + (ut - u) * z) -
        (β ^ 3 - p ^ 3) * ut * (vh - v + (uh - u) * z)) / pgl3ZUVDen p α β u ut uh v vt vh z - ut) =
        ((α ^ 3 - p ^ 3) * (uh - ut) * (vt - v + (ut - u) * z)) /
          pgl3ZUVDen p α β u ut uh v vt vh z := by
      field_simp [hd]; rw [pgl3ZUVDen_def]; ring
    rw [h1, h2, h3, h4]; field_simp [hd]
  · rw [div_eq_div_iff huth_uh hut_uh]
    field_simp [hd]; rw [pgl3ZUVDen_def]; ring

end Degenerations

/-! ### 2. Five-point coupled system `\eqref{sl3-invar}` and `3D` consistency -/

section FivePointAndConsistency

variable {K : Type*} [Field K]

/-- `3 × 3` determinant `det ![![1, 1, 1], ![u₁, u₂, u₃], ![v₁, v₂, v₃]]` appearing in
`\eqref{sl3-invar}` (`(4.23a,b)`). -/
def det3Pts (u₁ u₂ u₃ v₁ v₂ v₃ : K) : K :=
  Matrix.det (Matrix.of ![![1, 1, 1], ![u₁, u₂, u₃], ![v₁, v₂, v₃]])

theorem det3Pts_def (u₁ u₂ u₃ v₁ v₂ v₃ : K) :
    det3Pts u₁ u₂ u₃ v₁ v₂ v₃ =
      Matrix.det (Matrix.of ![![1, 1, 1], ![u₁, u₂, u₃], ![v₁, v₂, v₃]]) := by
  rfl

theorem det3Pts_apply (u₁ u₂ u₃ v₁ v₂ v₃ : K) :
    det3Pts u₁ u₂ u₃ v₁ v₂ v₃ = (u₂ - u₁) * (v₃ - v₁) - (u₃ - u₁) * (v₂ - v₁) := by
  rw [det3Pts_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma pgl3ZUVStepU_swap (p α β u ut uh v vt vh z : K) :
    pgl3ZUVStepU p α β u ut uh v vt vh z = pgl3ZUVStepU p β α u uh ut v vh vt z := by
  rw [pgl3ZUVStepU_def, pgl3ZUVStepU_def, pgl3ZUVDen_def, pgl3ZUVDen_def, ← neg_div_neg_eq]
  congr 1 <;> ring

private lemma pgl3ZUVStepV_swap (p α β u ut uh v vt vh z : K) :
    pgl3ZUVStepV p α β u ut uh v vt vh z = pgl3ZUVStepV p β α u uh ut v vh vt z := by
  rw [pgl3ZUVStepV_def, pgl3ZUVStepV_def, pgl3ZUVDen_def, pgl3ZUVDen_def, ← neg_div_neg_eq]
  congr 1 <;> ring

private lemma pgl3ZUV_K_shift (p α β u ut uh v vt vh z : K)
    (hut_u : ut - u ≠ 0) (hd_ab : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0) :
    pgl3ZUVStepV p α β u ut uh v vt vh z - vt +
      (pgl3ZUVStepU p α β u ut uh v vt vh z - ut) * pgl3ZUVSideZT u ut v vt =
      ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) * det3Pts u ut uh v vt vh) /
        (pgl3ZUVDen p α β u ut uh v vt vh z * (ut - u)) := by
  rw [pgl3ZUVStepU_def, pgl3ZUVStepV_def, pgl3ZUVSideZT_def, det3Pts_apply]
  set D := pgl3ZUVDen p α β u ut uh v vt vh z
  have hD : D ≠ 0 := hd_ab
  have hnum : (((α ^ 3 - p ^ 3) * vh * (vt - v + (ut - u) * z) -
        (β ^ 3 - p ^ 3) * vt * (vh - v + (uh - u) * z)) - vt * D) * (ut - u) +
      (((α ^ 3 - p ^ 3) * uh * (vt - v + (ut - u) * z) -
        (β ^ 3 - p ^ 3) * ut * (vh - v + (uh - u) * z)) - ut * D) * (v - vt) =
      (α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) *
        ((ut - u) * (vh - v) - (uh - u) * (vt - v)) := by
    simp only [D, pgl3ZUVDen_def]; ring
  rw [← hnum]; field_simp [hD, hut_u]

private lemma pgl3ZUV_num_aux (B C xt xh xb du Kt Kh Kb Dab Dag dth dtb : K)
    (hDab : Dab ≠ 0) (hDag : Dag ≠ 0) (hdu : du ≠ 0) (A : K) :
    B * ((A * xb * Kt - C * xt * Kb) / Dag) * ((A * Kt * dth) / (Dab * du)) -
      C * ((A * xh * Kt - B * xt * Kh) / Dab) * ((A * Kt * dtb) / (Dag * du)) =
      (A * Kt * (B * (A * xb * Kt - C * xt * Kb) * dth -
        C * (A * xh * Kt - B * xt * Kh) * dtb)) / (Dab * Dag * du) := by
  field_simp [hDab, hDag, hdu]

private lemma pgl3ZUV_faceL_alg_u (A B C du duh dub Kt Kh Kb : K) :
    let dth := du * Kh - duh * Kt
    let dtb := du * Kb - dub * Kt
    let dhb := duh * Kb - dub * Kh
    let Dab := A * Kt - B * Kh
    let Dag := A * Kt - C * Kb
    let Q := B * Dag * dth - C * Dab * dtb
    let c1 := B * C * dhb
    let c2 := C * A * (-dtb)
    let c3 := A * B * dth
    let S := c1 + c2 + c3
    (B * (A * dub * Kt - C * du * Kb) * dth - C * (A * duh * Kt - B * du * Kh) * dtb) * S =
      (c1 * du + c2 * duh + c3 * dub) * Q := by
  dsimp only
  ring

private lemma pgl3ZUV_faceL_alg_v (A B C du duh dub Kt Kh Kb z : K) :
    let dth := du * Kh - duh * Kt
    let dtb := du * Kb - dub * Kt
    let dhb := duh * Kb - dub * Kh
    let Dab := A * Kt - B * Kh
    let Dag := A * Kt - C * Kb
    let Q := B * Dag * dth - C * Dab * dtb
    let c1 := B * C * dhb
    let c2 := C * A * (-dtb)
    let c3 := A * B * dth
    let S := c1 + c2 + c3
    let dvt := Kt - z * du
    let dvh := Kh - z * duh
    let dvb := Kb - z * dub
    (B * (A * dvb * Kt - C * dvt * Kb) * dth - C * (A * dvh * Kt - B * dvt * Kh) * dtb) * S =
      (c1 * dvt + c2 * dvh + c3 * dvb) * Q := by
  dsimp only
  ring

private lemma pgl3ZUV_faceL_poly (p α β γ u ut uh ub v vt vh vb z : K) :
    let A := α ^ 3 - p ^ 3; let B := β ^ 3 - p ^ 3; let C := γ ^ 3 - p ^ 3
    let Kt := vt - v + (ut - u) * z
    let Kh := vh - v + (uh - u) * z
    let Kb := vb - v + (ub - u) * z
    let Dab := pgl3ZUVDen p α β u ut uh v vt vh z
    let Dag := pgl3ZUVDen p α γ u ut ub v vt vb z
    let dth := det3Pts u ut uh v vt vh; let dtb := det3Pts u ut ub v vt vb
    let Q := B * Dag * dth - C * Dab * dtb
    let c1 := B * C * det3Pts u uh ub v vh vb
    let c2 := C * A * det3Pts u ub ut v vb vt
    let c3 := A * B * det3Pts u ut uh v vt vh
    let S := c1 + c2 + c3
    (B * (A * ub * Kt - C * ut * Kb) * dth - C * (A * uh * Kt - B * ut * Kh) * dtb) * S =
      (c1 * ut + c2 * uh + c3 * ub) * Q ∧
    (B * (A * vb * Kt - C * vt * Kb) * dth - C * (A * vh * Kt - B * vt * Kh) * dtb) * S =
      (c1 * vt + c2 * vh + c3 * vb) * Q := by
  intro A B C Kt Kh Kb Dab Dag dth dtb Q c1 c2 c3 S
  have hdth : dth = (ut - u) * Kh - (uh - u) * Kt := by
    dsimp only [dth, Kt, Kh]; rw [det3Pts_apply]; ring
  have hdtb : dtb = (ut - u) * Kb - (ub - u) * Kt := by
    dsimp only [dtb, Kt, Kb]; rw [det3Pts_apply]; ring
  have hdhb : det3Pts u uh ub v vh vb = (uh - u) * Kb - (ub - u) * Kh := by
    dsimp only [Kh, Kb]; rw [det3Pts_apply]; ring
  have hdbt : det3Pts u ub ut v vb vt = -dtb := by
    dsimp only [dtb]; rw [det3Pts_apply, det3Pts_apply]; ring
  have hDab : Dab = A * Kt - B * Kh := by dsimp only [Dab, A, B, Kt, Kh]; rw [pgl3ZUVDen_def]
  have hDag : Dag = A * Kt - C * Kb := by dsimp only [Dag, A, C, Kt, Kb]; rw [pgl3ZUVDen_def]
  have hShift : ∀ (x xt xh xb : K),
      (B * (A * (x + xb) * Kt - C * (x + xt) * Kb) * dth -
          C * (A * (x + xh) * Kt - B * (x + xt) * Kh) * dtb) * S =
        (B * (A * xb * Kt - C * xt * Kb) * dth -
          C * (A * xh * Kt - B * xt * Kh) * dtb) * S + x * Q * S ∧
      (c1 * (x + xt) + c2 * (x + xh) + c3 * (x + xb)) * Q =
        (c1 * xt + c2 * xh + c3 * xb) * Q + x * Q * S := by
    intro x xt xh xb
    constructor
    · simp only [Q, hDab, hDag]; ring
    · simp only [S]; ring
  have hdth_c : det3Pts u ut uh v vt vh = (ut - u) * Kh - (uh - u) * Kt := hdth
  have hdtb_c : det3Pts u ut ub v vt vb = (ut - u) * Kb - (ub - u) * Kt := hdtb
  refine ⟨?_, ?_⟩
  · have hu0 := pgl3ZUV_faceL_alg_u A B C (ut - u) (uh - u) (ub - u) Kt Kh Kb
    dsimp only at hu0
    have hsh := hShift u (ut - u) (uh - u) (ub - u)
    simp only [add_sub_cancel] at hsh
    rw [hsh.1, hsh.2]
    have hu1 : (B * (A * (ub - u) * Kt - C * (ut - u) * Kb) * dth -
        C * (A * (uh - u) * Kt - B * (ut - u) * Kh) * dtb) * S =
        (c1 * (ut - u) + c2 * (uh - u) + c3 * (ub - u)) * Q := by
      simpa only [Q, S, c1, c2, c3, hDab, hDag, hdbt, hdth, hdtb, hdth_c, hdtb_c, hdhb] using hu0
    rw [hu1]
  · have hv0 := pgl3ZUV_faceL_alg_v A B C (ut - u) (uh - u) (ub - u) Kt Kh Kb z
    dsimp only at hv0
    have hvt_eq : v + (Kt - z * (ut - u)) = vt := by dsimp only [Kt]; ring
    have hvh_eq : v + (Kh - z * (uh - u)) = vh := by dsimp only [Kh]; ring
    have hvb_eq : v + (Kb - z * (ub - u)) = vb := by dsimp only [Kb]; ring
    have hsh := hShift v (Kt - z * (ut - u)) (Kh - z * (uh - u)) (Kb - z * (ub - u))
    rw [hvt_eq, hvh_eq, hvb_eq] at hsh
    rw [hsh.1, hsh.2]
    have hv1 : (B * (A * (Kb - z * (ub - u)) * Kt - C * (Kt - z * (ut - u)) * Kb) * dth -
        C * (A * (Kh - z * (uh - u)) * Kt - B * (Kt - z * (ut - u)) * Kh) * dtb) * S =
        (c1 * (Kt - z * (ut - u)) + c2 * (Kh - z * (uh - u)) + c3 * (Kb - z * (ub - u))) * Q := by
      simpa only [Q, S, c1, c2, c3, hDab, hDag, hdbt, hdth, hdtb, hdth_c, hdtb_c, hdhb] using hv0
    rw [hv1]

private lemma pgl3ZUV_faceL_eq_sym (p α β γ u ut uh ub v vt vh vb z : K)
    (hut_u : ut - u ≠ 0)
    (hd_ab : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0)
    (hd_ag : pgl3ZUVDen p α γ u ut ub v vt vb z ≠ 0)
    (hd_L : let uth := pgl3ZUVStepU p α β u ut uh v vt vh z
      let vth := pgl3ZUVStepV p α β u ut uh v vt vh z
      let utb := pgl3ZUVStepU p α γ u ut ub v vt vb z
      let vtb := pgl3ZUVStepV p α γ u ut ub v vt vb z
      pgl3ZUVDen p β γ ut uth utb vt vth vtb (pgl3ZUVSideZT u ut v vt) ≠ 0)
    (hS : ((β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb +
      (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt +
      (α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh) ≠ 0) :
    let uth := pgl3ZUVStepU p α β u ut uh v vt vh z
    let vth := pgl3ZUVStepV p α β u ut uh v vt vh z
    let utb := pgl3ZUVStepU p α γ u ut ub v vt vb z
    let vtb := pgl3ZUVStepV p α γ u ut ub v vt vb z
    let c1 := (β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb
    let c2 := (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt
    let c3 := (α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh
    let S := c1 + c2 + c3
    pgl3ZUVStepU p β γ ut uth utb vt vth vtb (pgl3ZUVSideZT u ut v vt) =
      (c1 * ut + c2 * uh + c3 * ub) / S ∧
    pgl3ZUVStepV p β γ ut uth utb vt vth vtb (pgl3ZUVSideZT u ut v vt) =
      (c1 * vt + c2 * vh + c3 * vb) / S := by
  dsimp only
  have hKL1 := pgl3ZUV_K_shift p α β u ut uh v vt vh z hut_u hd_ab
  have hKL2 := pgl3ZUV_K_shift p α γ u ut ub v vt vb z hut_u hd_ag
  have hDL : pgl3ZUVDen p β γ ut (pgl3ZUVStepU p α β u ut uh v vt vh z)
      (pgl3ZUVStepU p α γ u ut ub v vt vb z) vt (pgl3ZUVStepV p α β u ut uh v vt vh z)
      (pgl3ZUVStepV p α γ u ut ub v vt vb z) (pgl3ZUVSideZT u ut v vt) =
      ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) *
        ((β ^ 3 - p ^ 3) * pgl3ZUVDen p α γ u ut ub v vt vb z * det3Pts u ut uh v vt vh -
         (γ ^ 3 - p ^ 3) * pgl3ZUVDen p α β u ut uh v vt vh z * det3Pts u ut ub v vt vb)) /
        (pgl3ZUVDen p α β u ut uh v vt vh z * pgl3ZUVDen p α γ u ut ub v vt vb z * (ut - u)) := by
    rw [pgl3ZUVDen_def, hKL1, hKL2]
    field_simp [hd_ab, hd_ag, hut_u]
  have hAKt_ne : (α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) ≠ 0 := by
    intro h0; apply hd_L; rw [hDL, h0, zero_mul, zero_div]
  have hQ_ne : (β ^ 3 - p ^ 3) * pgl3ZUVDen p α γ u ut ub v vt vb z * det3Pts u ut uh v vt vh -
      (γ ^ 3 - p ^ 3) * pgl3ZUVDen p α β u ut uh v vt vh z * det3Pts u ut ub v vt vb ≠ 0 := by
    intro h0; apply hd_L; rw [hDL, h0, mul_zero, zero_div]
  have hd_u : pgl3ZUVDen p α β u ut uh v vt vh z * pgl3ZUVDen p α γ u ut ub v vt vb z *
      (ut - u) ≠ 0 := mul_ne_zero (mul_ne_zero hd_ab hd_ag) hut_u
  have hNumU : (β ^ 3 - p ^ 3) * pgl3ZUVStepU p α γ u ut ub v vt vb z *
        (pgl3ZUVStepV p α β u ut uh v vt vh z - vt +
          (pgl3ZUVStepU p α β u ut uh v vt vh z - ut) * pgl3ZUVSideZT u ut v vt) -
      (γ ^ 3 - p ^ 3) * pgl3ZUVStepU p α β u ut uh v vt vh z *
        (pgl3ZUVStepV p α γ u ut ub v vt vb z - vt +
          (pgl3ZUVStepU p α γ u ut ub v vt vb z - ut) * pgl3ZUVSideZT u ut v vt) =
      ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) *
        ((β ^ 3 - p ^ 3) * ((α ^ 3 - p ^ 3) * ub * (vt - v + (ut - u) * z) -
          (γ ^ 3 - p ^ 3) * ut * (vb - v + (ub - u) * z)) * det3Pts u ut uh v vt vh -
        (γ ^ 3 - p ^ 3) * ((α ^ 3 - p ^ 3) * uh * (vt - v + (ut - u) * z) -
          (β ^ 3 - p ^ 3) * ut * (vh - v + (uh - u) * z)) * det3Pts u ut ub v vt vb)) /
        (pgl3ZUVDen p α β u ut uh v vt vh z * pgl3ZUVDen p α γ u ut ub v vt vb z * (ut - u)) := by
    rw [hKL1, hKL2, pgl3ZUVStepU_def, pgl3ZUVStepU_def]
    exact pgl3ZUV_num_aux (β ^ 3 - p ^ 3) (γ ^ 3 - p ^ 3) ut uh ub (ut - u)
      (vt - v + (ut - u) * z) (vh - v + (uh - u) * z) (vb - v + (ub - u) * z)
      (pgl3ZUVDen p α β u ut uh v vt vh z) (pgl3ZUVDen p α γ u ut ub v vt vb z)
      (det3Pts u ut uh v vt vh) (det3Pts u ut ub v vt vb) hd_ab hd_ag hut_u (α ^ 3 - p ^ 3)
  have hNumV : (β ^ 3 - p ^ 3) * pgl3ZUVStepV p α γ u ut ub v vt vb z *
        (pgl3ZUVStepV p α β u ut uh v vt vh z - vt +
          (pgl3ZUVStepU p α β u ut uh v vt vh z - ut) * pgl3ZUVSideZT u ut v vt) -
      (γ ^ 3 - p ^ 3) * pgl3ZUVStepV p α β u ut uh v vt vh z *
        (pgl3ZUVStepV p α γ u ut ub v vt vb z - vt +
          (pgl3ZUVStepU p α γ u ut ub v vt vb z - ut) * pgl3ZUVSideZT u ut v vt) =
      ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z) *
        ((β ^ 3 - p ^ 3) * ((α ^ 3 - p ^ 3) * vb * (vt - v + (ut - u) * z) -
          (γ ^ 3 - p ^ 3) * vt * (vb - v + (ub - u) * z)) * det3Pts u ut uh v vt vh -
        (γ ^ 3 - p ^ 3) * ((α ^ 3 - p ^ 3) * vh * (vt - v + (ut - u) * z) -
          (β ^ 3 - p ^ 3) * vt * (vh - v + (uh - u) * z)) * det3Pts u ut ub v vt vb)) /
        (pgl3ZUVDen p α β u ut uh v vt vh z * pgl3ZUVDen p α γ u ut ub v vt vb z * (ut - u)) := by
    rw [hKL1, hKL2, pgl3ZUVStepV_def, pgl3ZUVStepV_def]
    exact pgl3ZUV_num_aux (β ^ 3 - p ^ 3) (γ ^ 3 - p ^ 3) vt vh vb (ut - u)
      (vt - v + (ut - u) * z) (vh - v + (uh - u) * z) (vb - v + (ub - u) * z)
      (pgl3ZUVDen p α β u ut uh v vt vh z) (pgl3ZUVDen p α γ u ut ub v vt vb z)
      (det3Pts u ut uh v vt vh) (det3Pts u ut ub v vt vb) hd_ab hd_ag hut_u (α ^ 3 - p ^ 3)
  have hpoly := pgl3ZUV_faceL_poly p α β γ u ut uh ub v vt vh vb z
  dsimp only at hpoly
  refine ⟨?_, ?_⟩
  · rw [pgl3ZUVStepU_def, hDL, hNumU, div_div_div_cancel_right₀ hd_u, mul_div_mul_left _ _ hAKt_ne,
      div_eq_div_iff hQ_ne hS]
    exact hpoly.1
  · rw [pgl3ZUVStepV_def, hDL, hNumV, div_div_div_cancel_right₀ hd_u, mul_div_mul_left _ _ hAKt_ne,
      div_eq_div_iff hQ_ne hS]
    exact hpoly.2

/-- 3D consistency of the degenerate `(u, v, z)` system `\eqref{eq:sl3zuv}` around an elementary
`(α, β, γ)` cube (`main.tex:1815`), over an arbitrary field `K`. -/
theorem pgl3ZUV_cube_consistency (p α β γ u ut uh ub v vt vh vb z : K)
    (hut_u : ut - u ≠ 0) (huh_u : uh - u ≠ 0) (hub_u : ub - u ≠ 0)
    (hd_ab : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0)
    (hd_ag : pgl3ZUVDen p α γ u ut ub v vt vb z ≠ 0)
    (hd_bg : pgl3ZUVDen p β γ u uh ub v vh vb z ≠ 0)
    (hd_L : let uth := pgl3ZUVStepU p α β u ut uh v vt vh z
      let vth := pgl3ZUVStepV p α β u ut uh v vt vh z
      let utb := pgl3ZUVStepU p α γ u ut ub v vt vb z
      let vtb := pgl3ZUVStepV p α γ u ut ub v vt vb z
      pgl3ZUVDen p β γ ut uth utb vt vth vtb (pgl3ZUVSideZT u ut v vt) ≠ 0)
    (hd_M : let uth := pgl3ZUVStepU p α β u ut uh v vt vh z
      let vth := pgl3ZUVStepV p α β u ut uh v vt vh z
      let uhb := pgl3ZUVStepU p β γ u uh ub v vh vb z
      let vhb := pgl3ZUVStepV p β γ u uh ub v vh vb z
      pgl3ZUVDen p α γ uh uth uhb vh vth vhb (pgl3ZUVSideZH u uh v vh) ≠ 0)
    (hd_N : let utb := pgl3ZUVStepU p α γ u ut ub v vt vb z
      let vtb := pgl3ZUVStepV p α γ u ut ub v vt vb z
      let uhb := pgl3ZUVStepU p β γ u uh ub v vh vb z
      let vhb := pgl3ZUVStepV p β γ u uh ub v vh vb z
      pgl3ZUVDen p α β ub utb uhb vb vtb vhb (pgl3ZUVSideZT u ub v vb) ≠ 0)
    (hS : ((β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb +
      (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt +
      (α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh) ≠ 0) :
    let zt := pgl3ZUVSideZT u ut v vt; let zh := pgl3ZUVSideZH u uh v vh
    let zb := pgl3ZUVSideZT u ub v vb
    let uth := pgl3ZUVStepU p α β u ut uh v vt vh z
    let vth := pgl3ZUVStepV p α β u ut uh v vt vh z
    let utb := pgl3ZUVStepU p α γ u ut ub v vt vb z
    let vtb := pgl3ZUVStepV p α γ u ut ub v vt vb z
    let uhb := pgl3ZUVStepU p β γ u uh ub v vh vb z
    let vhb := pgl3ZUVStepV p β γ u uh ub v vh vb z
    let u123_L := pgl3ZUVStepU p β γ ut uth utb vt vth vtb zt
    let v123_L := pgl3ZUVStepV p β γ ut uth utb vt vth vtb zt
    let u123_M := pgl3ZUVStepU p α γ uh uth uhb vh vth vhb zh
    let v123_M := pgl3ZUVStepV p α γ uh uth uhb vh vth vhb zh
    let u123_N := pgl3ZUVStepU p α β ub utb uhb vb vtb vhb zb
    let v123_N := pgl3ZUVStepV p α β ub utb uhb vb vtb vhb zb
    u123_L = u123_M ∧ u123_M = u123_N ∧ v123_L = v123_M ∧ v123_M = v123_N := by
  dsimp only
  let c1 := (β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb
  let c2 := (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt
  let c3 := (α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh
  let S := c1 + c2 + c3
  let uSym := (c1 * ut + c2 * uh + c3 * ub) / S
  let vSym := (c1 * vt + c2 * vh + c3 * vb) / S
  have hswap : ∀ u₁ u₂ u₃ v₁ v₂ v₃ : K,
      det3Pts u₁ u₃ u₂ v₁ v₃ v₂ = -det3Pts u₁ u₂ u₃ v₁ v₂ v₃ := by
    intro u₁ u₂ u₃ v₁ v₂ v₃; rw [det3Pts_apply, det3Pts_apply]; ring
  have hL := pgl3ZUV_faceL_eq_sym p α β γ u ut uh ub v vt vh vb z hut_u hd_ab hd_ag hd_L hS
  have hS_M : ((α ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u ut ub v vt vb +
      (γ ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ub uh v vb vh +
      (β ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u uh ut v vh vt) ≠ 0 := by
    intro h0; apply hS
    rw [hswap u ub ut v vb vt, hswap u uh ub v vh vb, hswap u ut uh v vt vh] at h0
    linear_combination -h0
  have hd_ba : pgl3ZUVDen p β α u uh ut v vh vt z ≠ 0 := by
    intro h0; apply hd_ab; rw [pgl3ZUVDen_def] at h0 ⊢; linear_combination -h0
  have hd_M' : let uth' := pgl3ZUVStepU p β α u uh ut v vh vt z
      let vth' := pgl3ZUVStepV p β α u uh ut v vh vt z
      let uhb := pgl3ZUVStepU p β γ u uh ub v vh vb z
      let vhb := pgl3ZUVStepV p β γ u uh ub v vh vb z
      pgl3ZUVDen p α γ uh uth' uhb vh vth' vhb (pgl3ZUVSideZT u uh v vh) ≠ 0 := by
    simpa only [← pgl3ZUVStepU_swap p α β, ← pgl3ZUVStepV_swap p α β, pgl3ZUVSideZT_def,
      ← pgl3ZUVSideZH_def] using hd_M
  have hM := pgl3ZUV_faceL_eq_sym p β α γ u uh ut ub v vh vt vb z huh_u hd_ba hd_bg hd_M' hS_M
  simp only [← pgl3ZUVStepU_swap p α β, ← pgl3ZUVStepV_swap p α β, pgl3ZUVSideZT_def,
    ← pgl3ZUVSideZH_def] at hM
  have hS_N : ((α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh +
      (β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb +
      (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt) ≠ 0 := by
    intro h0; apply hS; linear_combination h0
  have hd_ga : pgl3ZUVDen p γ α u ub ut v vb vt z ≠ 0 := by
    intro h0; apply hd_ag; rw [pgl3ZUVDen_def] at h0 ⊢; linear_combination -h0
  have hd_gb : pgl3ZUVDen p γ β u ub uh v vb vh z ≠ 0 := by
    intro h0; apply hd_bg; rw [pgl3ZUVDen_def] at h0 ⊢; linear_combination -h0
  have hd_N' : let utb' := pgl3ZUVStepU p γ α u ub ut v vb vt z
      let vtb' := pgl3ZUVStepV p γ α u ub ut v vb vt z
      let uhb' := pgl3ZUVStepU p γ β u ub uh v vb vh z
      let vhb' := pgl3ZUVStepV p γ β u ub uh v vb vh z
      pgl3ZUVDen p α β ub utb' uhb' vb vtb' vhb' (pgl3ZUVSideZT u ub v vb) ≠ 0 := by
    simpa only [← pgl3ZUVStepU_swap p α γ, ← pgl3ZUVStepV_swap p α γ,
      ← pgl3ZUVStepU_swap p β γ, ← pgl3ZUVStepV_swap p β γ] using hd_N
  have hN := pgl3ZUV_faceL_eq_sym p γ α β u ub ut uh v vb vt vh z hub_u hd_ga hd_gb hd_N' hS_N
  simp only [← pgl3ZUVStepU_swap p α γ, ← pgl3ZUVStepV_swap p α γ,
    ← pgl3ZUVStepU_swap p β γ, ← pgl3ZUVStepV_swap p β γ] at hN
  have huLM_eq : ((β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb * ut +
        (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt * uh +
        (α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh * ub) / S =
      ((α ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u ut ub v vt vb * uh +
        (γ ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ub uh v vb vh * ut +
        (β ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u uh ut v vh vt * ub) /
      ((α ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u ut ub v vt vb +
        (γ ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ub uh v vb vh +
        (β ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u uh ut v vh vt) := by
    rw [hswap u ub ut v vb vt, hswap u uh ub v vh vb, hswap u ut uh v vt vh, ← neg_div_neg_eq]
    congr 1 <;> ring
  have huMN_eq : ((α ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u ut ub v vt vb * uh +
        (γ ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ub uh v vb vh * ut +
        (β ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u uh ut v vh vt * ub) /
      ((α ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u ut ub v vt vb +
        (γ ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ub uh v vb vh +
        (β ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u uh ut v vh vt) =
      ((α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh * ub +
        (β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb * ut +
        (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt * uh) /
      ((α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh +
        (β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb +
        (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt) := by
    rw [hswap u ub ut v vb vt, hswap u uh ub v vh vb, hswap u ut uh v vt vh, ← neg_div_neg_eq]
    congr 1 <;> ring
  have hvLM_eq : ((β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb * vt +
        (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt * vh +
        (α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh * vb) / S =
      ((α ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u ut ub v vt vb * vh +
        (γ ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ub uh v vb vh * vt +
        (β ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u uh ut v vh vt * vb) /
      ((α ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u ut ub v vt vb +
        (γ ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ub uh v vb vh +
        (β ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u uh ut v vh vt) := by
    rw [hswap u ub ut v vb vt, hswap u uh ub v vh vb, hswap u ut uh v vt vh, ← neg_div_neg_eq]
    congr 1 <;> ring
  have hvMN_eq : ((α ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u ut ub v vt vb * vh +
        (γ ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ub uh v vb vh * vt +
        (β ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u uh ut v vh vt * vb) /
      ((α ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u ut ub v vt vb +
        (γ ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ub uh v vb vh +
        (β ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u uh ut v vh vt) =
      ((α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh * vb +
        (β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb * vt +
        (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt * vh) /
      ((α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh +
        (β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb +
        (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt) := by
    rw [hswap u ub ut v vb vt, hswap u uh ub v vh vb, hswap u ut uh v vt vh, ← neg_div_neg_eq]
    congr 1 <;> ring
  exact ⟨hL.1.trans (huLM_eq.trans hM.1.symm), hM.1.trans (huMN_eq.trans hN.1.symm),
    hL.2.trans (hvLM_eq.trans hM.2.symm), hM.2.trans (hvMN_eq.trans hN.2.symm)⟩

/-- Non-vacuity witness showing the hypotheses of `pgl3ZUV_cube_consistency` hold jointly in `ℚ`. -/
theorem pgl3ZUV_cube_nonvacuous :
    let p : ℚ := 1; let α : ℚ := 2; let β : ℚ := 3; let γ : ℚ := 5
    let u : ℚ := 0; let ut : ℚ := 1; let uh : ℚ := 2; let ub : ℚ := 4
    let v : ℚ := 1; let vt : ℚ := 3; let vh : ℚ := 7; let vb : ℚ := 11; let z : ℚ := 2
    ut - u ≠ 0 ∧ uh - u ≠ 0 ∧ ub - u ≠ 0 ∧
    pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0 ∧
    pgl3ZUVDen p α γ u ut ub v vt vb z ≠ 0 ∧
    pgl3ZUVDen p β γ u uh ub v vh vb z ≠ 0 ∧
    pgl3ZUVDen p β γ ut (pgl3ZUVStepU p α β u ut uh v vt vh z)
      (pgl3ZUVStepU p α γ u ut ub v vt vb z) vt (pgl3ZUVStepV p α β u ut uh v vt vh z)
      (pgl3ZUVStepV p α γ u ut ub v vt vb z) (pgl3ZUVSideZT u ut v vt) ≠ 0 ∧
    pgl3ZUVDen p α γ uh (pgl3ZUVStepU p α β u ut uh v vt vh z)
      (pgl3ZUVStepU p β γ u uh ub v vh vb z) vh (pgl3ZUVStepV p α β u ut uh v vt vh z)
      (pgl3ZUVStepV p β γ u uh ub v vh vb z) (pgl3ZUVSideZH u uh v vh) ≠ 0 ∧
    pgl3ZUVDen p α β ub (pgl3ZUVStepU p α γ u ut ub v vt vb z)
      (pgl3ZUVStepU p β γ u uh ub v vh vb z) vb (pgl3ZUVStepV p α γ u ut ub v vt vb z)
      (pgl3ZUVStepV p β γ u uh ub v vh vb z) (pgl3ZUVSideZT u ub v vb) ≠ 0 ∧
    ((β ^ 3 - p ^ 3) * (γ ^ 3 - p ^ 3) * det3Pts u uh ub v vh vb +
      (γ ^ 3 - p ^ 3) * (α ^ 3 - p ^ 3) * det3Pts u ub ut v vb vt +
      (α ^ 3 - p ^ 3) * (β ^ 3 - p ^ 3) * det3Pts u ut uh v vt vh) ≠ 0 := by
  dsimp only
  simp only [pgl3ZUVStepU_def, pgl3ZUVStepV_def, pgl3ZUVSideZT_def, pgl3ZUVSideZH_def,
    pgl3ZUVDen_def, det3Pts_apply]
  norm_num

/-- First five-point coupled system `\eqref{sl3-invar}` (`(4.23a)`), using `(u, v)`, forward
shifts `(~, ^, ^~)`, and backward `n`-shift `(u_ub, v_ub)`. -/
def PGL3Quad5PtA (p α β u ut uh uth u_ub v vt vh vth v_ub : K) : Prop :=
  (ut - uth) / (uh - uth) = (vt - vth) / (vh - vth) ∧
  (ut - uth) / (uh - uth) = ((α ^ 3 - p ^ 3) / (β ^ 3 - p ^ 3)) *
    (det3Pts u ut u_ub v vt v_ub / det3Pts u uh u_ub v vh v_ub)

/-- Second five-point coupled system `\eqref{sl3-invar}` (`(4.23b)`), using backward `m`-shift
`(u_hb, v_hb)`. -/
def PGL3Quad5PtB (p α β u ut uh uth u_hb v vt vh vth v_hb : K) : Prop :=
  PGL3Quad5PtA p β α u uh ut uth u_hb v vh vt vth v_hb

theorem pgl3Quad5PtA_def (p α β u ut uh uth u_ub v vt vh vth v_ub : K) :
    PGL3Quad5PtA p α β u ut uh uth u_ub v vt vh vth v_ub =
      ((ut - uth) / (uh - uth) = (vt - vth) / (vh - vth) ∧
      (ut - uth) / (uh - uth) = ((α ^ 3 - p ^ 3) / (β ^ 3 - p ^ 3)) *
        (det3Pts u ut u_ub v vt v_ub / det3Pts u uh u_ub v vh v_ub)) := by
  rfl

theorem pgl3Quad5PtB_def (p α β u ut uh uth u_hb v vt vh vth v_hb : K) :
    PGL3Quad5PtB p α β u ut uh uth u_hb v vt vh vth v_hb =
      PGL3Quad5PtA p β α u uh ut uth u_hb v vh vt vth v_hb := by
  rfl

/-- Five-point coupled system `\eqref{sl3-invar}` on `ℤ × ℤ → K`. -/
def PGL3System5Pt (p α β : K) (u v : ℤ × ℤ → K) : Prop :=
  ∀ n m : ℤ,
    PGL3Quad5PtA p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
      (shift2N (shift2M u) (n, m)) (unShift2N u (n, m))
      (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m))
      (shift2N (shift2M v) (n, m)) (unShift2N v (n, m)) ∧
    PGL3Quad5PtB p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
      (shift2N (shift2M u) (n, m)) (unShift2M u (n, m))
      (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m))
      (shift2N (shift2M v) (n, m)) (unShift2M v (n, m))

theorem pgl3System5Pt_def (p α β : K) (u v : ℤ × ℤ → K) :
    PGL3System5Pt p α β u v =
      ∀ n m : ℤ,
        PGL3Quad5PtA p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
          (shift2N (shift2M u) (n, m)) (unShift2N u (n, m))
          (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m))
          (shift2N (shift2M v) (n, m)) (unShift2N v (n, m)) ∧
        PGL3Quad5PtB p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
          (shift2N (shift2M u) (n, m)) (unShift2M u (n, m))
          (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m))
          (shift2N (shift2M v) (n, m)) (unShift2M v (n, m)) := by
  rfl

/-- Eliminating `z` via `z * (u - u_ub) = v_ub - v` from `(4.22b,c)` yields `(4.23a)`. -/
theorem pgl3ZUV_to_5ptA {p α β u ut uh uth u_ub v vt vh vth v_ub z : K}
    (hu_ub : u - u_ub ≠ 0)
    (hden : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0)
    (huh_uth : uh - uth ≠ 0) (hvh_vth : vh - vth ≠ 0)
    (hz : z * (u - u_ub) = v_ub - v)
    (huth : uth = pgl3ZUVStepU p α β u ut uh v vt vh z)
    (hvth : vth = pgl3ZUVStepV p α β u ut uh v vt vh z) :
    PGL3Quad5PtA p α β u ut uh uth u_ub v vt vh vth v_ub := by
  rw [pgl3Quad5PtA_def]
  rw [pgl3ZUVStepU_def] at huth
  rw [pgl3ZUVStepV_def] at hvth
  set D := pgl3ZUVDen p α β u ut uh v vt vh z
  have hD : D ≠ 0 := hden
  have hut_uth_eq : ut - uth =
      ((α ^ 3 - p ^ 3) * (ut - uh) * (vt - v + (ut - u) * z)) / D := by
    rw [huth, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [D, pgl3ZUVDen_def]; ring
  have huh_uth_eq : uh - uth =
      ((β ^ 3 - p ^ 3) * (ut - uh) * (vh - v + (uh - u) * z)) / D := by
    rw [huth, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [D, pgl3ZUVDen_def]; ring
  have hvt_vth_eq : vt - vth =
      ((α ^ 3 - p ^ 3) * (vt - vh) * (vt - v + (ut - u) * z)) / D := by
    rw [hvth, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [D, pgl3ZUVDen_def]; ring
  have hvh_vth_eq : vh - vth =
      ((β ^ 3 - p ^ 3) * (vt - vh) * (vh - v + (uh - u) * z)) / D := by
    rw [hvth, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [D, pgl3ZUVDen_def]; ring
  have hut_uh : ut - uh ≠ 0 := by
    intro h0; apply huh_uth; rw [huh_uth_eq, h0, mul_zero, zero_mul, zero_div]
  have hvt_vh : vt - vh ≠ 0 := by
    intro h0; apply hvh_vth; rw [hvh_vth_eq, h0, mul_zero, zero_mul, zero_div]
  have hratio_u : (ut - uth) / (uh - uth) =
      ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z)) /
        ((β ^ 3 - p ^ 3) * (vh - v + (uh - u) * z)) := by
    rw [hut_uth_eq, huh_uth_eq, div_div_div_cancel_right₀ hD]
    rw [show (α ^ 3 - p ^ 3) * (ut - uh) * (vt - v + (ut - u) * z) =
        (ut - uh) * ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z)) by ring,
      show (β ^ 3 - p ^ 3) * (ut - uh) * (vh - v + (uh - u) * z) =
        (ut - uh) * ((β ^ 3 - p ^ 3) * (vh - v + (uh - u) * z)) by ring,
      mul_div_mul_left _ _ hut_uh]
  have hratio_v : (vt - vth) / (vh - vth) =
      ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z)) /
        ((β ^ 3 - p ^ 3) * (vh - v + (uh - u) * z)) := by
    rw [hvt_vth_eq, hvh_vth_eq, div_div_div_cancel_right₀ hD]
    rw [show (α ^ 3 - p ^ 3) * (vt - vh) * (vt - v + (ut - u) * z) =
        (vt - vh) * ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * z)) by ring,
      show (β ^ 3 - p ^ 3) * (vt - vh) * (vh - v + (uh - u) * z) =
        (vt - vh) * ((β ^ 3 - p ^ 3) * (vh - v + (uh - u) * z)) by ring,
      mul_div_mul_left _ _ hvt_vh]
  have hdet1_eq : det3Pts u ut u_ub v vt v_ub = (u - u_ub) * (vt - v + (ut - u) * z) := by
    rw [det3Pts_apply]; linear_combination -(ut - u) * hz
  have hdet2_eq : det3Pts u uh u_ub v vh v_ub = (u - u_ub) * (vh - v + (uh - u) * z) := by
    rw [det3Pts_apply]; linear_combination -(uh - u) * hz
  refine ⟨hratio_u.trans hratio_v.symm, ?_⟩
  rw [hratio_u, hdet1_eq, hdet2_eq, mul_div_mul_left _ _ hu_ub, div_mul_div_comm]

/-- Eliminating `z` via `z * (u - u_hb) = v_hb - v` from `(4.22b,c)` yields `(4.23b)`. -/
theorem pgl3ZUV_to_5ptB {p α β u ut uh uth u_hb v vt vh vth v_hb z : K}
    (hu_hb : u - u_hb ≠ 0)
    (hden : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0)
    (hut_uth : ut - uth ≠ 0) (hvt_vth : vt - vth ≠ 0)
    (hz : z * (u - u_hb) = v_hb - v)
    (huth : uth = pgl3ZUVStepU p α β u ut uh v vt vh z)
    (hvth : vth = pgl3ZUVStepV p α β u ut uh v vt vh z) :
    PGL3Quad5PtB p α β u ut uh uth u_hb v vt vh vth v_hb := by
  rw [pgl3Quad5PtB_def]
  have hden' : pgl3ZUVDen p β α u uh ut v vh vt z ≠ 0 := by
    rw [pgl3ZUVDen_def] at hden ⊢
    intro h0; apply hden; linear_combination -h0
  have huth' : uth = pgl3ZUVStepU p β α u uh ut v vh vt z := by
    rw [huth, ← pgl3ZUVStepU_swap]
  have hvth' : vth = pgl3ZUVStepV p β α u uh ut v vh vt z := by
    rw [hvth, ← pgl3ZUVStepV_swap]
  exact pgl3ZUV_to_5ptA hu_hb hden' hut_uth hvt_vth hz huth' hvth'

/-- Any nondegenerate solution of `PGL3ZUVSystem` solves the five-point coupled system
`PGL3System5Pt` (`\eqref{sl3-invar}`). -/
theorem pgl3ZUVSystem_to_5pt {p α β : K} {u v z : ℤ × ℤ → K}
    (hsys : PGL3ZUVSystem p α β u v z)
    (hu_ub : ∀ n m : ℤ, u (n, m) - unShift2N u (n, m) ≠ 0)
    (hu_hb : ∀ n m : ℤ, u (n, m) - unShift2M u (n, m) ≠ 0)
    (hden : ∀ n m : ℤ, pgl3ZUVDen p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
      (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ≠ 0)
    (hut_uth : ∀ n m : ℤ, shift2N u (n, m) - shift2N (shift2M u) (n, m) ≠ 0)
    (huh_uth : ∀ n m : ℤ, shift2M u (n, m) - shift2N (shift2M u) (n, m) ≠ 0)
    (hvt_vth : ∀ n m : ℤ, shift2N v (n, m) - shift2N (shift2M v) (n, m) ≠ 0)
    (hvh_vth : ∀ n m : ℤ, shift2M v (n, m) - shift2N (shift2M v) (n, m) ≠ 0) :
    PGL3System5Pt p α β u v := by
  intro n m
  obtain ⟨_, _, huth, hvth⟩ := hsys n m
  have hz_ub : z (n, m) * (u (n, m) - unShift2N u (n, m)) = unShift2N v (n, m) - v (n, m) := by
    have hprev := (hsys (n - 1) m).1
    simpa [shift2N_apply, unShift2N_apply, sub_add_cancel] using hprev
  have hz_hb : z (n, m) * (u (n, m) - unShift2M u (n, m)) = unShift2M v (n, m) - v (n, m) := by
    have hprev := (hsys n (m - 1)).2.1
    simpa [shift2M_apply, unShift2M_apply, sub_add_cancel] using hprev
  exact ⟨pgl3ZUV_to_5ptA (hu_ub n m) (hden n m) (huh_uth n m) (hvh_vth n m) hz_ub huth hvth,
    pgl3ZUV_to_5ptB (hu_hb n m) (hden n m) (hut_uth n m) (hvt_vth n m) hz_hb huth hvth⟩

/-- Converse recovery of `(4.22b,c)` from `(4.23a)` together with `z * (u - u_ub) = v_ub - v`. -/
theorem pgl3_5pt_to_zuv {p α β u ut uh uth u_ub v vt vh vth v_ub z : K}
    (hb : β ^ 3 - p ^ 3 ≠ 0) (hu_ub : u - u_ub ≠ 0)
    (hden : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0)
    (huh_uth : uh - uth ≠ 0) (hvh_vth : vh - vth ≠ 0)
    (hdet2 : det3Pts u uh u_ub v vh v_ub ≠ 0)
    (h5pt : PGL3Quad5PtA p α β u ut uh uth u_ub v vt vh vth v_ub)
    (hz : z * (u - u_ub) = v_ub - v) :
    uth = pgl3ZUVStepU p α β u ut uh v vt vh z ∧
    vth = pgl3ZUVStepV p α β u ut uh v vt vh z := by
  rw [pgl3Quad5PtA_def] at h5pt
  rcases h5pt with ⟨hcol, hrat⟩
  have hz' : z = (v_ub - v) / (u - u_ub) := eq_div_of_mul_eq hu_ub hz
  subst hz'
  rw [det3Pts_apply] at hdet2 hrat
  rw [det3Pts_apply] at hrat
  rw [div_eq_div_iff huh_uth hvh_vth] at hcol
  rw [div_mul_div_comm, div_eq_div_iff huh_uth (mul_ne_zero hb hdet2)] at hrat
  rw [pgl3ZUVDen_def] at hden
  rw [pgl3ZUVStepU_def, pgl3ZUVStepV_def, pgl3ZUVDen_def]
  have hden_k : (α ^ 3 - p ^ 3) * (vt - v + (ut - u) * ((v_ub - v) / (u - u_ub))) -
      (β ^ 3 - p ^ 3) * (vh - v + (uh - u) * ((v_ub - v) / (u - u_ub))) ≠ 0 := hden
  have hu_eq : uth = ((α ^ 3 - p ^ 3) * uh * (vt - v + (ut - u) * ((v_ub - v) / (u - u_ub))) -
      (β ^ 3 - p ^ 3) * ut * (vh - v + (uh - u) * ((v_ub - v) / (u - u_ub)))) /
      ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * ((v_ub - v) / (u - u_ub))) -
        (β ^ 3 - p ^ 3) * (vh - v + (uh - u) * ((v_ub - v) / (u - u_ub)))) := by
    rw [eq_div_iff hden_k]
    have hpoly : (u - u_ub) *
        (uth * ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * ((v_ub - v) / (u - u_ub))) -
            (β ^ 3 - p ^ 3) * (vh - v + (uh - u) * ((v_ub - v) / (u - u_ub)))) -
          ((α ^ 3 - p ^ 3) * uh * (vt - v + (ut - u) * ((v_ub - v) / (u - u_ub))) -
            (β ^ 3 - p ^ 3) * ut * (vh - v + (uh - u) * ((v_ub - v) / (u - u_ub))))) = 0 := by
      field_simp [hu_ub]
      linear_combination hrat
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left hu_ub)
  refine ⟨hu_eq, ?_⟩
  rw [eq_div_iff hden_k]
  have hpolyV : (uh - uth) *
      (vth * ((α ^ 3 - p ^ 3) * (vt - v + (ut - u) * ((v_ub - v) / (u - u_ub))) -
          (β ^ 3 - p ^ 3) * (vh - v + (uh - u) * ((v_ub - v) / (u - u_ub)))) -
        ((α ^ 3 - p ^ 3) * vh * (vt - v + (ut - u) * ((v_ub - v) / (u - u_ub))) -
          (β ^ 3 - p ^ 3) * vt * (vh - v + (uh - u) * ((v_ub - v) / (u - u_ub))))) = 0 := by
    have hu_mul := (eq_div_iff hden_k).mp hu_eq
    linear_combination (vh - vth) * hu_mul -
      ((β ^ 3 - p ^ 3) * (vh - v + (uh - u) * ((v_ub - v) / (u - u_ub)))) * hcol
  exact sub_eq_zero.mp ((mul_eq_zero.mp hpolyV).resolve_left huh_uth)

end FivePointAndConsistency

/-! ### 3. `PGL(3, K)` projective invariance (`(4.24)`) -/

section PGL3Invariance

variable {K : Type*} [Field K]

/-- Projective denominator `m_{31} u + m_{32} v + m_{33}` of the `PGL_3` action `(4.24)`. -/
def pgl3AffineDen (M : Matrix (Fin 3) (Fin 3) K) (u v : K) : K :=
  M 2 0 * u + M 2 1 * v + M 2 2

/-- First coordinate of the `PGL_3` projective transformation `(4.24)` on `(u, v)`. -/
def pgl3ActU (M : Matrix (Fin 3) (Fin 3) K) (u v : K) : K :=
  (M 0 0 * u + M 0 1 * v + M 0 2) / pgl3AffineDen M u v

/-- Second coordinate of the `PGL_3` projective transformation `(4.24)` on `(u, v)`. -/
def pgl3ActV (M : Matrix (Fin 3) (Fin 3) K) (u v : K) : K :=
  (M 1 0 * u + M 1 1 * v + M 1 2) / pgl3AffineDen M u v

/-- Affine-chart action `(4.24)` of a `3 × 3` matrix `M` on `(u, v) : K × K`. -/
def pgl3Act (M : Matrix (Fin 3) (Fin 3) K) (x : K × K) : K × K :=
  (pgl3ActU M x.1 x.2, pgl3ActV M x.1 x.2)

theorem pgl3AffineDen_def (M : Matrix (Fin 3) (Fin 3) K) (u v : K) :
    pgl3AffineDen M u v = M 2 0 * u + M 2 1 * v + M 2 2 := by rfl

theorem pgl3ActU_def (M : Matrix (Fin 3) (Fin 3) K) (u v : K) :
    pgl3ActU M u v = (M 0 0 * u + M 0 1 * v + M 0 2) / pgl3AffineDen M u v := by rfl

theorem pgl3ActV_def (M : Matrix (Fin 3) (Fin 3) K) (u v : K) :
    pgl3ActV M u v = (M 1 0 * u + M 1 1 * v + M 1 2) / pgl3AffineDen M u v := by rfl

theorem pgl3Act_def (M : Matrix (Fin 3) (Fin 3) K) (x : K × K) :
    pgl3Act M x = (pgl3ActU M x.1 x.2, pgl3ActV M x.1 x.2) := by rfl

/-- Scalar multiples `c • M` (`c ≠ 0`) induce the same transformation `(4.24)`, descending cleanly
to `PGL(3, K)` (`Matrix.ProjGenLinGroup (Fin 3) K`). -/
theorem pgl3Act_scalar (M : Matrix (Fin 3) (Fin 3) K) {c : K} (hc : c ≠ 0) (x : K × K) :
    pgl3Act (c • M) x = pgl3Act M x := by
  simp only [pgl3Act_def, pgl3ActU_def, pgl3ActV_def, pgl3AffineDen_def, Matrix.smul_apply,
    smul_eq_mul]
  refine Prod.ext ?_ ?_
  · rw [show c * M 0 0 * x.1 + c * M 0 1 * x.2 + c * M 0 2 =
        c * (M 0 0 * x.1 + M 0 1 * x.2 + M 0 2) by ring,
      show c * M 2 0 * x.1 + c * M 2 1 * x.2 + c * M 2 2 =
        c * (M 2 0 * x.1 + M 2 1 * x.2 + M 2 2) by ring,
      mul_div_mul_left _ _ hc]
  · rw [show c * M 1 0 * x.1 + c * M 1 1 * x.2 + c * M 1 2 =
        c * (M 1 0 * x.1 + M 1 1 * x.2 + M 1 2) by ring,
      show c * M 2 0 * x.1 + c * M 2 1 * x.2 + c * M 2 2 =
        c * (M 2 0 * x.1 + M 2 1 * x.2 + M 2 2) by ring,
      mul_div_mul_left _ _ hc]

/-- Homogeneous compatibility with `ℙ K (Fin 3 → K)`: on the affine chart `pgl3AffineDen M u v ≠ 0`,
`![pgl3ActU M u v, pgl3ActV M u v, 1]` and `M.mulVec ![u, v, 1]` represent the same point in
`ℙ K (Fin 3 → K)`. -/
theorem pgl3Act_mk_proj (M : Matrix.GeneralLinearGroup (Fin 3) K) {u v : K}
    (hd : pgl3AffineDen M.1 u v ≠ 0) :
    let h1 : (![pgl3ActU M.1 u v, pgl3ActV M.1 u v, 1] : Fin 3 → K) ≠ 0 := by
      intro h0; have := congrFun h0 2; simp at this
    let h2 : (M.1.mulVec ![u, v, 1] : Fin 3 → K) ≠ 0 := by
      intro h0
      have h2' := congrFun h0 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one,
        Pi.zero_apply] at h2'
      rw [← pgl3AffineDen_def] at h2'
      exact hd h2'
    Projectivization.mk K ![pgl3ActU M.1 u v, pgl3ActV M.1 u v, 1] h1 =
      Projectivization.mk K (M.1.mulVec ![u, v, 1]) h2 := by
  intro h1 h2
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨(Units.mk0 (pgl3AffineDen M.1 u v) hd)⁻¹, ?_⟩
  have hden : M.1 2 0 * u + M.1 2 1 * v + M.1 2 2 ≠ 0 := by rwa [← pgl3AffineDen_def]
  ext i
  fin_cases i <;>
    simp [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, pgl3ActU_def, pgl3ActV_def, pgl3AffineDen_def] <;>
    field_simp [hden]

/-- Multiplicative transformation law of the `3 × 3` determinant `det3Pts` under `(4.24)`. -/
theorem det3Pts_pgl3Act (M : Matrix (Fin 3) (Fin 3) K) {u₁ u₂ u₃ v₁ v₂ v₃ : K}
    (hd₁ : pgl3AffineDen M u₁ v₁ ≠ 0) (hd₂ : pgl3AffineDen M u₂ v₂ ≠ 0)
    (hd₃ : pgl3AffineDen M u₃ v₃ ≠ 0) :
    det3Pts (pgl3ActU M u₁ v₁) (pgl3ActU M u₂ v₂) (pgl3ActU M u₃ v₃)
      (pgl3ActV M u₁ v₁) (pgl3ActV M u₂ v₂) (pgl3ActV M u₃ v₃) =
      (M.det / (pgl3AffineDen M u₁ v₁ * pgl3AffineDen M u₂ v₂ * pgl3AffineDen M u₃ v₃)) *
        det3Pts u₁ u₂ u₃ v₁ v₂ v₃ := by
  set d₁ := pgl3AffineDen M u₁ v₁
  set d₂ := pgl3AffineDen M u₂ v₂
  set d₃ := pgl3AffineDen M u₃ v₃
  set a₁ := M 0 0 * u₁ + M 0 1 * v₁ + M 0 2
  set a₂ := M 0 0 * u₂ + M 0 1 * v₂ + M 0 2
  set a₃ := M 0 0 * u₃ + M 0 1 * v₃ + M 0 2
  set b₁ := M 1 0 * u₁ + M 1 1 * v₁ + M 1 2
  set b₂ := M 1 0 * u₂ + M 1 1 * v₂ + M 1 2
  set b₃ := M 1 0 * u₃ + M 1 1 * v₃ + M 1 2
  have h123 : d₁ * d₂ * d₃ ≠ 0 := mul_ne_zero (mul_ne_zero hd₁ hd₂) hd₃
  change det3Pts (a₁ / d₁) (a₂ / d₂) (a₃ / d₃) (b₁ / d₁) (b₂ / d₂) (b₃ / d₃) =
    (M.det / (d₁ * d₂ * d₃)) * det3Pts u₁ u₂ u₃ v₁ v₂ v₃
  rw [det3Pts_apply, det3Pts_apply]
  have hnum : (a₂ / d₂ - a₁ / d₁) * (b₃ / d₃ - b₁ / d₁) -
      (a₃ / d₃ - a₁ / d₁) * (b₂ / d₂ - b₁ / d₁) =
      (Matrix.of ![![a₁, a₂, a₃], ![b₁, b₂, b₃], ![d₁, d₂, d₃]]).det / (d₁ * d₂ * d₃) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hd₁, hd₂, hd₃]; ring
  have hfac : (Matrix.of ![![a₁, a₂, a₃], ![b₁, b₂, b₃], ![d₁, d₂, d₃]]).det =
      M.det * ((u₂ - u₁) * (v₃ - v₁) - (u₃ - u₁) * (v₂ - v₁)) := by
    have hm : Matrix.of ![![a₁, a₂, a₃], ![b₁, b₂, b₃], ![d₁, d₂, d₃]] =
        M * Matrix.of ![![u₁, u₂, u₃], ![v₁, v₂, v₃], ![1, 1, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃,
          pgl3AffineDen_def]
    rw [hm, Matrix.det_mul]
    congr 1
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hnum, hfac, div_mul_eq_mul_div]

private lemma pgl3_collinear_ratio_eq (M : Matrix (Fin 3) (Fin 3) K)
    {ut uh uth vt vh vth : K}
    (hdt : pgl3AffineDen M ut vt ≠ 0) (hdh : pgl3AffineDen M uh vh ≠ 0)
    (hdth : pgl3AffineDen M uth vth ≠ 0)
    (hcol : (ut - uth) * (vh - vth) = (vt - vth) * (uh - uth)) :
    (pgl3ActU M ut vt - pgl3ActU M uth vth) * (pgl3ActV M uh vh - pgl3ActV M uth vth) =
      (pgl3ActV M ut vt - pgl3ActV M uth vth) * (pgl3ActU M uh vh - pgl3ActU M uth vth) ∧
    (uh - uth) * (pgl3ActU M ut vt - pgl3ActU M uth vth) * pgl3AffineDen M ut vt =
      pgl3AffineDen M uh vh * (ut - uth) * (pgl3ActU M uh vh - pgl3ActU M uth vth) := by
  set dt := pgl3AffineDen M ut vt
  set dh := pgl3AffineDen M uh vh
  set dth := pgl3AffineDen M uth vth
  set at' := M 0 0 * ut + M 0 1 * vt + M 0 2
  set ah' := M 0 0 * uh + M 0 1 * vh + M 0 2
  set ath' := M 0 0 * uth + M 0 1 * vth + M 0 2
  set bt' := M 1 0 * ut + M 1 1 * vt + M 1 2
  set bh' := M 1 0 * uh + M 1 1 * vh + M 1 2
  set bth' := M 1 0 * uth + M 1 1 * vth + M 1 2
  change (at' / dt - ath' / dth) * (bh' / dh - bth' / dth) =
      (bt' / dt - bth' / dth) * (ah' / dh - ath' / dth) ∧
    (uh - uth) * (at' / dt - ath' / dth) * dt = dh * (ut - uth) * (ah' / dh - ath' / dth)
  constructor
  · have h1 : at' / dt - ath' / dth = (at' * dth - ath' * dt) / (dt * dth) := by
      field_simp [hdt, hdth]
    have h2 : bh' / dh - bth' / dth = (bh' * dth - bth' * dh) / (dh * dth) := by
      field_simp [hdh, hdth]
    have h3 : bt' / dt - bth' / dth = (bt' * dth - bth' * dt) / (dt * dth) := by
      field_simp [hdt, hdth]
    have h4 : ah' / dh - ath' / dth = (ah' * dth - ath' * dh) / (dh * dth) := by
      field_simp [hdh, hdth]
    rw [h1, h2, h3, h4, div_mul_div_comm, div_mul_div_comm]
    congr 1
    have hp : (at' * dth - ath' * dt) * (bh' * dth - bth' * dh) -
        (bt' * dth - bth' * dt) * (ah' * dth - ath' * dh) =
        dth * M.det * ((ut - uth) * (vh - vth) - (vt - vth) * (uh - uth)) := by
      simp only [at', ah', ath', bt', bh', bth', dt, dh, dth, pgl3AffineDen_def,
        Matrix.det_fin_three]
      ring
    linear_combination hp + (dth * M.det) * hcol
  · have h1 : (uh - uth) * (at' / dt - ath' / dth) * dt =
        (uh - uth) * (at' * dth - ath' * dt) / dth := by
      field_simp [hdt, hdth]
    have h2 : dh * (ut - uth) * (ah' / dh - ath' / dth) =
        (ut - uth) * (ah' * dth - ath' * dh) / dth := by
      field_simp [hdh, hdth]
    rw [h1, h2]; congr 1
    have hp : (uh - uth) * (at' * dth - ath' * dt) - (ut - uth) * (ah' * dth - ath' * dh) =
        ((M 0 0 * M 2 1 - M 0 1 * M 2 0) * uth + (M 0 2 * M 2 1 - M 0 1 * M 2 2)) *
          ((ut - uth) * (vh - vth) - (vt - vth) * (uh - uth)) := by
      simp only [at', ah', ath', dt, dh, dth, pgl3AffineDen_def]; ring
    linear_combination hp +
      ((M 0 0 * M 2 1 - M 0 1 * M 2 0) * uth + (M 0 2 * M 2 1 - M 0 1 * M 2 2)) * hcol

/-- `PGL_3` invariance of the first five-point equation `(4.23a)` under any invertible `3 × 3`
matrix `M : Matrix.GeneralLinearGroup (Fin 3) K`. -/
theorem pgl3Quad5PtA_invariant (M : Matrix.GeneralLinearGroup (Fin 3) K)
    {p α β u ut uh uth u_ub v vt vh vth v_ub : K}
    (hd0 : pgl3AffineDen M.1 u v ≠ 0) (hdt : pgl3AffineDen M.1 ut vt ≠ 0)
    (hdh : pgl3AffineDen M.1 uh vh ≠ 0) (hdth : pgl3AffineDen M.1 uth vth ≠ 0)
    (hdub : pgl3AffineDen M.1 u_ub v_ub ≠ 0)
    (huh_uth : uh - uth ≠ 0) (hvh_vth : vh - vth ≠ 0)
    (huh'_uth' : pgl3ActU M.1 uh vh - pgl3ActU M.1 uth vth ≠ 0)
    (hvh'_vth' : pgl3ActV M.1 uh vh - pgl3ActV M.1 uth vth ≠ 0)
    (hb : β ^ 3 - p ^ 3 ≠ 0) (hdet2 : det3Pts u uh u_ub v vh v_ub ≠ 0)
    (h5pt : PGL3Quad5PtA p α β u ut uh uth u_ub v vt vh vth v_ub) :
    PGL3Quad5PtA p α β (pgl3ActU M.1 u v) (pgl3ActU M.1 ut vt) (pgl3ActU M.1 uh vh)
      (pgl3ActU M.1 uth vth) (pgl3ActU M.1 u_ub v_ub)
      (pgl3ActV M.1 u v) (pgl3ActV M.1 ut vt) (pgl3ActV M.1 uh vh)
      (pgl3ActV M.1 uth vth) (pgl3ActV M.1 u_ub v_ub) := by
  rw [pgl3Quad5PtA_def] at h5pt ⊢
  rcases h5pt with ⟨hcol, hrat⟩
  rw [div_eq_div_iff huh_uth hvh_vth] at hcol
  obtain ⟨hcol', hscale⟩ := pgl3_collinear_ratio_eq M.1 hdt hdh hdth hcol
  have hMdet : M.1.det ≠ 0 := M.det.isUnit.ne_zero
  have hdet2' : det3Pts (pgl3ActU M.1 u v) (pgl3ActU M.1 uh vh) (pgl3ActU M.1 u_ub v_ub)
      (pgl3ActV M.1 u v) (pgl3ActV M.1 uh vh) (pgl3ActV M.1 u_ub v_ub) ≠ 0 := by
    rw [det3Pts_pgl3Act M.1 hd0 hdh hdub]
    exact mul_ne_zero (div_ne_zero hMdet (mul_ne_zero (mul_ne_zero hd0 hdh) hdub)) hdet2
  refine ⟨(div_eq_div_iff huh'_uth' hvh'_vth').mpr hcol', ?_⟩
  rw [div_mul_div_comm, div_eq_div_iff huh'_uth' (mul_ne_zero hb hdet2')]
  rw [det3Pts_pgl3Act M.1 hd0 hdt hdub, det3Pts_pgl3Act M.1 hd0 hdh hdub]
  rw [div_mul_div_comm, div_eq_div_iff huh_uth (mul_ne_zero hb hdet2)] at hrat
  have hrat' : (ut - uth) * (β ^ 3 - p ^ 3) * det3Pts u uh u_ub v vh v_ub =
      (α ^ 3 - p ^ 3) * det3Pts u ut u_ub v vt v_ub * (uh - uth) := by linear_combination hrat
  have hpoly : (uh - uth) *
      ((pgl3ActU M.1 ut vt - pgl3ActU M.1 uth vth) * (β ^ 3 - p ^ 3) *
          det3Pts u uh u_ub v vh v_ub * pgl3AffineDen M.1 ut vt -
        (α ^ 3 - p ^ 3) * det3Pts u ut u_ub v vt v_ub *
          (pgl3ActU M.1 uh vh - pgl3ActU M.1 uth vth) * pgl3AffineDen M.1 uh vh) = 0 := by
    linear_combination (β ^ 3 - p ^ 3) * det3Pts u uh u_ub v vh v_ub * hscale +
      pgl3AffineDen M.1 uh vh * (pgl3ActU M.1 uh vh - pgl3ActU M.1 uth vth) * hrat'
  have hmain := sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left huh_uth)
  field_simp [hd0, hdt, hdh, hdub, hMdet]
  linear_combination hmain

/-- `PGL_3` invariance of the second five-point equation `(4.23b)` under any `M : GL (Fin 3) K`. -/
theorem pgl3Quad5PtB_invariant (M : Matrix.GeneralLinearGroup (Fin 3) K)
    {p α β u ut uh uth u_hb v vt vh vth v_hb : K}
    (hd0 : pgl3AffineDen M.1 u v ≠ 0) (hdt : pgl3AffineDen M.1 ut vt ≠ 0)
    (hdh : pgl3AffineDen M.1 uh vh ≠ 0) (hdth : pgl3AffineDen M.1 uth vth ≠ 0)
    (hdhb : pgl3AffineDen M.1 u_hb v_hb ≠ 0)
    (hut_uth : ut - uth ≠ 0) (hvt_vth : vt - vth ≠ 0)
    (hut'_uth' : pgl3ActU M.1 ut vt - pgl3ActU M.1 uth vth ≠ 0)
    (hvt'_vth' : pgl3ActV M.1 ut vt - pgl3ActV M.1 uth vth ≠ 0)
    (ha : α ^ 3 - p ^ 3 ≠ 0) (hdet2 : det3Pts u ut u_hb v vt v_hb ≠ 0)
    (h5pt : PGL3Quad5PtB p α β u ut uh uth u_hb v vt vh vth v_hb) :
    PGL3Quad5PtB p α β (pgl3ActU M.1 u v) (pgl3ActU M.1 ut vt) (pgl3ActU M.1 uh vh)
      (pgl3ActU M.1 uth vth) (pgl3ActU M.1 u_hb v_hb)
      (pgl3ActV M.1 u v) (pgl3ActV M.1 ut vt) (pgl3ActV M.1 uh vh)
      (pgl3ActV M.1 uth vth) (pgl3ActV M.1 u_hb v_hb) :=
  pgl3Quad5PtA_invariant M hd0 hdh hdt hdth hdhb hut_uth hvt_vth hut'_uth' hvt'_vth' ha hdet2 h5pt

/-- Full `PGL_3` lattice-system invariance of `\eqref{sl3-invar}` (`(4.23a,b)`): for any
`g : PGL(3, K)` (`Matrix.ProjGenLinGroup (Fin 3) K`) and any representative
`M : Matrix.GeneralLinearGroup (Fin 3) K` with `Matrix.ProjGenLinGroup.mk M = g` (scalar multiples
`c • M` act identically by `pgl3Act_scalar`), the action `(4.24)` sends a nondegenerate solution
`(u, v)` of `PGL3System5Pt` to another solution of `PGL3System5Pt`. -/
theorem pgl3System5Pt_invariant (g : Matrix.ProjGenLinGroup (Fin 3) K) {p α β : K}
    {u v : ℤ × ℤ → K}
    (ha : α ^ 3 - p ^ 3 ≠ 0) (hb : β ^ 3 - p ^ 3 ≠ 0)
    (hsys : PGL3System5Pt p α β u v)
    (hut_uth : ∀ n m : ℤ, shift2N u (n, m) - shift2N (shift2M u) (n, m) ≠ 0)
    (huh_uth : ∀ n m : ℤ, shift2M u (n, m) - shift2N (shift2M u) (n, m) ≠ 0)
    (hvt_vth : ∀ n m : ℤ, shift2N v (n, m) - shift2N (shift2M v) (n, m) ≠ 0)
    (hvh_vth : ∀ n m : ℤ, shift2M v (n, m) - shift2N (shift2M v) (n, m) ≠ 0)
    (hdetA : ∀ n m : ℤ, det3Pts (u (n, m)) (shift2M u (n, m)) (unShift2N u (n, m))
      (v (n, m)) (shift2M v (n, m)) (unShift2N v (n, m)) ≠ 0)
    (hdetB : ∀ n m : ℤ, det3Pts (u (n, m)) (shift2N u (n, m)) (unShift2M u (n, m))
      (v (n, m)) (shift2N v (n, m)) (unShift2M v (n, m)) ≠ 0) :
    ∀ M : Matrix.GeneralLinearGroup (Fin 3) K, Matrix.ProjGenLinGroup.mk M = g →
      (∀ n m : ℤ, pgl3AffineDen M.1 (u (n, m)) (v (n, m)) ≠ 0) →
      (∀ n m : ℤ, pgl3ActU M.1 (shift2N u (n, m)) (shift2N v (n, m)) -
        pgl3ActU M.1 (shift2N (shift2M u) (n, m)) (shift2N (shift2M v) (n, m)) ≠ 0) →
      (∀ n m : ℤ, pgl3ActU M.1 (shift2M u (n, m)) (shift2M v (n, m)) -
        pgl3ActU M.1 (shift2N (shift2M u) (n, m)) (shift2N (shift2M v) (n, m)) ≠ 0) →
      (∀ n m : ℤ, pgl3ActV M.1 (shift2N u (n, m)) (shift2N v (n, m)) -
        pgl3ActV M.1 (shift2N (shift2M u) (n, m)) (shift2N (shift2M v) (n, m)) ≠ 0) →
      (∀ n m : ℤ, pgl3ActV M.1 (shift2M u (n, m)) (shift2M v (n, m)) -
        pgl3ActV M.1 (shift2N (shift2M u) (n, m)) (shift2N (shift2M v) (n, m)) ≠ 0) →
      PGL3System5Pt p α β (fun q ↦ (pgl3Act M.1 (u q, v q)).1)
        (fun q ↦ (pgl3Act M.1 (u q, v q)).2) := by
  intro M _ hd hut' huh' hvt' hvh' n m
  rcases hsys n m with ⟨hA, hB⟩
  have h_uh_uth := huh_uth n m
  have h_vh_vth := hvh_vth n m
  have h_ut_uth := hut_uth n m
  have h_vt_vth := hvt_vth n m
  have h_detA := hdetA n m
  have h_detB := hdetB n m
  have h_hut' := hut' n m
  have h_huh' := huh' n m
  have h_hvt' := hvt' n m
  have h_hvh' := hvh' n m
  simp only [shift2N_apply, shift2M_apply] at h_uh_uth h_vh_vth h_ut_uth h_vt_vth
  simp only [shift2N_apply, shift2M_apply] at h_hut' h_huh' h_hvt' h_hvh'
  simp only [shift2M_apply, unShift2N_apply] at h_detA
  simp only [shift2N_apply, unShift2M_apply] at h_detB
  simp only [shift2N_apply, shift2M_apply, unShift2N_apply] at hA
  simp only [shift2N_apply, shift2M_apply, unShift2M_apply] at hB
  simp only [pgl3Act_def, shift2N_apply, shift2M_apply, unShift2N_apply, unShift2M_apply]
  refine ⟨?_, ?_⟩
  · exact pgl3Quad5PtA_invariant M (hd n m) (hd (n + 1) m) (hd n (m + 1)) (hd (n + 1) (m + 1))
      (hd (n - 1) m) h_uh_uth h_vh_vth h_huh' h_hvh' hb h_detA hA
  · exact pgl3Quad5PtB_invariant M (hd n m) (hd (n + 1) m) (hd n (m + 1)) (hd (n + 1) (m + 1))
      (hd n (m - 1)) h_ut_uth h_vt_vth h_hut' h_hvt' ha h_detB hB

end PGL3Invariance

end Papers.arxiv_2601_05565
