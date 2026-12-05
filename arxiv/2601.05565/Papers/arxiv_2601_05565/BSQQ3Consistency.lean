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

public import Papers.arxiv_2601_05565.Defs
public import Papers.arxiv_2601_05565.BSQQ3
public import Papers.arxiv_2601_05565.BSQQ3Properties
public import Papers.arxiv_2601_05565.BSQQ3CubeFrac

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3D Consistency of the Lattice BSQ-Q3 System (Theorem 4.1)

Formalization of Theorem 4.1 (`main.tex:1792–1798`) of Sun–Zhang–Nijhoff (`arXiv:2601.05565v1`):
consistency around an elementary `(α, β, γ)` cube for the non-autonomous three-component lattice
BSQ-Q3 system `\eqref{eq:fuvz}` (`BSQQ3System`) over any field `K`, proved by transferring
`frac_bsqQ3_cube_consistency` from `FracPoly 15` via `RatLoc`, together with an explicit rational
non-vacuity witness.

## Main declarations

* `BSQQ3CubeAdmissible`: explicit denominator nonvanishing conditions around an elementary
  `(α, β, γ)` cube for the side equations `\eqref{eq:tz}`, `\eqref{eq:hz}`, planar steps
  `\eqref{eq:thuu}`, `\eqref{eq:thv}`, and evolutionary step `\eqref{eq:thzz}`.
* `theorem_4_1_cube_consistency`: Theorem 4.1 over an arbitrary field `K`: the three top-face
  determinations `(u123_L, v123_L, z123_L)`, `(u123_M, v123_M, z123_M)`, and
  `(u123_N, v123_N, z123_N)` agree, and all six top-edge side equations agree with `z123`.
* `theorem_4_1_nonvacuous`: explicit `ℚ` witness proving joint consistency of
  `BSQQ3CubeAdmissible`.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Theorem 4.1 (lines 1792–1798): `BSQQ3CubeAdmissible`, `theorem_4_1_cube_consistency`,
    `theorem_4_1_nonvacuous`.

## Formalization Notes

None in the 3D consistency theorem statement itself (using the repaired `(1.7a,b)` and
`(4.20)–(4.21)` formulas from `BSQQ3.lean` and `BSQQ3Properties.lean`).
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. Cube admissibility predicate -/

section Admissibility

/-- Admissibility condition for the elementary `(α, β, γ)` cube initial-value problem
(`main.tex:1792–1798`): nonvanishing of `p^3 - α^3`, `p^3 - β^3`, `p^3 - γ^3` and all side,
quadrilateral `(u, v)`, and evolutionary `z` denominators across the six faces of the cube. -/
def BSQQ3CubeAdmissible {K : Type*} [Field K] (p q α β γ Δ u ut uh ub v vt vh vb z : K) :
    Prop :=
  let zt := bsqQ3SideZT p q α Δ u ut v vt z
  let zh := bsqQ3SideZH p q β Δ u uh v vh z
  let zb := bsqQ3SideZT p q γ Δ u ub v vb z
  let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
  let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
  let zth := bsqQ3StepZ p q α β Δ u ut uh v vt vh
  let utb := bsqQ3StepU p q α γ Δ u ut ub v vt vb z
  let vtb := bsqQ3StepV p q α γ Δ u ut ub v vt vb z
  let ztb := bsqQ3StepZ p q α γ Δ u ut ub v vt vb
  let uhb := bsqQ3StepU p q β γ Δ u uh ub v vh vb z
  let vhb := bsqQ3StepV p q β γ Δ u uh ub v vh vb z
  let zhb := bsqQ3StepZ p q β γ Δ u uh ub v vh vb
  let Δ_a := (bsqSig3 q α / bsqS3 p α) * Δ
  let Δ_b := (bsqTau3 q β / bsqT3 p β) * Δ
  let Δ_g := (bsqSig3 q γ / bsqS3 p γ) * Δ
  let Δ_ab := (bsqTau3 q β / bsqT3 p β) * Δ_a
  let Δ_ag := (bsqSig3 q γ / bsqS3 p γ) * Δ_a
  let Δ_bg := (bsqSig3 q γ / bsqS3 p γ) * Δ_b
  let u123_L := bsqQ3StepU p q β γ Δ_a ut uth utb vt vth vtb zt
  let v123_L := bsqQ3StepV p q β γ Δ_a ut uth utb vt vth vtb zt
  let u123_M := bsqQ3StepU p q α γ Δ_b uh uth uhb vh vth vhb zh
  let v123_M := bsqQ3StepV p q α γ Δ_b uh uth uhb vh vth vhb zh
  let u123_N := bsqQ3StepU p q α β Δ_g ub utb uhb vb vtb vhb zb
  let v123_N := bsqQ3StepV p q α β Δ_g ub utb uhb vb vtb vhb zb
  bsqS3 p α ≠ 0 ∧ bsqT3 p β ≠ 0 ∧ bsqS3 p γ ≠ 0 ∧
  bsqSideDen p q α Δ u ut v vt z ≠ 0 ∧
  bsqSideDen p q β Δ u uh v vh z ≠ 0 ∧
  bsqSideDen p q γ Δ u ub v vb z ≠ 0 ∧
  bsqUVDen p q α β u ut uh v vt vh z ≠ 0 ∧ bsqZDen p q α β Δ u ut uh v vt vh ≠ 0 ∧
  bsqUVDen p q α γ u ut ub v vt vb z ≠ 0 ∧ bsqZDen p q α γ Δ u ut ub v vt vb ≠ 0 ∧
  bsqUVDen p q β γ u uh ub v vh vb z ≠ 0 ∧ bsqZDen p q β γ Δ u uh ub v vh vb ≠ 0 ∧
  bsqSideDen p q β Δ_a ut uth vt vth zt ≠ 0 ∧ bsqSideDen p q α Δ_b uh uth vh vth zh ≠ 0 ∧
  bsqSideDen p q γ Δ_a ut utb vt vtb zt ≠ 0 ∧ bsqSideDen p q α Δ_g ub utb vb vtb zb ≠ 0 ∧
  bsqSideDen p q γ Δ_b uh uhb vh vhb zh ≠ 0 ∧ bsqSideDen p q β Δ_g ub uhb vb vhb zb ≠ 0 ∧
  bsqUVDen p q β γ ut uth utb vt vth vtb zt ≠ 0 ∧
  bsqZDen p q β γ Δ_a ut uth utb vt vth vtb ≠ 0 ∧
  bsqUVDen p q α γ uh uth uhb vh vth vhb zh ≠ 0 ∧
  bsqZDen p q α γ Δ_b uh uth uhb vh vth vhb ≠ 0 ∧
  bsqUVDen p q α β ub utb uhb vb vtb vhb zb ≠ 0 ∧
  bsqZDen p q α β Δ_g ub utb uhb vb vtb vhb ≠ 0 ∧
  bsqSideDen p q γ Δ_ab uth u123_L vth v123_L zth ≠ 0 ∧
  bsqSideDen p q β Δ_ag utb u123_L vtb v123_L ztb ≠ 0 ∧
  bsqSideDen p q γ Δ_ab uth u123_M vth v123_M zth ≠ 0 ∧
  bsqSideDen p q α Δ_bg uhb u123_M vhb v123_M zhb ≠ 0 ∧
  bsqSideDen p q β Δ_ag utb u123_N vtb v123_N ztb ≠ 0 ∧
  bsqSideDen p q α Δ_bg uhb u123_N vhb v123_N zhb ≠ 0

theorem bsqQ3CubeAdmissible_def {K : Type*} [Field K]
    (p q α β γ Δ u ut uh ub v vt vh vb z : K) :
    BSQQ3CubeAdmissible p q α β γ Δ u ut uh ub v vt vh vb z =
      (let zt := bsqQ3SideZT p q α Δ u ut v vt z
       let zh := bsqQ3SideZH p q β Δ u uh v vh z
       let zb := bsqQ3SideZT p q γ Δ u ub v vb z
       let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
       let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
       let zth := bsqQ3StepZ p q α β Δ u ut uh v vt vh
       let utb := bsqQ3StepU p q α γ Δ u ut ub v vt vb z
       let vtb := bsqQ3StepV p q α γ Δ u ut ub v vt vb z
       let ztb := bsqQ3StepZ p q α γ Δ u ut ub v vt vb
       let uhb := bsqQ3StepU p q β γ Δ u uh ub v vh vb z
       let vhb := bsqQ3StepV p q β γ Δ u uh ub v vh vb z
       let zhb := bsqQ3StepZ p q β γ Δ u uh ub v vh vb
       let Δ_a := (bsqSig3 q α / bsqS3 p α) * Δ
       let Δ_b := (bsqTau3 q β / bsqT3 p β) * Δ
       let Δ_g := (bsqSig3 q γ / bsqS3 p γ) * Δ
       let Δ_ab := (bsqTau3 q β / bsqT3 p β) * Δ_a
       let Δ_ag := (bsqSig3 q γ / bsqS3 p γ) * Δ_a
       let Δ_bg := (bsqSig3 q γ / bsqS3 p γ) * Δ_b
       let u123_L := bsqQ3StepU p q β γ Δ_a ut uth utb vt vth vtb zt
       let v123_L := bsqQ3StepV p q β γ Δ_a ut uth utb vt vth vtb zt
       let u123_M := bsqQ3StepU p q α γ Δ_b uh uth uhb vh vth vhb zh
       let v123_M := bsqQ3StepV p q α γ Δ_b uh uth uhb vh vth vhb zh
       let u123_N := bsqQ3StepU p q α β Δ_g ub utb uhb vb vtb vhb zb
       let v123_N := bsqQ3StepV p q α β Δ_g ub utb uhb vb vtb vhb zb
       bsqS3 p α ≠ 0 ∧ bsqT3 p β ≠ 0 ∧ bsqS3 p γ ≠ 0 ∧
       bsqSideDen p q α Δ u ut v vt z ≠ 0 ∧
       bsqSideDen p q β Δ u uh v vh z ≠ 0 ∧
       bsqSideDen p q γ Δ u ub v vb z ≠ 0 ∧
       bsqUVDen p q α β u ut uh v vt vh z ≠ 0 ∧ bsqZDen p q α β Δ u ut uh v vt vh ≠ 0 ∧
       bsqUVDen p q α γ u ut ub v vt vb z ≠ 0 ∧ bsqZDen p q α γ Δ u ut ub v vt vb ≠ 0 ∧
       bsqUVDen p q β γ u uh ub v vh vb z ≠ 0 ∧ bsqZDen p q β γ Δ u uh ub v vh vb ≠ 0 ∧
       bsqSideDen p q β Δ_a ut uth vt vth zt ≠ 0 ∧ bsqSideDen p q α Δ_b uh uth vh vth zh ≠ 0 ∧
       bsqSideDen p q γ Δ_a ut utb vt vtb zt ≠ 0 ∧ bsqSideDen p q α Δ_g ub utb vb vtb zb ≠ 0 ∧
       bsqSideDen p q γ Δ_b uh uhb vh vhb zh ≠ 0 ∧ bsqSideDen p q β Δ_g ub uhb vb vhb zb ≠ 0 ∧
       bsqUVDen p q β γ ut uth utb vt vth vtb zt ≠ 0 ∧
       bsqZDen p q β γ Δ_a ut uth utb vt vth vtb ≠ 0 ∧
       bsqUVDen p q α γ uh uth uhb vh vth vhb zh ≠ 0 ∧
       bsqZDen p q α γ Δ_b uh uth uhb vh vth vhb ≠ 0 ∧
       bsqUVDen p q α β ub utb uhb vb vtb vhb zb ≠ 0 ∧
       bsqZDen p q α β Δ_g ub utb uhb vb vtb vhb ≠ 0 ∧
       bsqSideDen p q γ Δ_ab uth u123_L vth v123_L zth ≠ 0 ∧
       bsqSideDen p q β Δ_ag utb u123_L vtb v123_L ztb ≠ 0 ∧
       bsqSideDen p q γ Δ_ab uth u123_M vth v123_M zth ≠ 0 ∧
       bsqSideDen p q α Δ_bg uhb u123_M vhb v123_M zhb ≠ 0 ∧
       bsqSideDen p q β Δ_ag utb u123_N vtb v123_N ztb ≠ 0 ∧
       bsqSideDen p q α Δ_bg uhb u123_N vhb v123_N zhb ≠ 0) := by
  rfl

end Admissibility

/-! ### 2. Main Theorem 4.1 over an arbitrary field `K` and non-vacuity witness -/

section MainTheorem

/-- 3D consistency around an elementary `(α, β, γ)` cube (`main.tex:1792–1798`) for the lattice
BSQ-Q3 system `\eqref{eq:fuvz}` (`BSQQ3System`) over any field `K`. Under `BSQQ3CubeAdmissible`, all
three top-face evolutions `(u123_L, v123_L, z123_L)`, `(u123_M, v123_M, z123_M)`, and
`(u123_N, v123_N, z123_N)` coincide, and all six top-edge side equations evaluate to this common
`z123`. -/
theorem theorem_4_1_cube_consistency {K : Type*} [Field K]
    (p q α β γ Δ u ut uh ub v vt vh vb z : K)
    (hadm : BSQQ3CubeAdmissible p q α β γ Δ u ut uh ub v vt vh vb z) :
    let zt := bsqQ3SideZT p q α Δ u ut v vt z
    let zh := bsqQ3SideZH p q β Δ u uh v vh z
    let zb := bsqQ3SideZT p q γ Δ u ub v vb z
    let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
    let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
    let zth := bsqQ3StepZ p q α β Δ u ut uh v vt vh
    let utb := bsqQ3StepU p q α γ Δ u ut ub v vt vb z
    let vtb := bsqQ3StepV p q α γ Δ u ut ub v vt vb z
    let ztb := bsqQ3StepZ p q α γ Δ u ut ub v vt vb
    let uhb := bsqQ3StepU p q β γ Δ u uh ub v vh vb z
    let vhb := bsqQ3StepV p q β γ Δ u uh ub v vh vb z
    let zhb := bsqQ3StepZ p q β γ Δ u uh ub v vh vb
    let Δ_a := (bsqSig3 q α / bsqS3 p α) * Δ
    let Δ_b := (bsqTau3 q β / bsqT3 p β) * Δ
    let Δ_g := (bsqSig3 q γ / bsqS3 p γ) * Δ
    let Δ_ab := (bsqTau3 q β / bsqT3 p β) * Δ_a
    let Δ_ag := (bsqSig3 q γ / bsqS3 p γ) * Δ_a
    let Δ_bg := (bsqSig3 q γ / bsqS3 p γ) * Δ_b
    let u123_L := bsqQ3StepU p q β γ Δ_a ut uth utb vt vth vtb zt
    let v123_L := bsqQ3StepV p q β γ Δ_a ut uth utb vt vth vtb zt
    let z123_L := bsqQ3StepZ p q β γ Δ_a ut uth utb vt vth vtb
    let u123_M := bsqQ3StepU p q α γ Δ_b uh uth uhb vh vth vhb zh
    let v123_M := bsqQ3StepV p q α γ Δ_b uh uth uhb vh vth vhb zh
    let z123_M := bsqQ3StepZ p q α γ Δ_b uh uth uhb vh vth vhb
    let u123_N := bsqQ3StepU p q α β Δ_g ub utb uhb vb vtb vhb zb
    let v123_N := bsqQ3StepV p q α β Δ_g ub utb uhb vb vtb vhb zb
    let z123_N := bsqQ3StepZ p q α β Δ_g ub utb uhb vb vtb vhb
    u123_L = u123_M ∧ u123_M = u123_N ∧
    v123_L = v123_M ∧ v123_M = v123_N ∧
    z123_L = z123_M ∧ z123_M = z123_N ∧
    bsqQ3SideZT p q γ Δ_ab uth u123_L vth v123_L zth = z123_L ∧
    bsqQ3SideZH p q β Δ_ag utb u123_L vtb v123_L ztb = z123_L ∧
    bsqQ3SideZT p q γ Δ_ab uth u123_M vth v123_M zth = z123_M ∧
    bsqQ3SideZT p q α Δ_bg uhb u123_M vhb v123_M zhb = z123_M ∧
    bsqQ3SideZH p q β Δ_ag utb u123_N vtb v123_N ztb = z123_N ∧
    bsqQ3SideZT p q α Δ_bg uhb u123_N vhb v123_N zhb = z123_N := by
  intro zt zh zb uth vth zth utb vtb ztb uhb vhb zhb Δ_a Δ_b Δ_g Δ_ab Δ_ag Δ_bg
    u123_L v123_L z123_L u123_M v123_M z123_M u123_N v123_N z123_N
  rw [bsqQ3CubeAdmissible_def] at hadm
  rcases hadm with ⟨hs3, ht3, hg3, hST, hSH, hSB, hUV_ab, hZ_ab, hUV_ag, hZ_ag, hUV_bg, hZ_bg,
    hS_bDa, hS_aDb, hS_gDa, hS_aDg, hS_gDb, hS_bDg, hUV_L, hZ_L, hUV_M, hZ_M, hUV_N, hZ_N,
    hS_L_g, hS_L_b, hS_M_g, hS_M_a, hS_N_b, hS_N_a⟩
  rw [bsqUVDen_def] at hUV_ab hUV_ag hUV_bg hUV_L hUV_M hUV_N
  rw [bsqSideDen_def] at hST hSH hSB hS_bDa hS_aDb hS_gDa hS_aDg hS_gDb hS_bDg
  rw [bsqSideDen_def] at hS_L_g hS_L_b hS_M_g hS_M_a hS_N_b hS_N_a
  rw [bsqZDen_def] at hZ_ab hZ_ag hZ_bg hZ_L hZ_M hZ_N
  let vals : Fin 15 → K := ![p, q, α, β, γ, Δ, u, ut, uh, ub, v, vt, vh, vb, z]
  let x := bsqVarLoc vals
  have hπ : ∀ i : Fin 15, ratLiftπ vals (x i) = vals i := fun i ↦ bsqVarLoc_π vals i
  have hπ0 : ratLiftπ vals (x 0) = p := hπ 0
  have hπ1 : ratLiftπ vals (x 1) = q := hπ 1
  have hπ2 : ratLiftπ vals (x 2) = α := hπ 2
  have hπ3 : ratLiftπ vals (x 3) = β := hπ 3
  have hπ4 : ratLiftπ vals (x 4) = γ := hπ 4
  have hπ5 : ratLiftπ vals (x 5) = Δ := hπ 5
  have hπ6 : ratLiftπ vals (x 6) = u := hπ 6
  have hπ7 : ratLiftπ vals (x 7) = ut := hπ 7
  have hπ8 : ratLiftπ vals (x 8) = uh := hπ 8
  have hπ9 : ratLiftπ vals (x 9) = ub := hπ 9
  have hπ10 : ratLiftπ vals (x 10) = v := hπ 10
  have hπ11 : ratLiftπ vals (x 11) = vt := hπ 11
  have hπ12 : ratLiftπ vals (x 12) = vh := hπ 12
  have hπ13 : ratLiftπ vals (x 13) = vb := hπ 13
  have hπ14 : ratLiftπ vals (x 14) = z := hπ 14
  have hι : ∀ i : Fin 15, ratLiftι vals (x i) = bsqFracX i := fun i ↦
    (bsqVarLoc_ι vals i).trans (bsqFracX_def i).symm
  let ztL := sideZLoc vals (x 0) (x 1) (x 2) (x 5) (x 6) (x 7) (x 10) (x 11) (x 14)
  let zhL := sideZLoc vals (x 0) (x 1) (x 3) (x 5) (x 6) (x 8) (x 10) (x 12) (x 14)
  let zbL := sideZLoc vals (x 0) (x 1) (x 4) (x 5) (x 6) (x 9) (x 10) (x 13) (x 14)
  let Δ_aL := ratDiv vals (bsqSig3 (x 1) (x 2) * x 5) (bsqS3 (x 0) (x 2))
  let Δ_bL := ratDiv vals (bsqTau3 (x 1) (x 3) * x 5) (bsqT3 (x 0) (x 3))
  let Δ_gL := ratDiv vals (bsqSig3 (x 1) (x 4) * x 5) (bsqS3 (x 0) (x 4))
  let uthL := stepULoc vals (x 0) (x 1) (x 2) (x 3) (x 5) (x 6) (x 7) (x 8)
    (x 10) (x 11) (x 12) (x 14)
  let vthL := stepVLoc vals (x 0) (x 1) (x 2) (x 3) (x 5) (x 6) (x 7) (x 8)
    (x 10) (x 11) (x 12) (x 14)
  let utbL := stepULoc vals (x 0) (x 1) (x 2) (x 4) (x 5) (x 6) (x 7) (x 9)
    (x 10) (x 11) (x 13) (x 14)
  let vtbL := stepVLoc vals (x 0) (x 1) (x 2) (x 4) (x 5) (x 6) (x 7) (x 9)
    (x 10) (x 11) (x 13) (x 14)
  let uhbL := stepULoc vals (x 0) (x 1) (x 3) (x 4) (x 5) (x 6) (x 8) (x 9)
    (x 10) (x 12) (x 13) (x 14)
  let vhbL := stepVLoc vals (x 0) (x 1) (x 3) (x 4) (x 5) (x 6) (x 8) (x 9)
    (x 10) (x 12) (x 13) (x 14)
  let u123_LL := stepULoc vals (x 0) (x 1) (x 3) (x 4) Δ_aL (x 7) uthL utbL
    (x 11) vthL vtbL ztL
  let v123_LL := stepVLoc vals (x 0) (x 1) (x 3) (x 4) Δ_aL (x 7) uthL utbL
    (x 11) vthL vtbL ztL
  let z123_LL := stepZLoc vals (x 0) (x 1) (x 3) (x 4) Δ_aL (x 7) uthL utbL (x 11) vthL vtbL
  let u123_ML := stepULoc vals (x 0) (x 1) (x 2) (x 4) Δ_bL (x 8) uthL uhbL
    (x 12) vthL vhbL zhL
  let v123_ML := stepVLoc vals (x 0) (x 1) (x 2) (x 4) Δ_bL (x 8) uthL uhbL
    (x 12) vthL vhbL zhL
  let z123_ML := stepZLoc vals (x 0) (x 1) (x 2) (x 4) Δ_bL (x 8) uthL uhbL (x 12) vthL vhbL
  let u123_NL := stepULoc vals (x 0) (x 1) (x 2) (x 3) Δ_gL (x 9) utbL uhbL
    (x 13) vtbL vhbL zbL
  let v123_NL := stepVLoc vals (x 0) (x 1) (x 2) (x 3) Δ_gL (x 9) utbL uhbL
    (x 13) vtbL vhbL zbL
  let z123_NL := stepZLoc vals (x 0) (x 1) (x 2) (x 3) Δ_gL (x 9) utbL uhbL (x 13) vtbL vhbL
  have hπ_s3 : ratLiftπ vals (bsqS3 (x 0) (x 2)) ≠ 0 := by
    simpa only [bsqS3_def, map_sub, map_pow, hπ0, hπ2] using hs3
  have hπ_t3 : ratLiftπ vals (bsqT3 (x 0) (x 3)) ≠ 0 := by
    simpa only [bsqT3_def, map_sub, map_pow, hπ0, hπ3] using ht3
  have hπ_g3 : ratLiftπ vals (bsqS3 (x 0) (x 4)) ≠ 0 := by
    simpa only [bsqS3_def, map_sub, map_pow, hπ0, hπ4] using hg3
  have hπ_ST : ratLiftπ vals (bsqSideDen (x 0) (x 1) (x 2) (x 5) (x 6) (x 7) (x 10) (x 11)
      (x 14)) ≠ 0 := by
    rw [bsqSideDen_def]
    simpa only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub,
      map_add, map_mul, map_neg, map_pow, hπ0, hπ1, hπ2, hπ5, hπ6, hπ7, hπ10, hπ11, hπ14] using
      hST
  have hπ_SH : ratLiftπ vals (bsqSideDen (x 0) (x 1) (x 3) (x 5) (x 6) (x 8) (x 10) (x 12)
      (x 14)) ≠ 0 := by
    rw [bsqSideDen_def]
    simpa only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub,
      map_add, map_mul, map_neg, map_pow, hπ0, hπ1, hπ3, hπ5, hπ6, hπ8, hπ10, hπ12, hπ14] using
      hSH
  have hπ_SB : ratLiftπ vals (bsqSideDen (x 0) (x 1) (x 4) (x 5) (x 6) (x 9) (x 10) (x 13)
      (x 14)) ≠ 0 := by
    rw [bsqSideDen_def]
    simpa only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub,
      map_add, map_mul, map_neg, map_pow, hπ0, hπ1, hπ4, hπ5, hπ6, hπ9, hπ10, hπ13, hπ14] using
      hSB
  have hπ_uv_ab : ratLiftπ vals (bsqUVDen (x 0) (x 1) (x 2) (x 3) (x 6) (x 7) (x 8)
      (x 10) (x 11) (x 12) (x 14)) ≠ 0 := by
    rw [bsqUVDen_def]
    simpa only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def,
      bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add, map_pow, hπ0, hπ1, hπ2, hπ3, hπ6,
      hπ7, hπ8, hπ10, hπ11, hπ12, hπ14] using hUV_ab
  have hπ_uv_ag : ratLiftπ vals (bsqUVDen (x 0) (x 1) (x 2) (x 4) (x 6) (x 7) (x 9)
      (x 10) (x 11) (x 13) (x 14)) ≠ 0 := by
    rw [bsqUVDen_def]
    simpa only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def,
      bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add, map_pow, hπ0, hπ1, hπ2, hπ4, hπ6,
      hπ7, hπ9, hπ10, hπ11, hπ13, hπ14] using hUV_ag
  have hπ_uv_bg : ratLiftπ vals (bsqUVDen (x 0) (x 1) (x 3) (x 4) (x 6) (x 8) (x 9)
      (x 10) (x 12) (x 13) (x 14)) ≠ 0 := by
    rw [bsqUVDen_def]
    simpa only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def,
      bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add, map_pow, hπ0, hπ1, hπ3, hπ4, hπ6,
      hπ8, hπ9, hπ10, hπ12, hπ13, hπ14] using hUV_bg
  have hztπ : ratLiftπ vals ztL = zt := by
    dsimp only [ztL]; rw [sideZLoc_map vals _ (ratLiftπ_ratDiv _) hπ_ST]; simp only [hπ]; rfl
  have hzhπ : ratLiftπ vals zhL = zh := by
    dsimp only [zhL]; rw [sideZLoc_map vals _ (ratLiftπ_ratDiv _) hπ_SH,
      ← bsqSideZH_eq_bsqSideZT]; simp only [hπ]; rfl
  have hzbπ : ratLiftπ vals zbL = zb := by
    dsimp only [zbL]; rw [sideZLoc_map vals _ (ratLiftπ_ratDiv _) hπ_SB]; simp only [hπ]; rfl
  have hΔaπ : ratLiftπ vals Δ_aL = Δ_a := by
    dsimp only [Δ_aL, Δ_a]; rw [ratLiftπ_ratDiv _ _ _ hπ_s3, map_mul]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, hπ, div_mul_eq_mul_div]; rfl
  have hΔbπ : ratLiftπ vals Δ_bL = Δ_b := by
    dsimp only [Δ_bL, Δ_b]; rw [ratLiftπ_ratDiv _ _ _ hπ_t3, map_mul]
    simp only [bsqTau3_def, bsqT3_def, map_sub, map_pow, hπ, div_mul_eq_mul_div]; rfl
  have hΔgπ : ratLiftπ vals Δ_gL = Δ_g := by
    dsimp only [Δ_gL, Δ_g]; rw [ratLiftπ_ratDiv _ _ _ hπ_g3, map_mul]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, hπ, div_mul_eq_mul_div]; rfl
  have huthπ : ratLiftπ vals uthL = uth := by
    dsimp only [uthL]; rw [stepULoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_ab]
    simp only [hπ]; rfl
  have hvthπ : ratLiftπ vals vthL = vth := by
    dsimp only [vthL]; rw [stepVLoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_ab]
    simp only [hπ]; rfl
  have hutbπ : ratLiftπ vals utbL = utb := by
    dsimp only [utbL]; rw [stepULoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_ag]
    simp only [hπ]; rfl
  have hvtbπ : ratLiftπ vals vtbL = vtb := by
    dsimp only [vtbL]; rw [stepVLoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_ag]
    simp only [hπ]; rfl
  have huhbπ : ratLiftπ vals uhbL = uhb := by
    dsimp only [uhbL]; rw [stepULoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_bg]
    simp only [hπ]; rfl
  have hvhbπ : ratLiftπ vals vhbL = vhb := by
    dsimp only [vhbL]; rw [stepVLoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_bg]
    simp only [hπ]; rfl
  have hπ_uv_L : ratLiftπ vals (bsqUVDen (x 0) (x 1) (x 3) (x 4) (x 7) uthL utbL
      (x 11) vthL vtbL ztL) ≠ 0 := by
    rw [bsqUVDen_def]
    simpa only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def,
      bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add, map_pow, hπ0, hπ1, hπ3, hπ4, hπ7,
      hπ11, huthπ, hutbπ, hvthπ, hvtbπ, hztπ] using hUV_L
  have hπ_z_L : ratLiftπ vals (bsqZDen (x 0) (x 1) (x 3) (x 4) Δ_aL (x 7) uthL utbL
      (x 11) vthL vtbL) ≠ 0 := by
    rw [bsqZDen_def]
    simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def,
      bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, map_sub, map_add, map_mul, map_pow, hπ0, hπ1,
      hπ3, hπ4, hπ7, hπ11, hΔaπ, huthπ, hutbπ, hvthπ, hvtbπ]
    dsimp only [Δ_a, uth, vth, utb, vtb]
    simpa only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def,
      bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def] using hZ_L
  have hπ_uv_M : ratLiftπ vals (bsqUVDen (x 0) (x 1) (x 2) (x 4) (x 8) uthL uhbL
      (x 12) vthL vhbL zhL) ≠ 0 := by
    rw [bsqUVDen_def]
    simpa only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def,
      bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add, map_pow, hπ0, hπ1, hπ2, hπ4, hπ8,
      hπ12, huthπ, huhbπ, hvthπ, hvhbπ, hzhπ] using hUV_M
  have hπ_z_M : ratLiftπ vals (bsqZDen (x 0) (x 1) (x 2) (x 4) Δ_bL (x 8) uthL uhbL
      (x 12) vthL vhbL) ≠ 0 := by
    rw [bsqZDen_def]
    simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def,
      bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, map_sub, map_add, map_mul, map_pow, hπ0, hπ1,
      hπ2, hπ4, hπ8, hπ12, hΔbπ, huthπ, huhbπ, hvthπ, hvhbπ]
    dsimp only [Δ_b, uth, vth, uhb, vhb]
    simpa only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def,
      bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def] using hZ_M
  have hπ_uv_N : ratLiftπ vals (bsqUVDen (x 0) (x 1) (x 2) (x 3) (x 9) utbL uhbL
      (x 13) vtbL vhbL zbL) ≠ 0 := by
    rw [bsqUVDen_def]
    simpa only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def,
      bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add, map_pow, hπ0, hπ1, hπ2, hπ3, hπ9,
      hπ13, hutbπ, huhbπ, hvtbπ, hvhbπ, hzbπ] using hUV_N
  have hπ_z_N : ratLiftπ vals (bsqZDen (x 0) (x 1) (x 2) (x 3) Δ_gL (x 9) utbL uhbL
      (x 13) vtbL vhbL) ≠ 0 := by
    rw [bsqZDen_def]
    simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def,
      bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, map_sub, map_add, map_mul, map_pow, hπ0, hπ1,
      hπ2, hπ3, hπ9, hπ13, hΔgπ, hutbπ, huhbπ, hvtbπ, hvhbπ]
    dsimp only [Δ_g, utb, vtb, uhb, vhb]
    simpa only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def,
      bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def] using hZ_N
  have huLπ : ratLiftπ vals u123_LL = u123_L := by
    dsimp only [u123_LL]; rw [stepULoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_L]
    simp only [hπ, hΔaπ, huthπ, hutbπ, hvthπ, hvtbπ, hztπ]; rfl
  have hvLπ : ratLiftπ vals v123_LL = v123_L := by
    dsimp only [v123_LL]; rw [stepVLoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_L]
    simp only [hπ, hΔaπ, huthπ, hutbπ, hvthπ, hvtbπ, hztπ]; rfl
  have hzLπ : ratLiftπ vals z123_LL = z123_L := by
    dsimp only [z123_LL]; rw [stepZLoc_map vals _ (ratLiftπ_ratDiv _) hπ_z_L]
    simp only [hπ, hΔaπ, huthπ, hutbπ, hvthπ, hvtbπ]; rfl
  have huMπ : ratLiftπ vals u123_ML = u123_M := by
    dsimp only [u123_ML]; rw [stepULoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_M]
    simp only [hπ, hΔbπ, huthπ, huhbπ, hvthπ, hvhbπ, hzhπ]; rfl
  have hvMπ : ratLiftπ vals v123_ML = v123_M := by
    dsimp only [v123_ML]; rw [stepVLoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_M]
    simp only [hπ, hΔbπ, huthπ, huhbπ, hvthπ, hvhbπ, hzhπ]; rfl
  have hzMπ : ratLiftπ vals z123_ML = z123_M := by
    dsimp only [z123_ML]; rw [stepZLoc_map vals _ (ratLiftπ_ratDiv _) hπ_z_M]
    simp only [hπ, hΔbπ, huthπ, huhbπ, hvthπ, hvhbπ]; rfl
  have huNπ : ratLiftπ vals u123_NL = u123_N := by
    dsimp only [u123_NL]; rw [stepULoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_N]
    simp only [hπ, hΔgπ, hutbπ, huhbπ, hvtbπ, hvhbπ, hzbπ]; rfl
  have hvNπ : ratLiftπ vals v123_NL = v123_N := by
    dsimp only [v123_NL]; rw [stepVLoc_map vals _ (ratLiftπ_ratDiv _) hπ_uv_N]
    simp only [hπ, hΔgπ, hutbπ, huhbπ, hvtbπ, hvhbπ, hzbπ]; rfl
  have hzNπ : ratLiftπ vals z123_NL = z123_N := by
    dsimp only [z123_NL]; rw [stepZLoc_map vals _ (ratLiftπ_ratDiv _) hπ_z_N]
    simp only [hπ, hΔgπ, hutbπ, huhbπ, hvtbπ, hvhbπ]; rfl
  have hztι : ratLiftι vals ztL = bsqQ3SideZT (bsqFracX 0) (bsqFracX 1) (bsqFracX 2)
      (bsqFracX 5) (bsqFracX 6) (bsqFracX 7) (bsqFracX 10) (bsqFracX 11) (bsqFracX 14) := by
    dsimp only [ztL]; rw [sideZLoc_map vals _ (ratLiftι_ratDiv _) hπ_ST]; simp only [hι]
  have hzhι : ratLiftι vals zhL = bsqQ3SideZH (bsqFracX 0) (bsqFracX 1) (bsqFracX 3)
      (bsqFracX 5) (bsqFracX 6) (bsqFracX 8) (bsqFracX 10) (bsqFracX 12) (bsqFracX 14) := by
    dsimp only [zhL]; rw [sideZLoc_map vals _ (ratLiftι_ratDiv _) hπ_SH,
      ← bsqSideZH_eq_bsqSideZT]; simp only [hι]
  have hzbι : ratLiftι vals zbL = bsqQ3SideZT (bsqFracX 0) (bsqFracX 1) (bsqFracX 4)
      (bsqFracX 5) (bsqFracX 6) (bsqFracX 9) (bsqFracX 10) (bsqFracX 13) (bsqFracX 14) := by
    dsimp only [zbL]; rw [sideZLoc_map vals _ (ratLiftι_ratDiv _) hπ_SB]; simp only [hι]
  have hΔaι : ratLiftι vals Δ_aL = (bsqSig3 (bsqFracX 1) (bsqFracX 2) /
      bsqS3 (bsqFracX 0) (bsqFracX 2)) * bsqFracX 5 := by
    dsimp only [Δ_aL]; rw [ratLiftι_ratDiv _ _ _ hπ_s3, map_mul]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, hι]; ring
  have hΔbι : ratLiftι vals Δ_bL = (bsqTau3 (bsqFracX 1) (bsqFracX 3) /
      bsqT3 (bsqFracX 0) (bsqFracX 3)) * bsqFracX 5 := by
    dsimp only [Δ_bL]; rw [ratLiftι_ratDiv _ _ _ hπ_t3, map_mul]
    simp only [bsqTau3_def, bsqT3_def, map_sub, map_pow, hι]; ring
  have hΔgι : ratLiftι vals Δ_gL = (bsqSig3 (bsqFracX 1) (bsqFracX 4) /
      bsqS3 (bsqFracX 0) (bsqFracX 4)) * bsqFracX 5 := by
    dsimp only [Δ_gL]; rw [ratLiftι_ratDiv _ _ _ hπ_g3, map_mul]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, hι]; ring
  have huthι : ratLiftι vals uthL = bsqQ3StepU (bsqFracX 0) (bsqFracX 1) (bsqFracX 2) (bsqFracX 3)
      (bsqFracX 5) (bsqFracX 6) (bsqFracX 7) (bsqFracX 8) (bsqFracX 10) (bsqFracX 11)
      (bsqFracX 12) (bsqFracX 14) := by
    dsimp only [uthL]; rw [stepULoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_ab]; simp only [hι]
  have hvthι : ratLiftι vals vthL = bsqQ3StepV (bsqFracX 0) (bsqFracX 1) (bsqFracX 2) (bsqFracX 3)
      (bsqFracX 5) (bsqFracX 6) (bsqFracX 7) (bsqFracX 8) (bsqFracX 10) (bsqFracX 11)
      (bsqFracX 12) (bsqFracX 14) := by
    dsimp only [vthL]; rw [stepVLoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_ab]; simp only [hι]
  have hutbι : ratLiftι vals utbL = bsqQ3StepU (bsqFracX 0) (bsqFracX 1) (bsqFracX 2) (bsqFracX 4)
      (bsqFracX 5) (bsqFracX 6) (bsqFracX 7) (bsqFracX 9) (bsqFracX 10) (bsqFracX 11)
      (bsqFracX 13) (bsqFracX 14) := by
    dsimp only [utbL]; rw [stepULoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_ag]; simp only [hι]
  have hvtbι : ratLiftι vals vtbL = bsqQ3StepV (bsqFracX 0) (bsqFracX 1) (bsqFracX 2) (bsqFracX 4)
      (bsqFracX 5) (bsqFracX 6) (bsqFracX 7) (bsqFracX 9) (bsqFracX 10) (bsqFracX 11)
      (bsqFracX 13) (bsqFracX 14) := by
    dsimp only [vtbL]; rw [stepVLoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_ag]; simp only [hι]
  have huhbι : ratLiftι vals uhbL = bsqQ3StepU (bsqFracX 0) (bsqFracX 1) (bsqFracX 3) (bsqFracX 4)
      (bsqFracX 5) (bsqFracX 6) (bsqFracX 8) (bsqFracX 9) (bsqFracX 10) (bsqFracX 12)
      (bsqFracX 13) (bsqFracX 14) := by
    dsimp only [uhbL]; rw [stepULoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_bg]; simp only [hι]
  have hvhbι : ratLiftι vals vhbL = bsqQ3StepV (bsqFracX 0) (bsqFracX 1) (bsqFracX 3) (bsqFracX 4)
      (bsqFracX 5) (bsqFracX 6) (bsqFracX 8) (bsqFracX 9) (bsqFracX 10) (bsqFracX 12)
      (bsqFracX 13) (bsqFracX 14) := by
    dsimp only [vhbL]; rw [stepVLoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_bg]; simp only [hι]
  obtain ⟨hFuLM, hFuMN, hFvLM, hFvMN, hFzLM, hFzMN⟩ := frac_bsqQ3_cube_consistency
  have huLM : u123_L = u123_M := by
    rw [← huLπ, ← huMπ]; apply ratLiftπ_eq_of_ratLiftι_eq
    dsimp only [u123_LL, u123_ML]
    rw [stepULoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_L,
      stepULoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_M,
      hΔaι, hΔbι, huthι, hutbι, huhbι, hvthι, hvtbι, hvhbι, hztι, hzhι]
    simpa only [hι] using hFuLM
  have huMN : u123_M = u123_N := by
    rw [← huMπ, ← huNπ]; apply ratLiftπ_eq_of_ratLiftι_eq
    dsimp only [u123_ML, u123_NL]
    rw [stepULoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_M,
      stepULoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_N,
      hΔbι, hΔgι, huthι, hutbι, huhbι, hvthι, hvtbι, hvhbι, hzhι, hzbι]
    simpa only [hι] using hFuMN
  have hvLM : v123_L = v123_M := by
    rw [← hvLπ, ← hvMπ]; apply ratLiftπ_eq_of_ratLiftι_eq
    dsimp only [v123_LL, v123_ML]
    rw [stepVLoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_L,
      stepVLoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_M,
      hΔaι, hΔbι, huthι, hutbι, huhbι, hvthι, hvtbι, hvhbι, hztι, hzhι]
    simpa only [hι] using hFvLM
  have hvMN : v123_M = v123_N := by
    rw [← hvMπ, ← hvNπ]; apply ratLiftπ_eq_of_ratLiftι_eq
    dsimp only [v123_ML, v123_NL]
    rw [stepVLoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_M,
      stepVLoc_map vals _ (ratLiftι_ratDiv _) hπ_uv_N,
      hΔbι, hΔgι, huthι, hutbι, huhbι, hvthι, hvtbι, hvhbι, hzhι, hzbι]
    simpa only [hι] using hFvMN
  have hzLM : z123_L = z123_M := by
    rw [← hzLπ, ← hzMπ]; apply ratLiftπ_eq_of_ratLiftι_eq
    dsimp only [z123_LL, z123_ML]
    rw [stepZLoc_map vals _ (ratLiftι_ratDiv _) hπ_z_L,
      stepZLoc_map vals _ (ratLiftι_ratDiv _) hπ_z_M,
      hΔaι, hΔbι, huthι, hutbι, huhbι, hvthι, hvtbι, hvhbι]
    simpa only [hι] using hFzLM
  have hzMN : z123_M = z123_N := by
    rw [← hzMπ, ← hzNπ]; apply ratLiftπ_eq_of_ratLiftι_eq
    dsimp only [z123_ML, z123_NL]
    rw [stepZLoc_map vals _ (ratLiftι_ratDiv _) hπ_z_M,
      stepZLoc_map vals _ (ratLiftι_ratDiv _) hπ_z_N,
      hΔbι, hΔgι, huthι, hutbι, huhbι, hvthι, hvtbι, hvhbι]
    simpa only [hι] using hFzMN
  have hzt_th : bsqQ3SideZH p q β Δ_a ut uth vt vth zt = zth := by
    have h := bsqQ3SideZH_shiftN_eq_bsqQ3StepZ p q α β Δ u ut uh v vt vh z
      hUV_ab hST (by simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv,
        bsqTau3_eq_bsqSig3 q β, bsqT3_eq_bsqS3 p β] using hS_bDa) hZ_ab
    exact h
  have hzt_tb : bsqQ3SideZH p q γ Δ_a ut utb vt vtb zt = ztb := by
    have h := bsqQ3SideZH_shiftN_eq_bsqQ3StepZ p q α γ Δ u ut ub v vt vb z
      hUV_ag hST (by simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv,
        bsqTau3_eq_bsqSig3 q γ, bsqT3_eq_bsqS3 p γ] using hS_gDa) hZ_ag
    exact h
  have hzh_hb : bsqQ3SideZH p q γ Δ_b uh uhb vh vhb zh = zhb := by
    have h := bsqQ3SideZH_shiftN_eq_bsqQ3StepZ p q β γ Δ u uh ub v vh vb z
      hUV_bg hSH
      (by simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3 q γ,
        bsqT3_eq_bsqS3 p γ, ← bsqTau3_eq_bsqSig3 q β, ← bsqT3_eq_bsqS3 p β,
        bsqSideZH_eq_bsqSideZT] using hS_gDb)
      hZ_bg
    dsimp only at h
    rwa [← bsqSideZH_eq_bsqSideZT p q β Δ u uh v vh z, ← bsqTau3_eq_bsqSig3 q β,
      ← bsqT3_eq_bsqS3 p β] at h
  have hs_L_g : bsqQ3SideZT p q γ Δ_ab uth u123_L vth v123_L zth = z123_L := by
    have h := bsqQ3SideZH_shiftN_eq_bsqQ3StepZ p q β γ Δ_a ut uth utb vt vth vtb zt
      hUV_L hS_bDa
      (by
        rw [← bsqSideZH_eq_bsqSideZT p q β Δ_a ut uth vt vth zt, hzt_th]
        simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3 q γ, bsqT3_eq_bsqS3 p γ,
          ← bsqTau3_eq_bsqSig3 q β, ← bsqT3_eq_bsqS3 p β] using hS_L_g)
      hZ_L
    dsimp only at h
    rwa [bsqSideZH_eq_bsqSideZT, ← bsqSideZH_eq_bsqSideZT p q β Δ_a ut uth vt vth zt, hzt_th,
      ← bsqTau3_eq_bsqSig3 q β, ← bsqT3_eq_bsqS3 p β] at h
  have hs_L_b : bsqQ3SideZH p q β Δ_ag utb u123_L vtb v123_L ztb = z123_L := by
    have h := bsqQ3SideZT_shiftM_eq_bsqQ3StepZ p q β γ Δ_a ut uth utb vt vth vtb zt
      hUV_L (by simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv,
        bsqTau3_eq_bsqSig3 q γ, bsqT3_eq_bsqS3 p γ] using hS_gDa)
      (by rw [hzt_tb]; simpa only [bsqTau3_eq_bsqSig3 q γ, bsqT3_eq_bsqS3 p γ] using hS_L_b)
      hZ_L
    dsimp only at h
    rwa [← bsqSideZH_eq_bsqSideZT, hzt_tb, bsqTau3_eq_bsqSig3 q γ,
      bsqT3_eq_bsqS3 p γ] at h
  have hs_M_g : bsqQ3SideZT p q γ Δ_ab uth u123_M vth v123_M zth = z123_M := by
    rw [← huLM, ← hvLM, ← hzLM]; exact hs_L_g
  have hs_M_a : bsqQ3SideZT p q α Δ_bg uhb u123_M vhb v123_M zhb = z123_M := by
    have h := bsqQ3SideZT_shiftM_eq_bsqQ3StepZ p q α γ Δ_b uh uth uhb vh vth vhb zh
      hUV_M (by simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv,
        bsqTau3_eq_bsqSig3 q γ, bsqT3_eq_bsqS3 p γ] using hS_gDb)
      (by rw [hzh_hb]; simpa only [bsqTau3_eq_bsqSig3 q γ, bsqT3_eq_bsqS3 p γ] using hS_M_a)
      hZ_M
    dsimp only at h
    rwa [hzh_hb, bsqTau3_eq_bsqSig3 q γ, bsqT3_eq_bsqS3 p γ] at h
  have hs_N_b : bsqQ3SideZH p q β Δ_ag utb u123_N vtb v123_N ztb = z123_N := by
    rw [← huMN, ← huLM, ← hvMN, ← hvLM, ← hzMN, ← hzLM]; exact hs_L_b
  have hs_N_a : bsqQ3SideZT p q α Δ_bg uhb u123_N vhb v123_N zhb = z123_N := by
    rw [← huMN, ← hvMN, ← hzMN]; exact hs_M_a
  exact ⟨huLM, huMN, hvLM, hvMN, hzLM, hzMN, hs_L_g, hs_L_b, hs_M_g, hs_M_a, hs_N_b, hs_N_a⟩

/-- Explicit rational non-vacuity witness demonstrating that `BSQQ3CubeAdmissible` holds jointly
around a nondegenerate elementary cube in `ℚ`. -/
theorem theorem_4_1_nonvacuous :
    BSQQ3CubeAdmissible (2 : ℚ) 1 0 (-1) (-2) 1 1 2 0 (-1) 1 0 3 2 2 := by
  rw [bsqQ3CubeAdmissible_def]
  have hzt : bsqQ3SideZT (2 : ℚ) 1 0 1 1 2 1 0 2 = -65 / 131 := by
    simp only [bsqQ3SideZT_def, bsqQ3SideZTVal_def, bsqSideZMap_def, bsqFu_def, bsqFv_def,
      bsqS3_def, bsqSig3_def, bsqR_def]; norm_num
  have hzh : bsqQ3SideZH (2 : ℚ) 1 (-1) 1 1 0 1 3 2 = 3 / 14 := by
    simp only [bsqQ3SideZH_def, bsqQ3SideZHVal_def, bsqSideZMap_def, bsqGu_def, bsqGv_def,
      bsqT3_def, bsqTau3_def, bsqR_def]; norm_num
  have hzb : bsqQ3SideZT (2 : ℚ) 1 (-2) 1 1 (-1) 1 2 2 = 1181 / 689 := by
    simp only [bsqQ3SideZT_def, bsqQ3SideZTVal_def, bsqSideZMap_def, bsqFu_def, bsqFv_def,
      bsqS3_def, bsqSig3_def, bsqR_def]; norm_num
  have huth : bsqQ3StepU (2 : ℚ) 1 0 (-1) 1 1 2 0 1 0 3 2 = -6097 / 576 := by
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hvth : bsqQ3StepV (2 : ℚ) 1 0 (-1) 1 1 2 0 1 0 3 2 = -53 / 288 := by
    simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hzth : bsqQ3StepZ (2 : ℚ) 1 0 (-1) 1 1 2 0 1 0 3 = -3138 / 93857 := by
    simp only [bsqQ3StepZ_def, bsqQ3StepZVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hutb : bsqQ3StepU (2 : ℚ) 1 0 (-2) 1 1 2 (-1) 1 0 2 2 = -97 / 896 := by
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hvtb : bsqQ3StepV (2 : ℚ) 1 0 (-2) 1 1 2 (-1) 1 0 2 2 = -103 / 448 := by
    simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hztb : bsqQ3StepZ (2 : ℚ) 1 0 (-2) 1 1 2 (-1) 1 0 2 = -911 / 2837 := by
    simp only [bsqQ3StepZ_def, bsqQ3StepZVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have huhb : bsqQ3StepU (2 : ℚ) 1 (-1) (-2) 1 1 0 (-1) 1 3 2 2 = -1351 / 6912 := by
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hvhb : bsqQ3StepV (2 : ℚ) 1 (-1) (-2) 1 1 0 (-1) 1 3 2 2 = 5377 / 3456 := by
    simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hzhb : bsqQ3StepZ (2 : ℚ) 1 (-1) (-2) 1 1 0 (-1) 1 3 2 = -81794 / 93281 := by
    simp only [bsqQ3StepZ_def, bsqQ3StepZVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hΔa : (bsqSig3 (1 : ℚ) 0 / bsqS3 2 0) * 1 = 1 / 8 := by
    simp only [bsqSig3_def, bsqS3_def]; norm_num
  have hΔb : (bsqTau3 (1 : ℚ) (-1) / bsqT3 2 (-1)) * 1 = 2 / 9 := by
    simp only [bsqTau3_def, bsqT3_def]; norm_num
  have hΔg : (bsqSig3 (1 : ℚ) (-2) / bsqS3 2 (-2)) * 1 = 9 / 16 := by
    simp only [bsqSig3_def, bsqS3_def]; norm_num
  dsimp only
  rw [hzt, hzh, hzb, huth, hvth, hzth, hutb, hvtb, hztb, huhb, hvhb, hzhb, hΔa, hΔb, hΔg]
  have hΔab : (bsqTau3 (1 : ℚ) (-1) / bsqT3 2 (-1)) * (1 / 8) = 1 / 36 := by
    simp only [bsqTau3_def, bsqT3_def]; norm_num
  have hΔag : (bsqSig3 (1 : ℚ) (-2) / bsqS3 2 (-2)) * (1 / 8) = 9 / 128 := by
    simp only [bsqSig3_def, bsqS3_def]; norm_num
  have hΔbg : (bsqSig3 (1 : ℚ) (-2) / bsqS3 2 (-2)) * (2 / 9) = 1 / 8 := by
    simp only [bsqSig3_def, bsqS3_def]; norm_num
  have huL : bsqQ3StepU (2 : ℚ) 1 (-1) (-2) (1 / 8) 2 (-6097 / 576) (-97 / 896)
      0 (-53 / 288) (-103 / 448) (-65 / 131) = 129623 / 91008 := by
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hvL : bsqQ3StepV (2 : ℚ) 1 (-1) (-2) (1 / 8) 2 (-6097 / 576) (-97 / 896)
      0 (-53 / 288) (-103 / 448) (-65 / 131) = 951 / 10112 := by
    simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have huM : bsqQ3StepU (2 : ℚ) 1 0 (-2) (2 / 9) 0 (-6097 / 576) (-1351 / 6912)
      3 (-53 / 288) (5377 / 3456) (3 / 14) = 129623 / 91008 := by
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hvM : bsqQ3StepV (2 : ℚ) 1 0 (-2) (2 / 9) 0 (-6097 / 576) (-1351 / 6912)
      3 (-53 / 288) (5377 / 3456) (3 / 14) = 951 / 10112 := by
    simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have huN : bsqQ3StepU (2 : ℚ) 1 0 (-1) (9 / 16) (-1) (-97 / 896) (-1351 / 6912)
      2 (-103 / 448) (5377 / 3456) (1181 / 689) = 129623 / 91008 := by
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  have hvN : bsqQ3StepV (2 : ℚ) 1 0 (-1) (9 / 16) (-1) (-97 / 896) (-1351 / 6912)
      2 (-103 / 448) (5377 / 3456) (1181 / 689) = 951 / 10112 := by
    simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]; norm_num
  rw [hΔab, hΔag, hΔbg, huL, hvL, huM, hvM, huN, hvN]
  simp only [bsqSideDen_def, bsqUVDen_def, bsqZDen_def, bsqFu_def, bsqFv_def, bsqGu_def,
    bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def]
  norm_num

end MainTheorem

end Papers.arxiv_2601_05565
