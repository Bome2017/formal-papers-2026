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
public import Papers.arxiv_2601_05565.LpBSQ
public import Papers.arxiv_2601_05565.LpBSQNinePoint
public import Papers.arxiv_2601_05565.LpBSQCompanion
public import Papers.arxiv_2601_05565.LpBSQCubeFrac

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consistency Around a $3 \times 3 \times 3$ Cube for Lattice Potential Boussinesq

Formalization of Section 3.2 (Figures 8–9 and Theorem 3.8) of Sun–Zhang–Nijhoff
(`arXiv:2601.05565v1`): the evolutionary construction around the `27`-vertex `2 × 2 × 2`
(`3 × 3 × 3`-point) cube from `12` initial values via the cubic companion systems and planar
nine-point equations, proof of all `10` consistency checks (`6` in Step 3, `4` + `1` extra cyclic
companion check in Step 4) and full satisfaction of all `9` nine-point and `24` companion
equations, combinatorial initial-data reduction (`Figure 9`), and a concrete counterexample showing
that the two redundant yellow vertices `(2, 0, 1)` and `(0, 2, 1)` in Figure 9 do not determine
the `ℓ = 2` slice.

## Main declarations

* `lpBSQCubeGrid`, `LpBSQCubeAdmissible`: explicit Steps 0–4 evolutionary construction of the `27`
  vertex values from the `12` Step-0 black dots and explicit nonvanishing admissibility predicate.
* `theorem_3_8_cube_consistency`: Theorem 3.8 over any field `K` (all `6` Step-3 planar vs cubic
  checks, all `5` alternative Step-4 checks at `(2, 2, 2)`, and all `9` nine-point and `24`
  companion equations across the `8` elementary subcubes).
* `theorem_3_8_nonvacuous`: explicit `ℚ` witness proving joint consistency of `LpBSQCubeAdmissible`.
* `fig9ToStep0`, `fig9_valid_initial_reduction`: combinatorial equivalence reducing `(10 black + 1
  of {101, 011} + 1 of {102, 012})` initial data to Step 0 of `Figure 8`.
* `fig9_yellow_erratum_counterexample`: concrete `ℚ` counterexample showing that the two
  remaining yellow dots `(2, 0, 1)` and `(0, 2, 1)` in `Figure 9` are already fixed by `ℓ ≤ 1`
  and fail to determine `(1, 0, 2)` and `(2, 2, 2)`.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Fig. 8 (, lines 1457–1486): `lpBSQCubeGrid`,
    `LpBSQCubeAdmissible`, `theorem_3_8_cube_consistency`
  - Theorem 3.8 (lines 1613–1617): `theorem_3_8_cube_consistency`, `theorem_3_8_nonvacuous`
  - Fig. 9 (, lines 1574–1608, 1618):
    `fig9ToStep0`, `fig9_valid_initial_reduction`, `fig9_yellow_erratum_counterexample`

## Formalization Notes

* `main.tex:1590, 1594, 1607` (`Figure 9`): lists `(2, 0, 1)` and `(0, 2, 1)` alongside `(1, 0, 2)`
  and `(0, 1, 2)` as equivalent yellow initial-value choices; `(2, 0, 1)` and `(0, 2, 1)` are
  already uniquely determined on `ℓ ≤ 1` and leave the `ℓ = 2` slice free (`w(1, 0, 2)` and
  `w(2, 2, 2)` unfixed), witnessed by `fig9_yellow_erratum_counterexample`.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. `3 × 3 × 3` evolutionary grid (`Figure 8`) and admissibility predicate -/

section EvolutionaryGrid

variable {K : Type*} [Field K]

/-- Given `12` Step-0 black-dot values `(w000, w100, w200, w010, w110, w210, w020, w120, w001,
w101, w002, w102)` (`Fin 12 → K`) and lattice parameters `(α, β, γ)`, constructs the `27` values
on `Fin 3 → Fin 3 → Fin 3 → K` via Steps 0–4 of `Figure 8` (choosing Mode 1 at `(2, 2, 2)`). -/
def lpBSQCubeGrid (α β γ : K) (d : Fin 12 → K) : Fin 3 → Fin 3 → Fin 3 → K :=
  let w000 := d 0; let w100 := d 1; let w200 := d 2
  let w010 := d 3; let w110 := d 4; let w210 := d 5
  let w020 := d 6; let w120 := d 7
  let w001 := d 8; let w101 := d 9; let w002 := d 10; let w102 := d 11
  let s1 := solveCubeMode3 α β γ w000 w100 w010 w001 w110 w101
  let w011 := s1.1; let w111 := s1.2
  let s2a := solveCubeMode2 α β γ w100 w200 w110 w101 w111 w210
  let w201 := s2a.1; let w211 := s2a.2
  let s2b := solveCubeMode3 α β γ w010 w110 w020 w011 w120 w111
  let w021 := s2b.1; let w121 := s2b.2
  let s2c := solveCubeMode3 α β γ w001 w101 w011 w002 w111 w102
  let w012 := s2c.1; let w112 := s2c.2
  let s3a := solveCubeMode1 α β γ w110 w210 w120 w111 w211 w121
  let w220 := s3a.1; let w221 := s3a.2
  let s3b := solveCubeMode2 α β γ w101 w201 w111 w102 w112 w211
  let w202 := s3b.1; let w212 := s3b.2
  let s3c := solveCubeMode3 α β γ w011 w111 w021 w012 w121 w112
  let w022 := s3c.1; let w122 := s3c.2
  let w222 := (solveCubeMode1 α β γ w111 w211 w121 w112 w212 w122).2
  fun i j k ↦ match i, j, k with
  | 0, 0, 0 => w000 | 1, 0, 0 => w100 | 2, 0, 0 => w200
  | 0, 1, 0 => w010 | 1, 1, 0 => w110 | 2, 1, 0 => w210
  | 0, 2, 0 => w020 | 1, 2, 0 => w120 | 2, 2, 0 => w220
  | 0, 0, 1 => w001 | 1, 0, 1 => w101 | 2, 0, 1 => w201
  | 0, 1, 1 => w011 | 1, 1, 1 => w111 | 2, 1, 1 => w211
  | 0, 2, 1 => w021 | 1, 2, 1 => w121 | 2, 2, 1 => w221
  | 0, 0, 2 => w002 | 1, 0, 2 => w102 | 2, 0, 2 => w202
  | 0, 1, 2 => w012 | 1, 1, 2 => w112 | 2, 1, 2 => w212
  | 0, 2, 2 => w022 | 1, 2, 2 => w122 | 2, 2, 2 => w222

theorem lpBSQCubeGrid_def (α β γ : K) (d : Fin 12 → K) :
    lpBSQCubeGrid α β γ d =
      let w000 := d 0; let w100 := d 1; let w200 := d 2
      let w010 := d 3; let w110 := d 4; let w210 := d 5
      let w020 := d 6; let w120 := d 7
      let w001 := d 8; let w101 := d 9; let w002 := d 10; let w102 := d 11
      let s1 := solveCubeMode3 α β γ w000 w100 w010 w001 w110 w101
      let w011 := s1.1; let w111 := s1.2
      let s2a := solveCubeMode2 α β γ w100 w200 w110 w101 w111 w210
      let w201 := s2a.1; let w211 := s2a.2
      let s2b := solveCubeMode3 α β γ w010 w110 w020 w011 w120 w111
      let w021 := s2b.1; let w121 := s2b.2
      let s2c := solveCubeMode3 α β γ w001 w101 w011 w002 w111 w102
      let w012 := s2c.1; let w112 := s2c.2
      let s3a := solveCubeMode1 α β γ w110 w210 w120 w111 w211 w121
      let w220 := s3a.1; let w221 := s3a.2
      let s3b := solveCubeMode2 α β γ w101 w201 w111 w102 w112 w211
      let w202 := s3b.1; let w212 := s3b.2
      let s3c := solveCubeMode3 α β γ w011 w111 w021 w012 w121 w112
      let w022 := s3c.1; let w122 := s3c.2
      let w222 := (solveCubeMode1 α β γ w111 w211 w121 w112 w212 w122).2
      fun i j k ↦ match i, j, k with
      | 0, 0, 0 => w000 | 1, 0, 0 => w100 | 2, 0, 0 => w200
      | 0, 1, 0 => w010 | 1, 1, 0 => w110 | 2, 1, 0 => w210
      | 0, 2, 0 => w020 | 1, 2, 0 => w120 | 2, 2, 0 => w220
      | 0, 0, 1 => w001 | 1, 0, 1 => w101 | 2, 0, 1 => w201
      | 0, 1, 1 => w011 | 1, 1, 1 => w111 | 2, 1, 1 => w211
      | 0, 2, 1 => w021 | 1, 2, 1 => w121 | 2, 2, 1 => w221
      | 0, 0, 2 => w002 | 1, 0, 2 => w102 | 2, 0, 2 => w202
      | 0, 1, 2 => w012 | 1, 1, 2 => w112 | 2, 1, 2 => w212
      | 0, 2, 2 => w022 | 1, 2, 2 => w122 | 2, 2, 2 => w222 := by
  rfl

/-- Explicit denominator nonvanishing condition for Steps 1–4 of Figure 8 (`w` edge/diagonal
differences, `F_{αβ}`, `F_{βγ}`, `F_{γα}` on all `8` subcubes, and the `9` planar `Q`
denominators). -/
def LpBSQCubeAdmissible (α β γ : K) (d : Fin 12 → K) : Prop :=
  let w := lpBSQCubeGrid α β γ d
  (∀ i j k : Fin 2,
    w i.succ j.castSucc k.castSucc ≠ w i.castSucc j.succ k.castSucc ∧
    w i.succ j.castSucc k.castSucc ≠ w i.castSucc j.castSucc k.succ ∧
    w i.castSucc j.succ k.castSucc ≠ w i.castSucc j.castSucc k.succ ∧
    w i.succ j.castSucc k.succ ≠ w i.castSucc j.succ k.succ ∧
    w i.castSucc j.succ k.succ ≠ w i.succ j.succ k.castSucc ∧
    w i.succ j.succ k.castSucc ≠ w i.succ j.castSucc k.succ ∧
    (α ^ 3 - γ ^ 3) / (w i.succ j.castSucc k.castSucc - w i.castSucc j.castSucc k.succ) -
      (β ^ 3 - γ ^ 3) / (w i.castSucc j.succ k.castSucc - w i.castSucc j.castSucc k.succ) ≠ 0 ∧
    (β ^ 3 - α ^ 3) / (w i.castSucc j.succ k.castSucc - w i.succ j.castSucc k.castSucc) -
      (γ ^ 3 - α ^ 3) / (w i.castSucc j.castSucc k.succ - w i.succ j.castSucc k.castSucc) ≠ 0 ∧
    (γ ^ 3 - β ^ 3) / (w i.castSucc j.castSucc k.succ - w i.castSucc j.succ k.castSucc) -
      (α ^ 3 - β ^ 3) / (w i.succ j.castSucc k.castSucc - w i.castSucc j.succ k.castSucc) ≠ 0) ∧
  (∀ k : Fin 3, w 1 1 k ≠ w 2 0 k ∧ w 0 2 k ≠ w 1 1 k ∧ w 1 2 k ≠ w 2 1 k) ∧
  (∀ i : Fin 3, w i 1 1 ≠ w i 2 0 ∧ w i 0 2 ≠ w i 1 1 ∧ w i 1 2 ≠ w i 2 1) ∧
  (∀ j : Fin 3, w 1 j 1 ≠ w 0 j 2 ∧ w 2 j 0 ≠ w 1 j 1 ∧ w 2 j 1 ≠ w 1 j 2)

end EvolutionaryGrid

/-! ### 2. `RatLoc` transfer from `fracCube27_identities` to arbitrary fields `K` -/

section FieldTransfer

private noncomputable def cubeVals {K : Type*} (α β γ : K) (d : Fin 12 → K) : Fin 15 → K :=
  ![d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7, d 8, d 9, d 10, d 11, α, β, γ]

private noncomputable def mkLoc {K : Type*} [Field K] (vals : Fin 15 → K) (i : Fin 15) :
    RatLoc vals :=
  algebraMap (RatPoly 15) (RatLoc vals) (MvPolynomial.X i)

private lemma mkLoc_pi {K : Type*} [Field K] (vals : Fin 15 → K) (i : Fin 15) :
    ratLiftπ vals (mkLoc vals i) = vals i := by
  simp [mkLoc]

private lemma mkLoc_iota {K : Type*} [Field K] (vals : Fin 15 → K) (i : Fin 15) :
    ratLiftι vals (mkLoc vals i) = fracCubeX i := by
  simp [mkLoc, fracCubeX_def]

private noncomputable def solveMode1Loc {K : Type*} [Field K] (vals : Fin 15 → K)
    (a1 a2 a3 w wt wh wb wtb whb : RatLoc vals) : RatLoc vals × RatLoc vals :=
  let Fab := ratDiv vals (a1 ^ 3 - a3 ^ 3) (wt - wb) - ratDiv vals (a2 ^ 3 - a3 ^ 3) (wh - wb)
  let Fbc := ratDiv vals (a2 ^ 3 - a1 ^ 3) (wh - wt) - ratDiv vals (a3 ^ 3 - a1 ^ 3) (wb - wt)
  (wtb + ratDiv vals Fbc Fab * (wtb - whb), w + ratDiv vals Fab (wtb - whb))

private noncomputable def solveMode2Loc {K : Type*} [Field K] (vals : Fin 15 → K)
    (a1 a2 a3 w wt wh wb whb wth : RatLoc vals) : RatLoc vals × RatLoc vals :=
  solveMode1Loc vals a3 a1 a2 w wb wt wh whb wth

private noncomputable def solveMode3Loc {K : Type*} [Field K] (vals : Fin 15 → K)
    (a1 a2 a3 w wt wh wb wth wtb : RatLoc vals) : RatLoc vals × RatLoc vals :=
  solveMode1Loc vals a2 a3 a1 w wh wb wt wth wtb

private noncomputable def solvePlanarQLoc {K : Type*} [Field K] (vals : Fin 15 → K)
    (a1 a2 w00 w10 w20 w01 w11 w21 w02 w12 : RatLoc vals) : RatLoc vals :=
  ratDiv vals
    (w00 * (w10 - w01) + (w01 * w12 - w10 * w21) +
      ratDiv vals (a1 ^ 3 - a2 ^ 3) (w11 - w20) - ratDiv vals (a1 ^ 3 - a2 ^ 3) (w02 - w11))
    (w12 - w21)

private lemma solveMode1Loc_pi {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 a3 w wt wh wb wtb whb : RatLoc vals}
    {a1K a2K a3K wK wtK whK wbK wtbK whbK : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K) (ha3 : ratLiftπ vals a3 = a3K)
    (hw : ratLiftπ vals w = wK) (hwt : ratLiftπ vals wt = wtK) (hwh : ratLiftπ vals wh = whK)
    (hwb : ratLiftπ vals wb = wbK) (hwtb : ratLiftπ vals wtb = wtbK)
    (hwhb : ratLiftπ vals whb = whbK)
    (h12 : wtK ≠ whK) (h13 : wtK ≠ wbK) (h23 : whK ≠ wbK) (h4 : wtbK ≠ whbK)
    (hFab : (a1K ^ 3 - a3K ^ 3) / (wtK - wbK) - (a2K ^ 3 - a3K ^ 3) / (whK - wbK) ≠ 0) :
    let res := solveMode1Loc vals a1 a2 a3 w wt wh wb wtb whb
    ratLiftπ vals res.1 = (solveCubeMode1 a1K a2K a3K wK wtK whK wbK wtbK whbK).1 ∧
    ratLiftπ vals res.2 = (solveCubeMode1 a1K a2K a3K wK wtK whK wbK wtbK whbK).2 := by
  have hd_tb : ratLiftπ vals (wt - wb) ≠ 0 := by rw [map_sub, hwt, hwb]; exact sub_ne_zero.mpr h13
  have hd_hb : ratLiftπ vals (wh - wb) ≠ 0 := by rw [map_sub, hwh, hwb]; exact sub_ne_zero.mpr h23
  have hd_ht : ratLiftπ vals (wh - wt) ≠ 0 := by
    rw [map_sub, hwh, hwt]; exact sub_ne_zero.mpr h12.symm
  have hd_bt : ratLiftπ vals (wb - wt) ≠ 0 := by
    rw [map_sub, hwb, hwt]; exact sub_ne_zero.mpr h13.symm
  have hd_tb_hb : ratLiftπ vals (wtb - whb) ≠ 0 := by
    rw [map_sub, hwtb, hwhb]; exact sub_ne_zero.mpr h4
  let Fab := ratDiv vals (a1 ^ 3 - a3 ^ 3) (wt - wb) - ratDiv vals (a2 ^ 3 - a3 ^ 3) (wh - wb)
  let Fbc := ratDiv vals (a2 ^ 3 - a1 ^ 3) (wh - wt) - ratDiv vals (a3 ^ 3 - a1 ^ 3) (wb - wt)
  have hFabπ : ratLiftπ vals Fab =
      (a1K ^ 3 - a3K ^ 3) / (wtK - wbK) - (a2K ^ 3 - a3K ^ 3) / (whK - wbK) := by
    dsimp only [Fab]
    rw [map_sub, ratLiftπ_ratDiv vals _ _ hd_tb, ratLiftπ_ratDiv vals _ _ hd_hb]
    simp only [map_sub, map_pow, ha1, ha2, ha3, hwt, hwh, hwb]
  have hd_Fab : ratLiftπ vals Fab ≠ 0 := by rw [hFabπ]; exact hFab
  have hFbcπ : ratLiftπ vals Fbc =
      (a2K ^ 3 - a1K ^ 3) / (whK - wtK) - (a3K ^ 3 - a1K ^ 3) / (wbK - wtK) := by
    dsimp only [Fbc]
    rw [map_sub, ratLiftπ_ratDiv vals _ _ hd_ht, ratLiftπ_ratDiv vals _ _ hd_bt]
    simp only [map_sub, map_pow, ha1, ha2, ha3, hwt, hwh, hwb]
  have htb_hb : ratLiftπ vals (wtb - whb) = wtbK - whbK := by rw [map_sub, hwtb, hwhb]
  dsimp only [solveMode1Loc]; rw [solveCubeMode1_def]; dsimp only
  change ratLiftπ vals (wtb + ratDiv vals Fbc Fab * (wtb - whb)) = _ ∧
    ratLiftπ vals (w + ratDiv vals Fab (wtb - whb)) = _
  rw [map_add, map_add, map_mul, ratLiftπ_ratDiv vals _ _ hd_Fab,
    ratLiftπ_ratDiv vals _ (wtb - whb) hd_tb_hb, hFabπ, hFbcπ, htb_hb, hw, hwtb]
  exact ⟨rfl, rfl⟩

private lemma solveMode1Loc_iota {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 a3 w wt wh wb wtb whb : RatLoc vals}
    {a1K a2K a3K wtK whK wbK wtbK whbK : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K) (ha3 : ratLiftπ vals a3 = a3K)
    (hwt : ratLiftπ vals wt = wtK) (hwh : ratLiftπ vals wh = whK)
    (hwb : ratLiftπ vals wb = wbK) (hwtb : ratLiftπ vals wtb = wtbK)
    (hwhb : ratLiftπ vals whb = whbK)
    (h12 : wtK ≠ whK) (h13 : wtK ≠ wbK) (h23 : whK ≠ wbK) (h4 : wtbK ≠ whbK)
    (hFab : (a1K ^ 3 - a3K ^ 3) / (wtK - wbK) - (a2K ^ 3 - a3K ^ 3) / (whK - wbK) ≠ 0) :
    let ι := ratLiftι vals
    let res := solveMode1Loc vals a1 a2 a3 w wt wh wb wtb whb
    (ι res.1, ι res.2) =
      solveCubeMode1 (ι a1) (ι a2) (ι a3) (ι w) (ι wt) (ι wh) (ι wb) (ι wtb) (ι whb) := by
  have hd_tb : ratLiftπ vals (wt - wb) ≠ 0 := by rw [map_sub, hwt, hwb]; exact sub_ne_zero.mpr h13
  have hd_hb : ratLiftπ vals (wh - wb) ≠ 0 := by rw [map_sub, hwh, hwb]; exact sub_ne_zero.mpr h23
  have hd_ht : ratLiftπ vals (wh - wt) ≠ 0 := by
    rw [map_sub, hwh, hwt]; exact sub_ne_zero.mpr h12.symm
  have hd_bt : ratLiftπ vals (wb - wt) ≠ 0 := by
    rw [map_sub, hwb, hwt]; exact sub_ne_zero.mpr h13.symm
  have hd_tb_hb : ratLiftπ vals (wtb - whb) ≠ 0 := by
    rw [map_sub, hwtb, hwhb]; exact sub_ne_zero.mpr h4
  have hd_Fab : ratLiftπ vals
      (ratDiv vals (a1 ^ 3 - a3 ^ 3) (wt - wb) - ratDiv vals (a2 ^ 3 - a3 ^ 3) (wh - wb)) ≠ 0 := by
    rw [map_sub, ratLiftπ_ratDiv vals _ _ hd_tb, ratLiftπ_ratDiv vals _ _ hd_hb]
    simpa only [map_sub, map_pow, ha1, ha2, ha3, hwt, hwh, hwb] using hFab
  dsimp only [solveMode1Loc]; rw [solveCubeMode1_def]; dsimp only
  rw [Prod.ext_iff]; constructor
  · simp only [map_add, map_mul, map_sub, map_pow,
      ratLiftι_ratDiv vals _ _ hd_Fab, ratLiftι_ratDiv vals _ _ hd_ht,
      ratLiftι_ratDiv vals _ _ hd_bt, ratLiftι_ratDiv vals _ _ hd_tb,
      ratLiftι_ratDiv vals _ _ hd_hb]
  · simp only [map_add, map_sub, map_pow,
      ratLiftι_ratDiv vals _ (wtb - whb) hd_tb_hb,
      ratLiftι_ratDiv vals _ _ hd_tb, ratLiftι_ratDiv vals _ _ hd_hb]

private lemma solveMode2Loc_pi {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 a3 w wt wh wb whb wth : RatLoc vals}
    {a1K a2K a3K wK wtK whK wbK whbK wthK : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K) (ha3 : ratLiftπ vals a3 = a3K)
    (hw : ratLiftπ vals w = wK) (hwt : ratLiftπ vals wt = wtK) (hwh : ratLiftπ vals wh = whK)
    (hwb : ratLiftπ vals wb = wbK) (hwhb : ratLiftπ vals whb = whbK)
    (hwth : ratLiftπ vals wth = wthK)
    (h12 : wtK ≠ whK) (h13 : wtK ≠ wbK) (h23 : whK ≠ wbK) (h5 : whbK ≠ wthK)
    (hFca : (a3K ^ 3 - a2K ^ 3) / (wbK - whK) - (a1K ^ 3 - a2K ^ 3) / (wtK - whK) ≠ 0) :
    let res := solveMode2Loc vals a1 a2 a3 w wt wh wb whb wth
    ratLiftπ vals res.1 = (solveCubeMode2 a1K a2K a3K wK wtK whK wbK whbK wthK).1 ∧
    ratLiftπ vals res.2 = (solveCubeMode2 a1K a2K a3K wK wtK whK wbK whbK wthK).2 := by
  simpa only [solveMode2Loc, solveCubeMode2_def] using
    solveMode1Loc_pi vals ha3 ha1 ha2 hw hwb hwt hwh hwhb hwth h13.symm h23.symm h12 h5 hFca

private lemma solveMode2Loc_iota {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 a3 w wt wh wb whb wth : RatLoc vals}
    {a1K a2K a3K wtK whK wbK whbK wthK : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K) (ha3 : ratLiftπ vals a3 = a3K)
    (hwt : ratLiftπ vals wt = wtK) (hwh : ratLiftπ vals wh = whK)
    (hwb : ratLiftπ vals wb = wbK) (hwhb : ratLiftπ vals whb = whbK)
    (hwth : ratLiftπ vals wth = wthK)
    (h12 : wtK ≠ whK) (h13 : wtK ≠ wbK) (h23 : whK ≠ wbK) (h5 : whbK ≠ wthK)
    (hFca : (a3K ^ 3 - a2K ^ 3) / (wbK - whK) - (a1K ^ 3 - a2K ^ 3) / (wtK - whK) ≠ 0) :
    let ι := ratLiftι vals
    let res := solveMode2Loc vals a1 a2 a3 w wt wh wb whb wth
    (ι res.1, ι res.2) =
      solveCubeMode2 (ι a1) (ι a2) (ι a3) (ι w) (ι wt) (ι wh) (ι wb) (ι whb) (ι wth) := by
  simpa only [solveMode2Loc, solveCubeMode2_def] using
    solveMode1Loc_iota vals ha3 ha1 ha2 hwb hwt hwh hwhb hwth h13.symm h23.symm h12 h5 hFca

private lemma solveMode3Loc_pi {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 a3 w wt wh wb wth wtb : RatLoc vals}
    {a1K a2K a3K wK wtK whK wbK wthK wtbK : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K) (ha3 : ratLiftπ vals a3 = a3K)
    (hw : ratLiftπ vals w = wK) (hwt : ratLiftπ vals wt = wtK) (hwh : ratLiftπ vals wh = whK)
    (hwb : ratLiftπ vals wb = wbK) (hwth : ratLiftπ vals wth = wthK)
    (hwtb : ratLiftπ vals wtb = wtbK)
    (h12 : wtK ≠ whK) (h13 : wtK ≠ wbK) (h23 : whK ≠ wbK) (h6 : wthK ≠ wtbK)
    (hFbc : (a2K ^ 3 - a1K ^ 3) / (whK - wtK) - (a3K ^ 3 - a1K ^ 3) / (wbK - wtK) ≠ 0) :
    let res := solveMode3Loc vals a1 a2 a3 w wt wh wb wth wtb
    ratLiftπ vals res.1 = (solveCubeMode3 a1K a2K a3K wK wtK whK wbK wthK wtbK).1 ∧
    ratLiftπ vals res.2 = (solveCubeMode3 a1K a2K a3K wK wtK whK wbK wthK wtbK).2 := by
  simpa only [solveMode3Loc, solveCubeMode3_def] using
    solveMode1Loc_pi vals ha2 ha3 ha1 hw hwh hwb hwt hwth hwtb h23 h12.symm h13.symm h6 hFbc

private lemma solveMode3Loc_iota {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 a3 w wt wh wb wth wtb : RatLoc vals}
    {a1K a2K a3K wtK whK wbK wthK wtbK : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K) (ha3 : ratLiftπ vals a3 = a3K)
    (hwt : ratLiftπ vals wt = wtK) (hwh : ratLiftπ vals wh = whK)
    (hwb : ratLiftπ vals wb = wbK) (hwth : ratLiftπ vals wth = wthK)
    (hwtb : ratLiftπ vals wtb = wtbK)
    (h12 : wtK ≠ whK) (h13 : wtK ≠ wbK) (h23 : whK ≠ wbK) (h6 : wthK ≠ wtbK)
    (hFbc : (a2K ^ 3 - a1K ^ 3) / (whK - wtK) - (a3K ^ 3 - a1K ^ 3) / (wbK - wtK) ≠ 0) :
    let ι := ratLiftι vals
    let res := solveMode3Loc vals a1 a2 a3 w wt wh wb wth wtb
    (ι res.1, ι res.2) =
      solveCubeMode3 (ι a1) (ι a2) (ι a3) (ι w) (ι wt) (ι wh) (ι wb) (ι wth) (ι wtb) := by
  simpa only [solveMode3Loc, solveCubeMode3_def] using
    solveMode1Loc_iota vals ha2 ha3 ha1 hwh hwb hwt hwth hwtb h23 h12.symm h13.symm h6 hFbc

private lemma solvePlanarQLoc_pi {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 w00 w10 w20 w01 w11 w21 w02 w12 : RatLoc vals}
    {a1K a2K w00K w10K w20K w01K w11K w21K w02K w12K : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K)
    (h00 : ratLiftπ vals w00 = w00K) (h10 : ratLiftπ vals w10 = w10K)
    (h20 : ratLiftπ vals w20 = w20K) (h01 : ratLiftπ vals w01 = w01K)
    (h11 : ratLiftπ vals w11 = w11K) (h21 : ratLiftπ vals w21 = w21K)
    (h02 : ratLiftπ vals w02 = w02K) (h12 : ratLiftπ vals w12 = w12K)
    (hd1 : w11K ≠ w20K) (hd2 : w02K ≠ w11K) (hd3 : w12K ≠ w21K) :
    ratLiftπ vals (solvePlanarQLoc vals a1 a2 w00 w10 w20 w01 w11 w21 w02 w12) =
      solvePlanarQ a1K a2K w00K w10K w20K w01K w11K w21K w02K w12K := by
  have h1 : ratLiftπ vals (w11 - w20) ≠ 0 := by rw [map_sub, h11, h20]; exact sub_ne_zero.mpr hd1
  have h2 : ratLiftπ vals (w02 - w11) ≠ 0 := by rw [map_sub, h02, h11]; exact sub_ne_zero.mpr hd2
  have h3 : ratLiftπ vals (w12 - w21) ≠ 0 := by rw [map_sub, h12, h21]; exact sub_ne_zero.mpr hd3
  dsimp only [solvePlanarQLoc]; rw [solvePlanarQ_def]
  rw [ratLiftπ_ratDiv vals _ _ h3, map_sub, map_add, map_add, map_mul, map_sub, map_sub, map_mul,
    map_mul, ratLiftπ_ratDiv vals _ _ h1, ratLiftπ_ratDiv vals _ _ h2]
  simp only [map_sub, map_pow, ha1, ha2, h00, h10, h20, h01, h11, h21, h02, h12]

private lemma solvePlanarQLoc_iota {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 w00 w10 w20 w01 w11 w21 w02 w12 : RatLoc vals}
    {w20K w11K w21K w02K w12K : K}
    (h20 : ratLiftπ vals w20 = w20K) (h11 : ratLiftπ vals w11 = w11K)
    (h21 : ratLiftπ vals w21 = w21K) (h02 : ratLiftπ vals w02 = w02K)
    (h12 : ratLiftπ vals w12 = w12K)
    (hd1 : w11K ≠ w20K) (hd2 : w02K ≠ w11K) (hd3 : w12K ≠ w21K) :
    let ι := ratLiftι vals
    ι (solvePlanarQLoc vals a1 a2 w00 w10 w20 w01 w11 w21 w02 w12) =
      solvePlanarQ (ι a1) (ι a2) (ι w00) (ι w10) (ι w20) (ι w01) (ι w11) (ι w21)
        (ι w02) (ι w12) := by
  have h1 : ratLiftπ vals (w11 - w20) ≠ 0 := by rw [map_sub, h11, h20]; exact sub_ne_zero.mpr hd1
  have h2 : ratLiftπ vals (w02 - w11) ≠ 0 := by rw [map_sub, h02, h11]; exact sub_ne_zero.mpr hd2
  have h3 : ratLiftπ vals (w12 - w21) ≠ 0 := by rw [map_sub, h12, h21]; exact sub_ne_zero.mpr hd3
  dsimp only [solvePlanarQLoc]; rw [solvePlanarQ_def]
  simp only [map_sub, map_add, map_mul, map_pow,
    ratLiftι_ratDiv vals _ (w12 - w21) h3, ratLiftι_ratDiv vals _ (w11 - w20) h1,
    ratLiftι_ratDiv vals _ (w02 - w11) h2]

private lemma planar_transfer_check {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 w00 w10 w20 w01 w11 w21 w02 w12 w22 : RatLoc vals}
    {a1K a2K w00K w10K w20K w01K w11K w21K w02K w12K w22K : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K)
    (h00 : ratLiftπ vals w00 = w00K) (h10 : ratLiftπ vals w10 = w10K)
    (h20 : ratLiftπ vals w20 = w20K) (h01 : ratLiftπ vals w01 = w01K)
    (h11 : ratLiftπ vals w11 = w11K) (h21 : ratLiftπ vals w21 = w21K)
    (h02 : ratLiftπ vals w02 = w02K) (h12 : ratLiftπ vals w12 = w12K)
    (h22 : ratLiftπ vals w22 = w22K)
    (hd1 : w11K ≠ w20K) (hd2 : w02K ≠ w11K) (hd3 : w12K ≠ w21K)
    (hF : ratLiftι vals w22 = solvePlanarQ (ratLiftι vals a1) (ratLiftι vals a2)
      (ratLiftι vals w00) (ratLiftι vals w10) (ratLiftι vals w20) (ratLiftι vals w01)
      (ratLiftι vals w11) (ratLiftι vals w21) (ratLiftι vals w02) (ratLiftι vals w12)) :
    w22K = solvePlanarQ a1K a2K w00K w10K w20K w01K w11K w21K w02K w12K := by
  let qL := solvePlanarQLoc vals a1 a2 w00 w10 w20 w01 w11 w21 w02 w12
  have hι : ratLiftι vals w22 = ratLiftι vals qL :=
    hF.trans (solvePlanarQLoc_iota vals h20 h11 h21 h02 h12 hd1 hd2 hd3).symm
  have hπ := ratLiftπ_eq_of_ratLiftι_eq vals hι
  rw [h22, solvePlanarQLoc_pi vals ha1 ha2 h00 h10 h20 h01 h11 h21 h02 h12 hd1 hd2 hd3] at hπ
  exact hπ

private lemma mode2_snd_transfer {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 a3 w wt wh wb whb wth wthb : RatLoc vals}
    {a1K a2K a3K wK wtK whK wbK whbK wthK wthbK : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K) (ha3 : ratLiftπ vals a3 = a3K)
    (hw : ratLiftπ vals w = wK) (hwt : ratLiftπ vals wt = wtK) (hwh : ratLiftπ vals wh = whK)
    (hwb : ratLiftπ vals wb = wbK) (hwhb : ratLiftπ vals whb = whbK)
    (hwth : ratLiftπ vals wth = wthK) (hwthb : ratLiftπ vals wthb = wthbK)
    (h12 : wtK ≠ whK) (h13 : wtK ≠ wbK) (h23 : whK ≠ wbK) (h5 : whbK ≠ wthK)
    (hFca : (a3K ^ 3 - a2K ^ 3) / (wbK - whK) - (a1K ^ 3 - a2K ^ 3) / (wtK - whK) ≠ 0)
    (hF : ratLiftι vals wthb = (solveCubeMode2 (ratLiftι vals a1) (ratLiftι vals a2)
      (ratLiftι vals a3) (ratLiftι vals w) (ratLiftι vals wt) (ratLiftι vals wh)
      (ratLiftι vals wb) (ratLiftι vals whb) (ratLiftι vals wth)).2) :
    wthbK = (solveCubeMode2 a1K a2K a3K wK wtK whK wbK whbK wthK).2 := by
  let mL := solveMode2Loc vals a1 a2 a3 w wt wh wb whb wth
  have hι : ratLiftι vals wthb = ratLiftι vals mL.2 :=
    hF.trans (congrArg Prod.snd
      (solveMode2Loc_iota vals ha1 ha2 ha3 hwt hwh hwb hwhb hwth h12 h13 h23 h5 hFca)).symm
  have hπ := ratLiftπ_eq_of_ratLiftι_eq vals hι
  rw [hwthb,
    (solveMode2Loc_pi vals ha1 ha2 ha3 hw hwt hwh hwb hwhb hwth h12 h13 h23 h5 hFca).2] at hπ
  exact hπ

private lemma mode3_snd_transfer {K : Type*} [Field K] (vals : Fin 15 → K)
    {a1 a2 a3 w wt wh wb wth wtb wthb : RatLoc vals}
    {a1K a2K a3K wK wtK whK wbK wthK wtbK wthbK : K}
    (ha1 : ratLiftπ vals a1 = a1K) (ha2 : ratLiftπ vals a2 = a2K) (ha3 : ratLiftπ vals a3 = a3K)
    (hw : ratLiftπ vals w = wK) (hwt : ratLiftπ vals wt = wtK) (hwh : ratLiftπ vals wh = whK)
    (hwb : ratLiftπ vals wb = wbK) (hwth : ratLiftπ vals wth = wthK)
    (hwtb : ratLiftπ vals wtb = wtbK) (hwthb : ratLiftπ vals wthb = wthbK)
    (h12 : wtK ≠ whK) (h13 : wtK ≠ wbK) (h23 : whK ≠ wbK) (h6 : wthK ≠ wtbK)
    (hFbc : (a2K ^ 3 - a1K ^ 3) / (whK - wtK) - (a3K ^ 3 - a1K ^ 3) / (wbK - wtK) ≠ 0)
    (hF : ratLiftι vals wthb = (solveCubeMode3 (ratLiftι vals a1) (ratLiftι vals a2)
      (ratLiftι vals a3) (ratLiftι vals w) (ratLiftι vals wt) (ratLiftι vals wh)
      (ratLiftι vals wb) (ratLiftι vals wth) (ratLiftι vals wtb)).2) :
    wthbK = (solveCubeMode3 a1K a2K a3K wK wtK whK wbK wthK wtbK).2 := by
  let mL := solveMode3Loc vals a1 a2 a3 w wt wh wb wth wtb
  have hι : ratLiftι vals wthb = ratLiftι vals mL.2 :=
    hF.trans (congrArg Prod.snd
      (solveMode3Loc_iota vals ha1 ha2 ha3 hwt hwh hwb hwth hwtb h12 h13 h23 h6 hFbc)).symm
  have hπ := ratLiftπ_eq_of_ratLiftι_eq vals hι
  rw [hwthb,
    (solveMode3Loc_pi vals ha1 ha2 ha3 hw hwt hwh hwb hwth hwtb h12 h13 h23 h6 hFbc).2] at hπ
  exact hπ

private noncomputable def lStep1 {K : Type*} [Field K] (vals : Fin 15 → K) :
    RatLoc vals × RatLoc vals :=
  solveMode3Loc vals (mkLoc vals 12) (mkLoc vals 13) (mkLoc vals 14)
    (mkLoc vals 0) (mkLoc vals 1) (mkLoc vals 3) (mkLoc vals 8) (mkLoc vals 4) (mkLoc vals 9)

private noncomputable def lStep2a {K : Type*} [Field K] (vals : Fin 15 → K) :
    RatLoc vals × RatLoc vals :=
  solveMode2Loc vals (mkLoc vals 12) (mkLoc vals 13) (mkLoc vals 14)
    (mkLoc vals 1) (mkLoc vals 2) (mkLoc vals 4) (mkLoc vals 9) (lStep1 vals).2 (mkLoc vals 5)

private noncomputable def lStep2b {K : Type*} [Field K] (vals : Fin 15 → K) :
    RatLoc vals × RatLoc vals :=
  solveMode3Loc vals (mkLoc vals 12) (mkLoc vals 13) (mkLoc vals 14)
    (mkLoc vals 3) (mkLoc vals 4) (mkLoc vals 6) (lStep1 vals).1 (mkLoc vals 7) (lStep1 vals).2

private noncomputable def lStep2c {K : Type*} [Field K] (vals : Fin 15 → K) :
    RatLoc vals × RatLoc vals :=
  solveMode3Loc vals (mkLoc vals 12) (mkLoc vals 13) (mkLoc vals 14)
    (mkLoc vals 8) (mkLoc vals 9) (lStep1 vals).1 (mkLoc vals 10) (lStep1 vals).2 (mkLoc vals 11)

private noncomputable def lStep3a {K : Type*} [Field K] (vals : Fin 15 → K) :
    RatLoc vals × RatLoc vals :=
  solveMode1Loc vals (mkLoc vals 12) (mkLoc vals 13) (mkLoc vals 14)
    (mkLoc vals 4) (mkLoc vals 5) (mkLoc vals 7) (lStep1 vals).2
    (lStep2a vals).2 (lStep2b vals).2

private noncomputable def lStep3b {K : Type*} [Field K] (vals : Fin 15 → K) :
    RatLoc vals × RatLoc vals :=
  solveMode2Loc vals (mkLoc vals 12) (mkLoc vals 13) (mkLoc vals 14)
    (mkLoc vals 9) (lStep2a vals).1 (lStep1 vals).2 (mkLoc vals 11)
    (lStep2c vals).2 (lStep2a vals).2

private noncomputable def lStep3c {K : Type*} [Field K] (vals : Fin 15 → K) :
    RatLoc vals × RatLoc vals :=
  solveMode3Loc vals (mkLoc vals 12) (mkLoc vals 13) (mkLoc vals 14)
    (lStep1 vals).1 (lStep1 vals).2 (lStep2b vals).1 (lStep2c vals).1
    (lStep2b vals).2 (lStep2c vals).2

private noncomputable def lStep4 {K : Type*} [Field K] (vals : Fin 15 → K) : RatLoc vals :=
  (solveMode1Loc vals (mkLoc vals 12) (mkLoc vals 13) (mkLoc vals 14)
    (lStep1 vals).2 (lStep2a vals).2 (lStep2b vals).2 (lStep2c vals).2
    (lStep3b vals).2 (lStep3c vals).2).2

private noncomputable def lGrid {K : Type*} [Field K] (vals : Fin 15 → K) :
    Fin 3 → Fin 3 → Fin 3 → RatLoc vals
  | 0, 0, 0 => mkLoc vals 0 | 1, 0, 0 => mkLoc vals 1 | 2, 0, 0 => mkLoc vals 2
  | 0, 1, 0 => mkLoc vals 3 | 1, 1, 0 => mkLoc vals 4 | 2, 1, 0 => mkLoc vals 5
  | 0, 2, 0 => mkLoc vals 6 | 1, 2, 0 => mkLoc vals 7 | 2, 2, 0 => (lStep3a vals).1
  | 0, 0, 1 => mkLoc vals 8 | 1, 0, 1 => mkLoc vals 9 | 2, 0, 1 => (lStep2a vals).1
  | 0, 1, 1 => (lStep1 vals).1 | 1, 1, 1 => (lStep1 vals).2 | 2, 1, 1 => (lStep2a vals).2
  | 0, 2, 1 => (lStep2b vals).1 | 1, 2, 1 => (lStep2b vals).2 | 2, 2, 1 => (lStep3a vals).2
  | 0, 0, 2 => mkLoc vals 10 | 1, 0, 2 => mkLoc vals 11 | 2, 0, 2 => (lStep3b vals).1
  | 0, 1, 2 => (lStep2c vals).1 | 1, 1, 2 => (lStep2c vals).2 | 2, 1, 2 => (lStep3b vals).2
  | 0, 2, 2 => (lStep3c vals).1 | 1, 2, 2 => (lStep3c vals).2 | 2, 2, 2 => lStep4 vals

end FieldTransfer

/-! ### 3. Theorem 3.8 (`3 × 3 × 3` cube consistency) and `ℚ` non-vacuity witness -/

section Theorem38

variable {K : Type*} [Field K]

/-- `3 × 3 × 3` cube consistency (`main.tex:1613–1617`, `Figure 8`): for any `12` Step-0 values and
lattice parameters `(α, β, γ)` over any field `K` satisfying `LpBSQCubeAdmissible α β γ d`, the
`27` vertex values `w := lpBSQCubeGrid α β γ d` satisfy:
1. All `6` Step-3 planar vs cubic checks;
2. All `5` Step-4 alternative formulas at `(2, 2, 2)` (Mode 2, Mode 3, and the `3` planar slices);
3. For every `ℤ³` extension `W` matching `w` on `{0, 1, 2}³`, all `9` nine-point equations
   `lpBSQ9Pt = 0` and all `24` companion equations across the `8` elementary subcubes. -/
theorem theorem_3_8_cube_consistency (α β γ : K) (d : Fin 12 → K)
    (hadm : LpBSQCubeAdmissible α β γ d) :
    let w := lpBSQCubeGrid α β γ d
    -- (1) All 6 Step-3 checks
    (w 2 2 0 = solvePlanarQ α β (w 0 0 0) (w 1 0 0) (w 2 0 0) (w 0 1 0) (w 1 1 0) (w 2 1 0)
        (w 0 2 0) (w 1 2 0) ∧
     w 2 2 1 = solvePlanarQ α β (w 0 0 1) (w 1 0 1) (w 2 0 1) (w 0 1 1) (w 1 1 1) (w 2 1 1)
        (w 0 2 1) (w 1 2 1) ∧
     w 2 0 2 = solvePlanarQ γ α (w 0 0 0) (w 0 0 1) (w 0 0 2) (w 1 0 0) (w 1 0 1) (w 1 0 2)
        (w 2 0 0) (w 2 0 1) ∧
     w 2 1 2 = solvePlanarQ γ α (w 0 1 0) (w 0 1 1) (w 0 1 2) (w 1 1 0) (w 1 1 1) (w 1 1 2)
        (w 2 1 0) (w 2 1 1) ∧
     w 0 2 2 = solvePlanarQ β γ (w 0 0 0) (w 0 1 0) (w 0 2 0) (w 0 0 1) (w 0 1 1) (w 0 2 1)
        (w 0 0 2) (w 0 1 2) ∧
     w 1 2 2 = solvePlanarQ β γ (w 1 0 0) (w 1 1 0) (w 1 2 0) (w 1 0 1) (w 1 1 1) (w 1 2 1)
        (w 1 0 2) (w 1 1 2)) ∧
    -- (2) All 5 alternative Step-4 formulas at (2, 2, 2)
    (w 2 2 2 = (solveCubeMode2 α β γ (w 1 1 1) (w 2 1 1) (w 1 2 1) (w 1 1 2)
        (w 1 2 2) (w 2 2 1)).2 ∧
     w 2 2 2 = (solveCubeMode3 α β γ (w 1 1 1) (w 2 1 1) (w 1 2 1) (w 1 1 2)
        (w 2 2 1) (w 2 1 2)).2 ∧
     w 2 2 2 = solvePlanarQ α β (w 0 0 2) (w 1 0 2) (w 2 0 2) (w 0 1 2) (w 1 1 2) (w 2 1 2)
        (w 0 2 2) (w 1 2 2) ∧
     w 2 2 2 = solvePlanarQ β γ (w 2 0 0) (w 2 1 0) (w 2 2 0) (w 2 0 1) (w 2 1 1) (w 2 2 1)
        (w 2 0 2) (w 2 1 2) ∧
     w 2 2 2 = solvePlanarQ γ α (w 0 2 0) (w 0 2 1) (w 0 2 2) (w 1 2 0) (w 1 2 1) (w 1 2 2)
        (w 2 2 0) (w 2 2 1)) ∧
    -- (3) All 9 nine-point equations and 24 companion equations on {0,1,2}³
    (∀ W : ℤ × ℤ × ℤ → K, (∀ i j k : Fin 3, W (i, j, k) = w i j k) →
      (∀ k : Fin 3, lpBSQ9Pt shiftN shiftM W α β (0, 0, k) = 0) ∧
      (∀ i : Fin 3, lpBSQ9Pt shiftM shiftL W β γ (i, 0, 0) = 0) ∧
      (∀ j : Fin 3, lpBSQ9Pt shiftL shiftN W γ α (0, j, 0) = 0) ∧
      (∀ i j k : Fin 2,
        lpBSQCompanion shiftN shiftM shiftL W α β γ (i, j, k) = 0 ∧
        lpBSQCompanion shiftM shiftL shiftN W β γ α (i, j, k) = 0 ∧
        lpBSQCompanion shiftL shiftN shiftM W γ α β (i, j, k) = 0)) := by
  intro w
  let vals := cubeVals α β γ d
  let π := ratLiftπ vals; let ι := ratLiftι vals
  rcases hadm with ⟨hC, hPnm, hPml, hPln⟩
  have c000 := hC 0 0 0; have c100 := hC 1 0 0; have c010 := hC 0 1 0; have c001 := hC 0 0 1
  have c110 := hC 1 1 0; have c101 := hC 1 0 1; have c011 := hC 0 1 1; have c111 := hC 1 1 1
  dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
    Fin.succ_one_eq_two] at c000 c100 c010 c001 c110 c101 c011 c111
  have pnm0 := hPnm 0; have pnm1 := hPnm 1; have pnm2 := hPnm 2
  have pml0 := hPml 0; have pml1 := hPml 1; have pml2 := hPml 2
  have pln0 := hPln 0; have pln1 := hPln 1; have pln2 := hPln 2
  have hαπ : π (mkLoc vals 12) = α := mkLoc_pi vals 12
  have hβπ : π (mkLoc vals 13) = β := mkLoc_pi vals 13
  have hγπ : π (mkLoc vals 14) = γ := mkLoc_pi vals 14
  have h000π : π (lGrid vals 0 0 0) = w 0 0 0 := mkLoc_pi vals 0
  have h100π : π (lGrid vals 1 0 0) = w 1 0 0 := mkLoc_pi vals 1
  have h200π : π (lGrid vals 2 0 0) = w 2 0 0 := mkLoc_pi vals 2
  have h010π : π (lGrid vals 0 1 0) = w 0 1 0 := mkLoc_pi vals 3
  have h110π : π (lGrid vals 1 1 0) = w 1 1 0 := mkLoc_pi vals 4
  have h210π : π (lGrid vals 2 1 0) = w 2 1 0 := mkLoc_pi vals 5
  have h020π : π (lGrid vals 0 2 0) = w 0 2 0 := mkLoc_pi vals 6
  have h120π : π (lGrid vals 1 2 0) = w 1 2 0 := mkLoc_pi vals 7
  have h001π : π (lGrid vals 0 0 1) = w 0 0 1 := mkLoc_pi vals 8
  have h101π : π (lGrid vals 1 0 1) = w 1 0 1 := mkLoc_pi vals 9
  have h002π : π (lGrid vals 0 0 2) = w 0 0 2 := mkLoc_pi vals 10
  have h102π : π (lGrid vals 1 0 2) = w 1 0 2 := mkLoc_pi vals 11
  have hs1π := solveMode3Loc_pi vals hαπ hβπ hγπ h000π h100π h010π h001π h110π h101π
    c000.1 c000.2.1 c000.2.2.1 c000.2.2.2.2.2.1 c000.2.2.2.2.2.2.2.1
  have h011π : π (lGrid vals 0 1 1) = w 0 1 1 := hs1π.1
  have h111π : π (lGrid vals 1 1 1) = w 1 1 1 := hs1π.2
  have hs2aπ := solveMode2Loc_pi vals hαπ hβπ hγπ h100π h200π h110π h101π h111π h210π
    c100.1 c100.2.1 c100.2.2.1 c100.2.2.2.2.1 c100.2.2.2.2.2.2.2.2
  have h201π : π (lGrid vals 2 0 1) = w 2 0 1 := hs2aπ.1
  have h211π : π (lGrid vals 2 1 1) = w 2 1 1 := hs2aπ.2
  have hs2bπ := solveMode3Loc_pi vals hαπ hβπ hγπ h010π h110π h020π h011π h120π h111π
    c010.1 c010.2.1 c010.2.2.1 c010.2.2.2.2.2.1 c010.2.2.2.2.2.2.2.1
  have h021π : π (lGrid vals 0 2 1) = w 0 2 1 := hs2bπ.1
  have h121π : π (lGrid vals 1 2 1) = w 1 2 1 := hs2bπ.2
  have hs2cπ := solveMode3Loc_pi vals hαπ hβπ hγπ h001π h101π h011π h002π h111π h102π
    c001.1 c001.2.1 c001.2.2.1 c001.2.2.2.2.2.1 c001.2.2.2.2.2.2.2.1
  have h012π : π (lGrid vals 0 1 2) = w 0 1 2 := hs2cπ.1
  have h112π : π (lGrid vals 1 1 2) = w 1 1 2 := hs2cπ.2
  have hs3aπ := solveMode1Loc_pi vals hαπ hβπ hγπ h110π h210π h120π h111π h211π h121π
    c110.1 c110.2.1 c110.2.2.1 c110.2.2.2.1 c110.2.2.2.2.2.2.1
  have h220π : π (lGrid vals 2 2 0) = w 2 2 0 := hs3aπ.1
  have h221π : π (lGrid vals 2 2 1) = w 2 2 1 := hs3aπ.2
  have hs3bπ := solveMode2Loc_pi vals hαπ hβπ hγπ h101π h201π h111π h102π h112π h211π
    c101.1 c101.2.1 c101.2.2.1 c101.2.2.2.2.1 c101.2.2.2.2.2.2.2.2
  have h202π : π (lGrid vals 2 0 2) = w 2 0 2 := hs3bπ.1
  have h212π : π (lGrid vals 2 1 2) = w 2 1 2 := hs3bπ.2
  have hs3cπ := solveMode3Loc_pi vals hαπ hβπ hγπ h011π h111π h021π h012π h121π h112π
    c011.1 c011.2.1 c011.2.2.1 c011.2.2.2.2.2.1 c011.2.2.2.2.2.2.2.1
  have h022π : π (lGrid vals 0 2 2) = w 0 2 2 := hs3cπ.1
  have h122π : π (lGrid vals 1 2 2) = w 1 2 2 := hs3cπ.2
  have hs4π := solveMode1Loc_pi vals hαπ hβπ hγπ h111π h211π h121π h112π h212π h122π
    c111.1 c111.2.1 c111.2.2.1 c111.2.2.2.1 c111.2.2.2.2.2.2.1
  have h222π : π (lGrid vals 2 2 2) = w 2 2 2 := hs4π.2
  let wF : Fin 3 → Fin 3 → Fin 3 → FracPoly 15 := fun i j k ↦ ι (lGrid vals i j k)
  have hαF : ι (mkLoc vals 12) = fracCubeX 12 := mkLoc_iota vals 12
  have hβF : ι (mkLoc vals 13) = fracCubeX 13 := mkLoc_iota vals 13
  have hγF : ι (mkLoc vals 14) = fracCubeX 14 := mkLoc_iota vals 14
  have hF := fracCube27_identities wF
    (mkLoc_iota vals 0) (mkLoc_iota vals 1) (mkLoc_iota vals 2) (mkLoc_iota vals 3)
    (mkLoc_iota vals 4) (mkLoc_iota vals 5) (mkLoc_iota vals 6) (mkLoc_iota vals 7)
    (mkLoc_iota vals 8) (mkLoc_iota vals 9) (mkLoc_iota vals 10) (mkLoc_iota vals 11)
    (by
      rw [← hαF, ← hβF, ← hγF]
      exact solveMode3Loc_iota vals hαπ hβπ hγπ h100π h010π h001π h110π h101π
        c000.1 c000.2.1 c000.2.2.1 c000.2.2.2.2.2.1 c000.2.2.2.2.2.2.2.1)
    (by
      rw [← hαF, ← hβF, ← hγF]
      exact solveMode2Loc_iota vals hαπ hβπ hγπ h200π h110π h101π h111π h210π
        c100.1 c100.2.1 c100.2.2.1 c100.2.2.2.2.1 c100.2.2.2.2.2.2.2.2)
    (by
      rw [← hαF, ← hβF, ← hγF]
      exact solveMode3Loc_iota vals hαπ hβπ hγπ h110π h020π h011π h120π h111π
        c010.1 c010.2.1 c010.2.2.1 c010.2.2.2.2.2.1 c010.2.2.2.2.2.2.2.1)
    (by
      rw [← hαF, ← hβF, ← hγF]
      exact solveMode3Loc_iota vals hαπ hβπ hγπ h101π h011π h002π h111π h102π
        c001.1 c001.2.1 c001.2.2.1 c001.2.2.2.2.2.1 c001.2.2.2.2.2.2.2.1)
    (by
      rw [← hαF, ← hβF, ← hγF]
      exact solveMode1Loc_iota vals hαπ hβπ hγπ h210π h120π h111π h211π h121π
        c110.1 c110.2.1 c110.2.2.1 c110.2.2.2.1 c110.2.2.2.2.2.2.1)
    (by
      rw [← hαF, ← hβF, ← hγF]
      exact solveMode2Loc_iota vals hαπ hβπ hγπ h201π h111π h102π h112π h211π
        c101.1 c101.2.1 c101.2.2.1 c101.2.2.2.2.1 c101.2.2.2.2.2.2.2.2)
    (by
      rw [← hαF, ← hβF, ← hγF]
      exact solveMode3Loc_iota vals hαπ hβπ hγπ h111π h021π h012π h121π h112π
        c011.1 c011.2.1 c011.2.2.1 c011.2.2.2.2.2.1 c011.2.2.2.2.2.2.2.1)
    (by
      rw [← hαF, ← hβF, ← hγF]
      exact congrArg Prod.snd
        (solveMode1Loc_iota vals hαπ hβπ hγπ h211π h121π h112π h212π h122π
          c111.1 c111.2.1 c111.2.2.1 c111.2.2.2.1 c111.2.2.2.2.2.2.1))
  dsimp only at hF
  rw [← hαF, ← hβF, ← hγF] at hF
  have hk0 : w 2 2 0 = solvePlanarQ α β (w 0 0 0) (w 1 0 0) (w 2 0 0) (w 0 1 0) (w 1 1 0)
      (w 2 1 0) (w 0 2 0) (w 1 2 0) :=
    planar_transfer_check vals hαπ hβπ h000π h100π h200π h010π h110π h210π h020π h120π h220π
      pnm0.1 pnm0.2.1 pnm0.2.2 hF.1.1
  have hk1 : w 2 2 1 = solvePlanarQ α β (w 0 0 1) (w 1 0 1) (w 2 0 1) (w 0 1 1) (w 1 1 1)
      (w 2 1 1) (w 0 2 1) (w 1 2 1) :=
    planar_transfer_check vals hαπ hβπ h001π h101π h201π h011π h111π h211π h021π h121π h221π
      pnm1.1 pnm1.2.1 pnm1.2.2 hF.1.2.1
  have hj0 : w 2 0 2 = solvePlanarQ γ α (w 0 0 0) (w 0 0 1) (w 0 0 2) (w 1 0 0) (w 1 0 1)
      (w 1 0 2) (w 2 0 0) (w 2 0 1) :=
    planar_transfer_check vals hγπ hαπ h000π h001π h002π h100π h101π h102π h200π h201π h202π
      pln0.1 pln0.2.1 pln0.2.2 hF.1.2.2.1
  have hj1 : w 2 1 2 = solvePlanarQ γ α (w 0 1 0) (w 0 1 1) (w 0 1 2) (w 1 1 0) (w 1 1 1)
      (w 1 1 2) (w 2 1 0) (w 2 1 1) :=
    planar_transfer_check vals hγπ hαπ h010π h011π h012π h110π h111π h112π h210π h211π h212π
      pln1.1 pln1.2.1 pln1.2.2 hF.1.2.2.2.1
  have hi0 : w 0 2 2 = solvePlanarQ β γ (w 0 0 0) (w 0 1 0) (w 0 2 0) (w 0 0 1) (w 0 1 1)
      (w 0 2 1) (w 0 0 2) (w 0 1 2) :=
    planar_transfer_check vals hβπ hγπ h000π h010π h020π h001π h011π h021π h002π h012π h022π
      pml0.1 pml0.2.1 pml0.2.2 hF.1.2.2.2.2.1
  have hi1 : w 1 2 2 = solvePlanarQ β γ (w 1 0 0) (w 1 1 0) (w 1 2 0) (w 1 0 1) (w 1 1 1)
      (w 1 2 1) (w 1 0 2) (w 1 1 2) :=
    planar_transfer_check vals hβπ hγπ h100π h110π h120π h101π h111π h121π h102π h112π h122π
      pml1.1 pml1.2.1 pml1.2.2 hF.1.2.2.2.2.2
  have hm2 : w 2 2 2 = (solveCubeMode2 α β γ (w 1 1 1) (w 2 1 1) (w 1 2 1) (w 1 1 2)
      (w 1 2 2) (w 2 2 1)).2 :=
    mode2_snd_transfer vals hαπ hβπ hγπ h111π h211π h121π h112π h122π h221π h222π
      c111.1 c111.2.1 c111.2.2.1 c111.2.2.2.2.1 c111.2.2.2.2.2.2.2.2 hF.2.1
  have hm3 : w 2 2 2 = (solveCubeMode3 α β γ (w 1 1 1) (w 2 1 1) (w 1 2 1) (w 1 1 2)
      (w 2 2 1) (w 2 1 2)).2 :=
    mode3_snd_transfer vals hαπ hβπ hγπ h111π h211π h121π h112π h221π h212π h222π
      c111.1 c111.2.1 c111.2.2.1 c111.2.2.2.2.2.1 c111.2.2.2.2.2.2.2.1 hF.2.2.1
  have hk2 : w 2 2 2 = solvePlanarQ α β (w 0 0 2) (w 1 0 2) (w 2 0 2) (w 0 1 2) (w 1 1 2)
      (w 2 1 2) (w 0 2 2) (w 1 2 2) :=
    planar_transfer_check vals hαπ hβπ h002π h102π h202π h012π h112π h212π h022π h122π h222π
      pnm2.1 pnm2.2.1 pnm2.2.2 hF.2.2.2.1
  have hi2 : w 2 2 2 = solvePlanarQ β γ (w 2 0 0) (w 2 1 0) (w 2 2 0) (w 2 0 1) (w 2 1 1)
      (w 2 2 1) (w 2 0 2) (w 2 1 2) :=
    planar_transfer_check vals hβπ hγπ h200π h210π h220π h201π h211π h221π h202π h212π h222π
      pml2.1 pml2.2.1 pml2.2.2 hF.2.2.2.2.1
  have hj2 : w 2 2 2 = solvePlanarQ γ α (w 0 2 0) (w 0 2 1) (w 0 2 2) (w 1 2 0) (w 1 2 1)
      (w 1 2 2) (w 2 2 0) (w 2 2 1) :=
    planar_transfer_check vals hγπ hαπ h020π h021π h022π h120π h121π h122π h220π h221π h222π
      pln2.1 pln2.2.1 pln2.2.2 hF.2.2.2.2.2
  refine ⟨⟨hk0, hk1, hj0, hj1, hi0, hi1⟩, ⟨hm2, hm3, hk2, hi2, hj2⟩, fun W hW ↦ ?_⟩
  have hW0 : (W (0, 0, 0) = w 0 0 0) ∧ (W (1, 0, 0) = w 1 0 0) ∧ (W (2, 0, 0) = w 2 0 0) ∧
      (W (0, 1, 0) = w 0 1 0) ∧ (W (1, 1, 0) = w 1 1 0) ∧ (W (2, 1, 0) = w 2 1 0) ∧
      (W (0, 2, 0) = w 0 2 0) ∧ (W (1, 2, 0) = w 1 2 0) ∧ (W (2, 2, 0) = w 2 2 0) ∧
      (W (0, 0, 1) = w 0 0 1) ∧ (W (1, 0, 1) = w 1 0 1) ∧ (W (2, 0, 1) = w 2 0 1) ∧
      (W (0, 1, 1) = w 0 1 1) ∧ (W (1, 1, 1) = w 1 1 1) ∧ (W (2, 1, 1) = w 2 1 1) ∧
      (W (0, 2, 1) = w 0 2 1) ∧ (W (1, 2, 1) = w 1 2 1) ∧ (W (2, 2, 1) = w 2 2 1) ∧
      (W (0, 0, 2) = w 0 0 2) ∧ (W (1, 0, 2) = w 1 0 2) ∧ (W (2, 0, 2) = w 2 0 2) ∧
      (W (0, 1, 2) = w 0 1 2) ∧ (W (1, 1, 2) = w 1 1 2) ∧ (W (2, 1, 2) = w 2 1 2) ∧
      (W (0, 2, 2) = w 0 2 2) ∧ (W (1, 2, 2) = w 1 2 2) ∧ (W (2, 2, 2) = w 2 2 2) :=
    ⟨hW 0 0 0, hW 1 0 0, hW 2 0 0, hW 0 1 0, hW 1 1 0, hW 2 1 0, hW 0 2 0, hW 1 2 0, hW 2 2 0,
     hW 0 0 1, hW 1 0 1, hW 2 0 1, hW 0 1 1, hW 1 1 1, hW 2 1 1, hW 0 2 1, hW 1 2 1, hW 2 2 1,
     hW 0 0 2, hW 1 0 2, hW 2 0 2, hW 0 1 2, hW 1 1 2, hW 2 1 2, hW 0 2 2, hW 1 2 2, hW 2 2 2⟩
  rcases hW0 with ⟨e000, e100, e200, e010, e110, e210, e020, e120, e220,
    e001, e101, e201, e011, e111, e211, e021, e121, e221,
    e002, e102, e202, e012, e112, e212, e022, e122, e222⟩
  have hQ_nm : ∀ k : Fin 3, lpBSQ9Pt shiftN shiftM W α β (0, 0, k) = 0 := fun k ↦ by
    fin_cases k <;> rw [lpBSQ9Pt_eq_zero_iff_eq_solvePlanarQ] <;>
      simp only [shiftN_apply, shiftM_apply] <;> norm_num only <;>
      simp only [e000, e100, e200, e010, e110, e210, e020, e120, e220,
        e001, e101, e201, e011, e111, e211, e021, e121, e221,
        e002, e102, e202, e012, e112, e212, e022, e122, e222]
    · exact hk0
    · exact (hPnm 0).2.2
    · exact hk1
    · exact (hPnm 1).2.2
    · exact hk2
    · exact (hPnm 2).2.2
  have hQ_ml : ∀ i : Fin 3, lpBSQ9Pt shiftM shiftL W β γ (i, 0, 0) = 0 := fun i ↦ by
    fin_cases i <;> rw [lpBSQ9Pt_eq_zero_iff_eq_solvePlanarQ] <;>
      simp only [shiftM_apply, shiftL_apply] <;> norm_num only <;>
      simp only [e000, e100, e200, e010, e110, e210, e020, e120, e220,
        e001, e101, e201, e011, e111, e211, e021, e121, e221,
        e002, e102, e202, e012, e112, e212, e022, e122, e222]
    · exact hi0
    · exact (hPml 0).2.2
    · exact hi1
    · exact (hPml 1).2.2
    · exact hi2
    · exact (hPml 2).2.2
  have hQ_ln : ∀ j : Fin 3, lpBSQ9Pt shiftL shiftN W γ α (0, j, 0) = 0 := fun j ↦ by
    fin_cases j <;> rw [lpBSQ9Pt_eq_zero_iff_eq_solvePlanarQ] <;>
      simp only [shiftL_apply, shiftN_apply] <;> norm_num only <;>
      simp only [e000, e100, e200, e010, e110, e210, e020, e120, e220,
        e001, e101, e201, e011, e111, e211, e021, e121, e221,
        e002, e102, e202, e012, e112, e212, e022, e122, e222]
    · exact hj0
    · exact (hPln 0).2.2
    · exact hj1
    · exact (hPln 1).2.2
    · exact hj2
    · exact (hPln 2).2.2
  refine ⟨hQ_nm, hQ_ml, hQ_ln, fun i j k ↦ ?_⟩
  have h2of : (lpBSQCompanion shiftN shiftM shiftL W α β γ (i, j, k) = 0 ∧
      lpBSQCompanion shiftM shiftL shiftN W β γ α (i, j, k) = 0) →
      lpBSQCompanion shiftN shiftM shiftL W α β γ (i, j, k) = 0 ∧
      lpBSQCompanion shiftM shiftL shiftN W β γ α (i, j, k) = 0 ∧
      lpBSQCompanion shiftL shiftN shiftM W γ α β (i, j, k) = 0 :=
    fun ⟨h1, h2⟩ ↦ ⟨h1, h2,
      lpBSQCompanion_third_of_two shiftN_shiftM shiftN_shiftL shiftM_shiftL h1 h2⟩
  apply h2of
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num only
  · rw [cube_companion_iff_mode3 W α β γ (0, 0, 0)] <;>
      (simp only [shiftN_apply, shiftM_apply, shiftL_apply]; norm_num only;
       simp only [e000, e100, e010, e110, e001, e101, e011, e111])
    · rfl
    · exact c000.2.2.2.2.2.1
    · exact c000.2.2.2.2.2.2.2.1
  · rw [cube_companion_iff_mode3 W α β γ (0, 0, 1)] <;>
      (simp only [shiftN_apply, shiftM_apply, shiftL_apply]; norm_num only;
       simp only [e001, e101, e011, e111, e002, e102, e012, e112])
    · rfl
    · exact c001.2.2.2.2.2.1
    · exact c001.2.2.2.2.2.2.2.1
  · rw [cube_companion_iff_mode3 W α β γ (0, 1, 0)] <;>
      (simp only [shiftN_apply, shiftM_apply, shiftL_apply]; norm_num only;
       simp only [e010, e110, e020, e120, e011, e111, e021, e121])
    · rfl
    · exact c010.2.2.2.2.2.1
    · exact c010.2.2.2.2.2.2.2.1
  · rw [cube_companion_iff_mode3 W α β γ (0, 1, 1)] <;>
      (simp only [shiftN_apply, shiftM_apply, shiftL_apply]; norm_num only;
       simp only [e011, e111, e021, e121, e012, e112, e022, e122])
    · rfl
    · exact c011.2.2.2.2.2.1
    · exact c011.2.2.2.2.2.2.2.1
  · rw [cube_companion_iff_mode2 W α β γ (1, 0, 0)] <;>
      (simp only [shiftN_apply, shiftM_apply, shiftL_apply]; norm_num only;
       simp only [e100, e200, e110, e210, e101, e201, e111, e211])
    · rfl
    · exact c100.2.2.2.2.1
    · exact c100.2.2.2.2.2.2.2.2
  · rw [cube_companion_iff_mode2 W α β γ (1, 0, 1)] <;>
      (simp only [shiftN_apply, shiftM_apply, shiftL_apply]; norm_num only;
       simp only [e101, e201, e111, e211, e102, e202, e112, e212])
    · rfl
    · exact c101.2.2.2.2.1
    · exact c101.2.2.2.2.2.2.2.2
  · rw [cube_companion_iff_mode1 W α β γ (1, 1, 0)] <;>
      (simp only [shiftN_apply, shiftM_apply, shiftL_apply]; norm_num only;
       simp only [e110, e210, e120, e220, e111, e211, e121, e221])
    · rfl
    · exact c110.2.2.2.1
    · exact c110.2.2.2.2.2.2.1
  · rw [lpBSQCompanion_def, lpBSQCompanion_def]
    simp only [shiftN_apply, shiftM_apply, shiftL_apply]; norm_num only
    simp only [e111, e211, e121, e221, e112, e212, e122, e222]
    have hden1 : w 2 1 2 - w 1 2 2 ≠ 0 := sub_ne_zero.mpr c111.2.2.2.1
    have hden3 : w 2 2 1 - w 2 1 2 ≠ 0 := sub_ne_zero.mpr c111.2.2.2.2.2.1
    have h1 : w 2 2 2 = (solveCubeMode1 α β γ (w 1 1 1) (w 2 1 1) (w 1 2 1) (w 1 1 2)
        (w 2 1 2) (w 1 2 2)).2 := rfl
    have hc1 : (w 2 1 2 - w 1 2 2) * (w 1 1 1 - w 2 2 2) +
        (α ^ 3 - γ ^ 3) / (w 2 1 1 - w 1 1 2) - (β ^ 3 - γ ^ 3) / (w 1 2 1 - w 1 1 2) = 0 := by
      rw [h1, solveCubeMode1_def]; field_simp [hden1]; ring
    have hc2 : (w 2 2 1 - w 2 1 2) * (w 1 1 1 - w 2 2 2) +
        (β ^ 3 - α ^ 3) / (w 1 2 1 - w 2 1 1) - (γ ^ 3 - α ^ 3) / (w 1 1 2 - w 2 1 1) = 0 := by
      rw [hm3, solveCubeMode3_def, solveCubeMode1_def]; field_simp [hden3]; ring
    exact ⟨hc1, hc2⟩

private def gridRat1 : Fin 3 → Fin 3 → Fin 3 → ℚ
  | 0, 0, 0 => 0 | 1, 0, 0 => 3 | 2, 0, 0 => 2
  | 0, 1, 0 => 2 | 1, 1, 0 => 3 | 2, 1, 0 => 1
  | 0, 2, 0 => 4 | 1, 2, 0 => -1 | 2, 2, 0 => 5 / 2
  | 0, 0, 1 => -1 | 1, 0, 1 => 0 | 2, 0, 1 => 0
  | 0, 1, 1 => -1 | 1, 1, 1 => 1 / 3 | 2, 1, 1 => 8
  | 0, 2, 1 => 1 / 15 | 1, 2, 1 => -1 / 4 | 2, 2, 1 => 10 / 11
  | 0, 0, 2 => -2 | 1, 0, 2 => 1 | 2, 0, 2 => -1
  | 0, 1, 2 => 5 / 3 | 1, 1, 2 => -11 / 2 | 2, 1, 2 => -5 / 9
  | 0, 2, 2 => -37 / 8 | 1, 2, 2 => -20 / 7 | 2, 2, 2 => 19 / 29

private def gridRat2 : Fin 3 → Fin 3 → Fin 3 → ℚ
  | 0, 0, 0 => 0 | 1, 0, 0 => 3 | 2, 0, 0 => 2
  | 0, 1, 0 => 2 | 1, 1, 0 => 3 | 2, 1, 0 => 1
  | 0, 2, 0 => 4 | 1, 2, 0 => -1 | 2, 2, 0 => 5 / 2
  | 0, 0, 1 => -1 | 1, 0, 1 => 0 | 2, 0, 1 => 0
  | 0, 1, 1 => -1 | 1, 1, 1 => 1 / 3 | 2, 1, 1 => 8
  | 0, 2, 1 => 1 / 15 | 1, 2, 1 => -1 / 4 | 2, 2, 1 => 10 / 11
  | 0, 0, 2 => -2 | 1, 0, 2 => 2 | 2, 0, 2 => -1
  | 0, 1, 2 => 11 / 3 | 1, 1, 2 => -14 / 5 | 2, 1, 2 => -1 / 9
  | 0, 2, 2 => -47 / 18 | 1, 2, 2 => -58 / 17 | 2, 2, 2 => 95 / 101

private lemma lpBSQCubeGrid_rat1 :
    lpBSQCubeGrid (0 : ℚ) 1 2 ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 1] = gridRat1 := by
  let w := lpBSQCubeGrid (0 : ℚ) 1 2 ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 1]
  have h011 : w 0 1 1 = -1 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h111 : w 1 1 1 = 1 / 3 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h201 : w 2 0 1 = 0 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode2_def, solveCubeMode3_def, solveCubeMode1_def]
    norm_num
  have h211 : w 2 1 1 = 8 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode2_def, solveCubeMode3_def, solveCubeMode1_def]
    norm_num
  have h021 : w 0 2 1 = 1 / 15 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h121 : w 1 2 1 = -1 / 4 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h012 : w 0 1 2 = 5 / 3 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h112 : w 1 1 2 = -11 / 2 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h220 : w 2 2 0 = 5 / 2 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode1_def, solveCubeMode2_def, solveCubeMode3_def]
    norm_num
  have h221 : w 2 2 1 = 10 / 11 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode1_def, solveCubeMode2_def, solveCubeMode3_def]
    norm_num
  have h202 : w 2 0 2 = -1 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode2_def, solveCubeMode3_def, solveCubeMode1_def]
    norm_num
  have h212 : w 2 1 2 = -5 / 9 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode2_def, solveCubeMode3_def, solveCubeMode1_def]
    norm_num
  have h022 : w 0 2 2 = -37 / 8 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h122 : w 1 2 2 = -20 / 7 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h222 : w 2 2 2 = 19 / 29 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode1_def, solveCubeMode2_def, solveCubeMode3_def]
    norm_num
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | rfl | exact h011 | exact h111 | exact h201 | exact h211 | exact h021 | exact h121 |
      exact h012 | exact h112 | exact h220 | exact h221 | exact h202 | exact h212 | exact h022 |
      exact h122 | exact h222

private lemma lpBSQCubeGrid_rat2 :
    lpBSQCubeGrid (0 : ℚ) 1 2 ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 2] = gridRat2 := by
  let w := lpBSQCubeGrid (0 : ℚ) 1 2 ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 2]
  have h011 : w 0 1 1 = -1 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h111 : w 1 1 1 = 1 / 3 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h201 : w 2 0 1 = 0 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode2_def, solveCubeMode3_def, solveCubeMode1_def]
    norm_num
  have h211 : w 2 1 1 = 8 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode2_def, solveCubeMode3_def, solveCubeMode1_def]
    norm_num
  have h021 : w 0 2 1 = 1 / 15 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h121 : w 1 2 1 = -1 / 4 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h012 : w 0 1 2 = 11 / 3 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h112 : w 1 1 2 = -14 / 5 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h220 : w 2 2 0 = 5 / 2 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode1_def, solveCubeMode2_def, solveCubeMode3_def]
    norm_num
  have h221 : w 2 2 1 = 10 / 11 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode1_def, solveCubeMode2_def, solveCubeMode3_def]
    norm_num
  have h202 : w 2 0 2 = -1 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode2_def, solveCubeMode3_def, solveCubeMode1_def]
    norm_num
  have h212 : w 2 1 2 = -1 / 9 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode2_def, solveCubeMode3_def, solveCubeMode1_def]
    norm_num
  have h022 : w 0 2 2 = -47 / 18 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h122 : w 1 2 2 = -58 / 17 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode3_def, solveCubeMode1_def]; norm_num
  have h222 : w 2 2 2 = 95 / 101 := by
    simp only [w, lpBSQCubeGrid_def, solveCubeMode1_def, solveCubeMode2_def, solveCubeMode3_def]
    norm_num
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | rfl | exact h011 | exact h111 | exact h201 | exact h211 | exact h021 | exact h121 |
      exact h012 | exact h112 | exact h220 | exact h221 | exact h202 | exact h212 | exact h022 |
      exact h122 | exact h222

private lemma admissible_rat_seed (d11 : ℚ) (h11 : d11 = 1 ∨ d11 = 2) :
    let d : Fin 12 → ℚ := ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, d11]
    LpBSQCubeAdmissible (0 : ℚ) 1 2 d := by
  intro d
  rw [LpBSQCubeAdmissible]
  rcases h11 with rfl | rfl
  · rw [show lpBSQCubeGrid (0 : ℚ) 1 2 d = gridRat1 from lpBSQCubeGrid_rat1]
    refine ⟨fun i j k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
        (simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
          Fin.succ_one_eq_two, gridRat1]; norm_num)
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;> (dsimp only [gridRat1]; norm_num)
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl <;> (dsimp only [gridRat1]; norm_num)
    · have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hj with rfl | rfl | rfl <;> (dsimp only [gridRat1]; norm_num)
  · rw [show lpBSQCubeGrid (0 : ℚ) 1 2 d = gridRat2 from lpBSQCubeGrid_rat2]
    refine ⟨fun i j k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
        (simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
          Fin.succ_one_eq_two, gridRat2]; norm_num)
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;> (dsimp only [gridRat2]; norm_num)
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl <;> (dsimp only [gridRat2]; norm_num)
    · have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hj with rfl | rfl | rfl <;> (dsimp only [gridRat2]; norm_num)

/-- Non-vacuity witness for `theorem_3_8_cube_consistency`: an explicit rational seed
`d : Fin 12 → ℚ` with `(α, β, γ) = (0, 1, 2)` satisfying `LpBSQCubeAdmissible`. -/
theorem theorem_3_8_nonvacuous :
    ∃ (α β γ : ℚ) (d : Fin 12 → ℚ), LpBSQCubeAdmissible α β γ d :=
  ⟨0, 1, 2, ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 1], admissible_rat_seed 1 (Or.inl rfl)⟩

end Theorem38

/-! ### 4. Figure 9 initial-data reduction and redundant yellow-dot erratum -/

section Figure9

variable {K : Type*} [Field K]

/-- Conversion from any of the `4` valid Figure 9 initial configurations (`10` black dots
`b : Fin 10 → K` ordered `(000, 100, 200, 010, 110, 210, 020, 120, 001, 002)`, `1` red dot chosen
by `useAltRed`, and `1` `ℓ = 2` yellow dot chosen by `useAltYellow`) to the `12` Step-0 black-dot
inputs of `Figure 8`. -/
def fig9ToStep0 (α β γ : K) (b : Fin 10 → K) (useAltRed : Bool) (rVal : K)
    (useAltYellow : Bool) (yVal : K) : Fin 12 → K :=
  let w101 := if useAltRed then
      (solveCubeMode2 α β γ (b 0) (b 1) (b 3) (b 8) rVal (b 4)).1
    else rVal
  let s1 := solveCubeMode3 α β γ (b 0) (b 1) (b 3) (b 8) (b 4) w101
  let w011 := if useAltRed then rVal else s1.1
  let w111 := if useAltRed then
      (solveCubeMode2 α β γ (b 0) (b 1) (b 3) (b 8) rVal (b 4)).2
    else s1.2
  let w102 := if useAltYellow then
      (solveCubeMode2 α β γ (b 8) w101 w011 (b 9) yVal w111).1
    else yVal
  ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, w101, b 9, w102]

theorem fig9ToStep0_def (α β γ : K) (b : Fin 10 → K) (useAltRed : Bool) (rVal : K)
    (useAltYellow : Bool) (yVal : K) :
    fig9ToStep0 α β γ b useAltRed rVal useAltYellow yVal =
      let w101 := if useAltRed then
          (solveCubeMode2 α β γ (b 0) (b 1) (b 3) (b 8) rVal (b 4)).1
        else rVal
      let s1 := solveCubeMode3 α β γ (b 0) (b 1) (b 3) (b 8) (b 4) w101
      let w011 := if useAltRed then rVal else s1.1
      let w111 := if useAltRed then
          (solveCubeMode2 α β γ (b 0) (b 1) (b 3) (b 8) rVal (b 4)).2
        else s1.2
      let w102 := if useAltYellow then
          (solveCubeMode2 α β γ (b 8) w101 w011 (b 9) yVal w111).1
        else yVal
      ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, w101, b 9, w102] := by rfl

/-- **Figure 9 valid reduction**: for any `3 × 3 × 3` field `W : ℤ × ℤ × ℤ → K` satisfying the
companion equations on the `000` and `001` subcubes (under generic denominators), choosing any `1`
of `{W(1,0,1), W(0,1,1)}` and any `1` of `{W(1,0,2), W(0,1,2)}` together with the `10` black dots
uniquely recovers the `12`-entry Step 0 vector of `Figure 8` (`fig9ToStep0`) matching `W` on those
`12` initial vertices. -/
theorem fig9_valid_initial_reduction (α β γ : K) (W : ℤ × ℤ × ℤ → K)
    (useAltRed useAltYellow : Bool)
    (hC000 : lpBSQCompanion shiftN shiftM shiftL W α β γ (0, 0, 0) = 0 ∧
      lpBSQCompanion shiftM shiftL shiftN W β γ α (0, 0, 0) = 0)
    (hC001 : lpBSQCompanion shiftN shiftM shiftL W α β γ (0, 0, 1) = 0 ∧
      lpBSQCompanion shiftM shiftL shiftN W β γ α (0, 0, 1) = 0)
    (h011_101 : W (1, 1, 0) ≠ W (1, 0, 1))
    (hFbc0 : (β ^ 3 - α ^ 3) / (W (0, 1, 0) - W (1, 0, 0)) -
      (γ ^ 3 - α ^ 3) / (W (0, 0, 1) - W (1, 0, 0)) ≠ 0)
    (h011_110 : W (0, 1, 1) ≠ W (1, 1, 0))
    (hFca0 : (γ ^ 3 - β ^ 3) / (W (0, 0, 1) - W (0, 1, 0)) -
      (α ^ 3 - β ^ 3) / (W (1, 0, 0) - W (0, 1, 0)) ≠ 0)
    (h012_111 : W (0, 1, 2) ≠ W (1, 1, 1))
    (hFca1 : (γ ^ 3 - β ^ 3) / (W (0, 0, 2) - W (0, 1, 1)) -
      (α ^ 3 - β ^ 3) / (W (1, 0, 1) - W (0, 1, 1)) ≠ 0) :
    let b : Fin 10 → K := ![W (0, 0, 0), W (1, 0, 0), W (2, 0, 0), W (0, 1, 0), W (1, 1, 0),
      W (2, 1, 0), W (0, 2, 0), W (1, 2, 0), W (0, 0, 1), W (0, 0, 2)]
    let rVal := if useAltRed then W (0, 1, 1) else W (1, 0, 1)
    let yVal := if useAltYellow then W (0, 1, 2) else W (1, 0, 2)
    let d := fig9ToStep0 α β γ b useAltRed rVal useAltYellow yVal
    d = ![W (0, 0, 0), W (1, 0, 0), W (2, 0, 0), W (0, 1, 0), W (1, 1, 0), W (2, 1, 0),
      W (0, 2, 0), W (1, 2, 0), W (0, 0, 1), W (1, 0, 1), W (0, 0, 2), W (1, 0, 2)] := by
  intro b rVal yVal d
  have hm3_0 := (cube_companion_iff_mode3 W α β γ (0, 0, 0)
    (by simpa [shiftN_apply, shiftM_apply] using h011_101)
    (by simpa [shiftN_apply, shiftM_apply, shiftL_apply] using hFbc0)).mp hC000
  have hm2_0 := (cube_companion_iff_mode2 W α β γ (0, 0, 0)
    (by simpa [shiftN_apply, shiftM_apply, shiftL_apply] using h011_110)
    (by simpa [shiftN_apply, shiftM_apply, shiftL_apply] using hFca0)).mp hC000
  have hm2_1 := (cube_companion_iff_mode2 W α β γ (0, 0, 1)
    (by simpa [shiftN_apply, shiftM_apply, shiftL_apply] using h012_111)
    (by simpa [shiftN_apply, shiftM_apply, shiftL_apply] using hFca1)).mp hC001
  simp only [shiftN_apply, shiftM_apply, shiftL_apply] at hm3_0 hm2_0 hm2_1
  norm_num only at hm3_0 hm2_0 hm2_1
  have hm3_01 : (solveCubeMode3 α β γ (W (0, 0, 0)) (W (1, 0, 0)) (W (0, 1, 0)) (W (0, 0, 1))
      (W (1, 1, 0)) (W (1, 0, 1))).1 = W (0, 1, 1) := (congrArg Prod.fst hm3_0).symm
  have hm3_02 : (solveCubeMode3 α β γ (W (0, 0, 0)) (W (1, 0, 0)) (W (0, 1, 0)) (W (0, 0, 1))
      (W (1, 1, 0)) (W (1, 0, 1))).2 = W (1, 1, 1) := (congrArg Prod.snd hm3_0).symm
  have hm2_01 : (solveCubeMode2 α β γ (W (0, 0, 0)) (W (1, 0, 0)) (W (0, 1, 0)) (W (0, 0, 1))
      (W (0, 1, 1)) (W (1, 1, 0))).1 = W (1, 0, 1) := (congrArg Prod.fst hm2_0).symm
  have hm2_02 : (solveCubeMode2 α β γ (W (0, 0, 0)) (W (1, 0, 0)) (W (0, 1, 0)) (W (0, 0, 1))
      (W (0, 1, 1)) (W (1, 1, 0))).2 = W (1, 1, 1) := (congrArg Prod.snd hm2_0).symm
  have hm2_11 : (solveCubeMode2 α β γ (W (0, 0, 1)) (W (1, 0, 1)) (W (0, 1, 1)) (W (0, 0, 2))
      (W (0, 1, 2)) (W (1, 1, 1))).1 = W (1, 0, 2) := (congrArg Prod.fst hm2_1).symm
  have hw101_0 : (if useAltRed = true then
        (solveCubeMode2 α β γ (W (0, 0, 0)) (W (1, 0, 0)) (W (0, 1, 0)) (W (0, 0, 1))
          (if useAltRed = true then W (0, 1, 1) else W (1, 0, 1)) (W (1, 1, 0))).1
      else if useAltRed = true then W (0, 1, 1) else W (1, 0, 1)) = W (1, 0, 1) := by
    cases useAltRed
    · rfl
    · simp only [↓reduceIte, hm2_01]
  have hw011_0 : (if useAltRed = true then
        if useAltRed = true then W (0, 1, 1) else W (1, 0, 1)
      else (solveCubeMode3 α β γ (W (0, 0, 0)) (W (1, 0, 0)) (W (0, 1, 0)) (W (0, 0, 1))
        (W (1, 1, 0)) (W (1, 0, 1))).1) = W (0, 1, 1) := by
    cases useAltRed
    · simp only [Bool.false_eq_true, ↓reduceIte, hm3_01]
    · rfl
  have hw111_0 : (if useAltRed = true then
        (solveCubeMode2 α β γ (W (0, 0, 0)) (W (1, 0, 0)) (W (0, 1, 0)) (W (0, 0, 1))
          (if useAltRed = true then W (0, 1, 1) else W (1, 0, 1)) (W (1, 1, 0))).2
      else (solveCubeMode3 α β γ (W (0, 0, 0)) (W (1, 0, 0)) (W (0, 1, 0)) (W (0, 0, 1))
        (W (1, 1, 0)) (W (1, 0, 1))).2) = W (1, 1, 1) := by
    cases useAltRed
    · simp only [Bool.false_eq_true, ↓reduceIte, hm3_02]
    · simp only [↓reduceIte, hm2_02]
  dsimp only [d, fig9ToStep0, b, rVal, yVal]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hw101_0, hw011_0, hw111_0]
  have hw102_0 : (if useAltYellow = true then
        (solveCubeMode2 α β γ (W (0, 0, 1)) (W (1, 0, 1)) (W (0, 1, 1)) (W (0, 0, 2))
          (if useAltYellow = true then W (0, 1, 2) else W (1, 0, 2)) (W (1, 1, 1))).1
      else if useAltYellow = true then W (0, 1, 2) else W (1, 0, 2)) = W (1, 0, 2) := by
    cases useAltYellow
    · rfl
    · simp only [↓reduceIte, hm2_11]
  rw [hw102_0]

/-- **Figure 9 erratum counterexample (`main.tex:1590, 1594, 1607`)**: over `ℚ` with parameters
`(0, 1, 2)`, two distinct admissible `27`-vertex cube solutions `w₀` and `w₁` satisfy all `9`
nine-point equations and all `24` companion equations, agree identically on all `10` black dots,
BOTH red dots `(1, 0, 1)` and `(0, 1, 1)`, AND BOTH `ℓ = 1` yellow dots `(2, 0, 1)` and
`(0, 2, 1)`, yet disagree at `(1, 0, 2)` and at `(2, 2, 2)`. -/
theorem fig9_yellow_erratum_counterexample :
    let d0 : Fin 12 → ℚ := ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 1]
    let d1 : Fin 12 → ℚ := ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 2]
    let w0 := lpBSQCubeGrid (0 : ℚ) 1 2 d0
    let w1 := lpBSQCubeGrid (0 : ℚ) 1 2 d1
    LpBSQCubeAdmissible (0 : ℚ) 1 2 d0 ∧
    LpBSQCubeAdmissible (0 : ℚ) 1 2 d1 ∧
    -- Same values on all 10 black dots:
    (w0 0 0 0 = w1 0 0 0 ∧ w0 1 0 0 = w1 1 0 0 ∧ w0 2 0 0 = w1 2 0 0 ∧
     w0 0 1 0 = w1 0 1 0 ∧ w0 1 1 0 = w1 1 1 0 ∧ w0 2 1 0 = w1 2 1 0 ∧
     w0 0 2 0 = w1 0 2 0 ∧ w0 1 2 0 = w1 1 2 0 ∧
     w0 0 0 1 = w1 0 0 1 ∧ w0 0 0 2 = w1 0 0 2) ∧
    -- Same values on BOTH red dots (1, 0, 1) and (0, 1, 1):
    (w0 1 0 1 = w1 1 0 1 ∧ w0 0 1 1 = w1 0 1 1) ∧
    -- Same values on BOTH redundant ℓ = 1 yellow dots (2, 0, 1) and (0, 2, 1):
    (w0 2 0 1 = w1 2 0 1 ∧ w0 0 2 1 = w1 0 2 1) ∧
    -- Distinct values on the ℓ = 2 slice:
    (w0 1 0 2 ≠ w1 1 0 2 ∧ w0 2 2 2 ≠ w1 2 2 2) := by
  refine ⟨admissible_rat_seed 1 (Or.inl rfl), admissible_rat_seed 2 (Or.inr rfl), ?_⟩
  rw [show lpBSQCubeGrid (0 : ℚ) 1 2 ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 1] = gridRat1 from
      lpBSQCubeGrid_rat1,
    show lpBSQCubeGrid (0 : ℚ) 1 2 ![0, 3, 2, 2, 3, 1, 4, -1, -1, 0, -2, 2] = gridRat2 from
      lpBSQCubeGrid_rat2]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩ <;>
    (dsimp only [gridRat1, gridRat2]; norm_num)

end Figure9

end Papers.arxiv_2601_05565
