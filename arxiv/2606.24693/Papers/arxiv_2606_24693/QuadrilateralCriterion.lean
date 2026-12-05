module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24693.StripedTiles

import PaperLib.Dynamics.SymbolicDynamics.WangPeriodicity

/-!
# Quadrilateral Non-Periodicity Criterion and Ammann's 16 Wang Tiles

This module formalizes the quadrilateral non-periodicity criterion for striped Wang tile sets and
its application to Ammann's set of 16 Wang tiles. For any admissible configuration periodic along
both coordinate axes with period `p`, the edge-difference vectors telescope to `(0, 0)` over the
fundamental square `periodBox p`. Combining this telescoping identity with row/column stripe
factorization shows that the vertical and horizontal stripe densities `(α, β)` of any valid tiling
with linearly independent periods satisfy `quadEval A B C D α β = (0, 0)`. Under the integer
determinant hypotheses `det2 A D = 0` and `det2 B D = -det2 C D ≠ 0` together with a positive
non-square discriminant in either coordinate, rationality of doubly-periodic stripe densities yields
a contradiction, proving `WangSet.HasNoPeriodicTiling S.tiles`. We instantiate this criterion on
Ammann's 16 Wang tiles and establish the trivial-partition degeneracy observations for empty
zero-stripe or one-stripe label sets.

## Main declarations

* `sum_periodBox_quadDiff_eq_zero`: periodic telescoping identity showing that the sum of
  `vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south` over `periodBox p` vanishes
  whenever `w` is an admissible Wang configuration invariant under shifts `(p, 0)` and `(0, p)`.
* `doubly_periodic_densities_satisfy_quadEval`: in any valid tiling `w` of a striped Wang
  tile set determining the quadrilateral `ABDC` such that `w` has linearly independent periods, the
  vertical and horizontal stripe densities `(α, β)` satisfy `quadEval A B C D α β = (0, 0)`.
* `hasNoPeriodicTiling_of_determinesQuad`,
  `hasNoPeriodicTiling_of_determinesQuad_finite`: non-periodicity criterion for finite
  striped Wang tile sets determining an integer quadrilateral `ABDC` with `det2 A D = 0`,
  `det2 B D = -det2 C D ≠ 0`, and positive non-square coordinate discriminant.
* `ammannTile`, `ammannTile_injective`, `ammannVV`, `ammannHH`,
  `ammannStripedSet`, `card_ammannStripedSet_tiles`,
  `nonempty_part_ammannStripedSet`, `determinesQuadWith_ammannStripedSet`,
  `determinesQuad_ammannStripedSet`, `hasNoPeriodicTiling_ammannStripedSet`:
  Ammann's 16 Wang tiles over `Fin 6`, their stripe partition and edge-vector encodings determining
  `A = (1, 0), B = (0, 1), C = (1, -1), D = (-1, 0)`, and non-periodicity of `ammannStripedSet`.
* `StripedWangSet.tiles_eq_boxplus_of_zeros_empty`,
  `StripedWangSet.tiles_eq_square_of_ones_empty`,
  `eq_zero_and_isSquare_disc_of_zeros_empty`,
  `eq_zero_and_isSquare_disc_of_ones_empty`: degeneracy under the trivial stripe
  partitions `hZeros = ∅ ∧ vZeros = ∅` and `hOnes = ∅ ∧ vOnes = ∅`, forcing `D = (0, 0)` (resp.
  `A = (0, 0)`) and square discriminants whenever a doubly-periodic valid tiling exists.

## Source correspondence

* `main.tex`:
  - , ,
    : `sum_periodBox_quadDiff_eq_zero`,
    `doubly_periodic_densities_satisfy_quadEval`.
  - : `hasNoPeriodicTiling_of_determinesQuad`,
    `hasNoPeriodicTiling_of_determinesQuad_finite`.
  -  (and Introduction Ammann striped presentation):
    `ammannTile`, `ammannTile_injective`, `ammannVV`,
    `ammannHH`, `ammannStripedSet`, `card_ammannStripedSet_tiles`,
    `nonempty_part_ammannStripedSet`, `determinesQuadWith_ammannStripedSet`,
    `determinesQuad_ammannStripedSet`, `hasNoPeriodicTiling_ammannStripedSet`.
  - Trivial-partition observation concluding :
    `StripedWangSet.tiles_eq_boxplus_of_zeros_empty`,
    `StripedWangSet.tiles_eq_square_of_ones_empty`,
    `eq_zero_and_isSquare_disc_of_zeros_empty`,
    `eq_zero_and_isSquare_disc_of_ones_empty`.
* `SAGEOUTPUTS/kernel_method_Ammann.tex`:
  - Ordering `\tau_0 .. \tau_{15}` and encodings `(V', H')`: `ammannTile`,
    `ammannVV`, `ammannHH`, `stripeTypeOf_ammannTile`.

## Formalization Notes

None.
-/

@[expose] public section

open SymbolicDynamics.FullShift

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### Periodic-box telescoping and doubly-periodic stripe-density equation -/

private lemma Ico_zero_natCast_eq_map_range (p : ℕ) :
    Finset.Ico (0 : ℤ) (p : ℤ) = (Finset.range p).map ⟨Nat.cast, Nat.cast_injective⟩ := by
  ext z
  simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨hz0, hzp⟩ ↦ ⟨z.toNat, by omega, Int.toNat_of_nonneg hz0⟩, ?_⟩
  rintro ⟨k, hkp, rfl⟩
  omega

private lemma sum_Ico_zero_natCast_sub {M : Type*} [AddCommGroup M] (g : ℤ → M) (p : ℕ) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (p : ℤ), (g (i + 1) - g i) = g (p : ℤ) - g 0 := by
  rw [Ico_zero_natCast_eq_map_range, Finset.sum_map]
  induction p with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_add, Nat.cast_one]
    abel

/-- On any admissible Wang configuration `w` invariant under both `((p : ℤ), 0)` and `(0, (p : ℤ))`,
the sum of `vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south` over `periodBox p`
telescopes to `(0, 0)`. -/
theorem sum_periodBox_quadDiff_eq_zero {I J : Type*} {w : ℤ × ℤ → WangTile I J}
    (hw : IsWangConfig w) {p : ℕ}
    (hpx : SymbolicDynamics.FullShift.shift ((p : ℤ), 0) w = w)
    (hpy : SymbolicDynamics.FullShift.shift (0, (p : ℤ)) w = w)
    (vv : I → ℝ × ℝ) (hh : J → ℝ × ℝ) :
    ∑ n ∈ periodBox p,
      (vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south) = (0, 0) := by
  have hcfg := isWangConfig_iff_int.mp hw
  let I_p : Finset ℤ := Finset.Ico (0 : ℤ) (p : ℤ)
  have hsplit :
      ∑ n ∈ I_p ×ˢ I_p,
          (vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south) =
        (∑ n ∈ I_p ×ˢ I_p, (vv (w n).east - vv (w n).west)) +
          (∑ n ∈ I_p ×ˢ I_p, (hh (w n).north - hh (w n).south)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    abel
  have hhoriz : ∑ n ∈ I_p ×ˢ I_p, (vv (w n).east - vv (w n).west) = 0 := by
    rw [Finset.sum_product_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hstep : ∑ i ∈ I_p, (vv (w (i, j)).east - vv (w (i, j)).west) =
        ∑ i ∈ I_p, (vv (w (i + 1, j)).west - vv (w (i, j)).west) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [(hcfg i j).1]
    have hper_x : w ((p : ℤ), j) = w (0, j) := by
      simpa [shift_apply] using congrFun hpx (0, j)
    rw [hstep, sum_Ico_zero_natCast_sub (fun i ↦ vv (w (i, j)).west) p, hper_x, sub_self]
  have hvert : ∑ n ∈ I_p ×ˢ I_p, (hh (w n).north - hh (w n).south) = 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hstep : ∑ j ∈ I_p, (hh (w (i, j)).north - hh (w (i, j)).south) =
        ∑ j ∈ I_p, (hh (w (i, j + 1)).south - hh (w (i, j)).south) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [(hcfg i j).2]
    have hper_y : w (i, (p : ℤ)) = w (i, 0) := by
      simpa [shift_apply] using congrFun hpy (i, 0)
    rw [hstep, sum_Ico_zero_natCast_sub (fun j ↦ hh (w (i, j)).south) p, hper_y, sub_self]
  rw [periodBox_def, hsplit, hhoriz, hvert, add_zero]
  rfl

/-- If a striped Wang tile set `S` determines the quadrilateral `ABDC` and `w` is a valid tiling of
`S.tiles` with linearly independent periods whose vertical and horizontal stripe densities are `α`
and `β`, then `quadEval A B C D α β = (0, 0)`. -/
theorem doubly_periodic_densities_satisfy_quadEval {I J : Type*} (S : StripedWangSet I J)
    {A B C D : ℝ × ℝ} (hQ : S.DeterminesQuad A B C D)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) (hper : HasIndependentPeriods w)
    {α β : ℝ} (hα : S.HasVertStripeDensity w α) (hβ : S.HasHorizStripeDensity w β) :
    quadEval A B C D α β = (0, 0) := by
  classical
  rcases S.determinesQuad_iff.mp hQ with ⟨vv, hh, hd⟩
  obtain ⟨p, hp, hpx, hpy⟩ := hasIndependentPeriods_iff_exists_pos_axis_periods.mp hper
  have hα_box : HasTileDensity w S.vertStriped
      ((((periodBox p).filter (fun n ↦ w n ∈ S.vertStriped)).card : ℝ) / ((p : ℝ) ^ 2)) :=
    hasTileDensity_of_pos_axis_periods hp hpx hpy S.vertStriped
  have hβ_box : HasTileDensity w S.horizStriped
      ((((periodBox p).filter (fun n ↦ w n ∈ S.horizStriped)).card : ℝ) / ((p : ℝ) ^ 2)) :=
    hasTileDensity_of_pos_axis_periods hp hpx hpy S.horizStriped
  have hα_eq : α =
      (((periodBox p).filter (fun n ↦ w n ∈ S.vertStriped)).card : ℝ) / ((p : ℝ) ^ 2) :=
    (S.hasVertStripeDensity_iff.mp hα).unique hα_box
  have hβ_eq : β =
      (((periodBox p).filter (fun n ↦ w n ∈ S.horizStriped)).card : ℝ) / ((p : ℝ) ^ 2) :=
    (S.hasHorizStripeDensity_iff.mp hβ).unique hβ_box
  have hIco : (Finset.Ico (0 : ℤ) (p : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_refl 0, Int.natCast_pos.mpr hp⟩⟩
  have hquad := S.inv_card_smul_sum_prod_eq_quadEval hd hw hIco hIco
  rw [← periodBox_def p, card_periodBox p, Nat.cast_pow,
    sum_periodBox_quadDiff_eq_zero hw.isWangConfig hpx hpy vv hh, ← hα_eq, ← hβ_eq] at hquad
  have hzero : (((p : ℝ) ^ 2))⁻¹ • ((0 : ℝ), (0 : ℝ)) = (0, 0) := smul_zero _
  exact hquad.symm.trans hzero

/-! ### Quadrilateral criterion for non-periodicity -/

/-- If a finite striped Wang tile set `S` determines the integer quadrilateral `ABDC` with
`det2 A D = 0`, `det2 B D = -det2 C D ≠ 0`, and positive non-square discriminant
`(B_i + C_i) ^ 2 - 4 * A_i * D_i` in at least one coordinate `i ∈ {1, 2}`, then `S.tiles` admits no
periodic valid tiling. -/
theorem hasNoPeriodicTiling_of_determinesQuad {I J : Type*} (S : StripedWangSet I J)
    (hfin : S.tiles.Finite) {A B C D : ℤ × ℤ}
    (hQ : S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    (hAD : det2 A D = 0) (hBC : det2 B D = -det2 C D) (hBD : det2 B D ≠ 0)
    (hdisc :
      (0 < (B.1 + C.1) ^ 2 - 4 * A.1 * D.1 ∧ ¬ IsSquare ((B.1 + C.1) ^ 2 - 4 * A.1 * D.1)) ∨
      (0 < (B.2 + C.2) ^ 2 - 4 * A.2 * D.2 ∧ ¬ IsSquare ((B.2 + C.2) ^ 2 - 4 * A.2 * D.2))) :
    WangSet.HasNoPeriodicTiling S.tiles := by
  refine WangSet.hasNoPeriodicTiling_of_forall_not_hasIndependentPeriods hfin fun w hw hper ↦ ?_
  obtain ⟨qα, hα⟩ := exists_rat_hasTileDensity_of_hasIndependentPeriods hper S.vertStriped
  obtain ⟨qβ, hβ⟩ := exists_rat_hasTileDensity_of_hasIndependentPeriods hper S.horizStriped
  have hsol : quadEvalRing (intPoint A) (intPoint B) (intPoint C) (intPoint D)
      (qα : ℝ) (qβ : ℝ) = (0, 0) := by
    rw [← quadEval_eq_quadEvalRing]
    exact doubly_periodic_densities_satisfy_quadEval S hQ hw hper
      (S.hasVertStripeDensity_iff.mpr hα) (S.hasHorizStripeDensity_iff.mpr hβ)
  have hAD_r : det2 (intPoint A) (intPoint D) = 0 := by
    rw [det2_intPoint, hAD, Int.cast_zero]
  have hBC_r : det2 (intPoint B) (intPoint D) = -det2 (intPoint C) (intPoint D) := by
    rw [det2_intPoint, det2_intPoint, hBC, Int.cast_neg]
  have hBD_r : det2 (intPoint B) (intPoint D) ≠ 0 := by
    rw [det2_intPoint]
    exact Int.cast_ne_zero.mpr hBD
  rcases eq_and_quad_of_det_conditions hsol hAD_r hBC_r hBD_r with ⟨_, hq1, hq2⟩
  rcases hdisc with ⟨hpos1, hnsq1⟩ | ⟨hpos2, hnsq2⟩
  · have hirr : Irrational (qα : ℝ) :=
      irrational_of_int_quad_eq_zero hpos1 hnsq1 (by push_cast; simpa using hq1)
    exact hirr ⟨qα, rfl⟩
  · have hirr : Irrational (qα : ℝ) :=
      irrational_of_int_quad_eq_zero hpos2 hnsq2 (by push_cast; simpa using hq2)
    exact hirr ⟨qα, rfl⟩

/-- Finite-alphabet specialization of `hasNoPeriodicTiling_of_determinesQuad` over finite color
types `I` and `J`, discharging `S.tiles.Finite` automatically. -/
theorem hasNoPeriodicTiling_of_determinesQuad_finite {I J : Type*} [Finite I] [Finite J]
    (S : StripedWangSet I J) {A B C D : ℤ × ℤ}
    (hQ : S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    (hAD : det2 A D = 0) (hBC : det2 B D = -det2 C D) (hBD : det2 B D ≠ 0)
    (hdisc :
      (0 < (B.1 + C.1) ^ 2 - 4 * A.1 * D.1 ∧ ¬ IsSquare ((B.1 + C.1) ^ 2 - 4 * A.1 * D.1)) ∨
      (0 < (B.2 + C.2) ^ 2 - 4 * A.2 * D.2 ∧ ¬ IsSquare ((B.2 + C.2) ^ 2 - 4 * A.2 * D.2))) :
    WangSet.HasNoPeriodicTiling S.tiles :=
  hasNoPeriodicTiling_of_determinesQuad S S.tiles.toFinite hQ hAD hBC hBD hdisc

/-! ### Ammann's set of 16 Wang tiles -/

/-- Ammann's 16 Wang tiles over horizontal and vertical color alphabet `Fin 6` (representing labels
`{1, ..., 6}` as `0..5`), ordered as `τ₀` (`square`), `τ₁..τ₇` (`boxplus`), `τ₈..τ₁₁` (`boxminus`),
and `τ₁₂..τ₁₅` (`boxbar`). -/
def ammannTile : Fin 16 → WangTile (Fin 6) (Fin 6)
  | ⟨0, _⟩ => ⟨0, 0, 1, 1⟩
  | ⟨1, _⟩ => ⟨2, 2, 3, 3⟩
  | ⟨2, _⟩ => ⟨3, 3, 4, 4⟩
  | ⟨3, _⟩ => ⟨5, 5, 2, 2⟩
  | ⟨4, _⟩ => ⟨3, 2, 3, 4⟩
  | ⟨5, _⟩ => ⟨5, 2, 3, 2⟩
  | ⟨6, _⟩ => ⟨2, 3, 4, 3⟩
  | ⟨7, _⟩ => ⟨2, 5, 2, 3⟩
  | ⟨8, _⟩ => ⟨4, 1, 2, 0⟩
  | ⟨9, _⟩ => ⟨3, 1, 5, 0⟩
  | ⟨10, _⟩ => ⟨4, 0, 3, 0⟩
  | ⟨11, _⟩ => ⟨2, 1, 5, 1⟩
  | ⟨12, _⟩ => ⟨1, 3, 0, 5⟩
  | ⟨13, _⟩ => ⟨1, 4, 0, 2⟩
  | ⟨14, _⟩ => ⟨1, 2, 1, 5⟩
  | ⟨15, _⟩ => ⟨0, 4, 0, 3⟩
  | ⟨_ + 16, h⟩ => absurd h (by omega)

theorem ammannTile_def :
    ammannTile =
      ![⟨0, 0, 1, 1⟩, ⟨2, 2, 3, 3⟩, ⟨3, 3, 4, 4⟩, ⟨5, 5, 2, 2⟩,
        ⟨3, 2, 3, 4⟩, ⟨5, 2, 3, 2⟩, ⟨2, 3, 4, 3⟩, ⟨2, 5, 2, 3⟩,
        ⟨4, 1, 2, 0⟩, ⟨3, 1, 5, 0⟩, ⟨4, 0, 3, 0⟩, ⟨2, 1, 5, 1⟩,
        ⟨1, 3, 0, 5⟩, ⟨1, 4, 0, 2⟩, ⟨1, 2, 1, 5⟩, ⟨0, 4, 0, 3⟩] := by
  funext i
  fin_cases i <;> rfl

@[simp, grind =] theorem ammannTile_zero : ammannTile 0 = ⟨0, 0, 1, 1⟩ := rfl
@[simp, grind =] theorem ammannTile_one : ammannTile 1 = ⟨2, 2, 3, 3⟩ := rfl
@[simp, grind =] theorem ammannTile_two : ammannTile 2 = ⟨3, 3, 4, 4⟩ := rfl
@[simp, grind =] theorem ammannTile_three : ammannTile 3 = ⟨5, 5, 2, 2⟩ := rfl
@[simp, grind =] theorem ammannTile_four : ammannTile 4 = ⟨3, 2, 3, 4⟩ := rfl
@[simp, grind =] theorem ammannTile_five : ammannTile 5 = ⟨5, 2, 3, 2⟩ := rfl
@[simp, grind =] theorem ammannTile_six : ammannTile 6 = ⟨2, 3, 4, 3⟩ := rfl
@[simp, grind =] theorem ammannTile_seven : ammannTile 7 = ⟨2, 5, 2, 3⟩ := rfl
@[simp, grind =] theorem ammannTile_eight : ammannTile 8 = ⟨4, 1, 2, 0⟩ := rfl
@[simp, grind =] theorem ammannTile_nine : ammannTile 9 = ⟨3, 1, 5, 0⟩ := rfl
@[simp, grind =] theorem ammannTile_ten : ammannTile 10 = ⟨4, 0, 3, 0⟩ := rfl
@[simp, grind =] theorem ammannTile_eleven : ammannTile 11 = ⟨2, 1, 5, 1⟩ := rfl
@[simp, grind =] theorem ammannTile_twelve : ammannTile 12 = ⟨1, 3, 0, 5⟩ := rfl
@[simp, grind =] theorem ammannTile_thirteen : ammannTile 13 = ⟨1, 4, 0, 2⟩ := rfl
@[simp, grind =] theorem ammannTile_fourteen : ammannTile 14 = ⟨1, 2, 1, 5⟩ := rfl
@[simp, grind =] theorem ammannTile_fifteen : ammannTile 15 = ⟨0, 4, 0, 3⟩ := rfl

/-- The 16 Wang tiles `ammannTile 0, ..., ammannTile 15` are pairwise distinct. -/
theorem ammannTile_injective : Function.Injective ammannTile := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | nomatch hij

/-- Planar vector encoding `vv : Fin 6 → ℝ × ℝ` of East/West edge labels for Ammann's 16 Wang
tiles. -/
def ammannVV : Fin 6 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (1, 0)
  | ⟨4, _⟩ => (1, 1)
  | ⟨5, _⟩ => (0, 0)

theorem ammannVV_def :
    ammannVV = ![(0, 1), (0, 0), (0, 1), (1, 0), (1, 1), (0, 0)] := by
  funext i
  fin_cases i <;> rfl

@[simp, grind =] theorem ammannVV_zero : ammannVV 0 = (0, 1) := rfl
@[simp, grind =] theorem ammannVV_one : ammannVV 1 = (0, 0) := rfl
@[simp, grind =] theorem ammannVV_two : ammannVV 2 = (0, 1) := rfl
@[simp, grind =] theorem ammannVV_three : ammannVV 3 = (1, 0) := rfl
@[simp, grind =] theorem ammannVV_four : ammannVV 4 = (1, 1) := rfl
@[simp, grind =] theorem ammannVV_five : ammannVV 5 = (0, 0) := rfl

/-- Planar vector encoding `hh : Fin 6 → ℝ × ℝ` of North/South edge labels for Ammann's 16 Wang
tiles. -/
def ammannHH : Fin 6 → ℝ × ℝ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 0)
  | ⟨3, _⟩ => (1, 1)
  | ⟨4, _⟩ => (2, 0)
  | ⟨5, _⟩ => (0, 1)

theorem ammannHH_def :
    ammannHH = ![(1, 0), (0, 1), (1, 0), (1, 1), (2, 0), (0, 1)] := by
  funext i
  fin_cases i <;> rfl

@[simp, grind =] theorem ammannHH_zero : ammannHH 0 = (1, 0) := rfl
@[simp, grind =] theorem ammannHH_one : ammannHH 1 = (0, 1) := rfl
@[simp, grind =] theorem ammannHH_two : ammannHH 2 = (1, 0) := rfl
@[simp, grind =] theorem ammannHH_three : ammannHH 3 = (1, 1) := rfl
@[simp, grind =] theorem ammannHH_four : ammannHH 4 = (2, 0) := rfl
@[simp, grind =] theorem ammannHH_five : ammannHH 5 = (0, 1) := rfl

/-- Ammann's set of 16 Wang tiles equipped with the horizontal and vertical stripe partitions
`{0, 1} ∪ {2, 3, 4, 5}` of `Fin 6`. -/
def ammannStripedSet : StripedWangSet (Fin 6) (Fin 6) :=
  StripedWangSet.ofSets (Set.range ammannTile) {c : Fin 6 | 2 ≤ c.1} {c : Fin 6 | 2 ≤ c.1}
    (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide)
    (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide)

theorem ammannStripedSet_def :
    ammannStripedSet.tiles = Set.range ammannTile ∧
      ammannStripedSet.hZeros = {c : Fin 6 | 2 ≤ c.1}ᶜ ∧
      ammannStripedSet.hOnes = {c : Fin 6 | 2 ≤ c.1} ∧
      ammannStripedSet.vZeros = {c : Fin 6 | 2 ≤ c.1}ᶜ ∧
      ammannStripedSet.vOnes = {c : Fin 6 | 2 ≤ c.1} :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem ammannStripedSet_tiles :
    ammannStripedSet.tiles = Set.range ammannTile := rfl

@[simp, grind =] theorem ammannStripedSet_hZeros :
    ammannStripedSet.hZeros = {c : Fin 6 | 2 ≤ c.1}ᶜ := rfl

@[simp, grind =] theorem ammannStripedSet_hOnes :
    ammannStripedSet.hOnes = {c : Fin 6 | 2 ≤ c.1} := rfl

@[simp, grind =] theorem ammannStripedSet_vZeros :
    ammannStripedSet.vZeros = {c : Fin 6 | 2 ≤ c.1}ᶜ := rfl

@[simp, grind =] theorem ammannStripedSet_vOnes :
    ammannStripedSet.vOnes = {c : Fin 6 | 2 ≤ c.1} := rfl

/-- Stripe-type classification of each of Ammann's 16 Wang tiles `ammannTile i`. -/
@[simp, grind =] theorem stripeTypeOf_ammannTile (i : Fin 16) :
    ammannStripedSet.stripeTypeOf (ammannTile i) =
      if i.1 = 0 then .square
      else if i.1 ≤ 7 then .boxplus
      else if i.1 ≤ 11 then .boxminus
      else .boxbar := by
  classical
  fin_cases i <;> simp [ammannStripedSet.stripeTypeOf_def]

/-- `ammannStripedSet.tiles` has cardinality `16`. -/
theorem card_ammannStripedSet_tiles : Nat.card ↥ammannStripedSet.tiles = 16 := by
  rw [ammannStripedSet_tiles]
  exact (Nat.card_congr (Equiv.ofInjective ammannTile ammannTile_injective).symm).trans
    (Nat.card_fin 16)

/-- Every stripe part `ammannStripedSet.part s` (`square`, `boxminus`, `boxbar`, `boxplus`) of
Ammann's 16-tile set is nonempty. -/
theorem nonempty_part_ammannStripedSet (s : StripeType) : (ammannStripedSet.part s).Nonempty := by
  cases s
  · refine ⟨ammannTile 0, ?_⟩
    rw [ammannStripedSet.mem_part_iff_stripeTypeOf ⟨0, rfl⟩, stripeTypeOf_ammannTile]
    rfl
  · refine ⟨ammannTile 8, ?_⟩
    rw [ammannStripedSet.mem_part_iff_stripeTypeOf ⟨8, rfl⟩, stripeTypeOf_ammannTile]
    rfl
  · refine ⟨ammannTile 12, ?_⟩
    rw [ammannStripedSet.mem_part_iff_stripeTypeOf ⟨12, rfl⟩, stripeTypeOf_ammannTile]
    rfl
  · refine ⟨ammannTile 1, ?_⟩
    rw [ammannStripedSet.mem_part_iff_stripeTypeOf ⟨1, rfl⟩, stripeTypeOf_ammannTile]
    rfl

/-- Ammann's 16-tile striped Wang set determines the quadrilateral
`A = (1, 0), B = (0, 1), C = (1, -1), D = (-1, 0)` via `ammannVV` and `ammannHH`. -/
theorem determinesQuadWith_ammannStripedSet :
    ammannStripedSet.DeterminesQuadWith ammannVV ammannHH (1, 0) (0, 1) (1, -1) (-1, 0) := by
  intro s t ht
  have hmem : t ∈ ammannStripedSet.tiles := ammannStripedSet.part_subset_tiles s ht
  have hs : ammannStripedSet.stripeTypeOf t = s :=
    (ammannStripedSet.mem_part_iff_stripeTypeOf hmem s).mp ht
  rw [← hs]
  rcases hmem with ⟨i, rfl⟩
  fin_cases i <;>
    (simp only [stripeTypeOf_ammannTile]; ext <;> norm_num)

/-- Ammann's 16-tile striped Wang set determines the quadrilateral
`A = (1, 0), B = (0, 1), C = (1, -1), D = (-1, 0)`. -/
theorem determinesQuad_ammannStripedSet :
    ammannStripedSet.DeterminesQuad (1, 0) (0, 1) (1, -1) (-1, 0) :=
  ⟨ammannVV, ammannHH, determinesQuadWith_ammannStripedSet⟩

private lemma not_isSquare_five_int : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨r, hr⟩
  rcases le_or_gt r (-3) with hle | hgt
  · nlinarith
  · rcases le_or_gt r 2 with hle2 | hgt2
    · interval_cases r <;> norm_num at hr
    · nlinarith

/-- Ammann's set of 16 Wang tiles admits no periodic valid tiling of `ℤ × ℤ`. -/
theorem hasNoPeriodicTiling_ammannStripedSet :
    WangSet.HasNoPeriodicTiling ammannStripedSet.tiles := by
  refine hasNoPeriodicTiling_of_determinesQuad_finite ammannStripedSet
    (A := (1, 0)) (B := (0, 1)) (C := (1, -1)) (D := (-1, 0)) ?_ (by decide) (by decide)
    (by decide) (Or.inl ⟨by decide, ?_⟩)
  · simpa [intPoint_def] using determinesQuad_ammannStripedSet
  · simpa using not_isSquare_five_int

/-! ### Degeneracy under trivial stripe partitions -/

namespace StripedWangSet

/-- When `S.hZeros = ∅` and `S.vZeros = ∅`, every tile in `S.tiles` belongs to `S.boxplus`. -/
theorem tiles_eq_boxplus_of_zeros_empty {I J : Type*} (S : StripedWangSet I J)
    (hh : S.hZeros = ∅) (hv : S.vZeros = ∅) :
    S.tiles = S.boxplus := by
  have hh1 : S.hOnes = Set.univ := by simpa [hh] using S.hUnion
  have hv1 : S.vOnes = Set.univ := by simpa [hv] using S.vUnion
  ext t
  rw [S.mem_boxplus_iff_east_north, hh1, hv1]
  simp

/-- When `S.hOnes = ∅` and `S.vOnes = ∅`, every tile in `S.tiles` belongs to `S.square`. -/
theorem tiles_eq_square_of_ones_empty {I J : Type*} (S : StripedWangSet I J)
    (hh : S.hOnes = ∅) (hv : S.vOnes = ∅) :
    S.tiles = S.square := by
  ext t
  rw [S.mem_square_iff_east_north, hh, hv]
  simp

end StripedWangSet

private lemma hasTileDensity_one_of_forall_mem {A : Type*} {w : ℤ × ℤ → A} {U : Set A}
    (hU : ∀ n : ℤ × ℤ, w n ∈ U) :
    HasTileDensity w U 1 := by
  classical
  rw [hasTileDensity_iff]
  have heq : tileBoxDensity w U = fun _ : ℕ ↦ (1 : ℝ) := by
    funext K
    have hfilt : (symmBox K).filter (fun n ↦ w n ∈ U) = symmBox K :=
      Finset.filter_eq_self.mpr fun n _ ↦ hU n
    have hpos : (0 : ℝ) < (2 * (K : ℝ) + 1) ^ 2 := by positivity
    rw [tileBoxDensity_def, hfilt, card_symmBox, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, div_self hpos.ne']
  rw [heq]
  exact tendsto_const_nhds

private lemma hasTileDensity_zero_of_forall_notMem {A : Type*} {w : ℤ × ℤ → A} {U : Set A}
    (hU : ∀ n : ℤ × ℤ, w n ∉ U) :
    HasTileDensity w U 0 := by
  classical
  rw [hasTileDensity_iff]
  have heq : tileBoxDensity w U = fun _ : ℕ ↦ (0 : ℝ) := by
    funext K
    have hfilt : (symmBox K).filter (fun n ↦ w n ∈ U) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun n _ ↦ hU n
    rw [tileBoxDensity_def, hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [heq]
  exact tendsto_const_nhds

/-- Under the trivial stripe partition `S.hZeros = ∅ ∧ S.vZeros = ∅`, if `S` determines the
integer quadrilateral `ABDC` and admits a valid tiling `w` with linearly independent periods, then
`D = (0, 0)` and both coordinate discriminants `(B_i + C_i) ^ 2 - 4 * A_i * D_i` are squares. -/
theorem eq_zero_and_isSquare_disc_of_zeros_empty {I J : Type*} (S : StripedWangSet I J)
    (hh : S.hZeros = ∅ ∧ S.vZeros = ∅) {A B C D : ℤ × ℤ}
    (hQ : S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) (hper : HasIndependentPeriods w) :
    D = (0, 0) ∧
      IsSquare ((B.1 + C.1) ^ 2 - 4 * A.1 * D.1) ∧
      IsSquare ((B.2 + C.2) ^ 2 - 4 * A.2 * D.2) := by
  have hv_all : ∀ n : ℤ × ℤ, w n ∈ S.vertStriped := fun n ↦ by
    rw [S.mem_vertStriped_iff]
    refine ⟨hw.mem n, ?_⟩
    by_contra hn
    have hv0 : (w n).north ∈ S.vZeros := S.mem_vZeros_iff_not_mem_vOnes.mpr hn
    rw [hh.2] at hv0
    exact hv0
  have hh_all : ∀ n : ℤ × ℤ, w n ∈ S.horizStriped := fun n ↦ by
    rw [S.mem_horizStriped_iff]
    refine ⟨hw.mem n, ?_⟩
    by_contra he
    have hh0 : (w n).east ∈ S.hZeros := S.mem_hZeros_iff_not_mem_hOnes.mpr he
    rw [hh.1] at hh0
    exact hh0
  have hsol := doubly_periodic_densities_satisfy_quadEval S hQ hw hper
    (S.hasVertStripeDensity_iff.mpr (hasTileDensity_one_of_forall_mem hv_all))
    (S.hasHorizStripeDensity_iff.mpr (hasTileDensity_one_of_forall_mem hh_all))
  have hD_int : intPoint D = intPoint (0, 0) := by
    simpa [quadEval_def, intPoint_def] using hsol
  have hD : D = (0, 0) := intPoint_inj.mp hD_int
  refine ⟨hD, ⟨B.1 + C.1, ?_⟩, ⟨B.2 + C.2, ?_⟩⟩
  · rw [hD]
    ring
  · rw [hD]
    ring

/-- Under the trivial stripe partition `S.hOnes = ∅ ∧ S.vOnes = ∅`, if `S` determines the integer
quadrilateral `ABDC` and admits a valid tiling `w` with linearly independent periods, then
`A = (0, 0)` and both coordinate discriminants `(B_i + C_i) ^ 2 - 4 * A_i * D_i` are squares. -/
theorem eq_zero_and_isSquare_disc_of_ones_empty {I J : Type*} (S : StripedWangSet I J)
    (hh : S.hOnes = ∅ ∧ S.vOnes = ∅) {A B C D : ℤ × ℤ}
    (hQ : S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) (hper : HasIndependentPeriods w) :
    A = (0, 0) ∧
      IsSquare ((B.1 + C.1) ^ 2 - 4 * A.1 * D.1) ∧
      IsSquare ((B.2 + C.2) ^ 2 - 4 * A.2 * D.2) := by
  have hv_none : ∀ n : ℤ × ℤ, w n ∉ S.vertStriped := fun n hm ↦ by
    have hn := (S.mem_vertStriped_iff.mp hm).2
    rw [hh.2] at hn
    exact hn
  have hh_none : ∀ n : ℤ × ℤ, w n ∉ S.horizStriped := fun n hm ↦ by
    have he := (S.mem_horizStriped_iff.mp hm).2
    rw [hh.1] at he
    exact he
  have hsol := doubly_periodic_densities_satisfy_quadEval S hQ hw hper
    (S.hasVertStripeDensity_iff.mpr (hasTileDensity_zero_of_forall_notMem hv_none))
    (S.hasHorizStripeDensity_iff.mpr (hasTileDensity_zero_of_forall_notMem hh_none))
  have hA_int : intPoint A = intPoint (0, 0) := by
    simpa [quadEval_def, intPoint_def] using hsol
  have hA : A = (0, 0) := intPoint_inj.mp hA_int
  refine ⟨hA, ⟨B.1 + C.1, ?_⟩, ⟨B.2 + C.2, ?_⟩⟩
  · rw [hA]
    ring
  · rw [hA]
    ring

end Papers.arxiv_2606_24693
