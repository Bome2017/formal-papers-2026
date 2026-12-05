module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Shuffle
public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Strict Meshes, Discrete Copulas, and Bilinear Checkerboard Extensions

This module formalizes Section 2 discrete meshes, discrete copulas, and
non-uniform bilinear checkerboard copula extensions from `arXiv:2610.13846` (*On diagonal sections
of Markov products of copulas* by Roman Drnovšek, Damjana Kokol Bukovšek, and Nik Stopar).

## Main declarations

* `Papers.arxiv_2610_13846.StrictUnitPartition`: finite strictly increasing partition
  `0 = a₀ < a₁ < ⋯ < aₙ = 1` of `unitInterval`, extending `ProbabilityTheory.UnitPartition`.
* `Papers.arxiv_2610_13846.StrictUnitPartition.cellCov`: non-uniform cell coverage fraction
  `projIcc 0 1 ((u - aᵢ₋₁) / (aᵢ - aᵢ₋₁))`, partition identity, symmetry, and interior derivative.
* `Papers.arxiv_2610_13846.IsDiscreteCopula`: discrete copula on a strict discrete mesh
  `δ₁ × δ₂` (Section 2 Definition).
* `Papers.arxiv_2610_13846.discreteCellMass`,
  `Papers.arxiv_2610_13846.checkerboardExtend`,
  `Papers.arxiv_2610_13846.checkerboardExtend_eq_bilinear`,
  `Papers.arxiv_2610_13846.IsCheckerboardOn`: piecewise bilinear checkerboard copula extension
  `\eqref{eq:CB}` and characterization of checkerboard copulas on `δ₁ × δ₂`.

## Source correspondence

* Section 2 discrete meshes (`sec:prelim`, `Diagonal_sections_of_Markov_products.tex:165-171`):
  `StrictUnitPartition`, `StrictUnitPartition.two`, `StrictUnitPartition.three`,
  `StrictUnitPartition.ofPieceLens`, `StrictUnitPartition.rev`.
* Section 2 Definition (`Diagonal_sections_of_Markov_products.tex:173-180`):
  `IsDiscreteCopula`, `IsDiscreteCopula.of_copula`.
* Equation `\eqref{eq:CB}` and checkerboard copula definition
  (`Diagonal_sections_of_Markov_products.tex:182-190`):
  `discreteCellMass`, `checkerboardExtend`, `checkerboardExtend_pts`,
  `checkerboardExtend_eq_bilinear`, `IsCheckerboardOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace Papers.arxiv_2610_13846

/-! ### 1. Strictly Increasing Partitions of `unitInterval` and Cell Coverage -/

/-- A finite strictly increasing partition `0 = a₀ < a₁ < ⋯ < aₙ = 1` of `unitInterval`
(`n ≥ 1`), extending `ProbabilityTheory.UnitPartition n`. -/
@[ext]
structure StrictUnitPartition (n : ℕ) extends UnitPartition n where
  /-- Strict monotonicity `a₀ < a₁ < ⋯ < aₙ`. -/
  strictMono' : StrictMono pts

namespace StrictUnitPartition

section Basic

variable {n : ℕ}

/-- Every `StrictUnitPartition n` satisfies `n ≠ 0`. -/
theorem ne_zero (P : StrictUnitPartition n) : n ≠ 0 := P.toUnitPartition.ne_zero

/-- Every `StrictUnitPartition n` satisfies `0 < n`. -/
theorem pos (P : StrictUnitPartition n) : 0 < n := P.toUnitPartition.pos

/-- Strict monotonicity of the splitting points of `P`. -/
theorem strictMono (P : StrictUnitPartition n) : StrictMono P.pts := P.strictMono'

/-- Strict ordering `P.pts p < P.pts q` whenever `p < q`. -/
theorem pts_lt_pts (P : StrictUnitPartition n) {p q : Fin (n + 1)} (hpq : p < q) :
    P.pts p < P.pts q := P.strictMono' hpq

/-- Real-valued strict ordering `(P.pts p : ℝ) < P.pts q` whenever `p < q`. -/
theorem coe_pts_lt_coe_pts (P : StrictUnitPartition n) {p q : Fin (n + 1)} (hpq : p < q) :
    (P.pts p : ℝ) < P.pts q := P.pts_lt_pts hpq

/-- Every subinterval of a `StrictUnitPartition` has strictly positive length. -/
theorem pieceLen_pos (P : StrictUnitPartition n) (i : Fin n) : 0 < P.pieceLen i := by
  rw [UnitPartition.pieceLen_apply]
  exact sub_pos.mpr (P.coe_pts_lt_coe_pts (Fin.castSucc_lt_succ (i := i)))

/-- Every subinterval length of a `StrictUnitPartition` is nonzero. -/
theorem pieceLen_ne_zero (P : StrictUnitPartition n) (i : Fin n) : P.pieceLen i ≠ 0 :=
  (P.pieceLen_pos i).ne'

/-- Coercion to `UnitPartition` is injective on `StrictUnitPartition`. -/
theorem toUnitPartition_injective : Function.Injective (toUnitPartition : StrictUnitPartition n → _)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Reversed strict partition `0 = 1 - aₙ < 1 - aₙ₋₁ < ⋯ < 1 - a₀ = 1`. -/
def rev (P : StrictUnitPartition n) : StrictUnitPartition n where
  toUnitPartition := P.toUnitPartition.rev
  strictMono' a b h := by
    rw [UnitPartition.pts_rev, UnitPartition.pts_rev]
    exact unitInterval.symm_lt_symm.mpr (P.strictMono' (Fin.rev_lt_rev.mpr h))

/-- Underlying `UnitPartition` of `P.rev`. -/
@[simp] theorem toUnitPartition_rev (P : StrictUnitPartition n) :
    P.rev.toUnitPartition = P.toUnitPartition.rev := (rfl)

/-- Grid points of `P.rev`. -/
@[grind =] theorem pts_rev (P : StrictUnitPartition n) (k : Fin (n + 1)) :
    P.rev.pts k = unitInterval.symm (P.pts k.rev) := UnitPartition.pts_rev P.toUnitPartition k

/-- Double reversal is the identity on `StrictUnitPartition`. -/
@[simp] theorem rev_rev (P : StrictUnitPartition n) : P.rev.rev = P := by
  ext k; simp

/-- Construct a `2`-piece strict partition `{0, a, 1}` from `0 < a < 1`. -/
def two (a : unitInterval) (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) :
    StrictUnitPartition 2 where
  toUnitPartition := UnitPartition.two a
  strictMono' := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · change (UnitPartition.two a).pts 0 < (UnitPartition.two a).pts 1
      rw [UnitPartition.pts_zero_eq, UnitPartition.pts_two_one]
      exact Subtype.coe_lt_coe.mp ha0
    · change (UnitPartition.two a).pts 1 < (UnitPartition.two a).pts (Fin.last 2)
      rw [UnitPartition.pts_two_one, UnitPartition.pts_last_eq]
      exact Subtype.coe_lt_coe.mp ha1

/-- Underlying `UnitPartition` of `StrictUnitPartition.two`. -/
@[simp] theorem toUnitPartition_two (a : unitInterval) (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) :
    (two a ha0 ha1).toUnitPartition = UnitPartition.two a := (rfl)

/-- Construct a `3`-piece strict partition `{0, a, b, 1}` from `0 < a < b < 1`. -/
def three (a b : unitInterval) (ha0 : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) < 1) :
    StrictUnitPartition 3 where
  toUnitPartition := UnitPartition.three a b hab.le
  strictMono' := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · change (UnitPartition.three a b hab.le).pts 0 < (UnitPartition.three a b hab.le).pts 1
      rw [UnitPartition.pts_zero_eq, UnitPartition.pts_three_one]
      exact Subtype.coe_lt_coe.mp ha0
    · change (UnitPartition.three a b hab.le).pts 1 < (UnitPartition.three a b hab.le).pts 2
      rw [UnitPartition.pts_three_one, UnitPartition.pts_three_two]
      exact hab
    · change (UnitPartition.three a b hab.le).pts 2 <
        (UnitPartition.three a b hab.le).pts (Fin.last 3)
      rw [UnitPartition.pts_three_two, UnitPartition.pts_last_eq]
      exact Subtype.coe_lt_coe.mp hb1

/-- Underlying `UnitPartition` of `StrictUnitPartition.three`. -/
@[simp] theorem toUnitPartition_three (a b : unitInterval) (ha0 : 0 < (a : ℝ)) (hab : a < b)
    (hb1 : (b : ℝ) < 1) :
    (three a b ha0 hab hb1).toUnitPartition = UnitPartition.three a b hab.le := (rfl)

/-- Construct a `StrictUnitPartition n` from positive subinterval lengths `v : Fin n → ℝ`
summing to `1`. -/
def ofPieceLens {n : ℕ} (v : Fin n → ℝ) (hv_pos : ∀ i, 0 < v i)
    (hv_sum : ∑ i : Fin n, v i = 1) : StrictUnitPartition n where
  pts k := ⟨∑ i : Fin n with i.1 < k.1, v i,
    Finset.sum_nonneg fun i _ ↦ (hv_pos i).le,
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hv_pos i).le).trans_eq hv_sum⟩
  pts_zero := by ext; simp
  pts_last := by
    ext
    change (∑ i : Fin n with i.1 < (Fin.last n).1, v i) = 1
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < (Fin.last n).1) = Finset.univ := by
      ext i; simp
    rw [hfilt, hv_sum]
  mono p q hpq := by
    change (∑ i : Fin n with i.1 < p.1, v i) ≤ ∑ i : Fin n with i.1 < q.1, v i
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hi hpq) fun i _ _ ↦ (hv_pos i).le
  strictMono' p q hpq := by
    change (∑ i : Fin n with i.1 < p.1, v i) < ∑ i : Fin n with i.1 < q.1, v i
    let p' : Fin n := ⟨p.1, Nat.lt_of_lt_of_le hpq (Nat.le_of_lt_succ q.isLt)⟩
    have hsub : Finset.univ.filter (fun i : Fin n ↦ i.1 < p.1) ⊆
        Finset.univ.filter (fun i : Fin n ↦ i.1 < q.1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans hpq
    exact Finset.sum_lt_sum_of_subset hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ p', hpq⟩)
      (by simp [p']) (hv_pos p') fun i _ _ ↦ (hv_pos i).le

/-- Coercion of `(ofPieceLens v hv_pos hv_sum).pts k` to `ℝ`. -/
theorem coe_pts_ofPieceLens {n : ℕ} (v : Fin n → ℝ) (hv_pos : ∀ i, 0 < v i)
    (hv_sum : ∑ i : Fin n, v i = 1) (k : Fin (n + 1)) :
    ((ofPieceLens v hv_pos hv_sum).pts k : ℝ) = ∑ i : Fin n with i.1 < k.1, v i := (rfl)

/-- The `i`-th piece length of `ofPieceLens v hv_pos hv_sum` is `v i`. -/
theorem pieceLen_ofPieceLens {n : ℕ} (v : Fin n → ℝ) (hv_pos : ∀ i, 0 < v i)
    (hv_sum : ∑ i : Fin n, v i = 1) (i : Fin n) :
    (ofPieceLens v hv_pos hv_sum).pieceLen i = v i := by
  rw [UnitPartition.pieceLen_apply, coe_pts_ofPieceLens, coe_pts_ofPieceLens]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.castSucc.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp)]; ring

end Basic

/-! ### 2. Non-Uniform Cell Coverage Fractions -/

section CellCov

variable {n : ℕ}

/-- Non-uniform **cell coverage fraction** `projIcc 0 1 ((u - aᵢ₋₁) / (aᵢ - aᵢ₋₁))` measuring
the fraction of `[P.pts i.castSucc, P.pts i.succ]` covered by `[0, u]`. -/
def cellCov (P : StrictUnitPartition n) (i : Fin n) (u : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((u : ℝ) - P.pts i.castSucc) / P.pieceLen i)

/-- Definitional unfolding of `StrictUnitPartition.cellCov`. -/
theorem cellCov_def (P : StrictUnitPartition n) (i : Fin n) (u : unitInterval) :
    P.cellCov i u =
      Set.projIcc 0 1 zero_le_one (((u : ℝ) - P.pts i.castSucc) / P.pieceLen i) := (rfl)

/-- Coercion of `StrictUnitPartition.cellCov` to `ℝ`. -/
@[simp, grind =] theorem coe_cellCov (P : StrictUnitPartition n) (i : Fin n) (u : unitInterval) :
    (P.cellCov i u : ℝ) =
      (Set.projIcc 0 1 zero_le_one (((u : ℝ) - P.pts i.castSucc) / P.pieceLen i) : ℝ) := (rfl)

/-- At `u = 0`, every cell coverage fraction vanishes. -/
@[simp] theorem cellCov_zero (P : StrictUnitPartition n) (i : Fin n) : P.cellCov i 0 = 0 := by
  rw [cellCov_def]
  exact Set.projIcc_of_le_left zero_le_one
    (div_nonpos_of_nonpos_of_nonneg (by simp [unitInterval.nonneg]) (P.pieceLen_pos i).le)

/-- At `u = 1`, every cell coverage fraction equals `1`. -/
@[simp] theorem cellCov_one (P : StrictUnitPartition n) (i : Fin n) : P.cellCov i 1 = 1 := by
  rw [cellCov_def]
  have hi_le : (P.pts i.succ : ℝ) ≤ 1 := unitInterval.le_one _
  have hle : P.pieceLen i ≤ 1 - (P.pts i.castSucc : ℝ) := by
    rw [UnitPartition.pieceLen_apply]; linarith
  exact Set.projIcc_of_right_le zero_le_one
    (by simp only [Icc.coe_one]; exact (one_le_div (P.pieceLen_pos i)).mpr hle)

/-- `P.cellCov i` is monotone nondecreasing on `unitInterval`. -/
theorem monotone_cellCov (P : StrictUnitPartition n) (i : Fin n) : Monotone (P.cellCov i) :=
  fun _ _ hu ↦ Set.monotone_projIcc zero_le_one
    (div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.mpr hu) _)
      (P.pieceLen_pos i).le)

/-- For `u ≤ P.pts i.castSucc`, `P.cellCov i u = 0`. -/
theorem cellCov_of_le (P : StrictUnitPartition n) (i : Fin n) {u : unitInterval}
    (hu : u ≤ P.pts i.castSucc) : P.cellCov i u = 0 := by
  rw [cellCov_def]
  exact Set.projIcc_of_le_left zero_le_one
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (P.pieceLen_pos i).le)

/-- For `P.pts i.succ ≤ u`, `P.cellCov i u = 1`. -/
theorem cellCov_of_ge (P : StrictUnitPartition n) (i : Fin n) {u : unitInterval}
    (hu : P.pts i.succ ≤ u) : P.cellCov i u = 1 := by
  rw [cellCov_def]
  have hle : P.pieceLen i ≤ (u : ℝ) - P.pts i.castSucc := by
    rw [UnitPartition.pieceLen_apply]; linarith [show (P.pts i.succ : ℝ) ≤ u from hu]
  exact Set.projIcc_of_right_le zero_le_one ((one_le_div (P.pieceLen_pos i)).mpr hle)

/-- On the `i`-th cell `[P.pts i.castSucc, P.pts i.succ]`, `(P.cellCov i u : ℝ)` is the linear
coordinate `((u : ℝ) - P.pts i.castSucc) / P.pieceLen i`. -/
theorem coe_cellCov_of_mem_Icc (P : StrictUnitPartition n) (i : Fin n) {u : unitInterval}
    (hu1 : P.pts i.castSucc ≤ u) (hu2 : u ≤ P.pts i.succ) :
    (P.cellCov i u : ℝ) = ((u : ℝ) - P.pts i.castSucc) / P.pieceLen i := by
  have hpos := P.pieceLen_pos i
  have hmem : ((u : ℝ) - P.pts i.castSucc) / P.pieceLen i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hu1) hpos.le, (div_le_one hpos).mpr ?_⟩
    rw [UnitPartition.pieceLen_apply]; linarith [show (u : ℝ) ≤ P.pts i.succ from hu2]
  rw [coe_cellCov, Set.projIcc_of_mem zero_le_one hmem]

/-- At any grid point `P.pts k`, `P.cellCov i` equals `1` if `i < k` and `0` otherwise. -/
@[simp] theorem cellCov_pts (P : StrictUnitPartition n) (i : Fin n) (k : Fin (n + 1)) :
    P.cellCov i (P.pts k) = if (i : ℕ) < (k : ℕ) then 1 else 0 := by
  split_ifs with hik
  · exact P.cellCov_of_ge i (P.mono (by change i.succ ≤ k; exact hik))
  · exact P.cellCov_of_le i (P.mono (by change k ≤ i.castSucc; exact Nat.le_of_not_lt hik))

/-- Reflection identity: `P.rev.cellCov i (1 - u) = 1 - P.cellCov i.rev u`. -/
theorem cellCov_symm (P : StrictUnitPartition n) (i : Fin n) (u : unitInterval) :
    P.rev.cellCov i (unitInterval.symm u) = unitInterval.symm (P.cellCov i.rev u) := by
  rw [cellCov_def, cellCov_def, unitInterval.coe_symm_eq, pts_rev, unitInterval.coe_symm_eq,
    Fin.rev_castSucc]
  have hlen : P.rev.pieceLen i = P.pieceLen i.rev := P.toUnitPartition.pieceLen_rev i
  have hpts : (P.pts i.rev.succ : ℝ) = (P.pts i.rev.castSucc : ℝ) + P.pieceLen i.rev := by
    rw [UnitPartition.pieceLen_apply]; ring
  have harg : (1 - (u : ℝ) - (1 - (P.pts i.rev.succ : ℝ))) / P.rev.pieceLen i =
      1 - ((u : ℝ) - (P.pts i.rev.castSucc : ℝ)) / P.pieceLen i.rev := by
    rw [hlen, hpts]
    have hne := P.pieceLen_ne_zero i.rev
    field_simp [hne]; ring
  rw [harg, ← unitInterval.symm_projIcc]

/-- Weighted partition of unity: `∑ i : Fin n, P.pieceLen i * (P.cellCov i u : ℝ) = u`. -/
theorem sum_pieceLen_mul_cellCov (P : StrictUnitPartition n) (u : unitInterval) :
    (∑ i : Fin n, P.pieceLen i * (P.cellCov i u : ℝ)) = u := by
  obtain ⟨k, hk1, hk2⟩ := P.exists_mem_Icc_pts u
  have hterm (i : Fin n) :
      P.pieceLen i * (P.cellCov i u : ℝ) =
        (if (i : ℕ) < (k : ℕ) then P.pieceLen i else 0) +
          (if i = k then (u : ℝ) - P.pts k.castSucc else 0) := by
    rcases lt_trichotomy i k with hik | hik | hik
    · have hik' : (i : ℕ) < (k : ℕ) := hik
      have hne : i ≠ k := hik.ne
      have hcell := P.cellCov_of_ge i ((P.mono (show i.succ ≤ k.castSucc from hik)).trans hk1)
      simp [hik', hne, hcell]
    · subst hik
      have hcell := P.coe_cellCov_of_mem_Icc i hk1 hk2
      rw [hcell, mul_div_cancel₀ _ (P.pieceLen_ne_zero i)]
      simp
    · have hnot : ¬ (i : ℕ) < (k : ℕ) := Nat.not_lt.mpr hik.le
      have hne : i ≠ k := hik.ne'
      have hcell := P.cellCov_of_le i (hk2.trans (P.mono (show k.succ ≤ i.castSucc from hik)))
      simp [hnot, hne, hcell]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hlt : (∑ i : Fin n, if (i : ℕ) < (k : ℕ) then P.pieceLen i else 0) =
      (P.pts k.castSucc : ℝ) := by
    rw [← Finset.sum_filter]
    simpa [Fin.val_castSucc] using P.sum_pieceLen_lt k.castSucc
  rw [hlt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- On the `i`-th open subinterval `(P.pts i.castSucc, P.pts i.succ)`, the clamped function
`s ↦ P.cellCov k (projIcc s)` has derivative `(P.pieceLen i)⁻¹` for `k = i` and `0` for `k ≠ i`. -/
theorem hasDerivAt_cellCov_of_mem_Ioo (P : StrictUnitPartition n) {i k : Fin n} {t : ℝ}
    (ht : t ∈ Set.Ioo (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ)) :
    HasDerivAt (fun s : ℝ ↦ (P.cellCov k (Set.projIcc 0 1 zero_le_one s) : ℝ))
      (if k = i then (P.pieceLen i)⁻¹ else 0) t := by
  have ht01 : Set.Ioo (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ hs ↦ ⟨(unitInterval.nonneg _).trans hs.1.le, hs.2.le.trans (unitInterval.le_one _)⟩
  rcases eq_or_ne k i with rfl | hki
  · simp only [↓reduceIte]
    have hev : (fun s : ℝ ↦ (P.cellCov k (Set.projIcc 0 1 zero_le_one s) : ℝ)) =ᶠ[𝓝 t]
        fun s ↦ (s - P.pts k.castSucc) / P.pieceLen k := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hs' := ht01 hs
      rw [Set.projIcc_of_mem zero_le_one hs', P.coe_cellCov_of_mem_Icc k hs.1.le hs.2.le]
    have hd : HasDerivAt (fun s : ℝ ↦ (s - P.pts k.castSucc) / P.pieceLen k)
        (P.pieceLen k)⁻¹ t := by
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_id t).sub_const (P.pts k.castSucc : ℝ)).div_const (P.pieceLen k)
    exact hd.congr_of_eventuallyEq hev
  · simp only [hki, ↓reduceIte]
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have hle : (P.pts k.succ : ℝ) ≤ P.pts i.castSucc :=
        P.mono (show k.succ ≤ i.castSucc from hlt)
      have hev : (fun s : ℝ ↦ (P.cellCov k (Set.projIcc 0 1 zero_le_one s) : ℝ)) =ᶠ[𝓝 t]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [Set.projIcc_of_mem zero_le_one (ht01 hs),
          P.cellCov_of_ge k (show P.pts k.succ ≤ ⟨s, ht01 hs⟩ from hle.trans hs.1.le)]
        rfl
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    · have hge : (P.pts i.succ : ℝ) ≤ P.pts k.castSucc :=
        P.mono (show i.succ ≤ k.castSucc from hgt)
      have hev : (fun s : ℝ ↦ (P.cellCov k (Set.projIcc 0 1 zero_le_one s) : ℝ)) =ᶠ[𝓝 t]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [Set.projIcc_of_mem zero_le_one (ht01 hs),
          P.cellCov_of_le k (show ⟨s, ht01 hs⟩ ≤ P.pts k.castSucc from hs.2.le.trans hge)]
        rfl
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

end CellCov

end StrictUnitPartition

/-! ### 3. Discrete Copulas and Bilinear Checkerboard Extensions -/

section DiscreteAndCheckerboard

/-- **Discrete copula** on a strict discrete mesh `P × Q` (Section 2 Definition): `[0, 1]`-valued,
grounded at `0`, uniform marginals on the boundary `1`, and `2`-increasing on every grid cell. -/
def IsDiscreteCopula {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n)
    (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ) : Prop :=
  (∀ i j, Ctilde i j ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i : Fin (m + 1), Ctilde i 0 = 0) ∧
    (∀ j : Fin (n + 1), Ctilde 0 j = 0) ∧
    (∀ i : Fin (m + 1), Ctilde i (Fin.last n) = (P.pts i : ℝ)) ∧
    (∀ j : Fin (n + 1), Ctilde (Fin.last m) j = (Q.pts j : ℝ)) ∧
    (∀ (i : Fin m) (j : Fin n),
      0 ≤ Ctilde i.succ j.succ - Ctilde i.succ j.castSucc -
        Ctilde i.castSucc j.succ + Ctilde i.castSucc j.castSucc)

/-- Characterization of `IsDiscreteCopula`. -/
@[simp, grind =]
theorem isDiscreteCopula_iff {m n : ℕ} {P : StrictUnitPartition m} {Q : StrictUnitPartition n}
    {Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ} :
    IsDiscreteCopula P Q Ctilde ↔
      (∀ i j, Ctilde i j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i : Fin (m + 1), Ctilde i 0 = 0) ∧
        (∀ j : Fin (n + 1), Ctilde 0 j = 0) ∧
        (∀ i : Fin (m + 1), Ctilde i (Fin.last n) = (P.pts i : ℝ)) ∧
        (∀ j : Fin (n + 1), Ctilde (Fin.last m) j = (Q.pts j : ℝ)) ∧
        (∀ (i : Fin m) (j : Fin n),
          0 ≤ Ctilde i.succ j.succ - Ctilde i.succ j.castSucc -
            Ctilde i.castSucc j.succ + Ctilde i.castSucc j.castSucc) :=
  Iff.rfl

/-- Restricting any bivariate copula `C` to the mesh `P × Q` yields a discrete copula. -/
theorem IsDiscreteCopula.of_copula {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (C : Copula) :
    IsDiscreteCopula P Q (fun i j ↦ C (P.pts i) (Q.pts j)) := by
  refine ⟨fun i j ↦ C.mem_Icc _ _, fun i ↦ by simp, fun j ↦ by simp,
    fun i ↦ by simp, fun j ↦ by simp, fun i j ↦ ?_⟩
  simpa only [Copula.rectVol_def] using
    C.rectVol_nonneg (P.mono (Fin.castSucc_le_succ i)) (Q.mono (Fin.castSucc_le_succ j))

/-- Discrete cell mass (rectangle volume) `Δ_{i,j} Ctilde` on the `(i, j)`-th mesh cell. -/
def discreteCellMass {m n : ℕ} (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ)
    (i : Fin m) (j : Fin n) : ℝ :=
  Ctilde i.succ j.succ - Ctilde i.succ j.castSucc -
    Ctilde i.castSucc j.succ + Ctilde i.castSucc j.castSucc

/-- Definitional unfolding of `discreteCellMass`. -/
theorem discreteCellMass_def {m n : ℕ} (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ)
    (i : Fin m) (j : Fin n) :
    discreteCellMass Ctilde i j =
      Ctilde i.succ j.succ - Ctilde i.succ j.castSucc -
        Ctilde i.castSucc j.succ + Ctilde i.castSucc j.castSucc := (rfl)

private lemma fin_sum_sub_of_lt {G : Type*} [AddCommGroup G] {m : ℕ}
    (f : Fin (m + 1) → G) (p : Fin (m + 1)) :
    (∑ i : Fin m, if (i : ℕ) < (p : ℕ) then f i.succ - f i.castSucc else 0) = f p - f 0 := by
  refine Fin.cases (by simp) (fun a ↦ ?_) p
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < (a.succ : ℕ)) = Finset.Iic a := by
    ext i; simp
  rw [← Finset.sum_filter, hfilt, Fin.sum_Iic_sub]

private lemma fin_sum_sub_univ {G : Type*} [AddCommGroup G] {m : ℕ} (f : Fin (m + 1) → G) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  simpa [Fin.val_last, Fin.is_lt] using fin_sum_sub_of_lt f (Fin.last m)

/-- Underlying function of the bilinear checkerboard extension `\eqref{eq:CB}` of a grid
table `Ctilde` on `P × Q`. -/
def checkerboardExtendFun {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n)
    (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ) (u v : unitInterval) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n,
    discreteCellMass Ctilde i j * (P.cellCov i u : ℝ) * (Q.cellCov j v : ℝ)

/-- Definitional unfolding of `checkerboardExtendFun`. -/
theorem checkerboardExtendFun_def {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ)
    (u v : unitInterval) :
    checkerboardExtendFun P Q Ctilde u v =
      ∑ i : Fin m, ∑ j : Fin n,
        discreteCellMass Ctilde i j * (P.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) := (rfl)

/-- Every discrete copula extends to a valid bivariate copula via `checkerboardExtendFun`. -/
theorem isCopula_checkerboardExtendFun {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} {Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ}
    (hC : IsDiscreteCopula P Q Ctilde) :
    IsCopula (checkerboardExtendFun P Q Ctilde) := by
  rw [isCopula_iff]
  refine ⟨fun u ↦ by simp [checkerboardExtendFun_def], fun v ↦ by simp [checkerboardExtendFun_def],
    fun u ↦ ?_, fun v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · simp only [checkerboardExtendFun_def, StrictUnitPartition.cellCov_one, Icc.coe_one, mul_one]
    have hrow (i : Fin m) : (∑ j : Fin n, discreteCellMass Ctilde i j * (P.cellCov i u : ℝ)) =
        P.pieceLen i * (P.cellCov i u : ℝ) := by
      rw [← Finset.sum_mul]
      have htel : (∑ j : Fin n, discreteCellMass Ctilde i j) =
          (∑ j : Fin n, ((Ctilde i.succ j.succ - Ctilde i.castSucc j.succ) -
            (Ctilde i.succ j.castSucc - Ctilde i.castSucc j.castSucc))) :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [discreteCellMass]; ring
      rw [htel, fin_sum_sub_univ (fun q ↦ Ctilde i.succ q - Ctilde i.castSucc q),
        hC.2.2.2.1 i.succ, hC.2.2.2.1 i.castSucc, hC.2.1 i.succ, hC.2.1 i.castSucc,
        sub_zero, sub_zero, ← UnitPartition.pieceLen_apply]
    simp_rw [hrow]
    exact P.sum_pieceLen_mul_cellCov u
  · simp only [checkerboardExtendFun_def, StrictUnitPartition.cellCov_one, Icc.coe_one, mul_one]
    rw [Finset.sum_comm]
    have hcol (j : Fin n) : (∑ i : Fin m, discreteCellMass Ctilde i j * (Q.cellCov j v : ℝ)) =
        Q.pieceLen j * (Q.cellCov j v : ℝ) := by
      rw [← Finset.sum_mul]
      have htel : (∑ i : Fin m, discreteCellMass Ctilde i j) =
          (∑ i : Fin m, ((Ctilde i.succ j.succ - Ctilde i.succ j.castSucc) -
            (Ctilde i.castSucc j.succ - Ctilde i.castSucc j.castSucc))) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [discreteCellMass]; ring
      rw [htel, fin_sum_sub_univ (fun p ↦ Ctilde p j.succ - Ctilde p j.castSucc),
        hC.2.2.2.2.1 j.succ, hC.2.2.2.2.1 j.castSucc, hC.2.2.1 j.succ, hC.2.2.1 j.castSucc,
        sub_zero, sub_zero, ← UnitPartition.pieceLen_apply]
    simp_rw [hcol]
    exact Q.sum_pieceLen_mul_cellCov v
  · have hfac : checkerboardExtendFun P Q Ctilde u₂ v₂ - checkerboardExtendFun P Q Ctilde u₂ v₁ -
        checkerboardExtendFun P Q Ctilde u₁ v₂ + checkerboardExtendFun P Q Ctilde u₁ v₁ =
        ∑ i : Fin m, ∑ j : Fin n, discreteCellMass Ctilde i j *
          ((P.cellCov i u₂ : ℝ) - P.cellCov i u₁) *
          ((Q.cellCov j v₂ : ℝ) - Q.cellCov j v₁) := by
      simp only [checkerboardExtendFun_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hC.2.2.2.2.2 i j) (sub_nonneg.mpr (P.monotone_cellCov i hu)))
        (sub_nonneg.mpr (Q.monotone_cellCov j hv))

/-- The **checkerboard copula extension** `\eqref{eq:CB}` of a discrete copula `Ctilde` on a strict
discrete mesh `P × Q`. -/
def checkerboardExtend {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n)
    (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ) (hC : IsDiscreteCopula P Q Ctilde) : Copula :=
  Copula.ofIsCopula (checkerboardExtendFun P Q Ctilde) (isCopula_checkerboardExtendFun hC)

/-- Definitional unfolding of `checkerboardExtend`. -/
theorem checkerboardExtend_def {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n)
    (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ) (hC : IsDiscreteCopula P Q Ctilde) :
    checkerboardExtend P Q Ctilde hC =
      Copula.ofIsCopula (checkerboardExtendFun P Q Ctilde) (isCopula_checkerboardExtendFun hC) :=
  (rfl)

/-- Pointwise evaluation of `checkerboardExtend`. -/
@[grind =] theorem checkerboardExtend_apply {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ)
    (hC : IsDiscreteCopula P Q Ctilde) (u v : unitInterval) :
    checkerboardExtend P Q Ctilde hC u v = checkerboardExtendFun P Q Ctilde u v := by
  rw [checkerboardExtend_def, Copula.ofIsCopula_apply]

/-- `checkerboardExtend` interpolates `Ctilde` at every mesh point `(P.pts p, Q.pts q)`. -/
@[simp] theorem checkerboardExtend_pts {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ)
    (hC : IsDiscreteCopula P Q Ctilde) (p : Fin (m + 1)) (q : Fin (n + 1)) :
    checkerboardExtend P Q Ctilde hC (P.pts p) (Q.pts q) = Ctilde p q := by
  rw [checkerboardExtend_apply, checkerboardExtendFun_def]
  have hcovP (i : Fin m) : (P.cellCov i (P.pts p) : ℝ) =
      if (i : ℕ) < (p : ℕ) then 1 else 0 := by
    rw [P.cellCov_pts i p]; split_ifs <;> simp
  have hcovQ (j : Fin n) : (Q.cellCov j (Q.pts q) : ℝ) =
      if (j : ℕ) < (q : ℕ) then 1 else 0 := by
    rw [Q.cellCov_pts j q]; split_ifs <;> simp
  simp_rw [hcovP, hcovQ]
  have hinner (i : Fin m) :
      (∑ j : Fin n, discreteCellMass Ctilde i j *
          (if (i : ℕ) < (p : ℕ) then (1 : ℝ) else 0) *
          (if (j : ℕ) < (q : ℕ) then (1 : ℝ) else 0)) =
        if (i : ℕ) < (p : ℕ) then Ctilde i.succ q - Ctilde i.castSucc q else 0 := by
    split_ifs with hip
    · simp only [mul_one]
      have hterm (j : Fin n) :
          discreteCellMass Ctilde i j * (if (j : ℕ) < (q : ℕ) then (1 : ℝ) else 0) =
            if (j : ℕ) < (q : ℕ) then (Ctilde i.succ j.succ - Ctilde i.castSucc j.succ) -
              (Ctilde i.succ j.castSucc - Ctilde i.castSucc j.castSucc) else 0 := by
        split_ifs with hjq
        · simp only [mul_one, discreteCellMass]; ring
        · exact mul_zero _
      simp_rw [hterm]
      rw [fin_sum_sub_of_lt (fun r ↦ Ctilde i.succ r - Ctilde i.castSucc r) q,
        hC.2.1 i.succ, hC.2.1 i.castSucc, sub_zero, sub_zero]
    · exact Finset.sum_eq_zero fun _ _ ↦ by rw [mul_zero, zero_mul]
  simp_rw [hinner]
  rw [fin_sum_sub_of_lt (fun r ↦ Ctilde r q) p, hC.2.2.1 q, sub_zero]

/-- **Bilinear formula** `\eqref{eq:CB}` for `checkerboardExtend` on every grid rectangle
`[P.pts i.castSucc, P.pts i.succ] × [Q.pts j.castSucc, Q.pts j.succ]`. -/
theorem checkerboardExtend_eq_bilinear {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ)
    (hC : IsDiscreteCopula P Q Ctilde) {i : Fin m} {j : Fin n} {u v : unitInterval}
    (hu1 : P.pts i.castSucc ≤ u) (hu2 : u ≤ P.pts i.succ)
    (hv1 : Q.pts j.castSucc ≤ v) (hv2 : v ≤ Q.pts j.succ) :
    let t : ℝ := ((u : ℝ) - P.pts i.castSucc) / P.pieceLen i
    let s : ℝ := ((v : ℝ) - Q.pts j.castSucc) / Q.pieceLen j
    checkerboardExtend P Q Ctilde hC u v =
      (1 - t) * (1 - s) * Ctilde i.castSucc j.castSucc +
        t * (1 - s) * Ctilde i.succ j.castSucc +
        (1 - t) * s * Ctilde i.castSucc j.succ +
        t * s * Ctilde i.succ j.succ := by
  intro t s
  rw [checkerboardExtend_apply, checkerboardExtendFun_def]
  have hP (k : Fin m) : (P.cellCov k u : ℝ) =
      (if (k : ℕ) < (i : ℕ) then (1 : ℝ) else 0) + (if k = i then t else 0) := by
    rcases lt_trichotomy k i with h | rfl | h
    · have hklt : (k : ℕ) < (i : ℕ) := h
      have hcell := P.cellCov_of_ge k ((P.mono (show k.succ ≤ i.castSucc from h)).trans hu1)
      simp [hklt, h.ne, hcell]
    · have hcell := P.coe_cellCov_of_mem_Icc k hu1 hu2
      rw [hcell]; simp only [lt_irrefl, ↓reduceIte, zero_add]; rfl
    · have hnot : ¬ (k : ℕ) < (i : ℕ) := Nat.not_lt.mpr h.le
      have hcell := P.cellCov_of_le k (hu2.trans (P.mono (show i.succ ≤ k.castSucc from h)))
      simp [hnot, h.ne', hcell]
  have hQ (l : Fin n) : (Q.cellCov l v : ℝ) =
      (if (l : ℕ) < (j : ℕ) then (1 : ℝ) else 0) + (if l = j then s else 0) := by
    rcases lt_trichotomy l j with h | rfl | h
    · have hllt : (l : ℕ) < (j : ℕ) := h
      have hcell := Q.cellCov_of_ge l ((Q.mono (show l.succ ≤ j.castSucc from h)).trans hv1)
      simp [hllt, h.ne, hcell]
    · have hcell := Q.coe_cellCov_of_mem_Icc l hv1 hv2
      rw [hcell]; simp only [lt_irrefl, ↓reduceIte, zero_add]; rfl
    · have hnot : ¬ (l : ℕ) < (j : ℕ) := Nat.not_lt.mpr h.le
      have hcell := Q.cellCov_of_le l (hv2.trans (Q.mono (show j.succ ≤ l.castSucc from h)))
      simp [hnot, h.ne', hcell]
  have h00 : (∑ k : Fin m, ∑ l : Fin n, discreteCellMass Ctilde k l *
      (if (k : ℕ) < (i : ℕ) then (1 : ℝ) else 0) *
      (if (l : ℕ) < (j : ℕ) then (1 : ℝ) else 0)) = Ctilde i.castSucc j.castSucc := by
    have hpts := checkerboardExtend_pts P Q Ctilde hC i.castSucc j.castSucc
    rw [checkerboardExtend_apply, checkerboardExtendFun_def] at hpts
    refine (Eq.trans ?_ hpts)
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [P.cellCov_pts, Q.cellCov_pts, Fin.val_castSucc, Fin.val_castSucc]
    split_ifs <;> simp
  have h10 : (∑ k : Fin m, ∑ l : Fin n, discreteCellMass Ctilde k l *
      (if k = i then t else 0) * (if (l : ℕ) < (j : ℕ) then (1 : ℝ) else 0)) =
      t * (Ctilde i.succ j.castSucc - Ctilde i.castSucc j.castSucc) := by
    have hr (k : Fin m) : (∑ l : Fin n, discreteCellMass Ctilde k l *
        (if k = i then t else 0) * (if (l : ℕ) < (j : ℕ) then (1 : ℝ) else 0)) =
        if k = i then t * (Ctilde i.succ j.castSucc - Ctilde i.castSucc j.castSucc) else 0 := by
      split_ifs with hk
      · subst hk
        have hterm (l : Fin n) : discreteCellMass Ctilde k l * t *
            (if (l : ℕ) < (j : ℕ) then (1 : ℝ) else 0) =
            t * (if (l : ℕ) < (j : ℕ) then (Ctilde k.succ l.succ - Ctilde k.castSucc l.succ) -
              (Ctilde k.succ l.castSucc - Ctilde k.castSucc l.castSucc) else 0) := by
          split_ifs with hl
          · simp only [mul_one, discreteCellMass]; ring
          · simp
        simp_rw [hterm, ← Finset.mul_sum]
        have hsum := fin_sum_sub_of_lt (fun r ↦ Ctilde k.succ r - Ctilde k.castSucc r) j.castSucc
        simp only [Fin.val_castSucc] at hsum
        rw [hsum, hC.2.1 k.succ, hC.2.1 k.castSucc, sub_zero, sub_zero]
      · exact Finset.sum_eq_zero fun _ _ ↦ by simp
    simp_rw [hr]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h01 : (∑ k : Fin m, ∑ l : Fin n, discreteCellMass Ctilde k l *
      (if (k : ℕ) < (i : ℕ) then (1 : ℝ) else 0) * (if l = j then s else 0)) =
      s * (Ctilde i.castSucc j.succ - Ctilde i.castSucc j.castSucc) := by
    rw [Finset.sum_comm]
    have hc (l : Fin n) : (∑ k : Fin m, discreteCellMass Ctilde k l *
        (if (k : ℕ) < (i : ℕ) then (1 : ℝ) else 0) * (if l = j then s else 0)) =
        if l = j then s * (Ctilde i.castSucc j.succ - Ctilde i.castSucc j.castSucc) else 0 := by
      split_ifs with hl
      · subst hl
        have hterm (k : Fin m) : discreteCellMass Ctilde k l *
            (if (k : ℕ) < (i : ℕ) then (1 : ℝ) else 0) * s =
            s * (if (k : ℕ) < (i : ℕ) then (Ctilde k.succ l.succ - Ctilde k.succ l.castSucc) -
              (Ctilde k.castSucc l.succ - Ctilde k.castSucc l.castSucc) else 0) := by
          split_ifs with hk
          · simp only [mul_one, discreteCellMass]; ring
          · simp
        simp_rw [hterm, ← Finset.mul_sum]
        have hsum := fin_sum_sub_of_lt (fun r ↦ Ctilde r l.succ - Ctilde r l.castSucc) i.castSucc
        simp only [Fin.val_castSucc] at hsum
        rw [hsum, hC.2.2.1 l.succ, hC.2.2.1 l.castSucc, sub_zero, sub_zero]
      · exact Finset.sum_eq_zero fun _ _ ↦ by simp
    simp_rw [hc]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h11 : (∑ k : Fin m, ∑ l : Fin n, discreteCellMass Ctilde k l *
      (if k = i then t else 0) * (if l = j then s else 0)) =
      t * s * discreteCellMass Ctilde i j := by
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  have hdecomp : (∑ k : Fin m, ∑ l : Fin n,
      discreteCellMass Ctilde k l * (P.cellCov k u : ℝ) * (Q.cellCov l v : ℝ)) =
      (∑ k : Fin m, ∑ l : Fin n, discreteCellMass Ctilde k l *
        (if (k : ℕ) < (i : ℕ) then (1 : ℝ) else 0) *
        (if (l : ℕ) < (j : ℕ) then (1 : ℝ) else 0)) +
      (∑ k : Fin m, ∑ l : Fin n, discreteCellMass Ctilde k l *
        (if k = i then t else 0) * (if (l : ℕ) < (j : ℕ) then (1 : ℝ) else 0)) +
      (∑ k : Fin m, ∑ l : Fin n, discreteCellMass Ctilde k l *
        (if (k : ℕ) < (i : ℕ) then (1 : ℝ) else 0) * (if l = j then s else 0)) +
      (∑ k : Fin m, ∑ l : Fin n, discreteCellMass Ctilde k l *
        (if k = i then t else 0) * (if l = j then s else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hP k, hQ l]; ring
  rw [hdecomp, h00, h10, h01, h11]
  dsimp only [discreteCellMass]
  ring

/-- Predicate asserting that `A : Copula` is a **checkerboard copula with splitting points
`P × Q`**, meaning `A` equals the bilinear checkerboard extension of its restriction
`A|_{P × Q}`. -/
def IsCheckerboardOn (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) : Prop :=
  A = checkerboardExtend P Q (fun i j ↦ A (P.pts i) (Q.pts j)) (IsDiscreteCopula.of_copula P Q A)

/-- Definitional characterization of `IsCheckerboardOn`. -/
theorem isCheckerboardOn_def (A : Copula) {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) :
    IsCheckerboardOn A P Q ↔
      A = checkerboardExtend P Q (fun i j ↦ A (P.pts i) (Q.pts j))
        (IsDiscreteCopula.of_copula P Q A) :=
  Iff.rfl

/-- Every `checkerboardExtend` is a checkerboard copula on `P × Q`. -/
theorem isCheckerboardOn_checkerboardExtend {m n : ℕ} (P : StrictUnitPartition m)
    (Q : StrictUnitPartition n) (Ctilde : Fin (m + 1) → Fin (n + 1) → ℝ)
    (hC : IsDiscreteCopula P Q Ctilde) :
    IsCheckerboardOn (checkerboardExtend P Q Ctilde hC) P Q := by
  rw [isCheckerboardOn_def]
  ext u v
  simp_rw [checkerboardExtend_pts]

/-- Pointwise mass-weighted cell expansion for any checkerboard copula on `P × Q`. -/
theorem IsCheckerboardOn.apply_eq_sum {A : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) (u v : unitInterval) :
    A u v = ∑ i : Fin m, ∑ j : Fin n,
      A.rectVol (P.pts i.castSucc) (P.pts i.succ) (Q.pts j.castSucc) (Q.pts j.succ) *
        (P.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) := by
  conv_lhs => rw [hA]
  simp only [checkerboardExtend_apply, checkerboardExtendFun_def, discreteCellMass,
    Copula.rectVol_def]

/-- Characterization of `IsCheckerboardOn` via `eq:CB` bilinear interpolation on every cell. -/
theorem isCheckerboardOn_iff_bilinear {A : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} :
    IsCheckerboardOn A P Q ↔
      ∀ (i : Fin m) (j : Fin n) {u v : unitInterval},
        P.pts i.castSucc ≤ u → u ≤ P.pts i.succ →
        Q.pts j.castSucc ≤ v → v ≤ Q.pts j.succ →
        let t : ℝ := ((u : ℝ) - P.pts i.castSucc) / P.pieceLen i
        let s : ℝ := ((v : ℝ) - Q.pts j.castSucc) / Q.pieceLen j
        A u v =
          (1 - t) * (1 - s) * A (P.pts i.castSucc) (Q.pts j.castSucc) +
            t * (1 - s) * A (P.pts i.succ) (Q.pts j.castSucc) +
            (1 - t) * s * A (P.pts i.castSucc) (Q.pts j.succ) +
            t * s * A (P.pts i.succ) (Q.pts j.succ) := by
  refine ⟨fun hA i j u v hu1 hu2 hv1 hv2 ↦ ?_, fun hbil ↦ ?_⟩
  · intro t s
    conv_lhs => rw [hA]
    exact checkerboardExtend_eq_bilinear P Q (fun p q ↦ A (P.pts p) (Q.pts q))
      (IsDiscreteCopula.of_copula P Q A) hu1 hu2 hv1 hv2
  · rw [isCheckerboardOn_def]
    ext u v
    obtain ⟨i, hu1, hu2⟩ := P.exists_mem_Icc_pts u
    obtain ⟨j, hv1, hv2⟩ := Q.exists_mem_Icc_pts v
    rw [hbil i j hu1 hu2 hv1 hv2]
    exact (checkerboardExtend_eq_bilinear P Q (fun p q ↦ A (P.pts p) (Q.pts q))
      (IsDiscreteCopula.of_copula P Q A) hu1 hu2 hv1 hv2).symm

/-- Transposing a checkerboard copula on `P × Q` yields a checkerboard copula on `Q × P`. -/
theorem IsCheckerboardOn.swap {A : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A P Q) :
    IsCheckerboardOn A.swap Q P := by
  rw [isCheckerboardOn_def]
  ext u v
  rw [Copula.swap_apply, hA.apply_eq_sum]
  simp only [checkerboardExtend_apply, checkerboardExtendFun_def, discreteCellMass,
    Copula.swap_apply, Copula.rectVol_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The independence copula `Copula.indep` is a checkerboard copula on every strict mesh `P × Q`. -/
theorem isCheckerboardOn_indep {m n : ℕ} (P : StrictUnitPartition m) (Q : StrictUnitPartition n) :
    IsCheckerboardOn Copula.indep P Q := by
  rw [isCheckerboardOn_def]
  ext u v
  simp only [Copula.indep_apply, checkerboardExtend_apply, checkerboardExtendFun_def,
    discreteCellMass]
  have hterm (i : Fin m) (j : Fin n) :
      ((P.pts i.succ : ℝ) * Q.pts j.succ - (P.pts i.succ : ℝ) * Q.pts j.castSucc -
        (P.pts i.castSucc : ℝ) * Q.pts j.succ + (P.pts i.castSucc : ℝ) * Q.pts j.castSucc) *
        (P.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) =
      (P.pieceLen i * (P.cellCov i u : ℝ)) * (Q.pieceLen j * (Q.cellCov j v : ℝ)) := by
    rw [UnitPartition.pieceLen_apply, UnitPartition.pieceLen_apply]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [P.sum_pieceLen_mul_cellCov, Q.sum_pieceLen_mul_cellCov]

end DiscreteAndCheckerboard

end Papers.arxiv_2610_13846
