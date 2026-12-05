module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.ArithmeticModel

import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint Multi-Scale Shells and Overlap Concentration (`lem:chazellesLemma`)

Implements the geometric shell family `chazelleShell`, coordinatewise-maximum overlap boxes
`genOverlapBox`, deterministic hit/overlap counting bound, expected overlap cancellation, and
negative-covariance second-moment concentration for `hitCount`.

## Main definitions

* `shellExp`, `shellExpSum`, `chazelleShell`, `genMaxCoord`, `genOverlapBox`, `shellGap`.
* `hitCount`, `overlapCount`.

## Main results

* `hitCount_le_queryCost_add_overlapCount`, `lintegral_overlapCount_le`, `measure_hitCount_low_le`.
-/

public section

namespace Papers.arxiv_2603_11898

open MeasureTheory
open scoped ENNReal

/-! ### Pairwise-disjoint multi-scale geometric shells (`d = k + 2 ≥ 2`) -/

/-- Exponent `j r + 1 ≥ 1` on axis `r : Fin (k + 1)`. -/
@[expose] public def shellExp {k M : ℕ} (j : Fin (k + 1) → Fin M) (r : Fin (k + 1)) : ℕ :=
  (j r : ℕ) + 1

/-- Sum of axis exponents `∑ r, (j r + 1)` determining the `d`-th shell side length. -/
@[expose] public def shellExpSum {k M : ℕ} (j : Fin (k + 1) → Fin M) : ℕ :=
  ∑ r : Fin (k + 1), shellExp j r

/-- The multi-scale geometric shell `D_j(q) ⊆ (-∞, q]` around query `q ∈ ℝ^{k+2}`. -/
@[expose] public noncomputable def chazelleShell {k M : ℕ} (B V₀ : ℝ) (q : Fin (k + 2) → ℝ)
    (j : Fin (k + 1) → Fin M) : Set (Fin (k + 2) → ℝ) :=
  Set.pi Set.univ fun r : Fin (k + 2) ↦
    Fin.lastCases
      (Set.Ioc (q (Fin.last (k + 1)) - V₀ * B ^ shellExpSum j) (q (Fin.last (k + 1))))
      (fun r' : Fin (k + 1) ↦
        Set.Ioc (q r'.castSucc - B⁻¹ ^ shellExp j r')
          (q r'.castSucc - B⁻¹ ^ (shellExp j r' + 1)))
      r

/-- Coordinate-box characterization of `chazelleShell`. -/
public theorem chazelleShell_eq_pi {k M : ℕ} (B V₀ : ℝ) (q : Fin (k + 2) → ℝ)
    (j : Fin (k + 1) → Fin M) :
    chazelleShell B V₀ q j =
      Set.pi Set.univ fun r : Fin (k + 2) ↦
        Fin.lastCases
          (Set.Ioc (q (Fin.last (k + 1)) - V₀ * B ^ shellExpSum j) (q (Fin.last (k + 1))))
          (fun r' : Fin (k + 1) ↦
            Set.Ioc (q r'.castSucc - B⁻¹ ^ shellExp j r')
              (q r'.castSucc - B⁻¹ ^ (shellExp j r' + 1)))
          r := rfl

private theorem measurableSet_chazelleShell {k M : ℕ} (B V₀ : ℝ) (q : Fin (k + 2) → ℝ)
    (j : Fin (k + 1) → Fin M) : MeasurableSet (chazelleShell B V₀ q j) := by
  apply MeasurableSet.univ_pi
  intro r
  cases r using Fin.lastCases with
  | last => simp only [Fin.lastCases_last]; exact measurableSet_Ioc
  | cast r' => simp only [Fin.lastCases_castSucc]; exact measurableSet_Ioc

private theorem chazelleShell_subset_dom {k M : ℕ} {B V₀ : ℝ} (hB : 1 ≤ B)
    (q : Fin (k + 2) → ℝ) (j : Fin (k + 1) → Fin M) {x : Fin (k + 2) → ℝ}
    (hx : x ∈ chazelleShell B V₀ q j) : ∀ r : Fin (k + 2), x r ≤ q r := by
  intro r
  have hr := hx r trivial
  cases r using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last] at hr
    exact hr.2
  | cast r' =>
    simp only [Fin.lastCases_castSucc] at hr
    have hnn : (0 : ℝ) ≤ B⁻¹ ^ (shellExp j r' + 1) := by positivity
    linarith [hr.2]

private theorem chazelleShell_disjoint {k M : ℕ} {B V₀ : ℝ} (hB : 1 < B)
    (q : Fin (k + 2) → ℝ) {j j' : Fin (k + 1) → Fin M} (hne : j ≠ j') :
    Disjoint (chazelleShell B V₀ q j) (chazelleShell B V₀ q j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hex : ∃ r : Fin (k + 1), j r ≠ j' r := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨r, hr⟩ := hex
  have h1 := hx r.castSucc trivial
  have h2 := hx' r.castSucc trivial
  simp only [Fin.lastCases_castSucc] at h1 h2
  have hBinv_pos : 0 < B⁻¹ := inv_pos.mpr (by linarith)
  have hBinv_lt1 : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with hlt | hgt
  · have hexp : shellExp j r + 1 ≤ shellExp j' r := by dsimp only [shellExp]; omega
    have hpow : B⁻¹ ^ shellExp j' r ≤ B⁻¹ ^ (shellExp j r + 1) :=
      pow_le_pow_of_le_one (le_of_lt hBinv_pos) (le_of_lt hBinv_lt1) hexp
    linarith [h1.2, h2.1]
  · have hexp : shellExp j' r + 1 ≤ shellExp j r := by dsimp only [shellExp]; omega
    have hpow : B⁻¹ ^ shellExp j r ≤ B⁻¹ ^ (shellExp j' r + 1) :=
      pow_le_pow_of_le_one (le_of_lt hBinv_pos) (le_of_lt hBinv_lt1) hexp
    linarith [h2.2, h1.1]

private theorem chazelleShell_measure {k M : ℕ} {B V₀ η : ℝ} (hB : 1 < B) (hV₀ : 0 < V₀)
    (hBη : B⁻¹ ≤ η) (hVη : V₀ * B ^ ((k + 1) * M) ≤ η)
    {q : Fin (k + 2) → ℝ} (hq_lo : ∀ r, η ≤ q r) (hq_hi : ∀ r, q r ≤ 1)
    (j : Fin (k + 1) → Fin M) :
    unitCubeMeasure (k + 2) (chazelleShell B V₀ q j) =
      ENNReal.ofReal (V₀ * (1 - B⁻¹) ^ (k + 1)) := by
  have hB_pos : 0 < B := by linarith
  have hBinv_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
  have hBinv_le1 : B⁻¹ ≤ 1 := le_of_lt (inv_lt_one_of_one_lt₀ hB)
  have hsum_le : shellExpSum j ≤ (k + 1) * M := by
    calc shellExpSum j = ∑ r : Fin (k + 1), ((j r : ℕ) + 1) := rfl
      _ ≤ ∑ _r : Fin (k + 1), M := Finset.sum_le_sum fun r _ ↦ Nat.succ_le_of_lt (j r).isLt
      _ = (k + 1) * M := by simp
  let a : Fin (k + 2) → ℝ := Fin.lastCases
    (q (Fin.last (k + 1)) - V₀ * B ^ shellExpSum j)
    (fun r' ↦ q r'.castSucc - B⁻¹ ^ shellExp j r')
  let b : Fin (k + 2) → ℝ := Fin.lastCases
    (q (Fin.last (k + 1)))
    (fun r' ↦ q r'.castSucc - B⁻¹ ^ (shellExp j r' + 1))
  have hpi : chazelleShell B V₀ q j = Set.pi Set.univ fun r ↦ Set.Ioc (a r) (b r) := by
    ext x; simp only [chazelleShell, Set.mem_univ_pi, a, b]
    apply forall_congr'; intro r
    refine Fin.lastCases ?_ ?_ r <;> simp
  rw [hpi, unitCubeMeasure_pi_Ioc]
  · congr 1
    rw [Fin.prod_univ_castSucc]
    have hlast : b (Fin.last (k + 1)) - a (Fin.last (k + 1)) = V₀ * B ^ shellExpSum j := by
      simp only [a, b, Fin.lastCases_last]; ring
    rw [hlast]
    have hpref : ∀ r' : Fin (k + 1),
        b r'.castSucc - a r'.castSucc = B⁻¹ ^ shellExp j r' * (1 - B⁻¹) := by
      intro r'
      simp only [a, b, Fin.lastCases_castSucc, pow_succ]; ring
    simp_rw [hpref, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_pow : (∏ r' : Fin (k + 1), B⁻¹ ^ shellExp j r') = B⁻¹ ^ shellExpSum j := by
      rw [Finset.prod_pow_eq_pow_sum]; rfl
    rw [hprod_pow]
    have hcancel : B⁻¹ ^ shellExpSum j * B ^ shellExpSum j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hB_pos), one_pow]
    calc B⁻¹ ^ shellExpSum j * (1 - B⁻¹) ^ (k + 1) * (V₀ * B ^ shellExpSum j)
        = V₀ * (B⁻¹ ^ shellExpSum j * B ^ shellExpSum j) * (1 - B⁻¹) ^ (k + 1) := by ring
      _ = V₀ * (1 - B⁻¹) ^ (k + 1) := by rw [hcancel, mul_one]
  · intro r
    refine Fin.lastCases ?_ ?_ r
    · simp only [a, Fin.lastCases_last]
      have hpow : B ^ shellExpSum j ≤ B ^ ((k + 1) * M) :=
        pow_le_pow_right₀ (le_of_lt hB) hsum_le
      have hle : V₀ * B ^ shellExpSum j ≤ η :=
        le_trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hV₀)) hVη
      linarith [hq_lo (Fin.last (k + 1))]
    · intro r'
      simp only [a, Fin.lastCases_castSucc]
      have hge1 : 1 ≤ shellExp j r' := Nat.succ_pos _
      have hpow : B⁻¹ ^ shellExp j r' ≤ B⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (le_of_lt hBinv_pos) hBinv_le1 hge1
      rw [pow_one] at hpow
      linarith [hq_lo r'.castSucc]
  · intro r
    refine Fin.lastCases ?_ ?_ r
    · simp only [a, b, Fin.lastCases_last]
      have : 0 ≤ V₀ * B ^ shellExpSum j := by positivity
      linarith
    · intro r'
      simp only [a, b, Fin.lastCases_castSucc]
      have hpow : B⁻¹ ^ (shellExp j r' + 1) ≤ B⁻¹ ^ shellExp j r' :=
        pow_le_pow_of_le_one (le_of_lt hBinv_pos) hBinv_le1 (Nat.le_succ _)
      linarith
  · intro r
    refine Fin.lastCases ?_ ?_ r
    · simp only [b, Fin.lastCases_last]; exact hq_hi _
    · intro r'
      simp only [b, Fin.lastCases_castSucc]
      have hnn : 0 ≤ B⁻¹ ^ (shellExp j r' + 1) := by positivity
      linarith [hq_hi r'.castSucc]

/-! ### Generator overlap boxes and geometric sum cancellation -/

/-- Coordinatewise maximum of a nonempty generator `G` of points in `P`. -/
@[expose] public noncomputable def genMaxCoord {d n : ℕ} (P : Fin n → (Fin d → ℝ))
    (G : Finset (Fin n)) (hG : G.Nonempty) (r : Fin d) : ℝ :=
  G.sup' hG (fun i ↦ P i r)

/-- Overlap box `R_j(G)` containing every query `q` for which `G ⊆ domSet P q` and `G` meets
`chazelleShell B V₀ q j`. Depends only on `genMaxCoord P G` (independent of `|G|`). -/
@[expose] public noncomputable def genOverlapBox {k M n : ℕ} (B V₀ : ℝ)
    (P : Fin n → (Fin (k + 2) → ℝ)) (G : Finset (Fin n)) (hG : G.Nonempty)
    (j : Fin (k + 1) → Fin M) : Set (Fin (k + 2) → ℝ) :=
  Set.pi Set.univ fun r : Fin (k + 2) ↦
    Fin.lastCases
      (Set.Ico (genMaxCoord P G hG (Fin.last (k + 1)))
        (genMaxCoord P G hG (Fin.last (k + 1)) + V₀ * B ^ shellExpSum j))
      (fun r' : Fin (k + 1) ↦
        Set.Ico (genMaxCoord P G hG r'.castSucc)
          (genMaxCoord P G hG r'.castSucc + B⁻¹ ^ shellExp j r'))
      r

private theorem measurableSet_genOverlapBox {k M n : ℕ} (B V₀ : ℝ)
    (P : Fin n → (Fin (k + 2) → ℝ)) (G : Finset (Fin n)) (hG : G.Nonempty)
    (j : Fin (k + 1) → Fin M) : MeasurableSet (genOverlapBox B V₀ P G hG j) := by
  apply MeasurableSet.univ_pi
  intro r
  cases r using Fin.lastCases with
  | last => simp only [Fin.lastCases_last]; exact measurableSet_Ico
  | cast r' => simp only [Fin.lastCases_castSucc]; exact measurableSet_Ico

private theorem mem_genOverlapBox_of_hit {k M n : ℕ} (B V₀ : ℝ)
    (P : Fin n → (Fin (k + 2) → ℝ)) (G : Finset (Fin n)) (hG : G.Nonempty)
    (q : Fin (k + 2) → ℝ) (j : Fin (k + 1) → Fin M)
    (hsub : G ⊆ domSet P q) {i : Fin n} (hiG : i ∈ G) (hish : P i ∈ chazelleShell B V₀ q j) :
    q ∈ genOverlapBox B V₀ P G hG j := by
  intro r _
  have hmax_le_q : genMaxCoord P G hG r ≤ q r :=
    Finset.sup'_le hG _ fun i' hi' ↦ (Finset.mem_filter.mp (hsub hi')).2 r
  have hpi_le_max : P i r ≤ genMaxCoord P G hG r :=
    Finset.le_sup' (fun i' ↦ P i' r) hiG
  have hsh := hish r trivial
  cases r using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last] at hsh ⊢
    exact ⟨hmax_le_q, by linarith [hsh.1]⟩
  | cast r' =>
    simp only [Fin.lastCases_castSucc] at hsh ⊢
    exact ⟨hmax_le_q, by linarith [hsh.1]⟩

/-- Scale gap `e(j, j') = ∑ max(j_r, j'_r) - min(∑ j_r, ∑ j'_r)` between two shell indices. -/
@[expose] public def shellGap {k M : ℕ} (j j' : Fin (k + 1) → Fin M) : ℕ :=
  (∑ r : Fin (k + 1), max (shellExp j r) (shellExp j' r)) - min (shellExpSum j) (shellExpSum j')

private theorem shellGap_double_ge_dist {k M : ℕ} (j j' : Fin (k + 1) → Fin M) :
    ∑ r : Fin (k + 1), Nat.dist (j r : ℕ) (j' r : ℕ) ≤ 2 * shellGap j j' := by
  have hmax_ge_l : shellExpSum j ≤ ∑ r : Fin (k + 1), max (shellExp j r) (shellExp j' r) :=
    Finset.sum_le_sum fun r _ ↦ le_max_left _ _
  have hmax_ge_r : shellExpSum j' ≤ ∑ r : Fin (k + 1), max (shellExp j r) (shellExp j' r) :=
    Finset.sum_le_sum fun r _ ↦ le_max_right _ _
  have hdist_eq : ∀ r : Fin (k + 1),
      Nat.dist (j r : ℕ) (j' r : ℕ) =
        2 * max (shellExp j r) (shellExp j' r) - (shellExp j r + shellExp j' r) := by
    intro r
    simp only [Nat.dist, shellExp]
    omega
  have hsum_le : ∀ r : Fin (k + 1),
      shellExp j r + shellExp j' r ≤ 2 * max (shellExp j r) (shellExp j' r) := fun r ↦ by omega
  have hdist_sum : ∑ r : Fin (k + 1), Nat.dist (j r : ℕ) (j' r : ℕ) +
      (shellExpSum j + shellExpSum j') =
      2 * ∑ r : Fin (k + 1), max (shellExp j r) (shellExp j' r) := by
    rw [Finset.mul_sum, shellExpSum, shellExpSum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [hdist_eq r]
    exact Nat.sub_add_cancel (hsum_le r)
  have hmin_le : 2 * min (shellExpSum j) (shellExpSum j') ≤ shellExpSum j + shellExpSum j' := by
    omega
  have hmin_le_max : min (shellExpSum j) (shellExpSum j') ≤
      ∑ r : Fin (k + 1), max (shellExp j r) (shellExp j' r) :=
    le_trans (min_le_left _ _) hmax_ge_l
  unfold shellGap
  omega

private theorem genOverlapBox_inter_measure_le {k M n : ℕ} {B V₀ : ℝ} (hB : 1 < B) (hV₀ : 0 < V₀)
    (P : Fin n → (Fin (k + 2) → ℝ)) (G : Finset (Fin n)) (hG : G.Nonempty)
    (j j' : Fin (k + 1) → Fin M) :
    unitCubeMeasure (k + 2) (genOverlapBox B V₀ P G hG j ∩ genOverlapBox B V₀ P G hG j') ≤
      ENNReal.ofReal (V₀ * B⁻¹ ^ shellGap j j') := by
  have hB_pos : 0 < B := by linarith
  have hBinv_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
  have hBinv_le1 : B⁻¹ ≤ 1 := le_of_lt (inv_lt_one_of_one_lt₀ hB)
  let c : Fin (k + 2) → ℝ := genMaxCoord P G hG
  let w : Fin (k + 2) → ℝ := Fin.lastCases
    (V₀ * B ^ min (shellExpSum j) (shellExpSum j'))
    (fun r' ↦ B⁻¹ ^ max (shellExp j r') (shellExp j' r'))
  have hsub : genOverlapBox B V₀ P G hG j ∩ genOverlapBox B V₀ P G hG j' ⊆
      Set.pi Set.univ fun r ↦ Set.Ico (c r) (c r + w r) := by
    intro q ⟨hq1, hq2⟩ r _
    have h1 := hq1 r trivial
    have h2 := hq2 r trivial
    cases r using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, c, w] at h1 h2 ⊢
      refine ⟨h1.1, ?_⟩
      rcases le_total (shellExpSum j) (shellExpSum j') with hle | hle
      · rw [min_eq_left hle]; exact h1.2
      · rw [min_eq_right hle]; exact h2.2
    | cast r' =>
      simp only [Fin.lastCases_castSucc, c, w] at h1 h2 ⊢
      refine ⟨h1.1, ?_⟩
      rcases le_total (shellExp j r') (shellExp j' r') with hle | hle
      · rw [max_eq_right hle]; exact h2.2
      · rw [max_eq_left hle]; exact h1.2
  calc unitCubeMeasure (k + 2) (genOverlapBox B V₀ P G hG j ∩ genOverlapBox B V₀ P G hG j')
      ≤ unitCubeMeasure (k + 2) (Set.pi Set.univ fun r ↦ Set.Ico (c r) (c r + w r)) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (∏ r : Fin (k + 2), (c r + w r - c r)) := by
        apply unitCubeMeasure_pi_Ico_le
        intro r
        cases r using Fin.lastCases with
        | last =>
          simp only [w, Fin.lastCases_last, le_add_iff_nonneg_right]; positivity
        | cast r' =>
          simp only [w, Fin.lastCases_castSucc, le_add_iff_nonneg_right]; positivity
    _ = ENNReal.ofReal (V₀ * B⁻¹ ^ shellGap j j') := by
        congr 1
        simp_rw [add_sub_cancel_left]
        rw [Fin.prod_univ_castSucc]
        simp only [w, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [Finset.prod_pow_eq_pow_sum]
        set Smax := ∑ r' : Fin (k + 1), max (shellExp j r') (shellExp j' r')
        set Smin := min (shellExpSum j) (shellExpSum j')
        have hle : Smin ≤ Smax :=
          le_trans (min_le_left _ _) (Finset.sum_le_sum fun r _ ↦ le_max_left _ _)
        have hsplit : Smax = shellGap j j' + Smin := (Nat.sub_add_cancel hle).symm
        rw [hsplit, pow_add]
        have hcancel : B⁻¹ ^ Smin * B ^ Smin = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hB_pos), one_pow]
        calc B⁻¹ ^ shellGap j j' * B⁻¹ ^ Smin * (V₀ * B ^ Smin)
            = V₀ * B⁻¹ ^ shellGap j j' * (B⁻¹ ^ Smin * B ^ Smin) := by ring
          _ = V₀ * B⁻¹ ^ shellGap j j' := by rw [hcancel, mul_one]

/-- 1D geometric tail bound: `∑_{x : Fin M} ρ^{|x - c|} ≤ 1 + 4 * ρ` for `0 ≤ ρ ≤ 1/2`. -/
private theorem sum_fin_dist_pow_le {M : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (c : Fin M) : ∑ x : Fin M, ρ ^ Nat.dist (x : ℕ) (c : ℕ) ≤ 1 + 4 * ρ := by
  have hgeom : ∀ (N : ℕ), ∑ t ∈ Finset.range N, ρ ^ (t + 1) ≤ 2 * ρ := by
    intro N
    have h1 : (1 - ρ) * ∑ t ∈ Finset.range N, ρ ^ (t + 1) = ρ - ρ ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        rw [pow_succ (ρ) (m + 1)]; ring
    have hpow_nn : 0 ≤ ρ ^ (N + 1) := pow_nonneg hρ0 _
    have h1m : (1 / 2 : ℝ) ≤ 1 - ρ := by linarith
    have hmul : (1 / 2 : ℝ) * ∑ t ∈ Finset.range N, ρ ^ (t + 1) ≤ ρ := by
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N, ρ ^ (t + 1) :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ0 _
      have := mul_le_mul_of_nonneg_right h1m hsum_nn
      linarith
    linarith
  have hsplit : ∑ x : Fin M, ρ ^ Nat.dist (x : ℕ) (c : ℕ) =
      ρ ^ Nat.dist (c : ℕ) (c : ℕ) +
      ∑ x ∈ Finset.univ.filter (fun x : Fin M ↦ (x : ℕ) < (c : ℕ)),
        ρ ^ Nat.dist (x : ℕ) (c : ℕ) +
      ∑ x ∈ Finset.univ.filter (fun x : Fin M ↦ (c : ℕ) < (x : ℕ)),
        ρ ^ Nat.dist (x : ℕ) (c : ℕ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have hpart : Finset.univ.erase c =
        Finset.univ.filter (fun x : Fin M ↦ (x : ℕ) < (c : ℕ)) ∪
        Finset.univ.filter (fun x : Fin M ↦ (c : ℕ) < (x : ℕ)) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      constructor
      · intro hne
        exact lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
      · rintro (h | h) heq <;> subst heq <;> omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : Fin M ↦ (x : ℕ) < (c : ℕ)))
        (Finset.univ.filter (fun x : Fin M ↦ (c : ℕ) < (x : ℕ))) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    rw [hpart, Finset.sum_union hdisj, add_assoc]
  rw [hsplit, Nat.dist_self, pow_zero]
  have hlt_le : ∑ x ∈ Finset.univ.filter (fun x : Fin M ↦ (x : ℕ) < (c : ℕ)),
      ρ ^ Nat.dist (x : ℕ) (c : ℕ) ≤ ∑ t ∈ Finset.range (c : ℕ), ρ ^ (t + 1) := by
    let sL := Finset.univ.filter (fun x : Fin M ↦ (x : ℕ) < (c : ℕ))
    let fL : Fin M → ℕ := fun x ↦ (c : ℕ) - (x : ℕ) - 1
    have hfL_inj : Set.InjOn fL (sL : Set (Fin M)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, sL, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      dsimp only [fL] at hxy
      exact Fin.ext (by omega)
    have hfL_sub : sL.image fL ⊆ Finset.range (c : ℕ) := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_range, fL]; omega
    have hEq : ∑ x ∈ sL, ρ ^ Nat.dist (x : ℕ) (c : ℕ) = ∑ t ∈ sL.image fL, ρ ^ (t + 1) := by
      rw [Finset.sum_image hfL_inj]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [sL, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      congr 1; simp only [Nat.dist, fL]; omega
    rw [hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hfL_sub fun _ _ _ ↦ pow_nonneg hρ0 _
  have hgt_le : ∑ x ∈ Finset.univ.filter (fun x : Fin M ↦ (c : ℕ) < (x : ℕ)),
      ρ ^ Nat.dist (x : ℕ) (c : ℕ) ≤ ∑ t ∈ Finset.range M, ρ ^ (t + 1) := by
    let sR := Finset.univ.filter (fun x : Fin M ↦ (c : ℕ) < (x : ℕ))
    let fR : Fin M → ℕ := fun x ↦ (x : ℕ) - (c : ℕ) - 1
    have hfR_inj : Set.InjOn fR (sR : Set (Fin M)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, sR, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      dsimp only [fR] at hxy
      exact Fin.ext (by omega)
    have hfR_sub : sR.image fR ⊆ Finset.range M := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_range, fR]; have := x.isLt; omega
    have hEq : ∑ x ∈ sR, ρ ^ Nat.dist (x : ℕ) (c : ℕ) = ∑ t ∈ sR.image fR, ρ ^ (t + 1) := by
      rw [Finset.sum_image hfR_inj]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [sR, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      congr 1; simp only [Nat.dist, fR]; omega
    rw [hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hfR_sub fun _ _ _ ↦ pow_nonneg hρ0 _
  linarith [hgeom (c : ℕ), hgeom M]

/-- Multi-dimensional overlap sum cancellation over `j' ≠ j` in the index cube `(Fin M)^{k+1}`. -/
private theorem sum_shellGap_offdiag_le {k M : ℕ} {B : ℝ} (hB : 16 ≤ B)
    (j : Fin (k + 1) → Fin M) :
    ∑ j' ∈ Finset.univ.erase j, B⁻¹ ^ shellGap j j' ≤
      4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B := by
  have hB_pos : 0 < B := by linarith
  have hsq_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hsq_ge4 : 4 ≤ Real.sqrt B := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hB
  set ρ := (Real.sqrt B)⁻¹
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ_le_quarter : ρ ≤ 1 / 4 := by
    dsimp only [ρ]
    rw [inv_le_comm₀ hsq_pos (by norm_num)]
    linarith
  have hρ_sq : ρ ^ 2 = B⁻¹ := by
    dsimp only [ρ]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hB_pos)]
  have hterm : ∀ j' : Fin (k + 1) → Fin M,
      B⁻¹ ^ shellGap j j' ≤ ∏ r : Fin (k + 1), ρ ^ Nat.dist (j' r : ℕ) (j r : ℕ) := by
    intro j'
    rw [← hρ_sq, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    have hdist_le : ∑ r : Fin (k + 1), Nat.dist (j' r : ℕ) (j r : ℕ) ≤ 2 * shellGap j j' := by
      have hsym : ∑ r : Fin (k + 1), Nat.dist (j' r : ℕ) (j r : ℕ) =
          ∑ r : Fin (k + 1), Nat.dist (j r : ℕ) (j' r : ℕ) :=
        Finset.sum_congr rfl fun r _ ↦ Nat.dist_comm _ _
      rw [hsym]; exact shellGap_double_ge_dist j j'
    exact pow_le_pow_of_le_one hρ0 (by linarith) hdist_le
  have hall : 1 + ∑ j' ∈ Finset.univ.erase j, B⁻¹ ^ shellGap j j' ≤
      (1 + 4 * ρ) ^ (k + 1) := by
    have h1 : 1 + ∑ j' ∈ Finset.univ.erase j, B⁻¹ ^ shellGap j j' ≤
        ∑ j' : Fin (k + 1) → Fin M, ∏ r : Fin (k + 1), ρ ^ Nat.dist (j' r : ℕ) (j r : ℕ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hself : (∏ r : Fin (k + 1), ρ ^ Nat.dist (j r : ℕ) (j r : ℕ)) = 1 := by
        simp [Nat.dist_self]
      rw [hself]
      exact add_le_add le_rfl (Finset.sum_le_sum fun j' _ ↦ hterm j')
    have hprod_sum :
        ∑ j' : Fin (k + 1) → Fin M, ∏ r : Fin (k + 1), ρ ^ Nat.dist (j' r : ℕ) (j r : ℕ) =
        ∏ r : Fin (k + 1), ∑ x : Fin M, ρ ^ Nat.dist (x : ℕ) (j r : ℕ) := by
      exact (Fintype.prod_sum fun (r : Fin (k + 1)) (x : Fin M) ↦
        ρ ^ Nat.dist (x : ℕ) (j r : ℕ)).symm
    have hprod_le :
        (∏ r : Fin (k + 1), ∑ x : Fin M, ρ ^ Nat.dist (x : ℕ) (j r : ℕ)) ≤
        (1 + 4 * ρ) ^ (k + 1) := by
      calc ∏ r : Fin (k + 1), ∑ x : Fin M, ρ ^ Nat.dist (x : ℕ) (j r : ℕ)
          ≤ ∏ _r : Fin (k + 1), (1 + 4 * ρ) :=
            Finset.prod_le_prod₀
              (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ0 _)
              (fun r _ ↦ sum_fin_dist_pow_le hρ0 (by linarith) (j r))
        _ = (1 + 4 * ρ) ^ (k + 1) := by simp
    linarith
  -- `(1 + x)^{k + 1} - 1 ≤ (k + 1) * x * 5^k` for `0 ≤ x ≤ 1`.
  have hpow_diff : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 →
      (1 + x) ^ n - 1 ≤ (n : ℝ) * x * (5 : ℝ) ^ (n - 1) := by
    intro n x hx0 hx1
    induction n with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        have h1 : (1 + x) ^ (m' + 2) - 1 = (1 + x) * ((1 + x) ^ (m' + 1) - 1) + x := by
          rw [pow_succ']; ring
        have hle2 : 1 + x ≤ 2 := by linarith
        have hih_nn : 0 ≤ (1 + x) ^ (m' + 1) - 1 := by
          have : 1 ≤ (1 + x) ^ (m' + 1) := one_le_pow₀ (by linarith)
          linarith
        have hstep := mul_le_mul hle2 ih hih_nn (by norm_num)
        have h5ge1 : (1 : ℝ) ≤ (5 : ℝ) ^ m' := one_le_pow₀ (by norm_num)
        have h5 : 2 * ((m' + 1 : ℕ) : ℝ) * x * (5 : ℝ) ^ m' + x ≤
            ((m' + 2 : ℕ) : ℝ) * x * (5 : ℝ) ^ (m' + 1) := by
          have hc1 : ((m' + 2 : ℕ) : ℝ) = ((m' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          have hc2 : (5 : ℝ) ^ (m' + 1) = 5 * (5 : ℝ) ^ m' := pow_succ' 5 m'
          rw [hc1, hc2]
          have hm_nn : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        linarith
  have h4ρ0 : 0 ≤ 4 * ρ := by positivity
  have h4ρ1 : 4 * ρ ≤ 1 := by linarith
  have hdiff := hpow_diff (k + 1) h4ρ0 h4ρ1
  simp only [Nat.add_sub_cancel] at hdiff
  have hrhs : ((k + 1 : ℕ) : ℝ) * (4 * ρ) * (5 : ℝ) ^ k =
      4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B := by
    dsimp only [ρ]; field_simp
  linarith

/-! ### Deterministic hit/overlap bound and expectation estimates -/

/-- Number of shells `D_j(q)` containing at least one point of `P`. -/
@[expose] public noncomputable def hitCount {k M n : ℕ} (B V₀ : ℝ)
    (P : Fin n → (Fin (k + 2) → ℝ)) (q : Fin (k + 2) → ℝ) : ℕ :=
  (@Finset.filter _ (fun j : Fin (k + 1) → Fin M ↦
    ∃ i : Fin n, P i ∈ chazelleShell B V₀ q j) (Classical.decPred _) Finset.univ).card

/-- Cardinality formula for `hitCount`. -/
public theorem hitCount_eq_card {k M n : ℕ} (B V₀ : ℝ)
    (P : Fin n → (Fin (k + 2) → ℝ)) (q : Fin (k + 2) → ℝ)
    [DecidablePred fun j : Fin (k + 1) → Fin M ↦ ∃ i : Fin n, P i ∈ chazelleShell B V₀ q j] :
    hitCount (M := M) B V₀ P q =
      (Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦
        ∃ i : Fin n, P i ∈ chazelleShell B V₀ q j).card := by
  unfold hitCount; congr 1; ext j; simp

/-- Excess multi-shell overlap count `∑_{G ∈ Γ} (N(G, q) - 1)_+`. -/
@[expose] public noncomputable def overlapCount {k M n : ℕ} {S : Type*} [AddCommSemigroup S]
    (B V₀ : ℝ) (P : Fin n → (Fin (k + 2) → ℝ)) (Γ : StorageScheme P S)
    (q : Fin (k + 2) → ℝ) : ℕ :=
  ∑ G ∈ Γ.generators,
    ((@Finset.filter _ (fun j : Fin (k + 1) → Fin M ↦
      G ⊆ domSet P q ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q j)
      (Classical.decPred _) Finset.univ).card - 1)

/-- Sum formula for `overlapCount`. -/
public theorem overlapCount_eq_sum {k M n : ℕ} {S : Type*} [AddCommSemigroup S]
    (B V₀ : ℝ) (P : Fin n → (Fin (k + 2) → ℝ)) (Γ : StorageScheme P S)
    (q : Fin (k + 2) → ℝ)
    [∀ G : Finset (Fin n), DecidablePred fun j : Fin (k + 1) → Fin M ↦
      G ⊆ domSet P q ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q j] :
    overlapCount (M := M) B V₀ P Γ q =
      ∑ G ∈ Γ.generators,
        ((Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦
          G ⊆ domSet P q ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q j).card - 1) := by
  unfold overlapCount
  apply Finset.sum_congr rfl; intro G _
  congr 2; ext j; simp

/-- Deterministic Chazelle counting inequality:
`hitCount B V₀ P q ≤ queryCost P Γ q + overlapCount B V₀ P Γ q`. -/
public theorem hitCount_le_queryCost_add_overlapCount {k M n : ℕ} {S : Type*}
    [AddCommSemigroup S] (hfaith : IsFaithfulSemigroup S) {B V₀ : ℝ} (hB : 1 ≤ B)
    (P : Fin n → (Fin (k + 2) → ℝ)) (Γ : StorageScheme P S) (q : Fin (k + 2) → ℝ) :
    hitCount (M := M) B V₀ P q ≤ queryCost P Γ q + overlapCount (M := M) B V₀ P Γ q := by
  classical
  by_cases hdom : (domSet P q).Nonempty
  · obtain ⟨F, hFsub, hFcard, hFbi, _⟩ := queryCost_spec_of_faithful hfaith P Γ q hdom
    let Jhit := Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦
      ∃ i : Fin n, P i ∈ chazelleShell B V₀ q j
    let Nset : Finset (Fin n) → Finset (Fin (k + 1) → Fin M) := fun G ↦
      Finset.univ.filter fun j ↦ G ⊆ domSet P q ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q j
    have hcover : Jhit ⊆ F.biUnion Nset := by
      intro j hj
      obtain ⟨i, hish⟩ := (Finset.mem_filter.mp hj).2
      have hi_dom : i ∈ domSet P q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, chazelleShell_subset_dom hB q j hish⟩
      rw [← hFbi] at hi_dom
      obtain ⟨G, hGF, hiG⟩ := Finset.mem_biUnion.mp hi_dom
      have hG_sub : G ⊆ domSet P q := by
        intro i' hi'; rw [← hFbi]; exact Finset.mem_biUnion.mpr ⟨G, hGF, hi'⟩
      exact Finset.mem_biUnion.mpr
        ⟨G, hGF, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hG_sub, i, hiG, hish⟩⟩
    have hcard_le : Jhit.card ≤ ∑ G ∈ F, (Nset G).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have hstep : ∑ G ∈ F, (Nset G).card ≤ F.card + ∑ G ∈ F, ((Nset G).card - 1) := by
      calc ∑ G ∈ F, (Nset G).card
          ≤ ∑ G ∈ F, (1 + ((Nset G).card - 1)) :=
            Finset.sum_le_sum fun G _ ↦ by omega
        _ = F.card + ∑ G ∈ F, ((Nset G).card - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hsub_sum : ∑ G ∈ F, ((Nset G).card - 1) ≤ ∑ G ∈ Γ.generators, ((Nset G).card - 1) :=
      Finset.sum_le_sum_of_subset hFsub
    have hhit_eq : hitCount (M := M) B V₀ P q = Jhit.card := by
      unfold hitCount; congr 1; ext j; simp [Jhit]
    have hov_eq : overlapCount (M := M) B V₀ P Γ q = ∑ G ∈ Γ.generators, ((Nset G).card - 1) := by
      unfold overlapCount
      apply Finset.sum_congr rfl; intro G _
      congr 2; ext j; simp [Nset]
    rw [hhit_eq, hov_eq, ← hFcard]
    exact le_trans hcard_le (le_trans hstep (Nat.add_le_add_left hsub_sum F.card))
  · have hhit0 : hitCount (M := M) B V₀ P q = 0 := by
      unfold hitCount
      refine Finset.card_eq_zero.mpr ?_
      rw [@Finset.filter_eq_empty_iff _ _ (Classical.decPred _)]
      intro j _ ⟨i, hish⟩
      exact hdom ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, chazelleShell_subset_dom hB q j hish⟩⟩
    omega

/-- For any fixed point set `P` and fixed storage scheme `Γ` of size `≤ m`, the expected overlap
count over a uniform query `q ∈ [0, 1]^{k + 2}` is bounded by
`m * V₀ * M^{k + 1} * (4 * (k + 1) * 5^k / √B)`. -/
public theorem lintegral_overlapCount_le {k M n m : ℕ} {S : Type*} [AddCommSemigroup S]
    {B V₀ : ℝ} (hB : 16 ≤ B) (hV₀ : 0 < V₀)
    (P : Fin n → (Fin (k + 2) → ℝ)) (Γ : StorageScheme P S) (hm : Γ.generators.card ≤ m) :
    ∫⁻ q, (overlapCount (M := M) B V₀ P Γ q : ℝ≥0∞) ∂(unitCubeMeasure (k + 2)) ≤
      ENNReal.ofReal ((m : ℝ) * V₀ * (M : ℝ) ^ (k + 1) *
        (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B)) := by
  classical
  have hB1 : 1 < B := by linarith
  -- Pointwise upper bound on `(N(G, q) - 1)` by sum of pair indicators `1_{q ∈ R_j(G) ∩ R_{j'}(G)}`
  let pairInd : ∀ (G : Finset (Fin n)), G.Nonempty → (Fin (k + 2) → ℝ) → ℝ≥0∞ :=
    fun G hG q ↦ ∑ j : Fin (k + 1) → Fin M, ∑ j' ∈ Finset.univ.erase j,
      (genOverlapBox B V₀ P G hG j ∩ genOverlapBox B V₀ P G hG j').indicator 1 q
  have hpt : ∀ q : Fin (k + 2) → ℝ,
      (overlapCount (M := M) B V₀ P Γ q : ℝ≥0∞) ≤
        ∑ G ∈ Γ.generators.attach, pairInd G.1 (Γ.nonempty_gen G.1 G.2) q := by
    intro q
    unfold overlapCount
    rw [Nat.cast_sum, ← Finset.sum_attach Γ.generators]
    apply Finset.sum_le_sum
    intro ⟨G, hGmem⟩ _
    set S_G := Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦
      G ⊆ domSet P q ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q j
    have hS_eq :
        (@Finset.filter _ (fun j : Fin (k + 1) → Fin M ↦
            G ⊆ domSet P q ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q j)
          (Classical.decPred _) Finset.univ).card = S_G.card := by
      congr 1; ext j; simp [S_G]
    rw [hS_eq]
    have hnat : S_G.card - 1 ≤
        ∑ j ∈ S_G, (S_G.erase j).card := by
      cases h : S_G.card with
      | zero => simp
      | succ c =>
        have hne : S_G.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨j₀, hj₀⟩ := hne
        have h1 : (S_G.erase j₀).card ≤ ∑ j ∈ S_G, (S_G.erase j).card :=
          Finset.single_le_sum (f := fun j ↦ (S_G.erase j).card) (fun _ _ ↦ Nat.zero_le _) hj₀
        rw [Finset.card_erase_of_mem hj₀, h] at h1
        omega
    have hnat_cast : ((S_G.card - 1 : ℕ) : ℝ≥0∞) ≤
        ∑ j ∈ S_G, ∑ j' ∈ S_G.erase j, (1 : ℝ≥0∞) := by
      have h1 : (∑ j ∈ S_G, (S_G.erase j).card : ℕ) =
          ∑ j ∈ S_G, ∑ _j' ∈ S_G.erase j, (1 : ℕ) := by simp
      calc ((S_G.card - 1 : ℕ) : ℝ≥0∞)
          ≤ ((∑ j ∈ S_G, (S_G.erase j).card : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hnat
        _ = ∑ j ∈ S_G, ∑ _j' ∈ S_G.erase j, (1 : ℝ≥0∞) := by rw [h1]; push_cast; rfl
    refine le_trans hnat_cast ?_
    dsimp only [pairInd]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ S_G))
    apply Finset.sum_le_sum
    intro j hj
    have hsub_er : S_G.erase j ⊆ Finset.univ.erase j :=
      Finset.erase_subset_erase j (Finset.subset_univ _)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub_er)
    apply Finset.sum_le_sum
    intro j' hj'
    have hj'_mem : j' ∈ S_G := Finset.mem_of_mem_erase hj'
    obtain ⟨hGsub, i, hiG, hish⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨_, i', hi'G, hi'sh⟩ := (Finset.mem_filter.mp hj'_mem).2
    have hmem : q ∈ genOverlapBox B V₀ P G (Γ.nonempty_gen G hGmem) j ∩
        genOverlapBox B V₀ P G (Γ.nonempty_gen G hGmem) j' :=
      ⟨mem_genOverlapBox_of_hit B V₀ P G _ q j hGsub hiG hish,
       mem_genOverlapBox_of_hit B V₀ P G _ q j' hGsub hi'G hi'sh⟩
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
  calc ∫⁻ q, (overlapCount (M := M) B V₀ P Γ q : ℝ≥0∞) ∂(unitCubeMeasure (k + 2))
      ≤ ∫⁻ q, ∑ G ∈ Γ.generators.attach, pairInd G.1 (Γ.nonempty_gen G.1 G.2) q
          ∂(unitCubeMeasure (k + 2)) := lintegral_mono hpt
    _ = ∑ G ∈ Γ.generators.attach,
          ∫⁻ q, pairInd G.1 (Γ.nonempty_gen G.1 G.2) q ∂(unitCubeMeasure (k + 2)) := by
        refine lintegral_finsetSum _ fun G _ ↦ ?_
        refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun j' _ ↦ ?_
        exact measurable_const.indicator
          ((measurableSet_genOverlapBox B V₀ P G.1 _ j).inter
            (measurableSet_genOverlapBox B V₀ P G.1 _ j'))
    _ ≤ ∑ _G ∈ Γ.generators.attach,
          ENNReal.ofReal (V₀ * (M : ℝ) ^ (k + 1) *
            (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B)) := by
        apply Finset.sum_le_sum
        intro ⟨G, hGmem⟩ _
        have hGne := Γ.nonempty_gen G hGmem
        dsimp only [pairInd]
        have hswap1 : ∫⁻ q, ∑ j : Fin (k + 1) → Fin M, ∑ j' ∈ Finset.univ.erase j,
              (genOverlapBox B V₀ P G hGne j ∩ genOverlapBox B V₀ P G hGne j').indicator 1 q
              ∂(unitCubeMeasure (k + 2)) =
            ∑ j : Fin (k + 1) → Fin M, ∫⁻ q, ∑ j' ∈ Finset.univ.erase j,
              (genOverlapBox B V₀ P G hGne j ∩ genOverlapBox B V₀ P G hGne j').indicator 1 q
              ∂(unitCubeMeasure (k + 2)) :=
          lintegral_finsetSum _ fun j _ ↦ Finset.measurable_sum _ fun j' _ ↦
            measurable_const.indicator
              ((measurableSet_genOverlapBox ..).inter (measurableSet_genOverlapBox ..))
        rw [hswap1]
        have hper_j : ∀ j : Fin (k + 1) → Fin M,
            ∫⁻ q, ∑ j' ∈ Finset.univ.erase j,
              (genOverlapBox B V₀ P G hGne j ∩ genOverlapBox B V₀ P G hGne j').indicator
                1 q ∂(unitCubeMeasure (k + 2)) ≤
              ENNReal.ofReal (V₀ * (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B)) := by
          intro j
          have hswap2 : ∫⁻ q, ∑ j' ∈ Finset.univ.erase j,
                (genOverlapBox B V₀ P G hGne j ∩ genOverlapBox B V₀ P G hGne j').indicator 1 q
                ∂(unitCubeMeasure (k + 2)) =
              ∑ j' ∈ Finset.univ.erase j, ∫⁻ q,
                (genOverlapBox B V₀ P G hGne j ∩ genOverlapBox B V₀ P G hGne j').indicator 1 q
                ∂(unitCubeMeasure (k + 2)) :=
            lintegral_finsetSum _ fun j' _ ↦ measurable_const.indicator
              ((measurableSet_genOverlapBox ..).inter (measurableSet_genOverlapBox ..))
          rw [hswap2]
          calc ∑ j' ∈ Finset.univ.erase j,
                ∫⁻ q, (genOverlapBox B V₀ P G hGne j ∩ genOverlapBox B V₀ P G hGne j').indicator
                  1 q ∂(unitCubeMeasure (k + 2))
              = ∑ j' ∈ Finset.univ.erase j,
                  unitCubeMeasure (k + 2) (genOverlapBox B V₀ P G hGne j ∩
                    genOverlapBox B V₀ P G hGne j') := by
                apply Finset.sum_congr rfl; intro j' _
                rw [lintegral_indicator_one
                  ((measurableSet_genOverlapBox ..).inter (measurableSet_genOverlapBox ..))]
            _ ≤ ∑ j' ∈ Finset.univ.erase j, ENNReal.ofReal (V₀ * B⁻¹ ^ shellGap j j') :=
                Finset.sum_le_sum fun j' _ ↦ genOverlapBox_inter_measure_le hB1 hV₀ P G hGne j j'
            _ = ENNReal.ofReal (∑ j' ∈ Finset.univ.erase j, V₀ * B⁻¹ ^ shellGap j j') :=
                (ENNReal.ofReal_sum_of_nonneg fun j' _ ↦ by positivity).symm
            _ ≤ ENNReal.ofReal (V₀ * (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B)) := by
                apply ENNReal.ofReal_le_ofReal
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (sum_shellGap_offdiag_le hB j) (le_of_lt hV₀)
        calc ∑ j : Fin (k + 1) → Fin M,
              ∫⁻ q, ∑ j' ∈ Finset.univ.erase j,
                (genOverlapBox B V₀ P G hGne j ∩ genOverlapBox B V₀ P G hGne j').indicator
                  1 q ∂(unitCubeMeasure (k + 2))
            ≤ ∑ _j : Fin (k + 1) → Fin M,
                ENNReal.ofReal (V₀ * (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B)) :=
              Finset.sum_le_sum fun j _ ↦ hper_j j
          _ = ENNReal.ofReal (V₀ * (M : ℝ) ^ (k + 1) *
                (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 1; push_cast; ring
    _ ≤ ENNReal.ofReal ((m : ℝ) * V₀ * (M : ℝ) ^ (k + 1) *
          (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B)) := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hmR : (Γ.generators.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have hnn : 0 ≤ V₀ * (M : ℝ) ^ (k + 1) *
            (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B) := by positivity
        have := mul_le_mul_of_nonneg_right hmR hnn
        linarith

/-! ### Negative covariance and Chebyshev concentration for `hitCount` -/

private theorem measurableSet_emptyShell {k M n : ℕ} (B V₀ : ℝ) (q : Fin (k + 2) → ℝ)
    (j : Fin (k + 1) → Fin M) :
    MeasurableSet {P : Fin n → (Fin (k + 2) → ℝ) |
      ∀ i : Fin n, P i ∉ chazelleShell B V₀ q j} := by
  have heq : {P : Fin n → (Fin (k + 2) → ℝ) | ∀ i : Fin n, P i ∉ chazelleShell B V₀ q j} =
      Set.pi Set.univ (fun _ : Fin n ↦ (chazelleShell B V₀ q j)ᶜ) := by
    ext P; simp
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ (measurableSet_chazelleShell B V₀ q j).compl

/-- Second-moment Chebyshev bound for `hitCount` on any fixed `q ∈ [η, 1]^{k+2}`:
using exact negative covariance `(1 - 2v)^n ≤ (1 - v)^{2n}` of disjoint shell empties,
`P_P(hitCount < (1/2) * M^{k+1} * p_hit) ≤ 4 / (M^{k+1} * p_hit)`. -/
public theorem measure_hitCount_low_le {k M n : ℕ} {B V₀ η : ℝ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hB : 1 < B) (hV₀ : 0 < V₀) (hV₀_le : V₀ ≤ 1 / 2)
    (hBη : B⁻¹ ≤ η) (hVη : V₀ * B ^ ((k + 1) * M) ≤ η)
    {q : Fin (k + 2) → ℝ} (hq_lo : ∀ r, η ≤ q r) (hq_hi : ∀ r, q r ≤ 1) :
    let v := V₀ * (1 - B⁻¹) ^ (k + 1)
    let p_hit := 1 - (1 - v) ^ n
    randPointsMeasure (k + 2) n
      {P | (hitCount (M := M) B V₀ P q : ℝ) < (1 / 2) * (M : ℝ) ^ (k + 1) * p_hit} ≤
      ENNReal.ofReal (4 / ((M : ℝ) ^ (k + 1) * p_hit)) := by
  intro v p_hit
  classical
  have hB_pos : 0 < B := by linarith
  have hBinv_lt1 : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hv_le_half : v ≤ 1 / 2 := by
    have hBinv_nn : 0 ≤ B⁻¹ := by positivity
    have h1 : (1 - B⁻¹) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    dsimp only [v]
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hV₀)
    linarith
  have hp0_lt1 : (1 - v) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hphit_pos : 0 < p_hit := by dsimp only [p_hit]; linarith
  set μ := randPointsMeasure (k + 2) n
  let E : (Fin (k + 1) → Fin M) → Set (Fin n → (Fin (k + 2) → ℝ)) :=
    fun j ↦ {P | ∀ i : Fin n, P i ∉ chazelleShell B V₀ q j}
  have hEm : ∀ j, MeasurableSet (E j) := fun j ↦ measurableSet_emptyShell B V₀ q j
  have hE_meas : ∀ j, μ (E j) = ENNReal.ofReal ((1 - v) ^ n) := by
    intro j
    have heq : E j = Set.pi Set.univ (fun _ : Fin n ↦ (chazelleShell B V₀ q j)ᶜ) := by
      ext P; simp [E]
    rw [heq]
    dsimp only [μ]
    rw [randPointsMeasure_eq_pi, Measure.pi_pi]
    have hcomp : unitCubeMeasure (k + 2) (chazelleShell B V₀ q j)ᶜ =
        ENNReal.ofReal (1 - v) := by
      rw [prob_compl_eq_one_sub (measurableSet_chazelleShell B V₀ q j),
        chazelleShell_measure hB hV₀ hBη hVη hq_lo hq_hi j,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (le_of_lt hv_pos)]
    simp only [hcomp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
  have hE_inter_meas : ∀ j j', j ≠ j' → μ (E j ∩ E j') = ENNReal.ofReal ((1 - 2 * v) ^ n) := by
    intro j j' hne
    have heq : E j ∩ E j' =
        Set.pi Set.univ (fun _ : Fin n ↦ (chazelleShell B V₀ q j ∪ chazelleShell B V₀ q j')ᶜ) := by
      ext P
      simp only [E, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_compl_iff, Set.mem_union,
        not_or, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    rw [heq]
    dsimp only [μ]
    rw [randPointsMeasure_eq_pi, Measure.pi_pi]
    have hunion : unitCubeMeasure (k + 2) (chazelleShell B V₀ q j ∪ chazelleShell B V₀ q j') =
        ENNReal.ofReal (2 * v) := by
      rw [measure_union (chazelleShell_disjoint hB q hne) (measurableSet_chazelleShell B V₀ q j'),
        chazelleShell_measure hB hV₀ hBη hVη hq_lo hq_hi j,
        chazelleShell_measure hB hV₀ hBη hVη hq_lo hq_hi j',
        ← ENNReal.ofReal_add (le_of_lt hv_pos) (le_of_lt hv_pos)]
      congr 1; ring
    have hcomp : unitCubeMeasure (k + 2) (chazelleShell B V₀ q j ∪ chazelleShell B V₀ q j')ᶜ =
        ENNReal.ofReal (1 - 2 * v) := by
      rw [prob_compl_eq_one_sub
          ((measurableSet_chazelleShell B V₀ q j).union (measurableSet_chazelleShell B V₀ q j')),
        hunion, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    simp only [hcomp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
  -- Indicator functions `Z j P = 1_{P ∈ E j}` and centered sum `Y P = ∑ j, (Z j P - p₀)`.
  set p₀ := (1 - v) ^ n
  have hp₀_nn : 0 ≤ p₀ := pow_nonneg (by linarith) n
  let Z : (Fin (k + 1) → Fin M) → (Fin n → (Fin (k + 2) → ℝ)) → ℝ :=
    fun j ↦ (E j).indicator 1
  have hZ_int : ∀ j, Integrable (Z j) μ := fun j ↦
    (integrable_const (1 : ℝ)).indicator (hEm j)
  have hZ_prod_int : ∀ j j', Integrable (fun P ↦ Z j P * Z j' P) μ := by
    intro j j'
    have heq : (fun P ↦ Z j P * Z j' P) = (E j ∩ E j').indicator 1 := by
      ext P; by_cases h1 : P ∈ E j <;> by_cases h2 : P ∈ E j' <;>
        simp [Z, Set.indicator, h1, h2]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator ((hEm j).inter (hEm j'))
  have hZ_mean : ∀ j, ∫ P, Z j P ∂μ = p₀ := by
    intro j
    dsimp only [Z]
    rw [integral_indicator_one (hEm j), Measure.real, hE_meas j, ENNReal.toReal_ofReal hp₀_nn]
  have hZ_cov_le : ∀ j j', ∫ P, (Z j P - p₀) * (Z j' P - p₀) ∂μ ≤
      if j = j' then 1 - p₀ else 0 := by
    intro j j'
    have hexp : (fun P ↦ (Z j P - p₀) * (Z j' P - p₀)) =
        fun P ↦ (Z j P * Z j' P - p₀ * Z j' P - p₀ * Z j P) + p₀ * p₀ := by
      ext P; ring
    rw [hexp]
    have hi1 : Integrable (fun P ↦ Z j P * Z j' P) μ := hZ_prod_int j j'
    have hi2 : Integrable (fun P ↦ p₀ * Z j' P) μ := (hZ_int j').const_mul p₀
    have hi3 : Integrable (fun P ↦ p₀ * Z j P) μ := (hZ_int j).const_mul p₀
    have hi12 : Integrable (fun P ↦ Z j P * Z j' P - p₀ * Z j' P) μ := hi1.sub hi2
    have hi123 : Integrable (fun P ↦ Z j P * Z j' P - p₀ * Z j' P - p₀ * Z j P) μ := hi12.sub hi3
    have hi4 : Integrable (fun _ : Fin n → (Fin (k + 2) → ℝ) ↦ p₀ * p₀) μ := integrable_const _
    rw [integral_add hi123 hi4, integral_sub hi12 hi3,
      integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hZ_mean j', hZ_mean j,
      integral_const, probReal_univ, one_smul]
    by_cases hjj : j = j'
    · subst hjj
      simp only [↓reduceIte]
      have hsq : (fun P ↦ Z j P * Z j P) = Z j := by
        ext P; by_cases h : P ∈ E j <;> simp [Z, h]
      rw [hsq, hZ_mean j]
      nlinarith
    · simp only [hjj, ↓reduceIte]
      have hinter : ∫ P, Z j P * Z j' P ∂μ = (1 - 2 * v) ^ n := by
        have heq : (fun P ↦ Z j P * Z j' P) = (E j ∩ E j').indicator 1 := by
          ext P; by_cases h1 : P ∈ E j <;> by_cases h2 : P ∈ E j' <;>
            simp [Z, h1, h2]
        rw [heq, integral_indicator_one ((hEm j).inter (hEm j')), Measure.real,
          hE_inter_meas j j' hjj, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)]
      rw [hinter]
      have hneg : (1 - 2 * v) ^ n ≤ p₀ * p₀ := by
        dsimp only [p₀]
        rw [← pow_add, ← two_mul, pow_mul]
        exact pow_le_pow_left₀ (by linarith) (by nlinarith) n
      linarith
  -- Compute variance of `Y P = ∑ j, (Z j P - p₀)`.
  let Y : (Fin n → (Fin (k + 2) → ℝ)) → ℝ := fun P ↦ ∑ j : Fin (k + 1) → Fin M, (Z j P - p₀)
  have hY2_int : Integrable (fun P ↦ (Y P) ^ 2) μ := by
    have heq : (fun P ↦ (Y P) ^ 2) =
        fun P ↦ ∑ j : Fin (k + 1) → Fin M, ∑ j' : Fin (k + 1) → Fin M,
          (Z j P - p₀) * (Z j' P - p₀) := by
      ext P; dsimp only [Y]; rw [sq, Finset.sum_mul_sum]
    rw [heq]
    refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun j' _ ↦ ?_
    have hexp : (fun P ↦ (Z j P - p₀) * (Z j' P - p₀)) =
        fun P ↦ Z j P * Z j' P - p₀ * Z j' P - p₀ * Z j P + p₀ * p₀ := by ext P; ring
    rw [hexp]
    exact (((hZ_prod_int j j').sub ((hZ_int j').const_mul p₀)).sub
      ((hZ_int j).const_mul p₀)).add (integrable_const _)
  have hvar : ∫ P, (Y P) ^ 2 ∂μ ≤ (M : ℝ) ^ (k + 1) * p_hit := by
    have heq : (fun P ↦ (Y P) ^ 2) =
        fun P ↦ ∑ j : Fin (k + 1) → Fin M, ∑ j' : Fin (k + 1) → Fin M,
          (Z j P - p₀) * (Z j' P - p₀) := by
      ext P; dsimp only [Y]; rw [sq, Finset.sum_mul_sum]
    rw [heq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun j' _ ↦ by
      have hexp : (fun P ↦ (Z j P - p₀) * (Z j' P - p₀)) =
          fun P ↦ Z j P * Z j' P - p₀ * Z j' P - p₀ * Z j P + p₀ * p₀ := by ext P; ring
      rw [hexp]
      exact (((hZ_prod_int j j').sub ((hZ_int j').const_mul p₀)).sub
        ((hZ_int j).const_mul p₀)).add (integrable_const _)]
    calc ∑ j : Fin (k + 1) → Fin M,
            ∫ P, ∑ j' : Fin (k + 1) → Fin M, (Z j P - p₀) * (Z j' P - p₀) ∂μ
        = ∑ j : Fin (k + 1) → Fin M, ∑ j' : Fin (k + 1) → Fin M,
            ∫ P, (Z j P - p₀) * (Z j' P - p₀) ∂μ := by
          apply Finset.sum_congr rfl; intro j _
          exact integral_finsetSum _ fun j' _ ↦ by
            have hexp : (fun P ↦ (Z j P - p₀) * (Z j' P - p₀)) =
                fun P ↦ Z j P * Z j' P - p₀ * Z j' P - p₀ * Z j P + p₀ * p₀ := by ext P; ring
            rw [hexp]
            exact (((hZ_prod_int j j').sub ((hZ_int j').const_mul p₀)).sub
              ((hZ_int j).const_mul p₀)).add (integrable_const _)
      _ ≤ ∑ j : Fin (k + 1) → Fin M, ∑ j' : Fin (k + 1) → Fin M,
            (if j = j' then 1 - p₀ else 0) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ hZ_cov_le j j'
      _ = (M : ℝ) ^ (k + 1) * p_hit := by
          simp [p_hit, p₀, Fintype.card_fin]; ring
  -- Relate `hitCount` to `Y`: `hitCount + ∑ j, Z j = M^{k+1}`, so `Y = M^{k+1} * p_hit - hitCount`.
  have hY_eq : ∀ P, Y P = (M : ℝ) ^ (k + 1) * p_hit - (hitCount (M := M) B V₀ P q : ℝ) := by
    intro P
    have hsumZ : ∑ j : Fin (k + 1) → Fin M, Z j P =
        ((Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦ P ∈ E j).card : ℝ) := by
      simp only [Z, Set.indicator, Pi.one_apply]
      simp
    have hcompl : (Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦ P ∈ E j).card +
        hitCount (M := M) B V₀ P q = M ^ (k + 1) := by
      have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun j : Fin (k + 1) → Fin M ↦ ∃ i : Fin n, P i ∈ chazelleShell B V₀ q j)
      have hfeq : (Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦ P ∈ E j) =
          Finset.univ.filter fun j ↦ ¬ ∃ i : Fin n, P i ∈ chazelleShell B V₀ q j := by
        ext j; simp [E]
      have hhit_eq : hitCount (M := M) B V₀ P q =
          (Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦
            ∃ i : Fin n, P i ∈ chazelleShell B V₀ q j).card := by
        unfold hitCount; congr 1; ext j; simp
      rw [hfeq, hhit_eq, add_comm]
      simpa [Fintype.card_fun, Fintype.card_fin] using hcard
    dsimp only [Y]
    rw [Finset.sum_sub_distrib, hsumZ, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have hcomplR : ((Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦ P ∈ E j).card : ℝ) +
        (hitCount (M := M) B V₀ P q : ℝ) = (M : ℝ) ^ (k + 1) := by exact_mod_cast hcompl
    dsimp only [p_hit, p₀]; push_cast; linarith
  -- Apply Bochner Markov on `A = {P | hitCount < (1/2) * M^{k+1} * p_hit}`.
  set A : Set (Fin n → (Fin (k + 2) → ℝ)) :=
    {P | (hitCount (M := M) B V₀ P q : ℝ) < (1 / 2) * (M : ℝ) ^ (k + 1) * p_hit}
  set thr : ℝ := ((1 / 2) * (M : ℝ) ^ (k + 1) * p_hit) ^ 2
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ (k + 1) := by
    have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hthr_pos : 0 < thr := by dsimp only [thr]; positivity
  have hAm : MeasurableSet A := by
    have hY_meas : Measurable Y :=
      Finset.measurable_sum _ fun j _ ↦
        (measurable_const.indicator (hEm j)).sub measurable_const
    have hA_eq : A = {P | (1 / 2) * (M : ℝ) ^ (k + 1) * p_hit < Y P} := by
      ext P; simp only [A, Set.mem_ofPred_eq, hY_eq P]; constructor <;> intro h <;> linarith
    rw [hA_eq]
    exact measurableSet_lt measurable_const hY_meas
  have hmarkov : thr * (μ A).toReal ≤ ∫ P, (Y P) ^ 2 ∂μ := by
    have h1 : thr * (μ A).toReal = ∫ _P in A, thr ∂μ := by
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    rw [h1]
    calc ∫ _P in A, thr ∂μ
        ≤ ∫ P in A, (Y P) ^ 2 ∂μ := by
          apply setIntegral_mono_on (integrableOn_const (measure_ne_top μ A))
            hY2_int.integrableOn hAm
          intro P hP
          have hYP : (1 / 2) * (M : ℝ) ^ (k + 1) * p_hit < Y P := by
            simp only [A, Set.mem_ofPred_eq] at hP; linarith [hY_eq P]
          dsimp only [thr]
          exact pow_le_pow_left₀ (by positivity) (le_of_lt hYP) 2
      _ ≤ ∫ P, (Y P) ^ 2 ∂μ :=
          setIntegral_le_integral hY2_int (Filter.Eventually.of_forall fun P ↦ sq_nonneg (Y P))
  have htoReal : (μ A).toReal ≤ 4 / ((M : ℝ) ^ (k + 1) * p_hit) := by
    have hdiv : (μ A).toReal ≤ ((M : ℝ) ^ (k + 1) * p_hit) / thr := by
      rw [le_div_iff₀ hthr_pos, mul_comm]
      exact le_trans hmarkov hvar
    have hsimp : ((M : ℝ) ^ (k + 1) * p_hit) / thr = 4 / ((M : ℝ) ^ (k + 1) * p_hit) := by
      dsimp only [thr]; field_simp; ring
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal htoReal


end Papers.arxiv_2603_11898
