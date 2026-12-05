module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Funano, "A note on the distribution of
   Neumann eigenvalues of the Laplacian on a Euclidean convex domain", arXiv:2603.16135,
   https://arxiv.org/abs/2603.16135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16135.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Universal Constants, Eroded Orthotopes, and Voronoi Partitions (`arXiv:2603.16135`)

Universal numeric constants, inner boundary-eroded orthotope geometry, maximal `2r`-separated
packings, and open Voronoi cell convex partitions for Section 3 of Kei Funano's *A note on the
distribution of Neumann eigenvalues of the Laplacian on a Euclidean convex domain*
(`arXiv:2603.16135`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_16135.kroegerPackingConst`, `Papers.arxiv_2603_16135.partitionDiamConst`:
  universal constants `C = 4` and `c = 24` together with all dimensional inequalities required in
  the inductive orthotope partition proofs.
* `Papers.arxiv_2603_16135.erodedSet_orthotopeOpen_eq`: characterization of the inner `r`-eroded
  domain `{x ∈ Ω | d(x, ∂Ω) ≥ r}` of an open orthotope `Convex.orthotopeOpen a` as the closed
  orthotope `Convex.orthotopeClosed (fun i ↦ a i - r)`.
* `Papers.arxiv_2603_16135.exists_voronoi_convexPartition_orthotopeOpen`: existence of a maximal
  `2r`-separated packing in the eroded orthotope whose open Voronoi cells form a convex partition of
  `Convex.orthotopeOpen a` with volume-packing cardinality bound and piece diameter at most
  `2 * (2 + √n) * r`.

## Source correspondence

* `main.tex`, Section 3 (lines 229–275 and 279–307).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_16135

open MeasureTheory Metric Set TopologicalSpace Bornology
open scoped RealInnerProductSpace

/-! ### Universal Constants and Dimensional Inequalities -/

/-- Universal ball-packing constant `C = 4` for Euclidean orthotope partitions. -/
def kroegerPackingConst : ℝ := 4

theorem kroegerPackingConst_def : kroegerPackingConst = 4 := by
  rfl

theorem kroegerPackingConst_pos : 0 < kroegerPackingConst := by
  rw [kroegerPackingConst_def]
  norm_num

/-- Universal convex-partition diameter constant `c = 24` for Euclidean orthotopes. -/
def partitionDiamConst : ℝ := 24

theorem partitionDiamConst_def : partitionDiamConst = 24 := by
  rfl

theorem partitionDiamConst_pos : 0 < partitionDiamConst := by
  rw [partitionDiamConst_def]
  norm_num

/-- Inscribed-cube lower bound `(2 / √n)^n ≤ ω_n` for the Euclidean unit ball in `ℝ^n` (`1 ≤ n`). -/
theorem unitBall_volume_ge_cube {n : ℕ} (hn : 1 ≤ n) :
    (2 / Real.sqrt n) ^ n ≤
      MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let a : Fin n → ℝ := fun _ ↦ 1 / Real.sqrt n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have ha : ∀ i : Fin n, 0 < a i := fun _ ↦ div_pos one_pos hsqrt_pos
  have hsub : (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro x hx
    rw [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff] at hx
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    have hsq : ∀ i : Fin n, ‖x i‖ ^ 2 < 1 / (n : ℝ) := by
      intro i
      have hxi : |x i| < 1 / Real.sqrt n := hx i
      have h1 : |x i| ^ 2 < (1 / Real.sqrt n) ^ 2 :=
        pow_lt_pow_left₀ hxi (abs_nonneg _) two_ne_zero
      rw [Real.norm_eq_abs]
      calc
        |x i| ^ 2 < (1 / Real.sqrt n) ^ 2 := h1
        _ = 1 / (Real.sqrt n) ^ 2 := by ring
        _ = 1 / (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
    have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 < 1 := by
      calc
        ∑ i : Fin n, ‖x i‖ ^ 2 < ∑ _i : Fin n, (1 / (n : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hsq i
        _ = (n : ℝ) * (1 / (n : ℝ)) := by simp
        _ = 1 := mul_one_div_cancel hn_pos.ne'
    calc
      Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hsum
      _ = 1 := Real.sqrt_one
  have hmono :
      volume.real (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) ≤
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    MeasureTheory.measureReal_mono hsub Metric.isBounded_ball.measure_lt_top.ne
  have hvol :
      volume.real (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) =
        (2 / Real.sqrt n) ^ n := by
    rw [Convex.volume_real_orthotopeOpen ha]
    simp [a, div_eq_mul_inv]
  linarith

private lemma add_two_le_two_pow_succ {n : ℕ} (hn : 1 ≤ n) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · decide
    · have hm1 : 1 ≤ m := hm
      have hih := ih hm1
      have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      calc
        m + 1 + 2 = (m + 2) + 1 := by omega
        _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
        _ = 2 ^ (m + 2) := by ring

/-- Power-`n` Kröger–ball-packing bound `(2π)^n ((n + 2) / 2) / ω_n^2 ≤ (C n)^n` for `1 ≤ n`. -/
theorem kroeger_factor_le_pow {n : ℕ} (hn : 1 ≤ n) :
    (2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) /
      (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ 2 ≤
      (kroegerPackingConst * (n : ℝ)) ^ n := by
  rw [kroegerPackingConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set ω := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hcube : (2 / Real.sqrt n) ^ n ≤ ω := unitBall_volume_ge_cube hn
  have hbase_pos : 0 < (2 / Real.sqrt n) ^ n := pow_pos (div_pos two_pos hsqrt_pos) n
  have hω_pos : 0 < ω := lt_of_lt_of_le hbase_pos hcube
  have hω_sq : (4 / (n : ℝ)) ^ n ≤ ω ^ 2 := by
    calc
      (4 / (n : ℝ)) ^ n = ((2 / Real.sqrt n) ^ 2) ^ n := by
        congr 1
        rw [div_pow, Real.sq_sqrt hn_pos.le]
        norm_num
      _ = ((2 / Real.sqrt n) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ω ^ 2 := pow_le_pow_left₀ hbase_pos.le hcube 2
  have hn2 : ((n : ℝ) + 2) / 2 ≤ (2 : ℝ) ^ n := by
    have hnat : ((n + 2 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (add_two_le_two_pow_succ hn)
    push_cast at hnat
    have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by ring
    linarith
  have hpi : (2 * Real.pi) ^ n ≤ (8 : ℝ) ^ n := by
    have h2pi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    exact pow_le_pow_left₀ (by positivity) h2pi n
  rw [div_le_iff₀ (sq_pos_of_pos hω_pos)]
  calc
    (2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2)
      ≤ (8 : ℝ) ^ n * (2 : ℝ) ^ n :=
        mul_le_mul hpi hn2 (by positivity) (by positivity)
    _ = (16 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    _ = (4 * (n : ℝ)) ^ n * (4 / (n : ℝ)) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ (4 * (n : ℝ)) ^ n * ω ^ 2 :=
      mul_le_mul_of_nonneg_left hω_sq (by positivity)

/-- `1/n`-root form of the Kröger packing constant bound for `2 ≤ n`. -/
theorem kroegerPackingConst_ge_root {n : ℕ} (hn : 2 ≤ n) :
    ((2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) *
      (1 / (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ 2)) ^
      ((1 : ℝ) / (n : ℝ)) * (1 / (n : ℝ)) ≤ kroegerPackingConst := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpow := kroeger_factor_le_pow hn1
  have heq :
      (2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) *
        (1 / (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ 2) =
      (2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) /
        (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ 2 := by
    ring
  rw [heq]
  have hbase_nn :
      0 ≤ (2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) /
        (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ 2 := by
    positivity
  have hcn_nn : 0 ≤ kroegerPackingConst * (n : ℝ) :=
    mul_nonneg kroegerPackingConst_pos.le hn_pos.le
  have hrpow :
      ((2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) /
        (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ 2) ^
        ((1 : ℝ) / (n : ℝ)) ≤ kroegerPackingConst * (n : ℝ) := by
    calc
      ((2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) /
          (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ 2) ^
          ((1 : ℝ) / (n : ℝ))
        ≤ ((kroegerPackingConst * (n : ℝ)) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow hbase_nn hpow (by positivity)
      _ = ((kroegerPackingConst * (n : ℝ)) ^ (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by
          rw [Real.rpow_natCast]
      _ = (kroegerPackingConst * (n : ℝ)) ^ ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) := by
          rw [← Real.rpow_mul hcn_nn]
      _ = (kroegerPackingConst * (n : ℝ)) ^ (1 : ℝ) := by
          rw [mul_one_div_cancel hn_pos.ne']
      _ = kroegerPackingConst * (n : ℝ) := Real.rpow_one _
  calc
    ((2 * Real.pi) ^ n * (((n : ℝ) + 2) / 2) /
        (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ 2) ^
        ((1 : ℝ) / (n : ℝ)) * (1 / (n : ℝ))
      ≤ (kroegerPackingConst * (n : ℝ)) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = kroegerPackingConst := by field_simp

/-- Relation `4 C ≤ c` between the universal constants `C = 4` and `c = 24`. -/
theorem four_mul_kroegerPackingConst_le :
    4 * kroegerPackingConst ≤ partitionDiamConst := by
  rw [kroegerPackingConst_def, partitionDiamConst_def]
  norm_num

/-- Strict bound `2 √n / (√n - 1) < c` for all `2 ≤ n`. -/
theorem two_mul_sqrt_div_sub_lt_partitionDiamConst {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.sqrt n / (Real.sqrt n - 1) < partitionDiamConst := by
  rw [partitionDiamConst_def]
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt n := Real.sqrt_le_sqrt hn2
  have h1_lt_sqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsub_pos : 0 < Real.sqrt n - 1 := by linarith
  rw [div_lt_iff₀ hsub_pos]
  have h24_lt : (24 : ℝ) < 22 * Real.sqrt 2 := by
    have hsq : Real.sqrt 576 < Real.sqrt (484 * 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h576 : Real.sqrt 576 = 24 := by
      rw [show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h484 : Real.sqrt (484 * 2) = 22 * Real.sqrt 2 := by
      rw [Real.sqrt_mul (by norm_num), show (484 : ℝ) = 22 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith
  linarith

/-- One-dimensional base-case constant bound `3π / 2 ≤ c`. -/
theorem three_mul_pi_div_two_le_partitionDiamConst :
    3 * Real.pi / 2 ≤ partitionDiamConst := by
  rw [partitionDiamConst_def]
  linarith [Real.pi_lt_four]

/-- Pythagorean product-slice diameter bound `√(4^2 C^2 n^2 + c^2 (n - 1)^3) ≤ c n^{3/2}` for
`2 ≤ n`. -/
theorem sqrt_case_one_le_partitionDiamConst {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (4 ^ 2 * kroegerPackingConst ^ 2 * (n : ℝ) ^ 2 +
      partitionDiamConst ^ 2 * ((n : ℝ) - 1) ^ 3) ≤
      partitionDiamConst * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_nn : (0 : ℝ) ≤ n := by linarith
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg partitionDiamConst_pos.le (Real.rpow_nonneg hn_nn _), ?_⟩
  have hrpow_sq : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
    calc
      ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2
        = ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (n : ℝ) ^ (((3 : ℝ) / 2) * 2) := (Real.rpow_mul hn_nn _ _).symm
      _ = (n : ℝ) ^ (3 : ℝ) := by norm_num
      _ = (n : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
  rw [mul_pow, hrpow_sq, kroegerPackingConst_def, partitionDiamConst_def]
  nlinarith [sq_nonneg ((n : ℝ) - 2)]

/-- Voronoi cell diameter constant bound `2 (2 + √n) C n ≤ c n^{3/2}` for `1 ≤ n`. -/
theorem voronoi_diam_factor_le_partitionDiamConst {n : ℕ} (hn : 1 ≤ n) :
    2 * (2 + Real.sqrt n) * kroegerPackingConst * (n : ℝ) ≤
      partitionDiamConst * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1_le_sqrt : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn1
  have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hrpow, kroegerPackingConst_def, partitionDiamConst_def]
  nlinarith

/-! ### Eroded Orthotope Characterization -/

private lemma frontier_orthotopeOpen_eq {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    frontier (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) =
      Convex.orthotopeClosed a \ (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [frontier, Convex.closure_orthotopeOpen ha, (Convex.orthotopeOpen a).isOpen.interior_eq]

private lemma frontier_orthotopeOpen_nonempty {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) :
    (frontier (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  rw [frontier_orthotopeOpen_eq ha]
  let i₀ : Fin n := ⟨0, hn⟩
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ if j = i₀ then a i₀ else 0)
  refine ⟨y, ?_, ?_⟩
  · rw [Convex.mem_orthotopeClosed_iff]
    intro j
    change |if j = i₀ then a i₀ else 0| ≤ a j
    split_ifs with hj
    · subst hj
      rw [abs_of_pos (ha i₀)]
    · rw [abs_zero]
      exact (ha j).le
  · rw [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff]
    push Not
    refine ⟨i₀, ?_⟩
    change a i₀ ≤ |if i₀ = i₀ then a i₀ else 0|
    simp [abs_of_pos (ha i₀)]

private lemma abs_coord_le_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |z i| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  have hle : |z i| ^ 2 ≤ ∑ j : Fin n, ‖z j‖ ^ 2 := by
    have hterm : |z i| ^ 2 = ‖z i‖ ^ 2 := by rw [Real.norm_eq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)
  calc
    |z i| = Real.sqrt (|z i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (∑ j : Fin n, ‖z j‖ ^ 2) := Real.sqrt_le_sqrt hle

/-- For `1 ≤ n`, positive half-side-lengths `a`, and `0 < r`, the inner `r`-eroded set of the open
orthotope `Convex.orthotopeOpen a` equals the closed orthotope
`Convex.orthotopeClosed (fun i ↦ a i - r)`. -/
theorem erodedSet_orthotopeOpen_eq {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {r : ℝ} (hr : 0 < r) :
    erodedSet (Convex.orthotopeOpen a) r = Convex.orthotopeClosed (fun i ↦ a i - r) := by
  have hfr_ne := frontier_orthotopeOpen_nonempty hn ha
  ext x
  rw [mem_erodedSet_iff, Convex.mem_orthotopeClosed_iff]
  constructor
  · rintro ⟨hx_open, hr_dist⟩ i
    rw [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff] at hx_open
    let c : ℝ := if 0 ≤ x i then a i else -a i
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ if j = i then c else x j)
    have hy_fr : y ∈ frontier (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [frontier_orthotopeOpen_eq ha]
      refine ⟨?_, ?_⟩
      · rw [Convex.mem_orthotopeClosed_iff]
        intro j
        change |if j = i then c else x j| ≤ a j
        split_ifs with hj
        · rw [hj]
          dsimp [c]
          split_ifs <;> simp [abs_of_pos (ha i)]
        · exact (hx_open j).le
      · rw [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff]
        push Not
        refine ⟨i, ?_⟩
        change a i ≤ |if i = i then c else x i|
        simp only [↓reduceIte, c]
        split_ifs <;> simp [abs_of_pos (ha i)]
    have hdist_xy : dist x y = a i - |x i| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin n, ‖(x - y) j‖ ^ 2 = (x i - c) ^ 2 := by
        rw [Finset.sum_eq_single i]
        · rw [Real.norm_eq_abs, sq_abs]
          change (x i - (if i = i then c else x i)) ^ 2 = (x i - c) ^ 2
          simp
        · intro j _ hji
          have hj : (x - y) j = 0 := by
            change x j - (if j = i then c else x j) = 0
            simp [hji]
          simp [hj]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsum, Real.sqrt_sq_eq_abs]
      have hxi : |x i| < a i := hx_open i
      have hxi_bounds := abs_lt.mp hxi
      dsimp [c]
      split_ifs with hnonneg
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg hnonneg]
        ring
      · push Not at hnonneg
        rw [sub_neg_eq_add, abs_of_pos (by linarith), abs_of_neg hnonneg]
        ring
    have hle : r ≤ dist x y := hr_dist.trans (Metric.infDist_le_dist_of_mem hy_fr)
    linarith
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff]
      intro i
      linarith [hx i]
    · rw [Metric.le_infDist hfr_ne]
      intro y hy
      rw [frontier_orthotopeOpen_eq ha] at hy
      have hy_not : ¬ ∀ i : Fin n, |y i| < a i := by
        simpa [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff] using hy.2
      push Not at hy_not
      rcases hy_not with ⟨i, hi⟩
      have h1 : r ≤ |y i| - |x i| := by linarith [hx i]
      have h2 : |y i| - |x i| ≤ |x i - y i| := by
        have htri : |y i| ≤ |y i - x i| + |x i| := by
          simpa using abs_add_le (y i - x i) (x i)
        rw [abs_sub_comm] at htri
        linarith
      have h3 : |x i - y i| ≤ ‖x - y‖ := abs_coord_le_norm (x - y) i
      rw [dist_eq_norm]
      linarith

/-! ### Maximal `2r`-Separated Packing and Open Voronoi Partition -/

private lemma volume_ball_eq_mul_unitBall {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} :
    MeasureTheory.volume (Metric.ball x r) =
      ENNReal.ofReal r ^ n *
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  simp

private lemma volume_real_ball_eq_mul_unitBall {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume.real (Metric.ball x r) =
      MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * r ^ n := by
  simp only [Measure.real, volume_ball_eq_mul_unitBall hn x, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
  ring

private lemma norm_sub_sq_diff_eq {n : ℕ} (x p q : EuclideanSpace ℝ (Fin n)) :
    ‖x - p‖ ^ 2 - ‖x - q‖ ^ 2 = 2 * ⟪x, q - p⟫ + (‖p‖ ^ 2 - ‖q‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  ring

private lemma norm_sub_lt_iff_inner_lt {n : ℕ} (x p q : EuclideanSpace ℝ (Fin n)) :
    ‖x - p‖ < ‖x - q‖ ↔ ⟪x, q - p⟫ < (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2 := by
  have hsq : ‖x - p‖ < ‖x - q‖ ↔ ‖x - p‖ ^ 2 < ‖x - q‖ ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hsq]
  have hdiff := norm_sub_sq_diff_eq x p q
  constructor <;> intro h <;> linarith

private lemma convex_halfspace_lt {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ⟪x, v⟫ < c} := by
  intro x hx y hy u w hu hw huw
  change ⟪x, v⟫ < c at hx
  change ⟪y, v⟫ < c at hy
  change ⟪u • x + w • y, v⟫ < c
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hw1 : w = 1 := by linarith
    subst hw1
    linarith
  · have h1 : u * ⟪x, v⟫ < u * c := mul_lt_mul_of_pos_left hx hu_pos
    have h2 : w * ⟪y, v⟫ ≤ w * c := mul_le_mul_of_nonneg_left hy.le hw
    have h3 : u * c + w * c = c := by rw [← add_mul, huw, one_mul]
    linarith

private lemma clamp_eroded_approx {n : ℕ} {a : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ i, 2 * r < a i) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Convex.orthotopeOpen a) :
    ∃ y ∈ Convex.orthotopeClosed (fun i ↦ a i - r), ‖x - y‖ ≤ Real.sqrt n * r := by
  rw [Convex.mem_orthotopeOpen_iff] at hx
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun k ↦ max (-(a k - r)) (min (a k - r) (x k)))
  refine ⟨y, ?_, ?_⟩
  · rw [Convex.mem_orthotopeClosed_iff]
    intro k
    have hak : 0 < a k - r := by linarith [ha k]
    change |max (-(a k - r)) (min (a k - r) (x k))| ≤ a k - r
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
    linarith
  · have hcoord : ∀ k : Fin n, |(x - y) k| ≤ r := by
      intro k
      have hak : 0 < a k - r := by linarith [ha k]
      have hxk := abs_lt.mp (hx k)
      change |x k - max (-(a k - r)) (min (a k - r) (x k))| ≤ r
      rcases lt_or_ge (a k - r) (x k) with hhi | hhi
      · rw [min_eq_left hhi.le, max_eq_right (by linarith)]
        rw [abs_le]
        constructor <;> linarith
      · rw [min_eq_right hhi]
        rcases le_or_gt (-(a k - r)) (x k) with hlo | hlo
        · rw [max_eq_right hlo, sub_self, abs_zero]
          exact hr.le
        · rw [max_eq_left hlo.le]
          rw [abs_le]
          constructor <;> linarith
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin n, ‖(x - y) k‖ ^ 2 ≤ (n : ℝ) * r ^ 2 := by
      calc
        ∑ k : Fin n, ‖(x - y) k‖ ^ 2
          ≤ ∑ _k : Fin n, r ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
        _ = (n : ℝ) * r ^ 2 := by simp
    calc
      Real.sqrt (∑ k : Fin n, ‖(x - y) k‖ ^ 2)
        ≤ Real.sqrt ((n : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * Real.sqrt (r ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt n * r := by rw [Real.sqrt_sq hr.le]

/-- For `1 ≤ n`, `0 < r`, and half-side-lengths `2 * r < a i`, there exist `m ≥ 1` and centers
`pts : Fin m → ℝ^n` in the inner `r`-eroded orthotope that are pairwise `2r`-separated, satisfy the
ball-packing bound `m ω_n r^n ≤ vol(Ω)`, and whose open Voronoi cells form a convex partition of
`Convex.orthotopeOpen a` with diameter at most `2 * (2 + √n) * r`. -/
theorem exists_voronoi_convexPartition_orthotopeOpen {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (ha : ∀ i, 2 * r < a i) :
    ∃ (m : ℕ) (pts : Fin m → EuclideanSpace ℝ (Fin n)),
      1 ≤ m ∧
      (∀ i, pts i ∈ erodedSet (Convex.orthotopeOpen a) r) ∧
      (∀ i j, i ≠ j → 2 * r ≤ ‖pts i - pts j‖) ∧
      (m : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        r ^ n ≤ MeasureTheory.volume.real
          (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsConvexPartition (Convex.orthotopeOpen a)
        (openVoronoiCell (Convex.orthotopeOpen a) pts) ∧
      (∀ i, Metric.diam
        (openVoronoiCell (Convex.orthotopeOpen a) pts i : Set (EuclideanSpace ℝ (Fin n))) ≤
        2 * (2 + Real.sqrt n) * r) := by
  classical
  have ha0 : ∀ i : Fin n, 0 < a i := fun i ↦ by linarith [ha i]
  let Ω := Convex.orthotopeOpen a
  let E := erodedSet Ω r
  have hE_eq : E = Convex.orthotopeClosed (fun i ↦ a i - r) :=
    erodedSet_orthotopeOpen_eq hn ha0 hr
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ E := by
    rw [hE_eq, Convex.mem_orthotopeClosed_iff]
    intro i
    simp only [PiLp.zero_apply, abs_zero]
    linarith [ha i]
  set ω := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω :=
    lt_of_lt_of_le (pow_pos (div_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) n)
      (unitBall_volume_ge_cube hn)
  have hωr_pos : 0 < ω * r ^ n := mul_pos hω_pos (pow_pos hr n)
  have hpack_vol : ∀ F : Finset (EuclideanSpace ℝ (Fin n)),
      (↑F : Set (EuclideanSpace ℝ (Fin n))) ⊆ E →
      (↑F : Set (EuclideanSpace ℝ (Fin n))).Pairwise (fun x y ↦ 2 * r ≤ ‖x - y‖) →
      (F.card : ℝ) * ω * r ^ n ≤
        MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    intro F hFE hFsep
    have hsub : (⋃ x ∈ F, Metric.ball x r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨x, hxF, hzx⟩
      have hxE : x ∈ Convex.orthotopeClosed (fun i ↦ a i - r) := hE_eq ▸ hFE hxF
      rw [Convex.mem_orthotopeClosed_iff] at hxE
      rw [Metric.mem_ball, dist_eq_norm] at hzx
      rw [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff]
      intro i
      have hcoord : |z i - x i| < r := lt_of_le_of_lt (abs_coord_le_norm (z - x) i) hzx
      have htri : |z i| ≤ |z i - x i| + |x i| := by
        simpa using abs_add_le (z i - x i) (x i)
      linarith [hxE i]
    have hdisj : (↑F : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
        (fun x ↦ Metric.ball x r) := by
      intro x hx y hy hxy
      refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
      have hsep : 2 * r ≤ ‖x - y‖ := hFsep hx hy hxy
      have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
      rw [norm_sub_rev z x] at hzx
      linarith
    have hmeas_eq :
        MeasureTheory.volume (⋃ x ∈ F, Metric.ball x r) =
          ∑ x ∈ F, MeasureTheory.volume (Metric.ball x r) :=
      MeasureTheory.measure_biUnion_finset hdisj fun x _ ↦ Metric.isOpen_ball.measurableSet
    have hΩ_fin : MeasureTheory.volume (Ω : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ :=
      (Convex.isBounded_orthotopeOpen a).measure_lt_top.ne
    have hle_enn :
        (∑ x ∈ F, MeasureTheory.volume (Metric.ball x r)) ≤
          MeasureTheory.volume (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← hmeas_eq]
      exact MeasureTheory.measure_mono hsub
    have htoReal := ENNReal.toReal_mono hΩ_fin hle_enn
    rw [ENNReal.toReal_sum fun x _ ↦ Metric.isBounded_ball.measure_lt_top.ne] at htoReal
    have hsum_real :
        (∑ x ∈ F, (MeasureTheory.volume (Metric.ball x r)).toReal) =
          (F.card : ℝ) * ω * r ^ n := by
      calc
        (∑ x ∈ F, (MeasureTheory.volume (Metric.ball x r)).toReal)
          = ∑ x ∈ F, MeasureTheory.volume.real (Metric.ball x r) := rfl
        _ = ∑ _x ∈ F, (ω * r ^ n) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            exact volume_real_ball_eq_mul_unitBall hn x hr
        _ = (F.card : ℝ) * (ω * r ^ n) := by simp
        _ = (F.card : ℝ) * ω * r ^ n := by ring
    simpa [Measure.real, hsum_real] using htoReal
  let Good : ℕ → Prop := fun k ↦
    ∃ F : Finset (EuclideanSpace ℝ (Fin n)),
      F.card = k ∧
      (↑F : Set (EuclideanSpace ℝ (Fin n))) ⊆ E ∧
      (↑F : Set (EuclideanSpace ℝ (Fin n))).Pairwise (fun x y ↦ 2 * r ≤ ‖x - y‖)
  let M : ℕ :=
    Nat.floor (MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / (ω * r ^ n))
  have hGood_le : ∀ k, Good k → k ≤ M := by
    rintro k ⟨F, rfl, hFE, hFsep⟩
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hωr_pos]
    linarith [hpack_vol F hFE hFsep]
  have hGood_one : Good 1 :=
    ⟨{0}, Finset.card_singleton 0, by simpa using h0_mem, by simp⟩
  have h1_le_M : 1 ≤ M := hGood_le 1 hGood_one
  let m : ℕ := Nat.findGreatest Good M
  have hm : 1 ≤ m := Nat.le_findGreatest h1_le_M hGood_one
  obtain ⟨F, hFcard, hFE, hFsep⟩ := Nat.findGreatest_spec h1_le_M hGood_one
  have hFcard_m : F.card = m := hFcard
  let eF : Fin m ≃ F := (F.equivFinOfCardEq hFcard_m).symm
  let pts : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (eF i).1
  have hpts_mem : ∀ i : Fin m, pts i ∈ E := fun i ↦ hFE (eF i).2
  have hpts_sep : ∀ i j : Fin m, i ≠ j → 2 * r ≤ ‖pts i - pts j‖ := by
    intro i j hij
    have hval_ne : pts i ≠ pts j := fun heq ↦ hij (eF.injective (Subtype.ext heq))
    exact hFsep (eF i).2 (eF j).2 hval_ne
  have hpts_vol :
      (m : ℝ) * ω * r ^ n ≤ MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← hFcard_m]
    exact hpack_vol F hFE hFsep
  have hmax_net : ∀ y ∈ E, ∃ j : Fin m, ‖y - pts j‖ < 2 * r := by
    intro y hy
    by_contra hnot
    push Not at hnot
    have hy_sepF : ∀ z ∈ F, 2 * r ≤ ‖y - z‖ := by
      intro z hz
      simpa [pts] using hnot (eF.symm ⟨z, hz⟩)
    have hy_notF : y ∉ F := by
      intro hyF
      have h0 := hy_sepF y hyF
      rw [sub_self, norm_zero] at h0
      linarith
    have hGood_succ : Good (m + 1) := by
      refine ⟨insert y F, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hy_notF, hFcard_m]
      · rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hy, hFE⟩
      · rw [Finset.coe_insert]
        exact Set.pairwise_insert.mpr
          ⟨hFsep, fun z hz _ ↦ ⟨hy_sepF z hz, by rw [norm_sub_rev]; exact hy_sepF z hz⟩⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (hGood_le (m + 1) hGood_succ)
      hGood_succ
  have hcover_Ω : ∀ x ∈ Ω, ∃ j : Fin m, ‖x - pts j‖ < (2 + Real.sqrt n) * r := by
    intro x hx
    obtain ⟨y, hy_closed, hxy⟩ := clamp_eroded_approx hr ha hx
    have hyE : y ∈ E := hE_eq.symm ▸ hy_closed
    obtain ⟨j, hyj⟩ := hmax_net y hyE
    refine ⟨j, ?_⟩
    have htri : ‖x - pts j‖ ≤ ‖x - y‖ + ‖y - pts j‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - pts j)
    calc
      ‖x - pts j‖ ≤ ‖x - y‖ + ‖y - pts j‖ := htri
      _ < Real.sqrt n * r + 2 * r := add_lt_add_of_le_of_lt hxy hyj
      _ = (2 + Real.sqrt n) * r := by ring
  refine ⟨m, pts, hm, hpts_mem, hpts_sep, hpts_vol, ?_, ?_⟩
  · rw [isConvexPartition_iff, Spectral.isMeasurePartition_iff]
    refine ⟨⟨hm, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      refine ⟨pts i, ?_⟩
      rw [SetLike.mem_coe, mem_openVoronoiCell_iff]
      refine ⟨(mem_erodedSet_iff.mp (hpts_mem i)).1, fun j hij ↦ ?_⟩
      rw [sub_self, norm_zero]
      linarith [hpts_sep i j hij.symm]
    · intro i x hx
      exact (mem_openVoronoiCell_iff.mp hx).1
    · intro i j hij
      have hemp : (openVoronoiCell Ω pts i : Set (EuclideanSpace ℝ (Fin n))) ∩
          (openVoronoiCell Ω pts j : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_openVoronoiCell_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
        exact lt_asymm (hi j hij.symm) (hj i hij)
      rw [hemp, MeasureTheory.measure_empty]
    · let P := {p : Fin m × Fin m // p.1 ≠ p.2}
      let H : P → Set (EuclideanSpace ℝ (Fin n)) := fun p ↦
        {x : EuclideanSpace ℝ (Fin n) |
          ⟪x, pts p.1.2 - pts p.1.1⟫ = (‖pts p.1.2‖ ^ 2 - ‖pts p.1.1‖ ^ 2) / 2}
      have hsub_rem :
          (Ω : Set (EuclideanSpace ℝ (Fin n))) \
            (⋃ i : Fin m, (openVoronoiCell Ω pts i : Set (EuclideanSpace ℝ (Fin n)))) ⊆
          ⋃ p : P, H p := by
        rintro x ⟨hxΩ, hx_not⟩
        have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
        obtain ⟨i₀, _, hi₀_min⟩ :=
          Finset.exists_min_image Finset.univ (fun i : Fin m ↦ ‖x - pts i‖) huniv_ne
        have hx_not_i₀ : x ∉ openVoronoiCell Ω pts i₀ := fun hmem ↦
          hx_not (Set.mem_iUnion.mpr ⟨i₀, hmem⟩)
        rw [mem_openVoronoiCell_iff] at hx_not_i₀
        push Not at hx_not_i₀
        obtain ⟨j, hji₀, hj_le⟩ := hx_not_i₀ hxΩ
        have heq_norm : ‖x - pts i₀‖ = ‖x - pts j‖ :=
          le_antisymm (hi₀_min j (Finset.mem_univ j)) hj_le
        refine Set.mem_iUnion.mpr ⟨⟨(i₀, j), hji₀.symm⟩, ?_⟩
        change ⟪x, pts j - pts i₀⟫ = (‖pts j‖ ^ 2 - ‖pts i₀‖ ^ 2) / 2
        have hdiff := norm_sub_sq_diff_eq x (pts i₀) (pts j)
        rw [heq_norm, sub_self] at hdiff
        linarith
      have hnull_union : MeasureTheory.volume (⋃ p : P, H p) = 0 := by
        rw [MeasureTheory.measure_iUnion_null_iff]
        intro p
        have hv_ne : pts p.1.2 - pts p.1.1 ≠ 0 := by
          intro hzero
          have hsep := hpts_sep p.1.2 p.1.1 p.2.symm
          rw [hzero, norm_zero] at hsep
          linarith
        exact MeasureTheory.Measure.addHaar_setOf_inner_eq MeasureTheory.volume hv_ne _
      exact MeasureTheory.measure_mono_null hsub_rem hnull_union
    · intro i
      have hcell_eq :
          (openVoronoiCell Ω pts i : Set (EuclideanSpace ℝ (Fin n))) =
            (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
              ⋂ j : Fin m,
                {x : EuclideanSpace ℝ (Fin n) | j ≠ i → ‖x - pts i‖ < ‖x - pts j‖} := by
        ext x
        simp [mem_openVoronoiCell_iff]
      rw [hcell_eq]
      refine (Convex.convex_orthotopeOpen a).inter (convex_iInter fun j ↦ ?_)
      by_cases hij : j = i
      · subst hij
        have huniv :
            {x : EuclideanSpace ℝ (Fin n) | j ≠ j → ‖x - pts j‖ < ‖x - pts j‖} = Set.univ := by
          ext x
          simp
        rw [huniv]
        exact convex_univ
      · have hset :
            {x : EuclideanSpace ℝ (Fin n) | j ≠ i → ‖x - pts i‖ < ‖x - pts j‖} =
              {x : EuclideanSpace ℝ (Fin n) |
                ⟪x, pts j - pts i⟫ < (‖pts j‖ ^ 2 - ‖pts i‖ ^ 2) / 2} := by
          ext x
          simp [hij, norm_sub_lt_iff_inner_lt]
        rw [hset]
        exact convex_halfspace_lt _ _
  · intro i
    have hsub_ball :
        (openVoronoiCell Ω pts i : Set (EuclideanSpace ℝ (Fin n))) ⊆
          Metric.closedBall (pts i) ((2 + Real.sqrt n) * r) := by
      intro x hx
      have hclosed := openVoronoiCell_subset_closedVoronoiCell Ω pts i hx
      rw [mem_closedVoronoiCell_iff] at hclosed
      obtain ⟨j, hj⟩ := hcover_Ω x hclosed.1
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_cases hij : j = i
      · subst hij
        exact hj.le
      · exact (hclosed.2 j hij).trans hj.le
    calc
      Metric.diam (openVoronoiCell Ω pts i : Set (EuclideanSpace ℝ (Fin n)))
        ≤ Metric.diam (Metric.closedBall (pts i) ((2 + Real.sqrt n) * r)) :=
          Metric.diam_mono hsub_ball Metric.isBounded_closedBall
      _ ≤ 2 * ((2 + Real.sqrt n) * r) := Metric.diam_closedBall (by positivity)
      _ = 2 * (2 + Real.sqrt n) * r := by ring

end Papers.arxiv_2603_16135

end
