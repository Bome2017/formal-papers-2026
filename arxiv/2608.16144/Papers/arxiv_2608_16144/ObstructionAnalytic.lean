module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.LaplaceEstimates
public import Papers.arxiv_2608_16144.ObstructionDist

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Strict Sub-Gaussian Bound and Strong Two-Sided Curvature for the Obstruction Law

This module formalizes Sections 12.2 (`ssec:the strict Laplace inequality`) and 12.3 (curvature
verification) of Zhen Fu and Jiange Li, *"Central limit theorem in Rényi divergence for lattice
random variables"* (`arXiv:2608.16144`), under standard Lean axioms:

## Main declarations

* Nearest-peak decomposition (`eq:remainder-definition`, `eq:psi-remainder`):
  `Papers.arxiv_2608_16144.obstructionRemainderDelta`,
  `Papers.arxiv_2608_16144.obstructionCellV`,
  `Papers.arxiv_2608_16144.obstructionCenter_mem_obstructionCellV`,
  `Papers.arxiv_2608_16144.exists_mem_obstructionCellV`,
  `Papers.arxiv_2608_16144.obstructionRemainderDelta_nonneg`, and
  `Papers.arxiv_2608_16144.obstructionRemainderDelta_le`.
* Strict sub-Gaussian inequality and zero locus of `A` (Section 12.2, `thm:obstruction`(1)):
  `Papers.arxiv_2608_16144.obstructionPsi_lt_one_of_ne_zero`,
  `Papers.arxiv_2608_16144.mgf_obstructionMeasure_lt_exp_half_sq`,
  `Papers.arxiv_2608_16144.condSG_obstructionMeasure`,
  `Papers.arxiv_2608_16144.laplaceDefectA_obstructionMeasure_eq`, and
  `Papers.arxiv_2608_16144.laplaceDefectA_obstructionMeasure_eq_zero_iff`.
* Strong two-sided curvature condition (Section 12.3, `thm:obstruction`(2), `eq:c1`, `eq:c2`):
  `Papers.arxiv_2608_16144.abs_deriv_obstructionRemainderDelta_le`,
  `Papers.arxiv_2608_16144.abs_iteratedDeriv_two_obstructionRemainderDelta_le`,
  `Papers.arxiv_2608_16144.condC1_obstructionMeasure`,
  `Papers.arxiv_2608_16144.tendsto_iteratedDeriv_two_laplaceDefectA_obstructionMeasure_zero`,
  `Papers.arxiv_2608_16144.obstruction_strong_curvature`, and
  `Papers.arxiv_2608_16144.condC_obstructionMeasure`.

## Source correspondence

* Section 12.2 (`ssec:the strict Laplace inequality`, `eq:L-near-origin` through
  `eq:psi-remainder`, lines 2696--2824) and Section 12.3 (`eq:c1` through
  `eq:nearest-derivative-remainder`, lines 2830--2906) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Peak Profile Bounds and Nearest-Peak Cell Decomposition -/

/-- Strict upper bound `obstructionPeakG t < 1` for every `t ≠ 0`. -/
theorem obstructionPeakG_lt_one_of_ne_zero {t : ℝ} (ht : t ≠ 0) : obstructionPeakG t < 1 := by
  have heq : obstructionPeakG |t| = obstructionPeakG t := by
    rcases le_or_gt 0 t with h | h <;> simp [abs_of_nonneg, abs_of_neg, h]
  rw [← heq, ← obstructionPeakG_zero]
  exact strictAntiOn_obstructionPeakG self_mem_Ici (abs_nonneg t) (abs_pos.mpr ht)

/-- Global upper bound `obstructionPeakG t ≤ 1`. -/
theorem obstructionPeakG_le_one (t : ℝ) : obstructionPeakG t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact obstructionPeakG_zero.le
  · exact (obstructionPeakG_lt_one_of_ne_zero ht).le

/-- Quantitative bound `obstructionPeakG 1 ≤ 23 / 24` (`eq:g1-bound`). -/
theorem obstructionPeakG_one_le : obstructionPeakG 1 ≤ 23 / 24 := by
  rw [obstructionPeakG_def, Real.cosh_eq]
  have heq : Real.exp (-(1 ^ 2 / 2 : ℝ)) * ((Real.exp 1 + Real.exp (-1)) / 2) =
      (Real.exp (1 / 2) + (Real.exp (3 / 2))⁻¹) / 2 := by
    rw [← Real.exp_neg, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  rw [heq]
  have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := 4) (by positivity)
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hb hs
  norm_num [Nat.factorial] at hb hs
  have h2 : (Real.exp (3 / 2))⁻¹ ≤ 16 / 67 := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  linarith

/-- Quadratic tail bound `obstructionPeakG u ≤ exp (-(u^2 / 4))` for `4 ≤ |u|` (`eq:g-tail`). -/
theorem obstructionPeakG_le_exp_neg_quarter_sq {u : ℝ} (hu : 4 ≤ |u|) :
    obstructionPeakG u ≤ Real.exp (-(u ^ 2 / 4)) := by
  rw [obstructionPeakG_def]
  refine (mul_le_mul_of_nonneg_left (cosh_le_exp_abs u) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by rw [← sq_abs u]; nlinarith)

/-- Convergence `obstructionPeakG (u k) → 1` forces `u k → 0`. -/
theorem tendsto_zero_of_tendsto_obstructionPeakG_one {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto (fun k ↦ obstructionPeakG (u k)) l (𝓝 1)) :
    Tendsto u l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hu.eventually (Ioi_mem_nhds (obstructionPeakG_lt_one_of_ne_zero hε.ne'))]
    with k hk
  simp only [Real.dist_eq, sub_zero]
  by_contra hle
  have hg_abs : obstructionPeakG |u k| = obstructionPeakG (u k) := by
    rcases le_or_gt 0 (u k) with h | h <;> simp [abs_of_nonneg, abs_of_neg, h]
  linarith [strictAntiOn_obstructionPeakG.antitoneOn (mem_Ici.mpr hε.le)
    (abs_nonneg (u k)) (not_lt.mp hle)]

/-- Nearest-peak remainder `Δ_{j+1}(t) = ψ(t) - ω_{j+1} * g(t - b_{j+1})`
(`eq:remainder-definition`). -/
def obstructionRemainderDelta (j : ℕ) (t : ℝ) : ℝ :=
  obstructionPsi t - obstructionOmega j * obstructionPeakG (t - obstructionCenter j)

/-- Definitional unfolding of `obstructionRemainderDelta`. -/
theorem obstructionRemainderDelta_def (j : ℕ) (t : ℝ) :
    obstructionRemainderDelta j t =
      obstructionPsi t - obstructionOmega j * obstructionPeakG (t - obstructionCenter j) := by rfl

/-- Partition cell `V_{j+1}` around `obstructionCenter j` covering `(5, ∞)`:
`V_1 = (5, (b_1 + b_2)/2]` for `j = 0`, and `V_{j+2} = ((b_{j+1} + b_{j+2})/2,
(b_{j+2} + b_{j+3})/2]` for `j + 1`. -/
def obstructionCellV : ℕ → Set ℝ
  | 0 => Set.Ioc 5 ((obstructionCenter 0 + obstructionCenter 1 : ℝ) / 2)
  | j + 1 => Set.Ioc ((obstructionCenter j + obstructionCenter (j + 1) : ℝ) / 2)
      ((obstructionCenter (j + 1) + obstructionCenter (j + 2) : ℝ) / 2)

/-- Evaluation of `obstructionCellV` at `0`. -/
@[simp] theorem obstructionCellV_zero :
    obstructionCellV 0 = Set.Ioc 5 ((obstructionCenter 0 + obstructionCenter 1 : ℝ) / 2) := by rfl

/-- Evaluation of `obstructionCellV` at `j + 1`. -/
@[simp] theorem obstructionCellV_succ (j : ℕ) :
    obstructionCellV (j + 1) =
      Set.Ioc ((obstructionCenter j + obstructionCenter (j + 1) : ℝ) / 2)
        ((obstructionCenter (j + 1) + obstructionCenter (j + 2) : ℝ) / 2) := by rfl

private def bNat (m : ℕ) : ℝ := 10 * (m : ℝ) ^ 2
private lemma bNat_zero : bNat 0 = 0 := by simp [bNat]
private lemma bNat_succ (j : ℕ) : bNat (j + 1) = (obstructionCenter j : ℝ) := by
  simp [bNat, obstructionCenter_def]

private lemma obstructionCellV_eq_bNat (j : ℕ) :
    obstructionCellV j =
      Set.Ioc ((bNat j + bNat (j + 1)) / 2) ((bNat (j + 1) + bNat (j + 2)) / 2) := by
  cases j with
  | zero =>
    rw [obstructionCellV_zero, bNat_zero, bNat_succ, bNat_succ]
    congr 1; simp [obstructionCenter_def]; norm_num
  | succ j => rw [obstructionCellV_succ, bNat_succ, bNat_succ, bNat_succ]

/-- Every center `obstructionCenter j` lies in its cell `obstructionCellV j`. -/
theorem obstructionCenter_mem_obstructionCellV (j : ℕ) :
    (obstructionCenter j : ℝ) ∈ obstructionCellV j := by
  rw [obstructionCellV_eq_bNat, ← bNat_succ, Set.mem_Ioc]
  dsimp [bNat]; push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor <;> nlinarith

/-- Every `t > 5` belongs to `obstructionCellV j` for some `j : ℕ`. -/
theorem exists_mem_obstructionCellV {t : ℝ} (ht : 5 < t) :
    ∃ j : ℕ, t ∈ obstructionCellV j := by
  classical
  let mid : ℕ → ℝ := fun m ↦ (bNat m + bNat (m + 1)) / 2
  have hex : ∃ m : ℕ, t ≤ mid m := ⟨⌈t⌉₊, by
    dsimp [mid, bNat]; push_cast
    nlinarith [Nat.le_ceil t, Nat.cast_nonneg (α := ℝ) ⌈t⌉₊]⟩
  have hm_ne : Nat.find hex ≠ 0 := by
    intro hm0
    have h5 : mid 0 = 5 := by dsimp [mid, bNat]; norm_num
    have hle := Nat.find_spec hex
    rw [hm0, h5] at hle
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hspec : t ≤ mid (j + 1) := by rw [← Nat.succ_eq_add_one, ← hj]; exact Nat.find_spec hex
  have hmin : ¬ t ≤ mid j := Nat.find_min hex (by omega)
  refine ⟨j, ?_⟩
  rw [obstructionCellV_eq_bNat]
  exact ⟨not_le.mp hmin, hspec⟩

/-- If `t k → ∞` and `t k ∈ obstructionCellV (idx k)` eventually, then `idx k → ∞`. -/
theorem tendsto_atTop_of_mem_obstructionCellV {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {idx : ι → ℕ} (ht : Tendsto t l atTop)
    (hmem : ∀ᶠ k in l, t k ∈ obstructionCellV (idx k)) :
    Tendsto idx l atTop := by
  rw [tendsto_atTop]; intro N
  let B : ℝ := (bNat N + bNat (N + 1)) / 2
  filter_upwards [ht.eventually (Ioi_mem_atTop B), hmem] with k hkB hk_mem
  rw [obstructionCellV_eq_bNat, Set.mem_Ioc] at hk_mem
  by_contra hlt
  have hR : ((idx k + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (Nat.succ_le_of_lt (not_le.mp hlt))
  have hmid : (bNat (idx k + 1) + bNat (idx k + 2)) / 2 ≤ B := by
    dsimp [B, bNat] at hR ⊢; push_cast at hR ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) (idx k)]
  linarith [show B < t k from hkB, hk_mem.2]

private lemma cell_dist_gt {j m : ℕ} {t : ℝ} (ht : t ∈ obstructionCellV j) (hm : j + 1 < m) :
    10 * ((m - (j + 1) : ℕ) : ℝ) + 10 * ((j : ℝ) + 1) - 15 ≤ bNat m - t := by
  rw [obstructionCellV_eq_bNat, Set.mem_Ioc] at ht
  obtain ⟨k, hk_pos, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ m = (j + 1) + k := ⟨m - (j + 1), by omega, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  have hmid : 10 * (k : ℝ) + 10 * ((j : ℝ) + 1) - 15 ≤
      bNat ((j + 1) + k) - (bNat (j + 1) + bNat (j + 2)) / 2 := by
    dsimp [bNat]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  linarith [ht.2]

private lemma cell_dist_lt {j m : ℕ} {t : ℝ} (ht : t ∈ obstructionCellV j) (hm : m < j + 1) :
    10 * (((j + 1) - m : ℕ) : ℝ) + 10 * ((j : ℝ) + 1) - 15 ≤ t - bNat m := by
  rw [obstructionCellV_eq_bNat, Set.mem_Ioc] at ht
  set k : ℕ := (j + 1) - m
  have hk_ge : 1 ≤ k := by omega
  have hm_eq : (m : ℝ) = ((j : ℝ) + 1) - (k : ℝ) := by
    have : (m : ℝ) + (k : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (by omega : m + k = j + 1)
    linarith
  have hk_quad : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    rcases eq_or_ne k 1 with hk1 | _
    · rw [hk1]; norm_num
    · have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      nlinarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge
  have hjk : (0 : ℝ) ≤ ((j : ℝ) + 1 - (k : ℝ)) * ((k : ℝ) - 1) := by
    rw [← hm_eq]; exact mul_nonneg (Nat.cast_nonneg m) (by linarith)
  have hmid : 10 * (k : ℝ) + 10 * ((j : ℝ) + 1) - 15 ≤
      (bNat j + bNat (j + 1)) / 2 - bNat m := by
    dsimp [bNat]; rw [hm_eq]; push_cast; nlinarith
  linarith [ht.1]

private lemma cell_dist_add {j n : ℕ} {t : ℝ} (ht : t ∈ obstructionCellV j) :
    10 * ((n : ℝ) + 1) + 10 * ((j : ℝ) + 1) - 5 ≤ t + (obstructionCenter n : ℝ) := by
  rw [obstructionCellV_eq_bNat, Set.mem_Ioc] at ht
  rw [← bNat_succ]
  have hmid : 10 * ((n : ℝ) + 1) + 10 * ((j : ℝ) + 1) - 5 ≤
      (bNat j + bNat (j + 1)) / 2 + bNat (n + 1) := by
    dsimp [bNat]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n,
      sq_nonneg (j : ℝ), sq_nonneg (n : ℝ)]
  linarith [ht.1]

private lemma cell_lower_bounds {j : ℕ} {t : ℝ} (ht : t ∈ obstructionCellV j) :
    5 + 10 * (j : ℝ) ≤ t ∧
      (∀ n : ℕ, n ≠ j → 5 + 10 * (j : ℝ) ≤ |t - (obstructionCenter n : ℝ)|) ∧
      (∀ n : ℕ, 5 + 10 * (j : ℝ) ≤ t + (obstructionCenter n : ℝ)) := by
  refine ⟨?_, fun n hn ↦ ?_, fun n ↦ ?_⟩
  · have hd := cell_dist_lt (m := 0) ht (Nat.succ_pos j)
    rw [bNat_zero, sub_zero] at hd
    have : (1 : ℝ) ≤ ((j + 1 - 0 : ℕ) : ℝ) := by simp
    linarith
  · rw [← bNat_succ]
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hd := cell_dist_lt ht (Nat.succ_lt_succ hlt)
      have hk : (1 : ℝ) ≤ (((j + 1) - (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ (j + 1) - (n + 1))
      exact (by linarith : 5 + 10 * (j : ℝ) ≤ t - bNat (n + 1)).trans (le_abs_self _)
    · have hd := cell_dist_gt ht (Nat.succ_lt_succ hgt)
      have hk : (1 : ℝ) ≤ (((n + 1) - (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ (n + 1) - (j + 1))
      exact (by linarith : 5 + 10 * (j : ℝ) ≤ bNat (n + 1) - t).trans
        (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  · linarith [cell_dist_add (n := n) ht, Nat.cast_nonneg (α := ℝ) n]

private lemma exp_one_gt_two_aux : (2 : ℝ) < Real.exp 1 := by
  have hs := Real.sum_le_exp_of_nonneg zero_le_one 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
  norm_num [Nat.factorial] at hs; linarith

private lemma tsum_exp_quarter_linear_le {a : ℝ} (ha : 5 ≤ a) :
    (∑' k : ℕ, Real.exp (-((a + 10 * (k : ℝ)) ^ 2 / 4))) ≤ 2 * Real.exp (-(a ^ 2 / 4)) := by
  have hgeom : Summable (fun k : ℕ ↦ Real.exp (-(a ^ 2 / 4)) * (Real.exp (-25)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-25 : ℝ) < 0))).mul_left _
  have hterm : ∀ k : ℕ, Real.exp (-((a + 10 * (k : ℝ)) ^ 2 / 4)) ≤
      Real.exp (-(a ^ 2 / 4)) * (Real.exp (-25)) ^ k := fun k ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm hgeom
  have hle := hsum.tsum_le_tsum hterm hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-25 : ℝ) < 0))] at hle
  have hexp25 : Real.exp (-25) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    exact exp_one_gt_two_aux.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 25))
  have hinv : (1 - Real.exp (-25))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  exact hle.trans ((mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le).trans_eq (mul_comm _ _))

private lemma master_cell_series_bound {j : ℕ} {t M e₀ : ℝ} (ht : t ∈ obstructionCellV j)
    (hM_t : M ≤ t) (hM_sub : ∀ n : ℕ, n ≠ j → M ≤ |t - (obstructionCenter n : ℝ)|)
    (hM_add : ∀ n : ℕ, M ≤ t + (obstructionCenter n : ℝ)) {G : ℝ → ℝ}
    (he₀ : |e₀| ≤ Real.exp (-(t ^ 2 / 4)))
    (hG : ∀ u : ℝ, M ≤ |u| → |G u| ≤ Real.exp (-(u ^ 2 / 4))) :
    |(1 - obstructionV) * G t + (obstructionV - obstructionR) * e₀ +
        ∑' n : ℕ, obstructionOmega n *
          ((if n = j then 0 else G (t - obstructionCenter n)) +
            G (t + obstructionCenter n))| ≤
      6 * Real.exp (-((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4) := by
  set a : ℝ := 10 * ((j : ℝ) + 1) - 5
  have ha : 5 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have h1v : 0 ≤ 1 - obstructionV := sub_nonneg.mpr obstructionV_lt_one.le
  have hvr : 0 ≤ obstructionV - obstructionR := sub_nonneg.mpr obstructionR_lt_obstructionV.le
  have hcentral : |(1 - obstructionV) * G t + (obstructionV - obstructionR) * e₀| ≤
      Real.exp (-((t - bNat 0) ^ 2 / 4)) := by
    have hGt : |G t| ≤ Real.exp (-(t ^ 2 / 4)) := hG t (hM_t.trans (le_abs_self t))
    calc |(1 - obstructionV) * G t + (obstructionV - obstructionR) * e₀|
        ≤ (1 - obstructionV) * |G t| + (obstructionV - obstructionR) * |e₀| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg h1v, abs_of_nonneg hvr])
      _ ≤ (1 - obstructionV) * Real.exp (-(t ^ 2 / 4)) +
            (obstructionV - obstructionR) * Real.exp (-(t ^ 2 / 4)) :=
          add_le_add (mul_le_mul_of_nonneg_left hGt h1v) (mul_le_mul_of_nonneg_left he₀ hvr)
      _ ≤ 1 * Real.exp (-(t ^ 2 / 4)) := by
          nlinarith [obstructionR_pos, Real.exp_pos (-(t ^ 2 / 4))]
      _ = Real.exp (-((t - bNat 0) ^ 2 / 4)) := by rw [one_mul, bNat_zero, sub_zero]
  let flin : ℕ → ℝ := fun k ↦ Real.exp (-((a + 10 * (k : ℝ)) ^ 2 / 4))
  have hflin_sum : Summable flin := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (fun k ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-25 : ℝ) < 0))).mul_left (Real.exp (-(a ^ 2 / 4))))
  have hsub_term : ∀ m : ℕ, m ≠ j + 1 →
      Real.exp (-((t - bNat m) ^ 2 / 4)) ≤ flin ((max m (j + 1) - min m (j + 1)) - 1) := by
    intro m hm; dsimp [flin]
    refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ (by norm_num)))
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have hd := cell_dist_lt ht hlt
      rw [show max m (j + 1) - min m (j + 1) - 1 = (j + 1 - m) - 1 by omega]
      have hpos : 0 ≤ a + 10 * ((((j + 1 - m) - 1 : ℕ) : ℝ)) := by positivity
      have heq : a + 10 * ((((j + 1 - m) - 1 : ℕ) : ℝ)) =
          10 * (((j + 1 - m : ℕ) : ℝ)) + 10 * ((j : ℝ) + 1) - 15 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j + 1 - m)]; dsimp [a]; push_cast; ring
      rw [heq] at hpos ⊢; nlinarith
    · have hd := cell_dist_gt ht hgt
      rw [show max m (j + 1) - min m (j + 1) - 1 = (m - (j + 1)) - 1 by omega]
      have hpos : 0 ≤ a + 10 * ((((m - (j + 1)) - 1 : ℕ) : ℝ)) := by positivity
      have heq : a + 10 * ((((m - (j + 1)) - 1 : ℕ) : ℝ)) =
          10 * (((m - (j + 1) : ℕ) : ℝ)) + 10 * ((j : ℝ) + 1) - 15 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m - (j + 1))]; dsimp [a]; push_cast; ring
      rw [heq] at hpos ⊢; rw [show (t - bNat m) ^ 2 = (bNat m - t) ^ 2 by ring]; nlinarith
  let gSub : ℕ → ℝ := fun n ↦
    if n = j then 0 else Real.exp (-((t - obstructionCenter n) ^ 2 / 4))
  let gAdd : ℕ → ℝ := fun n ↦ Real.exp (-((t + obstructionCenter n) ^ 2 / 4))
  have hgAdd_le : ∀ n : ℕ, gAdd n ≤ flin n := fun n ↦ by
    dsimp [gAdd, flin]
    refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ (by norm_num)))
    have hd := cell_dist_add (n := n) ht
    have hlo : a + 10 * (n : ℝ) ≤ 10 * ((n : ℝ) + 1) + 10 * ((j : ℝ) + 1) - 5 := by
      dsimp [a]; linarith
    have hpos : 0 ≤ a + 10 * (n : ℝ) := by positivity
    nlinarith
  have hgAdd_sum : Summable gAdd :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hgAdd_le hflin_sum
  have hgSub_tail : ∀ k : ℕ, gSub (k + (j + 1)) ≤ flin k := fun k ↦ by
    have hne : k + (j + 1) ≠ j := by omega
    have hne' : k + (j + 1) + 1 ≠ j + 1 := by omega
    simp only [gSub, hne, ↓reduceIte, ← bNat_succ]
    exact (hsub_term (k + (j + 1) + 1) hne').trans_eq (by congr 1; omega)
  have hgSub_sum : Summable gSub := (summable_nat_add_iff (j + 1)).mp <|
    Summable.of_nonneg_of_le (fun k ↦ by dsimp [gSub]; split_ifs <;> positivity)
      hgSub_tail hflin_sum
  let term : ℕ → ℝ := fun n ↦ obstructionOmega n *
    ((if n = j then 0 else G (t - obstructionCenter n)) + G (t + obstructionCenter n))
  have hterm_abs : ∀ n : ℕ, ‖term n‖ ≤ gSub n + gAdd n := fun n ↦ by
    rw [Real.norm_eq_abs]; dsimp [term, gSub, gAdd]
    rw [abs_mul, abs_of_pos (obstructionOmega_pos n)]
    have h1 : |if n = j then 0 else G (t - obstructionCenter n)| ≤
        if n = j then 0 else Real.exp (-((t - obstructionCenter n) ^ 2 / 4)) := by
      split_ifs with hnj
      · simp
      · exact hG _ (hM_sub n hnj)
    have h2 : |G (t + obstructionCenter n)| ≤ Real.exp (-((t + obstructionCenter n) ^ 2 / 4)) :=
      hG _ ((hM_add n).trans (le_abs_self _))
    exact (mul_le_of_le_one_left (abs_nonneg _) (obstructionOmega_lt_one n).le).trans
      ((abs_add_le _ _).trans (add_le_add h1 h2))
  have hterm_norm : Summable (fun n ↦ ‖term n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_abs (hgSub_sum.add hgAdd_sum)
  have htsum_abs : |∑' n : ℕ, term n| ≤ ∑' n : ℕ, gSub n + ∑' n : ℕ, gAdd n :=
    (Real.norm_eq_abs _).symm.trans_le <| (norm_tsum_le_tsum_norm hterm_norm).trans <|
      (hterm_norm.tsum_le_tsum hterm_abs (hgSub_sum.add hgAdd_sum)).trans_eq
        (hgSub_sum.tsum_add hgAdd_sum)
  have hsplit_sub : Real.exp (-((t - bNat 0) ^ 2 / 4)) + ∑' n : ℕ, gSub n ≤
      2 * ∑' k : ℕ, flin k := by
    rw [← hgSub_sum.sum_add_tsum_nat_add (j + 1)]
    have htail_le : (∑' k : ℕ, gSub (k + (j + 1))) ≤ ∑' k : ℕ, flin k :=
      (hgSub_sum.comp_injective (add_left_injective (j + 1))).tsum_le_tsum hgSub_tail hflin_sum
    have hfin_eq : Real.exp (-((t - bNat 0) ^ 2 / 4)) + ∑ n ∈ Finset.range (j + 1), gSub n =
        ∑ m ∈ Finset.range (j + 1), Real.exp (-((t - bNat m) ^ 2 / 4)) := by
      rw [Finset.sum_range_succ gSub j, show gSub j = 0 by simp [gSub], add_zero,
        Finset.sum_range_succ' (fun m ↦ Real.exp (-((t - bNat m) ^ 2 / 4))) j, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [gSub, (Finset.mem_range.mp hn).ne, bNat_succ]
    have hfin_le : (∑ m ∈ Finset.range (j + 1), Real.exp (-((t - bNat m) ^ 2 / 4))) ≤
        ∑ k ∈ Finset.range (j + 1), flin k := by
      rw [← Finset.sum_range_reflect flin (j + 1)]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hlt : m < j + 1 := Finset.mem_range.mp hm
      exact (hsub_term m hlt.ne).trans_eq (by congr 1; omega)
    have hpart_le := hflin_sum.sum_le_tsum (Finset.range (j + 1)) fun _ _ ↦ (Real.exp_pos _).le
    linarith
  have hadd_le : (∑' n : ℕ, gAdd n) ≤ ∑' k : ℕ, flin k := hgAdd_sum.tsum_le_tsum hgAdd_le hflin_sum
  have hlin_bound := tsum_exp_quarter_linear_le ha
  rw [show -((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4 = -(a ^ 2 / 4) by dsimp [a]; ring]
  linarith [abs_add_le ((1 - obstructionV) * G t + (obstructionV - obstructionR) * e₀)
    (∑' n : ℕ, term n)]

private lemma summable_peak_series_of_quad_bound {F : ℝ → ℝ} {C₀ : ℝ}
    (hF : ∀ u : ℝ, |F u| ≤ Real.exp (-(u ^ 2 / 4) + C₀)) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ y : ℝ, |y| ≤ R → ∀ n : ℕ,
      obstructionOmega n * (|F (y - obstructionCenter n)| + |F (y + obstructionCenter n)|) ≤
        u n := by
  refine ⟨fun n ↦ 2 * Real.exp (C₀ + R ^ 2 / 4 - 12) * (Real.exp (-12)) ^ n,
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-12 : ℝ) < 0))).mul_left _, fun y hy n ↦ ?_⟩
  set b : ℝ := (obstructionCenter n : ℝ)
  have hb_ge : 10 * ((n : ℝ) + 1) ≤ b := by
    dsimp [b]; rw [obstructionCenter_def]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hb_sq : 12 + 12 * (n : ℝ) ≤ b ^ 2 / 8 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hy_sq : y ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hshift : ∀ s : ℝ, s ^ 2 = b ^ 2 →
      |F (y + s)| ≤ Real.exp (C₀ + R ^ 2 / 4 - 12) * (Real.exp (-12)) ^ n := fun s hs2 ↦ by
    refine (hF (y + s)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (2 * y + s)])
  have h1 : |F (y - b)| ≤ Real.exp (C₀ + R ^ 2 / 4 - 12) * (Real.exp (-12)) ^ n := by
    simpa [sub_eq_add_neg] using hshift (-b) (neg_sq b)
  have h2 : |F (y + b)| ≤ Real.exp (C₀ + R ^ 2 / 4 - 12) * (Real.exp (-12)) ^ n := hshift b rfl
  refine (mul_le_of_le_one_left (by positivity) (obstructionOmega_lt_one n).le).trans ?_
  linarith

private lemma tsum_peak_sub_single (j : ℕ) (t : ℝ) {F : ℝ → ℝ} {C₀ : ℝ}
    (hF : ∀ u : ℝ, |F u| ≤ Real.exp (-(u ^ 2 / 4) + C₀)) :
    (∑' n : ℕ, obstructionOmega n *
        (F (t - obstructionCenter n) + F (t + obstructionCenter n))) -
      obstructionOmega j * F (t - obstructionCenter j) =
      ∑' n : ℕ, obstructionOmega n *
        ((if n = j then 0 else F (t - obstructionCenter n)) + F (t + obstructionCenter n)) := by
  obtain ⟨u, hu_sum, hu_bd⟩ := summable_peak_series_of_quad_bound hF |t|
  have hfull : Summable (fun n : ℕ ↦ obstructionOmega n *
      (F (t - obstructionCenter n) + F (t + obstructionCenter n))) :=
    Summable.of_norm_bounded hu_sum fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (obstructionOmega_pos n)]
      exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (obstructionOmega_pos n).le).trans
        (hu_bd t le_rfl n)
  let single : ℕ → ℝ := fun n ↦
    if n = j then obstructionOmega j * F (t - obstructionCenter j) else 0
  have hsingle_sum : Summable single := summable_of_ne_finset_zero (s := {j}) fun n hn ↦ by
    simp [single, Finset.mem_singleton.not.mp hn]
  have hsingle_tsum : ∑' n : ℕ, single n = obstructionOmega j * F (t - obstructionCenter j) := by
    rw [tsum_eq_single j (fun n hn ↦ by simp [single, hn])]; simp [single]
  rw [← hsingle_tsum, ← hfull.tsum_sub hsingle_sum]
  refine tsum_congr fun n ↦ ?_
  dsimp [single]; split_ifs with hnj <;> [subst hnj; skip] <;> ring

private lemma obstructionRemainderDelta_series_eq (j : ℕ) (t : ℝ) :
    obstructionRemainderDelta j t =
      (1 - obstructionV) * obstructionPeakG t +
        (obstructionV - obstructionR) * Real.exp (-(t ^ 2 / 2)) +
        ∑' n : ℕ, obstructionOmega n *
          ((if n = j then 0 else obstructionPeakG (t - obstructionCenter n)) +
            obstructionPeakG (t + obstructionCenter n)) := by
  rw [obstructionRemainderDelta_def, obstructionPsi_def,
    exp_neg_half_sq_mul_mgf_obstructionMeasure_eq,
    ← tsum_peak_sub_single j t (C₀ := 1) fun z ↦ by
      rw [abs_of_pos (obstructionPeakG_pos z)]; exact obstructionPeakG_le_exp_quarter_add_one z]
  ring

/-- Nonnegativity `0 ≤ obstructionRemainderDelta j t` (`eq:psi-remainder`). -/
theorem obstructionRemainderDelta_nonneg (j : ℕ) (t : ℝ) :
    0 ≤ obstructionRemainderDelta j t := by
  rw [obstructionRemainderDelta_series_eq]
  have h1 : 0 ≤ (1 - obstructionV) * obstructionPeakG t :=
    mul_nonneg (sub_nonneg.mpr obstructionV_lt_one.le) (obstructionPeakG_pos t).le
  have h2 : 0 ≤ (obstructionV - obstructionR) * Real.exp (-(t ^ 2 / 2)) :=
    mul_nonneg (sub_nonneg.mpr obstructionR_lt_obstructionV.le) (Real.exp_pos _).le
  have h3 : 0 ≤ ∑' n : ℕ, obstructionOmega n *
      ((if n = j then 0 else obstructionPeakG (t - obstructionCenter n)) +
        obstructionPeakG (t + obstructionCenter n)) :=
    tsum_nonneg fun n ↦ mul_nonneg (obstructionOmega_pos n).le
      (add_nonneg (by split_ifs <;> [exact le_rfl; exact (obstructionPeakG_pos _).le])
        (obstructionPeakG_pos _).le)
  linarith

/-- Gaussian tail bound `obstructionRemainderDelta j t ≤ 6 * exp (-((10(j+1) - 5)^2) / 4)` for
`t ∈ obstructionCellV j` (`eq:psi-remainder`). -/
theorem obstructionRemainderDelta_le {j : ℕ} {t : ℝ} (ht : t ∈ obstructionCellV j) :
    obstructionRemainderDelta j t ≤
      6 * Real.exp (-((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4) := by
  obtain ⟨ht_lo, hsub_lo, hadd_lo⟩ := cell_lower_bounds ht
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [obstructionRemainderDelta_series_eq]
  refine (le_abs_self _).trans (master_cell_series_bound (M := 4) ht (by linarith)
    (fun n hn ↦ by linarith [hsub_lo n hn]) (fun n ↦ by linarith [hadd_lo n]) ?_ ?_)
  · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by nlinarith)
  · intro z hz; rw [abs_of_pos (obstructionPeakG_pos z)]
    exact obstructionPeakG_le_exp_neg_quarter_sq hz

/-- Specialization of `obstructionRemainderDelta_le` at `t = obstructionCenter j`. -/
theorem obstructionRemainderDelta_center_le (j : ℕ) :
    obstructionRemainderDelta j (obstructionCenter j) ≤
      6 * Real.exp (-((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4) :=
  obstructionRemainderDelta_le (obstructionCenter_mem_obstructionCellV j)

/-! ### 2. Strict Sub-Gaussian Inequality (Section 12.2) -/

private lemma mono_on_Ici_of_hasDerivAt {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x ≥ 0, 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) :
    f 0 ≤ f t :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x).deriv ▸ hpos x (interior_subset hx)) self_mem_Ici (mem_Ici.mpr ht) ht

private lemma mono_on_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Set.Icc 0 B, 0 ≤ f' x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 B) : f 0 ≤ f t :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 B)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x).deriv ▸ hpos x (interior_subset hx)) ⟨le_rfl, hB⟩ ht ht.1

private lemma cosh_sub_one_ge_half_sq (t : ℝ) : t ^ 2 / 2 ≤ Real.cosh t - 1 := by
  have hsinh : ∀ u ≥ 0, u ≤ Real.sinh u := fun u hu ↦ by
    have h0 := mono_on_Ici_of_hasDerivAt (f := fun z ↦ Real.sinh z - z)
      (fun z ↦ (Real.hasDerivAt_sinh z).fun_sub (hasDerivAt_id z))
      (fun z _ ↦ by linarith [Real.one_le_cosh z]) hu
    linarith [Real.sinh_zero]
  have hcosh : ∀ s ≥ 0, s ^ 2 / 2 ≤ Real.cosh s - 1 := fun s hs ↦ by
    have h0 := mono_on_Ici_of_hasDerivAt (f := fun z ↦ Real.cosh z - 1 - z ^ 2 / 2)
      (fun z ↦ ((Real.hasDerivAt_cosh z).sub_const 1).fun_sub
        (((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)))
      (fun z hz ↦ by linarith [hsinh z hz]) hs
    norm_num at h0; linarith
  have habs := hcosh |t| (abs_nonneg t)
  have hc : Real.cosh |t| = Real.cosh t := by
    rcases le_or_gt 0 t with h | h <;> simp [abs_of_nonneg, abs_of_neg, h]
  rw [sq_abs, hc] at habs; exact habs

private lemma cosh_mul_sub_quad_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ) :
    Real.cosh (t * x) - 1 - x ^ 2 * (Real.cosh t - 1) ≤
      (x ^ 4 * t ^ 4 / 24) * Real.cosh x := by
  have hstep1 : Real.cosh (t * x) - 1 - x ^ 2 * (Real.cosh t - 1) ≤
      Real.cosh (t * x) - 1 - (t * x) ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (cosh_sub_one_ge_half_sq t) (sq_nonneg x)]
  refine hstep1.trans ?_
  set M : ℝ := Real.cosh x
  set u : ℝ := |t * x|
  have hu_le : u ≤ |x| := by
    dsimp [u]; rw [abs_mul, abs_of_nonneg ht0]
    exact (mul_le_mul_of_nonneg_right ht1 (abs_nonneg x)).trans_eq (one_mul _)
  have hcosh_le : ∀ z ∈ Set.Icc 0 |x|, Real.cosh z ≤ M := fun z hz ↦ by
    have hMx : Real.cosh |x| = M := by
      dsimp [M]; rcases le_or_gt 0 x with h | h <;> simp [abs_of_nonneg, abs_of_neg, h]
    have h0 := mono_on_Ici_of_hasDerivAt (f := fun w ↦ Real.cosh (z + w))
      (fun w ↦ (Real.hasDerivAt_cosh (z + w)).comp w ((hasDerivAt_id w).const_add z) |>.congr_deriv
        (mul_one _))
      (fun w hw ↦ Real.sinh_nonneg_iff.mpr (by linarith [hz.1])) (sub_nonneg.mpr hz.2)
    simpa [hMx] using h0
  have hm1 : ∀ z ∈ Set.Icc 0 |x|, Real.sinh z ≤ M * z := fun z hz ↦ by
    have h0 := mono_on_Icc_of_hasDerivAt (abs_nonneg x) (f := fun w ↦ M * w - Real.sinh w)
      (fun w ↦ (((hasDerivAt_id w).const_mul M).congr_deriv (mul_one M)).fun_sub
        (Real.hasDerivAt_sinh w))
      (fun w hw ↦ by linarith [hcosh_le w hw]) hz
    norm_num at h0; linarith
  have hm2 : ∀ z ∈ Set.Icc 0 |x|, Real.cosh z - 1 ≤ M * z ^ 2 / 2 := fun z hz ↦ by
    have h0 := mono_on_Icc_of_hasDerivAt (abs_nonneg x)
      (f := fun w ↦ M * w ^ 2 / 2 - (Real.cosh w - 1))
      (f' := fun w ↦ M * w - Real.sinh w)
      (fun w ↦ (((((hasDerivAt_pow 2 w).const_mul M).div_const 2).fun_sub
        ((Real.hasDerivAt_cosh w).sub_const 1))).congr_deriv (by ring))
      (fun w hw ↦ by linarith [hm1 w hw]) hz
    norm_num at h0; linarith
  have hm3 : ∀ z ∈ Set.Icc 0 |x|, Real.sinh z - z ≤ M * z ^ 3 / 6 := fun z hz ↦ by
    have h0 := mono_on_Icc_of_hasDerivAt (abs_nonneg x)
      (f := fun w ↦ M * w ^ 3 / 6 - (Real.sinh w - w))
      (f' := fun w ↦ M * w ^ 2 / 2 - (Real.cosh w - 1))
      (fun w ↦ (((((hasDerivAt_pow 3 w).const_mul M).div_const 6).fun_sub
        ((Real.hasDerivAt_sinh w).fun_sub (hasDerivAt_id w)))).congr_deriv (by ring))
      (fun w hw ↦ by linarith [hm2 w hw]) hz
    norm_num at h0; linarith
  have hu_res := mono_on_Icc_of_hasDerivAt (abs_nonneg x)
    (f := fun w ↦ M * w ^ 4 / 24 - (Real.cosh w - 1 - w ^ 2 / 2))
    (f' := fun w ↦ M * w ^ 3 / 6 - (Real.sinh w - w))
    (fun w ↦ (((((hasDerivAt_pow 4 w).const_mul M).div_const 24).fun_sub
      (((Real.hasDerivAt_cosh w).sub_const 1).fun_sub
        ((hasDerivAt_pow 2 w).div_const 2)))).congr_deriv (by ring))
    (fun w hw ↦ by linarith [hm3 w hw]) (t := u) ⟨abs_nonneg _, hu_le⟩
  norm_num at hu_res
  have hcosh_u : Real.cosh u = Real.cosh (t * x) := by
    dsimp [u]; rcases le_or_gt 0 (t * x) with h | h <;> simp [abs_of_nonneg, abs_of_neg, h]
  have hu2 : u ^ 2 = (t * x) ^ 2 := sq_abs _
  have hu4 : u ^ 4 = x ^ 4 * t ^ 4 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = x ^ 4 * t ^ 4 := by rw [hu2]; ring
  rw [hcosh_u, hu2, hu4] at hu_res; linarith

private lemma exp_half_sq_sub_cosh_ge (t : ℝ) :
    t ^ 4 / 12 ≤ Real.exp (t ^ 2 / 2) - Real.cosh t := by
  have hEC : ∀ z : ℝ, Real.cosh z ≤ Real.exp (z ^ 2 / 2) := fun z ↦ by
    have hg := obstructionPeakG_le_one z
    rwa [obstructionPeakG_def, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at hg
  have hd_exp : ∀ w : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2 / 2))
      (Real.exp (w ^ 2 / 2) * w) w := fun w ↦
    (((hasDerivAt_pow 2 w).div_const 2).congr_deriv (by ring)).exp
  have hd1 : ∀ z ≥ 0, 0 ≤ z * Real.exp (z ^ 2 / 2) - Real.sinh z - z ^ 3 / 3 := fun z hz ↦ by
    have h0 := mono_on_Ici_of_hasDerivAt
      (f := fun w ↦ w * Real.exp (w ^ 2 / 2) - Real.sinh w - w ^ 3 / 3)
      (f' := fun w ↦ (w ^ 2 + 1) * Real.exp (w ^ 2 / 2) - Real.cosh w - w ^ 2)
      (fun w ↦ (((((hasDerivAt_id w).fun_mul (hd_exp w)).fun_sub (Real.hasDerivAt_sinh w)).fun_sub
        ((hasDerivAt_pow 3 w).div_const 3))).congr_deriv (by simp only [id_eq]; ring))
      (fun w _ ↦ by
        have h1 := hEC w; have h2 : 1 ≤ Real.exp (w ^ 2 / 2) := Real.one_le_exp (by positivity)
        nlinarith [sq_nonneg w]) hz
    norm_num at h0; linarith
  have hpos : ∀ s ≥ 0, s ^ 4 / 12 ≤ Real.exp (s ^ 2 / 2) - Real.cosh s := fun s hs ↦ by
    have h0 := mono_on_Ici_of_hasDerivAt
      (f := fun w ↦ Real.exp (w ^ 2 / 2) - Real.cosh w - w ^ 4 / 12)
      (f' := fun w ↦ w * Real.exp (w ^ 2 / 2) - Real.sinh w - w ^ 3 / 3)
      (fun w ↦ (((hd_exp w).fun_sub (Real.hasDerivAt_cosh w)).fun_sub
        ((hasDerivAt_pow 4 w).div_const 12)).congr_deriv (by ring))
      (fun w hw ↦ hd1 w hw) hs
    norm_num at h0; linarith
  have habs := hpos |t| (abs_nonneg t)
  have hc : Real.cosh |t| = Real.cosh t := by
    rcases le_or_gt 0 t with h | h <;> simp [abs_of_nonneg, abs_of_neg, h]
  have h4 : |t| ^ 4 = t ^ 4 := by
    calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = t ^ 4 := by rw [sq_abs]; ring
  rw [sq_abs, h4, hc] at habs; exact habs

private lemma remoteBlockSum_pow_four_cosh_le (j : ℕ) :
    remoteBlockSum j (fun k : ℤ ↦ (k : ℝ) ^ 4 * Real.cosh (k : ℝ)) ≤
      Real.exp (-((obstructionCenter j : ℝ) ^ 2 / 8)) := by
  rw [remoteBlockSum_eq_sum]
  set b : ℝ := (obstructionCenter j : ℝ)
  have hb10 : 10 ≤ b := by
    dsimp [b]; rw [obstructionCenter_def]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hpt : ∀ i : Fin 4, obstructionRemotePMF (remotePoint (j, i)) •
      ((remotePoint (j, i) : ℝ) ^ 4 * Real.cosh (remotePoint (j, i) : ℝ)) ≤
      (1 / 2) * (b + 1) ^ 4 * Real.exp (-b ^ 2 / 2 + 2 * b + 1) := fun i ↦ by
    rw [smul_eq_mul, obstructionRemotePMF_remotePoint]
    set x : ℝ := (remotePoint (j, i) : ℝ)
    have hx_lo : b - 1 ≤ |x| := by dsimp [x, b]; exact_mod_cast abs_remotePoint_ge (j, i)
    have hx_hi : |x| ≤ b + 1 := by
      dsimp [x, b]
      rcases i with ⟨_ | _ | _ | _ | i, hi⟩
      · rw [Fin.mk_zero, remotePoint_zero, Int.cast_sub, Int.cast_one, abs_of_nonneg (by linarith)]
        linarith
      · rw [Fin.mk_one, remotePoint_one, Int.cast_add, Int.cast_one, abs_of_nonneg (by linarith)]
      · rw [show (⟨2, hi⟩ : Fin 4) = 2 from rfl, remotePoint_two, Int.cast_neg, abs_neg,
          Int.cast_sub, Int.cast_one, abs_of_nonneg (by linarith)]
        linarith
      · rw [show (⟨3, hi⟩ : Fin 4) = 3 from rfl, remotePoint_three, Int.cast_neg, abs_neg,
          Int.cast_add, Int.cast_one, abs_of_nonneg (by linarith)]
      · omega
    have hx4 : x ^ 4 ≤ (b + 1) ^ 4 := by
      have : x ^ 4 = |x| ^ 4 := by
        calc x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |x| ^ 4 := by ring
      rw [this]; exact pow_le_pow_left₀ (abs_nonneg x) hx_hi 4
    have hcosh : Real.cosh x ≤ Real.exp (b + 1) :=
      (cosh_le_exp_abs x).trans (Real.exp_le_exp.mpr hx_hi)
    have hexp_x : Real.exp ((-x ^ 2 + 1) / 2) ≤ Real.exp (-b ^ 2 / 2 + b) :=
      Real.exp_le_exp.mpr (by
        have : (b - 1) ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ (by linarith) hx_lo 2
        linarith)
    have hω : obstructionOmega j / 2 ≤ 1 / 2 :=
      div_le_div_of_nonneg_right (obstructionOmega_lt_one j).le two_pos.le
    calc (obstructionOmega j / 2 * Real.exp ((-x ^ 2 + 1) / 2)) * (x ^ 4 * Real.cosh x)
        ≤ (1 / 2 * Real.exp (-b ^ 2 / 2 + b)) * ((b + 1) ^ 4 * Real.exp (b + 1)) :=
          mul_le_mul (mul_le_mul hω hexp_x (Real.exp_pos _).le (by norm_num))
            (mul_le_mul hx4 hcosh (Real.cosh_pos x).le (by positivity))
            (by positivity) (by positivity)
      _ = (1 / 2) * (b + 1) ^ 4 * Real.exp (-b ^ 2 / 2 + 2 * b + 1) := by
          rw [show (1 / 2 * Real.exp (-b ^ 2 / 2 + b)) * ((b + 1) ^ 4 * Real.exp (b + 1)) =
            (1 / 2) * (b + 1) ^ 4 * (Real.exp (-b ^ 2 / 2 + b) * Real.exp (b + 1)) by ring,
            ← Real.exp_add]
          congr 2; ring
  have hsum_le : (∑ i : Fin 4, obstructionRemotePMF (remotePoint (j, i)) •
      ((remotePoint (j, i) : ℝ) ^ 4 * Real.cosh (remotePoint (j, i) : ℝ))) ≤
      (2 * (b + 1) ^ 4) * Real.exp (-b ^ 2 / 2 + 2 * b + 1) :=
    (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by simp; ring)
  refine hsum_le.trans ?_
  set z : ℝ := (3 * b ^ 2 / 8 - 2 * b - 2) / 4
  have hz_lo : 31 / 8 + (11 / 8) * (b - 10) ≤ z := by dsimp [z]; nlinarith
  have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ z) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
  norm_num [Nat.factorial] at hs
  have hb4_le : (b + 1) ^ 4 ≤ Real.exp (4 * z) := by
    have : (31 / 8) ^ 2 ≤ z ^ 2 := by nlinarith
    calc (b + 1) ^ 4 ≤ (Real.exp z) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ = Real.exp (4 * z) := by rw [← Real.exp_nat_mul]; norm_num
  have h2_le : 2 * (b + 1) ^ 4 ≤ Real.exp (1 + 4 * z) := by
    rw [Real.exp_add]
    exact mul_le_mul exp_one_gt_two_aux.le hb4_le (by positivity) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_right h2_le (Real.exp_pos (-b ^ 2 / 2 + 2 * b + 1)).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; dsimp [z]; ring)

private lemma mgf_obstructionMeasure_lt_case_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    mgf id obstructionMeasure t < Real.exp (t ^ 2 / 2) := by
  have hR_sum : Summable (fun j : ℕ ↦ remoteBlockSum j (fun _ : ℤ ↦ (1 : ℝ))) ∧
      obstructionR = ∑' j : ℕ, remoteBlockSum j (fun _ : ℤ ↦ (1 : ℝ)) := by
    have h0 : obstructionR = ∑' j : ℕ, remoteBlockSum j (fun _ : ℤ ↦ (1 : ℝ)) := by
      rw [obstructionR_def]; simpa using (summable_remote_exp_mul 0).2.2
    refine ⟨?_, h0⟩
    by_contra hns; linarith [obstructionR_pos, h0 ▸ tsum_eq_zero_of_not_summable hns]
  have hV_sum : Summable (fun j : ℕ ↦ remoteBlockSum j (fun k : ℤ ↦ (k : ℝ) ^ 2)) ∧
      obstructionV = ∑' j : ℕ, remoteBlockSum j (fun k : ℤ ↦ (k : ℝ) ^ 2) := by
    have h2 : obstructionV = ∑' j : ℕ, remoteBlockSum j (fun k : ℤ ↦ (k : ℝ) ^ 2) := by
      rw [obstructionV_def, ← summable_remote_sq.2.2]
      exact tsum_congr fun k ↦ mul_comm _ _
    refine ⟨?_, h2⟩
    by_contra hns
    linarith [obstructionR_pos, obstructionR_lt_obstructionV, h2 ▸ tsum_eq_zero_of_not_summable hns]
  have hE_sum : Summable (fun j : ℕ ↦ remoteBlockSum j (fun k : ℤ ↦ Real.exp (t * (k : ℝ)))) := by
    by_contra hns
    have hpos : 0 < ∑' k : ℤ, obstructionRemotePMF k * Real.exp (t * (k : ℝ)) := by
      refine (summable_remote_exp_mul t).2.1.tsum_pos
        (fun k ↦ mul_nonneg (obstructionRemotePMF_nonneg k) (Real.exp_pos _).le) 9 ?_
      rw [show (9 : ℤ) = remotePoint (0, 0) by simp [obstructionCenter_def],
        obstructionRemotePMF_remotePoint]
      exact mul_pos (mul_pos (div_pos (obstructionOmega_pos 0) two_pos) (Real.exp_pos _))
        (Real.exp_pos _)
    linarith [(summable_remote_exp_mul t).2.2 ▸ tsum_eq_zero_of_not_summable hns ▸ hpos]
  let remF : ℕ → ℝ := fun j ↦ remoteBlockSum j
    (fun k : ℤ ↦ Real.cosh (t * (k : ℝ)) - 1 - (k : ℝ) ^ 2 * (Real.cosh t - 1))
  have hrem_eq : remF = fun j ↦
      (remoteBlockSum j (fun k : ℤ ↦ (k : ℝ) ^ 2) - remoteBlockSum j (fun _ : ℤ ↦ (1 : ℝ)) -
        Real.cosh t * remoteBlockSum j (fun k : ℤ ↦ (k : ℝ) ^ 2)) +
        remoteBlockSum j (fun k : ℤ ↦ Real.exp (t * (k : ℝ))) := by
    ext j; simp only [remF, remoteBlockSum_def, smul_eq_mul, Int.cast_neg, mul_neg, Real.cosh_eq]
    ring
  have hrem_sum : Summable remF := by
    rw [hrem_eq]
    exact ((hV_sum.1.sub hR_sum.1).sub (hV_sum.1.mul_left (Real.cosh t))).add hE_sum
  have hnear : mgf id obstructionMeasure t = Real.cosh t + ∑' j : ℕ, remF j := by
    rw [mgf_obstructionMeasure_eq, hrem_eq,
      ((hV_sum.1.sub hR_sum.1).sub (hV_sum.1.mul_left (Real.cosh t))).tsum_add hE_sum,
      (hV_sum.1.sub hR_sum.1).tsum_sub (hV_sum.1.mul_left (Real.cosh t)),
      hV_sum.1.tsum_sub hR_sum.1, tsum_mul_left, ← hV_sum.2, ← hR_sum.2]
    ring
  have hrem_le : ∀ j : ℕ, remF j ≤
      (t ^ 4 / 24) * Real.exp (-((obstructionCenter j : ℝ) ^ 2 / 8)) := fun j ↦ by
    calc remF j
        ≤ (t ^ 4 / 24) * remoteBlockSum j (fun k : ℤ ↦ (k : ℝ) ^ 4 * Real.cosh (k : ℝ)) := by
          dsimp [remF]
          rw [remoteBlockSum_eq_sum, remoteBlockSum_eq_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [smul_eq_mul]
          nlinarith [cosh_mul_sub_quad_le ht0.le ht1 (remotePoint (j, i) : ℝ),
            obstructionRemotePMF_nonneg (remotePoint (j, i))]
      _ ≤ (t ^ 4 / 24) * Real.exp (-((obstructionCenter j : ℝ) ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (remoteBlockSum_pow_four_cosh_le j) (by positivity)
  have hmaj_geom : ∀ j : ℕ, Real.exp (-((obstructionCenter j : ℝ) ^ 2 / 8)) ≤
      Real.exp (-12) * (Real.exp (-12)) ^ j := fun j ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hb : 10 * ((j : ℝ) + 1) ≤ (obstructionCenter j : ℝ) := by
      rw [obstructionCenter_def]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hgeom12 : Summable (fun j : ℕ ↦ Real.exp (-12) * (Real.exp (-12)) ^ j) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-12 : ℝ) < 0))).mul_left _
  have hmaj_sum := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hmaj_geom hgeom12
  have hH_lt_one : (∑' j : ℕ, Real.exp (-((obstructionCenter j : ℝ) ^ 2 / 8))) < 1 := by
    have hle := hmaj_sum.tsum_le_tsum hmaj_geom hgeom12
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-12 : ℝ) < 0))] at hle
    have hexp12 : Real.exp (-12) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
      exact exp_one_gt_two_aux.trans_le (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 12))
    exact hle.trans_lt (by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith)
  have htsum_le : (∑' j : ℕ, remF j) ≤ t ^ 4 / 24 := by
    have h1 := hrem_sum.tsum_le_tsum hrem_le (hmaj_sum.mul_left (t ^ 4 / 24))
    rw [tsum_mul_left] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hH_lt_one.le (by positivity)).trans_eq (mul_one _))
  rw [hnear]
  linarith [exp_half_sq_sub_cosh_ge t, pow_pos ht0 4]

private lemma obstructionPsi_lt_case_two {t : ℝ} (ht1 : 1 < t) (ht5 : t ≤ 5) :
    obstructionPsi t < 1 := by
  rw [obstructionPsi_def, exp_neg_half_sq_mul_mgf_obstructionMeasure_eq]
  have hgt : obstructionPeakG t ≤ 23 / 24 :=
    (strictAntiOn_obstructionPeakG.antitoneOn (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (mem_Ici.mpr (by linarith)) ht1.le).trans obstructionPeakG_one_le
  have h1v : 0 ≤ 1 - obstructionV := sub_nonneg.mpr obstructionV_lt_one.le
  have hvr : 0 ≤ obstructionV - obstructionR := sub_nonneg.mpr obstructionR_lt_obstructionV.le
  have hcentral : (1 - obstructionV) * obstructionPeakG t +
      (obstructionV - obstructionR) * Real.exp (-(t ^ 2 / 2)) ≤ 23 / 24 := by
    have hexp_t := (exp_neg_half_sq_le_obstructionPeakG t).trans hgt
    nlinarith [obstructionR_pos]
  let flin : ℕ → ℝ := fun j ↦ 2 * Real.exp (-((5 + 10 * (j : ℝ)) ^ 2 / 4))
  have hflin_sum : Summable flin :=
    (Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun j ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : (-25 : ℝ) < 0))).mul_left
          (Real.exp (-(25 / 4))))).mul_left 2
  have hterm : ∀ j : ℕ, obstructionOmega j *
      (obstructionPeakG (t - obstructionCenter j) +
        obstructionPeakG (t + obstructionCenter j)) ≤ flin j := fun j ↦ by
    set b : ℝ := (obstructionCenter j : ℝ)
    have hb_ge : 10 * ((j : ℝ) + 1) ≤ b := by
      dsimp [b]; rw [obstructionCenter_def]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hd1 : 5 + 10 * (j : ℝ) ≤ |t - b| :=
      (by linarith : 5 + 10 * (j : ℝ) ≤ b - t).trans
        (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
    have hd2 : 5 + 10 * (j : ℝ) ≤ |t + b| :=
      (by linarith : 5 + 10 * (j : ℝ) ≤ t + b).trans (le_abs_self _)
    have hg1 : obstructionPeakG (t - b) ≤ Real.exp (-((5 + 10 * (j : ℝ)) ^ 2 / 4)) :=
      (obstructionPeakG_le_exp_neg_quarter_sq (by linarith)).trans <|
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
          (by rw [← sq_abs (t - b)]; exact pow_le_pow_left₀ (by positivity) hd1 2) (by norm_num)))
    have hg2 : obstructionPeakG (t + b) ≤ Real.exp (-((5 + 10 * (j : ℝ)) ^ 2 / 4)) :=
      (obstructionPeakG_le_exp_neg_quarter_sq (by linarith)).trans <|
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
          (by rw [← sq_abs (t + b)]; exact pow_le_pow_left₀ (by positivity) hd2 2) (by norm_num)))
    refine (mul_le_of_le_one_left (add_nonneg (obstructionPeakG_pos _).le
      (obstructionPeakG_pos _).le) (obstructionOmega_lt_one j).le).trans ?_
    dsimp [flin]; linarith
  have hpeak_sum := Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (obstructionOmega_pos j).le
    (add_nonneg (obstructionPeakG_pos _).le (obstructionPeakG_pos _).le)) hterm hflin_sum
  have htsum_le : (∑' j : ℕ, obstructionOmega j *
      (obstructionPeakG (t - obstructionCenter j) +
        obstructionPeakG (t + obstructionCenter j))) ≤ 4 * Real.exp (-(25 / 4)) := by
    have h1 := hpeak_sum.tsum_le_tsum hterm hflin_sum
    dsimp [flin] at h1; rw [tsum_mul_left] at h1
    have h2 := tsum_exp_quarter_linear_le (a := 5) le_rfl
    norm_num at h2; linarith
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 4) 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hs
  norm_num [Nat.factorial] at hs
  have htail_lt : 4 * Real.exp (-(25 / 4)) < 1 / 24 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
  linarith

private lemma obstructionPsi_lt_case_three {t : ℝ} (ht5 : 5 < t) :
    obstructionPsi t < 1 := by
  obtain ⟨j, hj⟩ := exists_mem_obstructionCellV ht5
  have hdecomp : obstructionPsi t =
      obstructionOmega j * obstructionPeakG (t - obstructionCenter j) +
        obstructionRemainderDelta j t := by rw [obstructionRemainderDelta_def]; ring
  have hg_le := mul_le_of_le_one_right (obstructionOmega_pos j).le
    (obstructionPeakG_le_one (t - obstructionCenter j))
  have hrem_le := obstructionRemainderDelta_le hj
  set J : ℝ := (j : ℝ) + 1
  have hJ1 : 1 ≤ J := by dsimp [J]; linarith [Nat.cast_nonneg (α := ℝ) j]
  set y : ℝ := (10 * J - 5) ^ 2 / 4
  have hy_ge : 25 / 4 + (25 / 2) * (J - 1) ≤ y := by dsimp [y]; nlinarith
  have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ y) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
  norm_num [Nat.factorial] at hs
  have hrem_lt : 6 * Real.exp (-((10 * J - 5) ^ 2) / 4) < 1 / (J + 1) := by
    have hy_sq : (25 / 4) ^ 2 ≤ y ^ 2 := by nlinarith
    rw [show -((10 * J - 5) ^ 2) / 4 = -y by dsimp [y]; ring, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hω_eq : obstructionOmega j = 1 - 1 / (J + 1) := by
    rw [obstructionOmega_def]; dsimp [J]; field_simp; ring
  rw [hdecomp]; linarith

/-- Strict normalized sub-Gaussian inequality `obstructionPsi t < 1` for all `t ≠ 0`
(Section 12.2, `thm:obstruction`(1)). -/
theorem obstructionPsi_lt_one_of_ne_zero {t : ℝ} (ht : t ≠ 0) : obstructionPsi t < 1 := by
  suffices hpos : ∀ s > 0, obstructionPsi s < 1 by
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [← obstructionPsi_neg]; exact hpos (-t) (neg_pos.mpr hlt)
    · exact hpos t hgt
  intro s hs
  rcases le_or_gt s 1 with hs1 | hs1
  · rw [obstructionPsi_def]
    exact (mul_lt_mul_of_pos_left (mgf_obstructionMeasure_lt_case_one hs hs1)
      (Real.exp_pos _)).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  · rcases le_or_gt s 5 with hs5 | hs5
    · exact obstructionPsi_lt_case_two hs1 hs5
    · exact obstructionPsi_lt_case_three hs5

/-- Global upper bound `obstructionPsi t ≤ 1`. -/
theorem obstructionPsi_le_one (t : ℝ) : obstructionPsi t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
    simp [obstructionPsi_def]
  · exact (obstructionPsi_lt_one_of_ne_zero ht).le

/-- Strict sub-Gaussian MGF bound `mgf id obstructionMeasure t < exp (t^2 / 2)` for every `t ≠ 0`
(`thm:obstruction`(1)). -/
theorem mgf_obstructionMeasure_lt_exp_half_sq {t : ℝ} (ht : t ≠ 0) :
    mgf id obstructionMeasure t < Real.exp (t ^ 2 / 2) := by
  have hpsi := obstructionPsi_lt_one_of_ne_zero ht
  rwa [obstructionPsi_def, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one] at hpsi

/-- `obstructionMeasure` satisfies condition `CondSG`. -/
theorem condSG_obstructionMeasure : CondSG obstructionMeasure := by
  rw [condSG_def]
  refine ⟨integrable_exp_mul_obstructionMeasure, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
    simp
  · exact (mgf_obstructionMeasure_lt_exp_half_sq ht).le

/-- Representation `laplaceDefectA obstructionMeasure t = -log (obstructionPsi t)`. -/
theorem laplaceDefectA_obstructionMeasure_eq (t : ℝ) :
    laplaceDefectA obstructionMeasure t = -Real.log (obstructionPsi t) := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  rw [laplaceDefectA_def, cgf, obstructionPsi_def,
    Real.log_mul (Real.exp_pos _).ne'
      (mgf_pos (X := id) (integrable_exp_mul_obstructionMeasure t)).ne',
    Real.log_exp]
  ring

/-- Even symmetry `laplaceDefectA obstructionMeasure (-t) = laplaceDefectA obstructionMeasure t`.
-/
theorem laplaceDefectA_obstructionMeasure_neg (t : ℝ) :
    laplaceDefectA obstructionMeasure (-t) = laplaceDefectA obstructionMeasure t := by
  rw [laplaceDefectA_obstructionMeasure_eq, laplaceDefectA_obstructionMeasure_eq,
    obstructionPsi_neg]

/-- Zero locus characterization `laplaceDefectA obstructionMeasure t = 0 ↔ t = 0`. -/
theorem laplaceDefectA_obstructionMeasure_eq_zero_iff (t : ℝ) :
    laplaceDefectA obstructionMeasure t = 0 ↔ t = 0 := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  refine ⟨fun hA ↦ ?_, fun ht ↦ ht ▸ laplaceDefectA_zero obstructionMeasure⟩
  by_contra ht
  rw [laplaceDefectA_obstructionMeasure_eq] at hA
  linarith [Real.log_neg (obstructionPsi_pos t) (obstructionPsi_lt_one_of_ne_zero ht)]

/-! ### 3. Strong Two-Sided Curvature Condition (Section 12.3) -/

private lemma sq_one_add_abs_mul_exp_le {u : ℝ} (hu : 9 ≤ |u|) :
    (1 + |u|) ^ 2 * Real.exp (-(u ^ 2 / 2) + |u|) ≤ Real.exp (-(u ^ 2 / 4)) := by
  set d : ℝ := |u| - 9
  have hd : 0 ≤ d := sub_nonneg.mpr hu
  set y : ℝ := |u| ^ 2 / 4 - |u|
  have hy_lin : 11 + 3 * d ≤ y := by dsimp [y, d]; nlinarith
  have hy2 : (11 + 3 * d) ^ 2 ≤ y ^ 2 := by nlinarith
  have hy3 : 11 * y ^ 2 ≤ y ^ 3 := by nlinarith [sq_nonneg y]
  have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ y) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hs
  norm_num [Nat.factorial] at hs
  have hpoly : (1 + |u|) ^ 2 ≤ Real.exp y := by
    rw [show 1 + |u| = 10 + d by dsimp [d]; ring]; nlinarith
  rw [show -(u ^ 2 / 4) = y + (-(u ^ 2 / 2) + |u|) by dsimp [y]; rw [sq_abs]; ring,
    Real.exp_add y]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le

private lemma poly_exp_le_exp_quarter_add_nine (u : ℝ) :
    (1 + |u|) ^ 2 * Real.exp (-(u ^ 2 / 2) + |u|) ≤ Real.exp (-(u ^ 2 / 4) + 9) := by
  have h2 : (1 + |u|) ^ 2 ≤ Real.exp (2 * |u|) := by
    calc (1 + |u|) ^ 2 ≤ (Real.exp |u|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |u|]) 2
      _ = Real.exp (2 * |u|) := by rw [← Real.exp_nat_mul]; norm_num
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by rw [← sq_abs u]; nlinarith [sq_nonneg (|u| / 2 - 3)])

private lemma abs_peakGDeriv1_le_poly_exp (u : ℝ) :
    |peakGDeriv1 u| ≤ (1 + |u|) ^ 2 * Real.exp (-(u ^ 2 / 2) + |u|) := by
  rw [peakGDeriv1_def, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Real.exp_pos _).le
  rw [abs_mul, abs_of_pos (Real.cosh_pos u)]
  nlinarith [abs_sinh_le_exp_abs u,
    mul_le_mul_of_nonneg_left (cosh_le_exp_abs u) (abs_nonneg u),
    Real.exp_pos |u|, abs_nonneg u, sq_nonneg |u|]

private lemma abs_peakGDeriv2_le_poly_exp (u : ℝ) :
    |peakGDeriv2 u| ≤ (1 + |u|) ^ 2 * Real.exp (-(u ^ 2 / 2) + |u|) := by
  rw [peakGDeriv2_def, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Real.exp_pos _).le
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.cosh_pos u), abs_two]
  nlinarith [mul_le_mul_of_nonneg_left (abs_sinh_le_exp_abs u) (by positivity : 0 ≤ 2 * |u|),
    mul_le_mul_of_nonneg_left (cosh_le_exp_abs u) (sq_nonneg |u|), Real.exp_pos |u|]

private lemma abs_peakGDeriv1_le_exp_quarter_add_nine (u : ℝ) :
    |peakGDeriv1 u| ≤ Real.exp (-(u ^ 2 / 4) + 9) :=
  (abs_peakGDeriv1_le_poly_exp u).trans (poly_exp_le_exp_quarter_add_nine u)

private lemma abs_peakGDeriv2_le_exp_quarter_add_nine (u : ℝ) :
    |peakGDeriv2 u| ≤ Real.exp (-(u ^ 2 / 4) + 9) :=
  (abs_peakGDeriv2_le_poly_exp u).trans (poly_exp_le_exp_quarter_add_nine u)

/-- Tail bound `|peakGDeriv1 u| ≤ exp (-(u^2 / 4))` for `9 ≤ |u|`. -/
theorem abs_peakGDeriv1_le_exp_neg_quarter_sq {u : ℝ} (hu : 9 ≤ |u|) :
    |peakGDeriv1 u| ≤ Real.exp (-(u ^ 2 / 4)) :=
  (abs_peakGDeriv1_le_poly_exp u).trans (sq_one_add_abs_mul_exp_le hu)

/-- Tail bound `|peakGDeriv2 u| ≤ exp (-(u^2 / 4))` for `9 ≤ |u|`. -/
theorem abs_peakGDeriv2_le_exp_neg_quarter_sq {u : ℝ} (hu : 9 ≤ |u|) :
    |peakGDeriv2 u| ≤ Real.exp (-(u ^ 2 / 4)) :=
  (abs_peakGDeriv2_le_poly_exp u).trans (sq_one_add_abs_mul_exp_le hu)

private lemma hasDerivAt_peak_tsum {F F' : ℝ → ℝ} {C₀ C₁ : ℝ}
    (hd : ∀ u : ℝ, HasDerivAt F (F' u) u)
    (hF : ∀ u : ℝ, |F u| ≤ Real.exp (-(u ^ 2 / 4) + C₀))
    (hF' : ∀ u : ℝ, |F' u| ≤ Real.exp (-(u ^ 2 / 4) + C₁)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∑' n : ℕ, obstructionOmega n *
        (F (s - obstructionCenter n) + F (s + obstructionCenter n)))
      (∑' n : ℕ, obstructionOmega n *
        (F' (t - obstructionCenter n) + F' (t + obstructionCenter n))) t := by
  let R : ℝ := |t| + 1
  obtain ⟨u, hu_sum, hu_bd⟩ := summable_peak_series_of_quad_bound hF' R
  obtain ⟨u₀, hu₀_sum, hu₀_bd⟩ := summable_peak_series_of_quad_bound hF R
  have ht_mem : t ∈ Set.Ioo (-R) R := ⟨by dsimp [R]; linarith [neg_le_abs t],
    by dsimp [R]; linarith [le_abs_self t]⟩
  refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
    (g := fun n s ↦ obstructionOmega n *
      (F (s - obstructionCenter n) + F (s + obstructionCenter n)))
    (g' := fun n s ↦ obstructionOmega n *
      (F' (s - obstructionCenter n) + F' (s + obstructionCenter n)))
    hu_sum isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ht_mem ?_ ht_mem
  · have hm := ((hd (y - obstructionCenter n)).comp y
      ((hasDerivAt_id y).sub_const _)).congr_deriv (mul_one _)
    have hp := ((hd (y + obstructionCenter n)).comp y
      ((hasDerivAt_id y).add_const _)).congr_deriv (mul_one _)
    exact (hm.fun_add hp).const_mul (obstructionOmega n)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (obstructionOmega_pos n)]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (obstructionOmega_pos n).le).trans
      (hu_bd y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) n)
  · exact Summable.of_norm_bounded hu₀_sum fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (obstructionOmega_pos n)]
      exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (obstructionOmega_pos n).le).trans
        (hu₀_bd t (by dsimp [R]; linarith) n)

private def psiDeriv1 (t : ℝ) : ℝ :=
  (1 - obstructionV) * peakGDeriv1 t +
    (obstructionV - obstructionR) * (-t * Real.exp (-(t ^ 2 / 2))) +
    ∑' n : ℕ, obstructionOmega n *
      (peakGDeriv1 (t - obstructionCenter n) + peakGDeriv1 (t + obstructionCenter n))

private def psiDeriv2 (t : ℝ) : ℝ :=
  (1 - obstructionV) * peakGDeriv2 t +
    (obstructionV - obstructionR) * ((t ^ 2 - 1) * Real.exp (-(t ^ 2 / 2))) +
    ∑' n : ℕ, obstructionOmega n *
      (peakGDeriv2 (t - obstructionCenter n) + peakGDeriv2 (t + obstructionCenter n))

private lemma hasDerivAt_obstructionPsi (t : ℝ) :
    HasDerivAt obstructionPsi (psiDeriv1 t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2)))
      (-t * Real.exp (-(t ^ 2 / 2))) t :=
    ((((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv (by ring)).exp).congr_deriv (mul_comm _ _)
  have hfn : obstructionPsi = fun s : ℝ ↦
      (1 - obstructionV) * obstructionPeakG s +
        (obstructionV - obstructionR) * Real.exp (-(s ^ 2 / 2)) +
        ∑' n : ℕ, obstructionOmega n *
          (obstructionPeakG (s - obstructionCenter n) +
            obstructionPeakG (s + obstructionCenter n)) := by
    ext s; rw [obstructionPsi_def, exp_neg_half_sq_mul_mgf_obstructionMeasure_eq]
  rw [hfn]
  exact (((hasDerivAt_obstructionPeakG t).const_mul (1 - obstructionV)).fun_add
    (hexp.const_mul (obstructionV - obstructionR))).fun_add
    (hasDerivAt_peak_tsum hasDerivAt_obstructionPeakG
      (fun z ↦ by rw [abs_of_pos (obstructionPeakG_pos z)]; exact
        obstructionPeakG_le_exp_quarter_add_one z)
      abs_peakGDeriv1_le_exp_quarter_add_nine t)

private lemma hasDerivAt_psiDeriv1 (t : ℝ) : HasDerivAt psiDeriv1 (psiDeriv2 t) t := by
  have hexp2 : HasDerivAt (fun s : ℝ ↦ -s * Real.exp (-(s ^ 2 / 2)))
      ((t ^ 2 - 1) * Real.exp (-(t ^ 2 / 2))) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
      (((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv (by ring)).exp
    exact (((hasDerivAt_id t).fun_neg).fun_mul hp).congr_deriv (by simp only [id_eq]; ring)
  exact (((hasDerivAt_peakGDeriv1 t).const_mul (1 - obstructionV)).fun_add
    (hexp2.const_mul (obstructionV - obstructionR))).fun_add
    (hasDerivAt_peak_tsum hasDerivAt_peakGDeriv1 abs_peakGDeriv1_le_exp_quarter_add_nine
      abs_peakGDeriv2_le_exp_quarter_add_nine t)

private lemma hasDerivAt_obstructionRemainderDelta (j : ℕ) (t : ℝ) :
    HasDerivAt (obstructionRemainderDelta j)
      (psiDeriv1 t - obstructionOmega j * peakGDeriv1 (t - obstructionCenter j)) t := by
  have hg := (((hasDerivAt_obstructionPeakG (t - obstructionCenter j)).comp t
    ((hasDerivAt_id t).sub_const _)).congr_deriv (mul_one _)).const_mul (obstructionOmega j)
  rw [show obstructionRemainderDelta j = fun s : ℝ ↦
    obstructionPsi s - obstructionOmega j * obstructionPeakG (s - obstructionCenter j) from
      funext (obstructionRemainderDelta_def j)]
  exact (hasDerivAt_obstructionPsi t).fun_sub hg

private lemma hasDerivAt_deriv_obstructionRemainderDelta (j : ℕ) (t : ℝ) :
    HasDerivAt (deriv (obstructionRemainderDelta j))
      (psiDeriv2 t - obstructionOmega j * peakGDeriv2 (t - obstructionCenter j)) t := by
  rw [show deriv (obstructionRemainderDelta j) = fun s : ℝ ↦
    psiDeriv1 s - obstructionOmega j * peakGDeriv1 (s - obstructionCenter j) from
      funext fun s ↦ (hasDerivAt_obstructionRemainderDelta j s).deriv]
  have hg := (((hasDerivAt_peakGDeriv1 (t - obstructionCenter j)).comp t
    ((hasDerivAt_id t).sub_const _)).congr_deriv (mul_one _)).const_mul (obstructionOmega j)
  exact (hasDerivAt_psiDeriv1 t).fun_sub hg

/-- First-derivative remainder bound `|Δ_{j+1}'(t)| ≤ 6 * exp (-((10(j+1) - 5)^2) / 4)` for
`2 ≤ j` and `t ∈ obstructionCellV j` (`eq:nearest-derivative-remainder`). -/
theorem abs_deriv_obstructionRemainderDelta_le {j : ℕ} (hj : 2 ≤ j) {t : ℝ}
    (ht : t ∈ obstructionCellV j) :
    |deriv (obstructionRemainderDelta j) t| ≤
      6 * Real.exp (-((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4) := by
  obtain ⟨ht_lo, hsub_lo, hadd_lo⟩ := cell_lower_bounds ht
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h9t : 9 ≤ t := by linarith
  have hseries : deriv (obstructionRemainderDelta j) t =
      (1 - obstructionV) * peakGDeriv1 t +
        (obstructionV - obstructionR) * (-t * Real.exp (-(t ^ 2 / 2))) +
        ∑' n : ℕ, obstructionOmega n *
          ((if n = j then 0 else peakGDeriv1 (t - obstructionCenter n)) +
            peakGDeriv1 (t + obstructionCenter n)) := by
    rw [(hasDerivAt_obstructionRemainderDelta j t).deriv]; dsimp [psiDeriv1]
    rw [← tsum_peak_sub_single j t abs_peakGDeriv1_le_exp_quarter_add_nine]; ring
  rw [hseries]
  refine master_cell_series_bound (M := 9) ht h9t (fun n hn ↦ by linarith [hsub_lo n hn])
    (fun n ↦ by linarith [hadd_lo n]) ?_ (fun _ hz ↦ abs_peakGDeriv1_le_exp_neg_quarter_sq hz)
  rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  refine (?_ : |t| * Real.exp (-(t ^ 2 / 2)) ≤
    (1 + |t|) ^ 2 * Real.exp (-(t ^ 2 / 2) + |t|)).trans
      (sq_one_add_abs_mul_exp_le (h9t.trans (le_abs_self t)))
  exact mul_le_mul (by nlinarith [abs_nonneg t, sq_nonneg |t|])
    (Real.exp_le_exp.mpr (by linarith [abs_nonneg t])) (Real.exp_pos _).le (by positivity)

/-- Second-derivative remainder bound `|Δ_{j+1}''(t)| ≤ 6 * exp (-((10(j+1) - 5)^2) / 4)` for
`2 ≤ j` and `t ∈ obstructionCellV j` (`eq:nearest-derivative-remainder`). -/
theorem abs_iteratedDeriv_two_obstructionRemainderDelta_le {j : ℕ} (hj : 2 ≤ j) {t : ℝ}
    (ht : t ∈ obstructionCellV j) :
    |iteratedDeriv 2 (obstructionRemainderDelta j) t| ≤
      6 * Real.exp (-((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4) := by
  obtain ⟨ht_lo, hsub_lo, hadd_lo⟩ := cell_lower_bounds ht
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h9t : 9 ≤ t := by linarith
  have hseries : iteratedDeriv 2 (obstructionRemainderDelta j) t =
      (1 - obstructionV) * peakGDeriv2 t +
        (obstructionV - obstructionR) * ((t ^ 2 - 1) * Real.exp (-(t ^ 2 / 2))) +
        ∑' n : ℕ, obstructionOmega n *
          ((if n = j then 0 else peakGDeriv2 (t - obstructionCenter n)) +
            peakGDeriv2 (t + obstructionCenter n)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      (hasDerivAt_deriv_obstructionRemainderDelta j t).deriv]; dsimp [psiDeriv2]
    rw [← tsum_peak_sub_single j t abs_peakGDeriv2_le_exp_quarter_add_nine]; ring
  rw [hseries]
  refine master_cell_series_bound (M := 9) ht h9t (fun n hn ↦ by linarith [hsub_lo n hn])
    (fun n ↦ by linarith [hadd_lo n]) ?_ (fun _ hz ↦ abs_peakGDeriv2_le_exp_neg_quarter_sq hz)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (?_ : |t ^ 2 - 1| * Real.exp (-(t ^ 2 / 2)) ≤
    (1 + |t|) ^ 2 * Real.exp (-(t ^ 2 / 2) + |t|)).trans
      (sq_one_add_abs_mul_exp_le (h9t.trans (le_abs_self t)))
  have h1 : |t ^ 2 - 1| ≤ (1 + |t|) ^ 2 := by
    rw [abs_of_nonneg (by nlinarith : 0 ≤ t ^ 2 - 1), ← sq_abs t]; nlinarith [abs_nonneg t]
  exact mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith [abs_nonneg t]))
    (Real.exp_pos _).le (by positivity)

private lemma iteratedDeriv_two_laplaceDefectA_obstructionMeasure_eq (t : ℝ) :
    iteratedDeriv 2 (laplaceDefectA obstructionMeasure) t =
      (psiDeriv1 t / obstructionPsi t) ^ 2 - psiDeriv2 t / obstructionPsi t := by
  have hd1 : ∀ s : ℝ, HasDerivAt (laplaceDefectA obstructionMeasure)
      (-(psiDeriv1 s / obstructionPsi s)) s := fun s ↦ by
    rw [show laplaceDefectA obstructionMeasure = fun z : ℝ ↦ -Real.log (obstructionPsi z) from
      funext laplaceDefectA_obstructionMeasure_eq]
    exact ((hasDerivAt_obstructionPsi s).log (obstructionPsi_pos s).ne').neg
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (laplaceDefectA obstructionMeasure) = fun s : ℝ ↦ -(psiDeriv1 s / obstructionPsi s)
      from funext fun s ↦ (hd1 s).deriv]
  have hpos := (obstructionPsi_pos t).ne'
  exact (((hasDerivAt_psiDeriv1 t).div (hasDerivAt_obstructionPsi t) hpos).neg.congr_deriv
    (by field_simp; ring)).deriv

private lemma iteratedDeriv_two_laplaceDefectA_obstructionMeasure_neg (t : ℝ) :
    iteratedDeriv 2 (laplaceDefectA obstructionMeasure) (-t) =
      iteratedDeriv 2 (laplaceDefectA obstructionMeasure) t := by
  let A : ℝ → ℝ := laplaceDefectA obstructionMeasure
  have hana := analyticOnNhd_laplaceDefectA integrable_exp_mul_obstructionMeasure
  have hdiff1 : Differentiable ℝ A := fun s ↦ (hana s (mem_univ s)).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv A) := fun s ↦ by
    simpa [Function.iterate_one] using (hana.iterated_deriv 1 s (mem_univ s)).differentiableAt
  have hd1 : ∀ s : ℝ, deriv A (-s) = -deriv A s := fun s ↦ by
    have hc := (hdiff1 (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    rw [show (A ∘ Neg.neg) = A from funext laplaceDefectA_obstructionMeasure_neg] at hc
    linarith [hc.deriv]
  have hc2 := (hdiff2 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  rw [show (deriv A ∘ Neg.neg) = fun z : ℝ ↦ -deriv A z from funext hd1] at hc2
  have heq := hc2.unique (hdiff2 t).hasDerivAt.fun_neg
  dsimp [A] at heq
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  linarith

/-- At `t = 0`, `iteratedDeriv 2 (laplaceDefectA obstructionMeasure) 0 = 0` (`A''(0) = 1 - Var(X)`).
-/
theorem iteratedDeriv_two_laplaceDefectA_obstructionMeasure_zero :
    iteratedDeriv 2 (laplaceDefectA obstructionMeasure) 0 = 0 := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  rw [iteratedDeriv_two_laplaceDefectA integrable_exp_mul_obstructionMeasure 0]
  have ht0 : (0 : ℝ) ∈ interior (integrableExpSet id obstructionMeasure) := by
    simp [integrableExpSet_id_eq_univ integrable_exp_mul_obstructionMeasure]
  rw [iteratedDeriv_two_cgf ht0, deriv_cgf_id integrable_exp_mul_obstructionMeasure 0]
  simp only [id_eq, zero_mul, Real.exp_zero, mul_one, mgf_zero, div_one]
  rw [integral_sq_obstructionMeasure, integral_id_obstructionMeasure]; norm_num

/-- Zero-locus curvature condition `CondC1 obstructionMeasure` (`eq:c1`). -/
theorem condC1_obstructionMeasure : CondC1 obstructionMeasure := by
  rw [condC1_def]; intro t ht
  rw [(laplaceDefectA_obstructionMeasure_eq_zero_iff t).mp ht]
  exact iteratedDeriv_two_laplaceDefectA_obstructionMeasure_zero

/-- Sequential asymptotic curvature limit (`eq:c2`): if `|t k| → ∞` and
`laplaceDefectA obstructionMeasure (t k) → 0`, then
`iteratedDeriv 2 (laplaceDefectA obstructionMeasure) (t k) → 0`. -/
theorem tendsto_iteratedDeriv_two_laplaceDefectA_obstructionMeasure_zero {t : ℕ → ℝ}
    (ht_inf : Tendsto (fun k ↦ |t k|) atTop atTop)
    (hA : Tendsto (fun k ↦ laplaceDefectA obstructionMeasure (t k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ iteratedDeriv 2 (laplaceDefectA obstructionMeasure) (t k)) atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun k ↦ |t k|
  have hs_A : (fun k ↦ laplaceDefectA obstructionMeasure (s k)) =
      fun k ↦ laplaceDefectA obstructionMeasure (t k) := by
    ext k; dsimp [s]
    rcases le_or_gt 0 (t k) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, laplaceDefectA_obstructionMeasure_neg]
  have hs_A'' : (fun k ↦ iteratedDeriv 2 (laplaceDefectA obstructionMeasure) (s k)) =
      fun k ↦ iteratedDeriv 2 (laplaceDefectA obstructionMeasure) (t k) := by
    ext k; dsimp [s]
    rcases le_or_gt 0 (t k) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, iteratedDeriv_two_laplaceDefectA_obstructionMeasure_neg]
  rw [← hs_A'']; rw [← hs_A] at hA
  have hpsi_one : Tendsto (fun k ↦ obstructionPsi (s k)) atTop (𝓝 1) := by
    have heq : (fun k ↦ obstructionPsi (s k)) =
        fun k ↦ Real.exp (-laplaceDefectA obstructionMeasure (s k)) := by
      ext k; rw [laplaceDefectA_obstructionMeasure_eq, neg_neg, Real.exp_log (obstructionPsi_pos _)]
    rw [heq, ← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp (by simpa using hA.neg)
  classical
  let idx : ℕ → ℕ := fun k ↦
    if hs5 : 5 < s k then Classical.choose (exists_mem_obstructionCellV hs5) else 0
  have hmem_ev : ∀ᶠ k in atTop, s k ∈ obstructionCellV (idx k) := by
    filter_upwards [ht_inf.eventually (Ioi_mem_atTop (5 : ℝ))] with k hk5
    have hs5 : 5 < s k := hk5
    simp only [idx, hs5, ↓reduceDIte]
    exact Classical.choose_spec (exists_mem_obstructionCellV hs5)
  have hidx_top : Tendsto idx atTop atTop := tendsto_atTop_of_mem_obstructionCellV ht_inf hmem_ev
  have htail_zero : Tendsto
      (fun j : ℕ ↦ 6 * Real.exp (-((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4)) atTop (𝓝 0) := by
    have harg : Tendsto (fun j : ℕ ↦ ((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4) atTop atTop :=
      tendsto_atTop_mono (fun j : ℕ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) j])
        tendsto_natCast_atTop_atTop
    have hexp0 : Tendsto (fun j : ℕ ↦ Real.exp (-((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4))
        atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg)).congr fun j ↦ by
        simp only [Function.comp_apply, neg_div]
    simpa using hexp0.const_mul 6
  have hrem_zero : Tendsto (fun k ↦ obstructionRemainderDelta (idx k) (s k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htail_zero.comp hidx_top)
      (Eventually.of_forall fun _ ↦ obstructionRemainderDelta_nonneg _ _)
      (hmem_ev.mono fun _ hk ↦ obstructionRemainderDelta_le hk)
  have hω_one : Tendsto (fun k ↦ obstructionOmega (idx k)) atTop (𝓝 1) :=
    tendsto_obstructionOmega_one.comp hidx_top
  have hg_one : Tendsto (fun k ↦ obstructionPeakG (s k - obstructionCenter (idx k)))
      atTop (𝓝 1) := by
    have heq : (fun k ↦ obstructionPeakG (s k - obstructionCenter (idx k))) =
        fun k ↦ (obstructionPsi (s k) - obstructionRemainderDelta (idx k) (s k)) /
          obstructionOmega (idx k) := by
      ext k; have hne := (obstructionOmega_pos (idx k)).ne'
      rw [obstructionRemainderDelta_def]; field_simp; ring
    rw [heq, show (1 : ℝ) = (1 - 0) / 1 by norm_num]
    exact (hpsi_one.sub hrem_zero).div hω_one one_ne_zero
  have hu_zero : Tendsto (fun k ↦ s k - obstructionCenter (idx k)) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_obstructionPeakG_one hg_one
  have hg1_zero : Tendsto (fun k ↦ peakGDeriv1 (s k - obstructionCenter (idx k))) atTop (𝓝 0) := by
    rw [← peakGDeriv1_zero]; exact (continuous_peakGDeriv1.tendsto 0).comp hu_zero
  have hg2_zero : Tendsto (fun k ↦ peakGDeriv2 (s k - obstructionCenter (idx k))) atTop (𝓝 0) := by
    rw [← peakGDeriv2_zero]; exact (continuous_peakGDeriv2.tendsto 0).comp hu_zero
  have hidx2 : ∀ᶠ k in atTop, 2 ≤ idx k := hidx_top.eventually (Ici_mem_atTop 2)
  have hd1_rem_zero : Tendsto (fun k ↦ deriv (obstructionRemainderDelta (idx k)) (s k))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (htail_zero.comp hidx_top) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hidx2, hmem_ev] with k hk2 hkm
    simpa [Real.norm_eq_abs] using abs_deriv_obstructionRemainderDelta_le hk2 hkm
  have hd2_rem_zero : Tendsto (fun k ↦ iteratedDeriv 2 (obstructionRemainderDelta (idx k)) (s k))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (htail_zero.comp hidx_top) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hidx2, hmem_ev] with k hk2 hkm
    simpa [Real.norm_eq_abs] using abs_iteratedDeriv_two_obstructionRemainderDelta_le hk2 hkm
  have hpsi1_zero : Tendsto (fun k ↦ psiDeriv1 (s k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ psiDeriv1 (s k)) = fun k ↦
        obstructionOmega (idx k) * peakGDeriv1 (s k - obstructionCenter (idx k)) +
          deriv (obstructionRemainderDelta (idx k)) (s k) := by
      ext k; rw [(hasDerivAt_obstructionRemainderDelta (idx k) (s k)).deriv]; ring
    rw [heq, show (0 : ℝ) = 1 * 0 + 0 by norm_num]
    exact (hω_one.mul hg1_zero).add hd1_rem_zero
  have hpsi2_zero : Tendsto (fun k ↦ psiDeriv2 (s k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ psiDeriv2 (s k)) = fun k ↦
        obstructionOmega (idx k) * peakGDeriv2 (s k - obstructionCenter (idx k)) +
          iteratedDeriv 2 (obstructionRemainderDelta (idx k)) (s k) := by
      ext k; rw [iteratedDeriv_succ, iteratedDeriv_one,
        (hasDerivAt_deriv_obstructionRemainderDelta (idx k) (s k)).deriv]; ring
    rw [heq, show (0 : ℝ) = 1 * 0 + 0 by norm_num]
    exact (hω_one.mul hg2_zero).add hd2_rem_zero
  rw [funext fun k ↦ iteratedDeriv_two_laplaceDefectA_obstructionMeasure_eq (s k),
    show (0 : ℝ) = (0 / 1) ^ 2 - 0 / 1 by norm_num]
  exact ((hpsi1_zero.div hpsi_one one_ne_zero).pow 2).sub (hpsi2_zero.div hpsi_one one_ne_zero)

/-- Strong two-sided curvature property (`thm:obstruction`(2)):
`lim_{A(t) → 0} |A''(t)| = 0`. -/
theorem obstruction_strong_curvature :
    ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ,
      laplaceDefectA obstructionMeasure t ≤ δ →
        |iteratedDeriv 2 (laplaceDefectA obstructionMeasure) t| ≤ ε := by
  by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose t ht_A ht_gt using fun j : ℕ ↦ hbad (1 / ((j : ℝ) + 1)) (by positivity)
  have hA_zero : Tendsto (fun j : ℕ ↦ laplaceDefectA obstructionMeasure (t j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun j ↦ laplaceDefectA_nonneg condSG_obstructionMeasure (t j)) ht_A
  by_cases hbdd : ∃ R : ℝ, ∃ᶠ j in atTop, |t j| ≤ R
  · obtain ⟨R, hR⟩ := hbdd
    obtain ⟨ψ, hψ_mono, hψ_le⟩ := extraction_of_frequently_atTop hR
    obtain ⟨t₀, _, φ, hφ_mono, hφ_tendsto⟩ :=
      isCompact_Icc.tendsto_subseq (fun k : ℕ ↦ abs_le.mp (hψ_le k) : ∀ k, t (ψ k) ∈ Icc (-R) R)
    have hAt₀ : laplaceDefectA obstructionMeasure t₀ = 0 := tendsto_nhds_unique
      ((continuous_laplaceDefectA integrable_exp_mul_obstructionMeasure).continuousAt.tendsto.comp
        hφ_tendsto)
      (hA_zero.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
    have hA''_tendsto : Tendsto
        (fun k ↦ |iteratedDeriv 2 (laplaceDefectA obstructionMeasure) (t (ψ (φ k)))|)
        atTop (𝓝 0) := by
      rw [← show |iteratedDeriv 2 (laplaceDefectA obstructionMeasure) t₀| = 0 by
        rw [condC1_obstructionMeasure t₀ hAt₀, abs_zero]]
      exact (continuous_abs.comp (continuous_iteratedDeriv_laplaceDefectA
        integrable_exp_mul_obstructionMeasure 2)).continuousAt.tendsto.comp hφ_tendsto
    linarith [ge_of_tendsto hA''_tendsto (Eventually.of_forall fun k ↦ (ht_gt (ψ (φ k))).le)]
  · push Not at hbdd
    have ht_inf : Tendsto (fun j : ℕ ↦ |t j|) atTop atTop :=
      tendsto_atTop.mpr fun R ↦ (hbdd R).mono fun j hj ↦ hj.le
    have hA''_zero :=
      (tendsto_iteratedDeriv_two_laplaceDefectA_obstructionMeasure_zero ht_inf hA_zero).abs
    rw [abs_zero] at hA''_zero
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hA''_zero.eventually (Iio_mem_nhds (half_pos hε)))
    have hN' : |iteratedDeriv 2 (laplaceDefectA obstructionMeasure) (t N)| < ε / 2 := hN N le_rfl
    linarith [ht_gt N]

/-- `obstructionMeasure` satisfies condition `CondC`. -/
theorem condC_obstructionMeasure : CondC obstructionMeasure := by
  rw [condC_iff]; intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := obstruction_strong_curvature ε hε
  exact ⟨δ, hδ, fun t ht ↦ (le_abs_self _).trans (hbound t ht)⟩

end Papers.arxiv_2608_16144
