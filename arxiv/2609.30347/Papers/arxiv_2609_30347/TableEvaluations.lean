module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.LinearAlgebra.Matrix.BorderedGram
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2609_30347.RingStructure
public import Papers.arxiv_2609_30347.HyperbolicDisk
public import Papers.arxiv_2609_30347.BulkExpansion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Table Evaluations, Figure Disk Counts, and Linear Fit (`arXiv:2609.30347v1`)

Formalizes all deterministic numerical evaluations, figure-caption vertex counts, growth-rate
closed forms, certified 11-row table enclosures, and OLS linear-fit checks from
`arXiv:2609.30347v1` (Figures 1 and 2, Tables 3 and 4, and Section 4.4).

## Formalization notes

* Every entry of Table 3 (`derived, eq. (7)`) and Table 4 (`derived, eq. (8)`) matches exact
  rounding of `muDerived q` (5 decimals) and `h1Derived q` (4 decimals). At $q = 8, 9, 12$,
  `muDerived q` lies within $1.2 \times 10^{-7}$ of a 5th-decimal midpoint
  ($0.257964927\dots < 0.257965$, $0.265135080\dots > 0.265135$, and
  $0.275105113\dots > 0.275105$), resolved cleanly by our $10^{-8}$-scale bounds.
-/

public section

namespace Papers.arxiv_2609_30347

open Filter MeasureTheory intervalIntegral

/-! ### 1. Figure 1, Figure 2, and Table 4 Disk Vertex Counts -/
private def ringNat (q : ℕ) : ℕ → ℕ
  | 0 => 1 | 1 => q | 2 => q * (q - 4)
  | n + 3 => (q - 4) * ringNat q (n + 2) - ringNat q (n + 1)
private lemma ringCount_eq_ringNat (q : ℕ) : ∀ n : ℕ, ringCount q n = ringNat q n
  | 0 => ringCount_zero q | 1 => ringCount_one q | 2 => ringCount_two q
  | n + 3 => by
    rw [ringCount_succ_three, ringCount_eq_ringNat q (n + 2), ringCount_eq_ringNat q (n + 1)]; rfl
private def diskNat (q : ℕ) : ℕ → ℕ
  | 0 => 1 | n + 1 => diskNat q n + ringNat q (n + 1)
private lemma diskVertexCount_eq_diskNat (q N : ℕ) : diskVertexCount q N = diskNat q N := by
  induction N with
  | zero => rw [diskVertexCount_def]; simp [diskNat]
  | succ n ih =>
    rw [diskVertexCount_def, show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ← add_assoc, add_right_comm 1, ← diskVertexCount_def, ih,
      diskNat, ringCount_eq_ringNat]
private lemma dcp {q N V : ℕ} (h : diskNat q N = V) :
    diskVertexCount q N = V ∧ Fintype.card (HyperbolicDiskVertex q N) = V :=
  ⟨(diskVertexCount_eq_diskNat q N).trans h,
    (card_hyperbolicDiskVertex q N).trans ((diskVertexCount_eq_diskNat q N).trans h)⟩

/-- Figure 1: $\{3, 7\}$ up to ring 4 has $V = 232$ vertices. -/
theorem hyperbolicDisk_q7_ring4_vertex_count :
    diskVertexCount 7 4 = 232 ∧ Fintype.card (HyperbolicDiskVertex 7 4) = 232 := dcp rfl

/-- Figure 2: $\{3, 7\}$ up to ring 8 has $V = 11{,}173$ vertices,
with $6{,}909$ vertices on the outermost ring ($\approx 61.84\%$ of the disk). -/
theorem hyperbolicDisk_q7_ring8_vertex_count :
    diskVertexCount 7 8 = 11173 ∧ Fintype.card (HyperbolicDiskVertex 7 8) = 11173 ∧
      618 / 1000 < ((ringCount 7 8 : ℝ) / (diskVertexCount 7 8 : ℝ)) ∧
      ((ringCount 7 8 : ℝ) / (diskVertexCount 7 8 : ℝ)) < 619 / 1000 := by
  obtain ⟨hv, hc⟩ := dcp (q := 7) (N := 8) (V := 11173) rfl
  have hr : ringCount 7 8 = 6909 := ringCount_eq_ringNat 7 8
  refine ⟨hv, hc, ?_, ?_⟩ <;> · rw [hr, hv]; norm_num

/-- Table 4 row 1: $\{3, 7\}$ up to ring 9 has $V = 29{,}261$. -/
theorem hyperbolicDisk_q7_ring9_vertex_count :
    diskVertexCount 7 9 = 29261 ∧ Fintype.card (HyperbolicDiskVertex 7 9) = 29261 := dcp rfl
/-- Table 4 row 2: $\{3, 8\}$ up to ring 7 has $V = 31{,}809$. -/
theorem hyperbolicDisk_q8_ring7_vertex_count :
    diskVertexCount 8 7 = 31809 ∧ Fintype.card (HyperbolicDiskVertex 8 7) = 31809 := dcp rfl
/-- Table 4 row 3: $\{3, 9\}$ up to ring 6 has $V = 30{,}025$. -/
theorem hyperbolicDisk_q9_ring6_vertex_count :
    diskVertexCount 9 6 = 30025 ∧ Fintype.card (HyperbolicDiskVertex 9 6) = 30025 := dcp rfl
/-- Table 4 row 4: $\{3, 10\}$ up to ring 5 has $V = 14{,}351$. -/
theorem hyperbolicDisk_q10_ring5_vertex_count :
    diskVertexCount 10 5 = 14351 ∧ Fintype.card (HyperbolicDiskVertex 10 5) = 14351 := dcp rfl
/-- Table 4 row 5: $\{3, 11\}$ up to ring 5 has $V = 29{,}041$. -/
theorem hyperbolicDisk_q11_ring5_vertex_count :
    diskVertexCount 11 5 = 29041 ∧ Fintype.card (HyperbolicDiskVertex 11 5) = 29041 := dcp rfl
/-- Table 4 row 7: $\{3, 13\}$ up to ring 4 has $V = 10{,}414$. -/
theorem hyperbolicDisk_q13_ring4_vertex_count :
    diskVertexCount 13 4 = 10414 ∧ Fintype.card (HyperbolicDiskVertex 13 4) = 10414 := dcp rfl
/-- Table 4 row 8: $\{3, 14\}$ up to ring 4 has $V = 15{,}261$. -/
theorem hyperbolicDisk_q14_ring4_vertex_count :
    diskVertexCount 14 4 = 15261 ∧ Fintype.card (HyperbolicDiskVertex 14 4) = 15261 := dcp rfl
/-- Table 4 row 9: $\{3, 16\}$ up to ring 4 has $V = 29{,}761$. -/
theorem hyperbolicDisk_q16_ring4_vertex_count :
    diskVertexCount 16 4 = 29761 ∧ Fintype.card (HyperbolicDiskVertex 16 4) = 29761 := dcp rfl
/-- Table 4 row 10: $\{3, 18\}$ up to ring 3 has $V = 3{,}781$. -/
theorem hyperbolicDisk_q18_ring3_vertex_count :
    diskVertexCount 18 3 = 3781 ∧ Fintype.card (HyperbolicDiskVertex 18 3) = 3781 := dcp rfl

/-- Exact vertex counts across all eleven rows of Table 4. -/
theorem table_h1_vertex_counts :
    Fintype.card (HyperbolicDiskVertex 7 9) = 29261 ∧
    Fintype.card (HyperbolicDiskVertex 8 7) = 31809 ∧
    Fintype.card (HyperbolicDiskVertex 9 6) = 30025 ∧
    Fintype.card (HyperbolicDiskVertex 10 5) = 14351 ∧
    Fintype.card (HyperbolicDiskVertex 11 5) = 29041 ∧
    Fintype.card (HyperbolicDiskVertex 12 4) = 6817 ∧
    Fintype.card (HyperbolicDiskVertex 13 4) = 10414 ∧
    Fintype.card (HyperbolicDiskVertex 14 4) = 15261 ∧
    Fintype.card (HyperbolicDiskVertex 16 4) = 29761 ∧
    Fintype.card (HyperbolicDiskVertex 18 3) = 3781 ∧
    Fintype.card (HyperbolicDiskVertex 20 3) = 5441 :=
  ⟨hyperbolicDisk_q7_ring9_vertex_count.2, hyperbolicDisk_q8_ring7_vertex_count.2,
    hyperbolicDisk_q9_ring6_vertex_count.2,
    hyperbolicDisk_q10_ring5_vertex_count.2, hyperbolicDisk_q11_ring5_vertex_count.2,
    hyperbolicDisk_q12_ring4_counts.1,
    hyperbolicDisk_q13_ring4_vertex_count.2, hyperbolicDisk_q14_ring4_vertex_count.2,
    hyperbolicDisk_q16_ring4_vertex_count.2,
    hyperbolicDisk_q18_ring3_vertex_count.2, hyperbolicDisk_q20_ring3_counts.1⟩

/-! ### 2. Growth-Rate Closed Forms and Tight 11-Row Enclosures -/
private lemma growthRate_def_eq (q : ℕ) :
    growthRate q = ((q - 4 : ℝ) + Real.sqrt ((q - 4 : ℝ) ^ 2 - 4)) / 2 := by
  linarith [growthRate_add_conjGrowthRate q, growthRate_sub_conjGrowthRate q]
private lemma growthRate_of_sq_mul (q : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (h : ((q : ℝ) - 4) ^ 2 - 4 = a ^ 2 * b) :
    growthRate q = ((q - 4 : ℝ) + a * Real.sqrt b) / 2 := by
  rw [growthRate_def_eq, h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
private lemma growthRate_bounds_of_quad {q : ℕ} {lo hi : ℝ} (hhi_pos : 0 < 2 * hi - (q - 4 : ℝ))
    (hlo : lo ^ 2 - (q - 4 : ℝ) * lo + 1 < 0) (hhi : 0 < hi ^ 2 - (q - 4 : ℝ) * hi + 1) :
    lo < growthRate q ∧ growthRate q < hi := by
  rw [growthRate_def_eq]
  have hs1 : 2 * lo - ((q : ℝ) - 4) < Real.sqrt (((q : ℝ) - 4) ^ 2 - 4) := by
    by_cases h : 0 ≤ 2 * lo - ((q : ℝ) - 4)
    · exact (Real.sqrt_sq h).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) (by
        linarith only [show (2 * lo - ((q : ℝ) - 4)) ^ 2 =
          ((q : ℝ) - 4) ^ 2 - 4 + 4 * (lo ^ 2 - ((q : ℝ) - 4) * lo + 1) by ring, hlo]))
    · exact lt_of_lt_of_le (not_le.mp h) (Real.sqrt_nonneg _)
  have hs2 : Real.sqrt (((q : ℝ) - 4) ^ 2 - 4) < 2 * hi - ((q : ℝ) - 4) :=
    (Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg (2 * lo - ((q : ℝ) - 4))]) (by
      linarith only [show (2 * hi - ((q : ℝ) - 4)) ^ 2 =
        ((q : ℝ) - 4) ^ 2 - 4 + 4 * (hi ^ 2 - ((q : ℝ) - 4) * hi + 1) by ring,
        hhi])).trans_eq (Real.sqrt_sq hhi_pos.le)
  exact ⟨by linarith, by linarith⟩
/-- Closed form $\lambda(10) = 3 + 2\sqrt{2}$. -/
theorem growthRate_ten : growthRate 10 = 3 + 2 * Real.sqrt 2 := by
  rw [growthRate_of_sq_mul 10 4 2 (by norm_num) (by norm_num)]; ring
/-- Decimal enclosure $5.8284 < \lambda(10) < 5.8285$ matching Table 3 (`5.828`). -/
theorem growthRate_ten_bounds : 58284 / 10000 < growthRate 10 ∧ growthRate 10 < 58285 / 10000 :=
  growthRate_bounds_of_quad (by norm_num) (by norm_num) (by norm_num)
/-- Closed form $\lambda(11) = (7 + 3\sqrt{5}) / 2$. -/
theorem growthRate_eleven : growthRate 11 = (7 + 3 * Real.sqrt 5) / 2 := by
  rw [growthRate_of_sq_mul 11 3 5 (by norm_num) (by norm_num)]; ring
/-- Equivalent unsimplified closed form $\lambda(11) = (7 + \sqrt{45}) / 2$. -/
theorem growthRate_eleven_alt : growthRate 11 = (7 + Real.sqrt 45) / 2 := by
  rw [growthRate_def_eq]; norm_num
/-- Decimal enclosure $6.8540 < \lambda(11) < 6.8542$ matching Table 3 (`6.854`). -/
theorem growthRate_eleven_bounds : 68540 / 10000 < growthRate 11 ∧ growthRate 11 < 68542 / 10000 :=
  growthRate_bounds_of_quad (by norm_num) (by norm_num) (by norm_num)
/-- Closed form $\lambda(13) = (9 + \sqrt{77}) / 2$. -/
theorem growthRate_thirteen : growthRate 13 = (9 + Real.sqrt 77) / 2 := by
  rw [growthRate_def_eq]; norm_num
/-- Decimal enclosure $8.8874 < \lambda(13) < 8.8875$ matching Table 3 (`8.887`). -/
theorem growthRate_thirteen_bounds :
    88874 / 10000 < growthRate 13 ∧ growthRate 13 < 88875 / 10000 :=
  growthRate_bounds_of_quad (by norm_num) (by norm_num) (by norm_num)
/-- Closed form $\lambda(14) = 5 + 2\sqrt{6}$. -/
theorem growthRate_fourteen : growthRate 14 = 5 + 2 * Real.sqrt 6 := by
  rw [growthRate_of_sq_mul 14 4 6 (by norm_num) (by norm_num)]; ring
/-- Decimal enclosure $9.8989 < \lambda(14) < 9.8990$ matching Table 3 (`9.899`). -/
theorem growthRate_fourteen_bounds :
    98989 / 10000 < growthRate 14 ∧ growthRate 14 < 98990 / 10000 :=
  growthRate_bounds_of_quad (by norm_num) (by norm_num) (by norm_num)
/-- Closed form $\lambda(18) = 7 + 4\sqrt{3}$. -/
theorem growthRate_eighteen : growthRate 18 = 7 + 4 * Real.sqrt 3 := by
  rw [growthRate_of_sq_mul 18 8 3 (by norm_num) (by norm_num)]; ring
/-- Decimal enclosure $13.9281 < \lambda(18) < 13.9283$ matching Table 3 (`13.928`). -/
theorem growthRate_eighteen_bounds :
    139281 / 10000 < growthRate 18 ∧ growthRate 18 < 139283 / 10000 :=
  growthRate_bounds_of_quad (by norm_num) (by norm_num) (by norm_num)
private lemma abs_sub_lt_of_bounds {x lo hi target δ : ℝ}
    (hx : lo < x ∧ x < hi) (hl : target - δ ≤ lo) (hu : hi ≤ target + δ) : |x - target| < δ :=
  abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Verification of all eleven 3-decimal $\lambda(q)$ entries in Table 3. -/
theorem table_mu_growthRate_enclosures :
    |growthRate 7 - 2618 / 1000| < 5 / 10000 ∧ |growthRate 8 - 3732 / 1000| < 5 / 10000 ∧
      |growthRate 9 - 4791 / 1000| < 5 / 10000 ∧ |growthRate 10 - 5828 / 1000| < 5 / 10000 ∧
      |growthRate 11 - 6854 / 1000| < 5 / 10000 ∧ |growthRate 12 - 7873 / 1000| < 5 / 10000 ∧
      |growthRate 13 - 8887 / 1000| < 5 / 10000 ∧ |growthRate 14 - 9899 / 1000| < 5 / 10000 ∧
      |growthRate 16 - 11916 / 1000| < 5 / 10000 ∧ |growthRate 18 - 13928 / 1000| < 5 / 10000 ∧
      |growthRate 20 - 15937 / 1000| < 5 / 10000 := by
  refine ⟨abs_sub_lt_of_bounds growthRate_seven_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_eight_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_nine_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_ten_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_eleven_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_twelve_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_thirteen_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_fourteen_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_sixteen_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_eighteen_bounds ?_ ?_,
    abs_sub_lt_of_bounds growthRate_twenty_bounds ?_ ?_⟩ <;> norm_num

/-! ### 3. Universal 6-Term Alternating Expansion for `muWheel` -/
private noncomputable def wheelKernel (k : ℕ) (p : ℝ) : ℝ :=
  p ^ (2 * k + 1) * (1 - p) ^ (k + 3) / (p ^ 2 - p + 1) ^ (k + 2)
private lemma d0_pos (p : ℝ) : 0 < p ^ 2 - p + 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
private lemma wheelDen_pos {α p : ℝ} (hα : 0 ≤ α) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - p * (1 - p) * (1 - α * p) := by
  rw [show 1 - p * (1 - p) * (1 - α * p) = (p ^ 2 - p + 1) + α * p ^ 2 * (1 - p) by ring]
  have hd0 := d0_pos p; have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2; have hp0 := hp.1; positivity
private lemma wheelIntegrand_series_rem (K : ℕ) {α p : ℝ} (hα : 0 ≤ α)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : wheelIntegrand α p -
      (wheelIntegrand 0 p + ∑ k ∈ Finset.range K, (-α) ^ (k + 1) * wheelKernel k p) =
      (-α) ^ (K + 1) * wheelKernel K p *
        ((p ^ 2 - p + 1) / (1 - p * (1 - p) * (1 - α * p))) := by
  have hd0 : p ^ 2 - p + 1 ≠ 0 := ne_of_gt (d0_pos p)
  have hda : 1 - p * (1 - p) * (1 - α * p) ≠ 0 := ne_of_gt (wheelDen_pos hα hp)
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, pow_one]
    rw [wheelIntegrand_apply, wheelIntegrand_apply]; unfold wheelKernel
    rw [show 1 - p * (1 - p) * (1 - 0 * p) = p ^ 2 - p + 1 by ring, div_sub_div _ _ hda hd0,
      mul_assoc (-α), div_mul_div_comm, ← mul_div_assoc,
      div_eq_div_iff (mul_ne_zero hda hd0) (mul_ne_zero (pow_ne_zero _ hd0) hda)]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, sub_add_eq_sub_sub, ih]
    conv_lhs => rhs; rw [← mul_one ((-α) ^ (m + 1) * wheelKernel m p)]
    rw [← mul_sub_left_distrib,
      show (p ^ 2 - p + 1) / (1 - p * (1 - p) * (1 - α * p)) - 1 =
        -α * p ^ 2 * (1 - p) / (1 - p * (1 - p) * (1 - α * p)) by
        rw [div_sub_one hda]; congr 1; ring]
    unfold wheelKernel
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, show (m + 1) + 3 = (m + 3) + 1 by omega,
      show (m + 1) + 2 = (m + 2) + 1 by omega, mul_assoc ((-α) ^ (m + 1)), div_mul_div_comm,
      ← mul_div_assoc, mul_assoc ((-α) ^ (m + 1 + 1)), div_mul_div_comm, ← mul_div_assoc,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hd0) hda)
        (mul_ne_zero (pow_ne_zero _ hd0) hda)]; ring
private def horner : List ℝ → ℝ → ℝ
  | [], _ => 0 | a :: as, p => a + p * horner as p
private def hornerDeriv : List ℝ → ℝ → ℝ
  | [], _ => 0 | _ :: as, p => horner as p + p * hornerDeriv as p
private lemma continuous_horner : ∀ cs : List ℝ, Continuous (horner cs)
  | [] => by simpa [horner] using continuous_const
  | _ :: as => continuous_const.add (continuous_id.mul (continuous_horner as))
private lemma continuous_hornerDeriv : ∀ cs : List ℝ, Continuous (hornerDeriv cs)
  | [] => by simpa [hornerDeriv] using continuous_const
  | _ :: as => (continuous_horner as).add (continuous_id.mul (continuous_hornerDeriv as))
private lemma hasDerivAt_horner :
    ∀ (cs : List ℝ) (x : ℝ), HasDerivAt (horner cs) (hornerDeriv cs x) x
  | [], x => by simpa [horner, hornerDeriv] using hasDerivAt_const x (0 : ℝ)
  | a :: as, x => by
    have h := (hasDerivAt_const x a).add ((hasDerivAt_id x).mul (hasDerivAt_horner as x))
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [horner])).congr_deriv (by simp [hornerDeriv])
private lemma continuous_wheelKernel (k : ℕ) : Continuous (wheelKernel k) := by
  unfold wheelKernel
  exact Continuous.div (by fun_prop) (by fun_prop) (fun p ↦ pow_ne_zero _ (ne_of_gt (d0_pos p)))
private lemma integral_wheelKernel (k : ℕ) (cs : List ℝ) (c d : ℝ)
    (hId : ∀ p : ℝ, hornerDeriv cs p * (p ^ 2 - p + 1) - ((k + 1 : ℕ) : ℝ) * horner cs p *
        (2 * p - 1) + (c * (2 * p - 1) + d) * (p ^ 2 - p + 1) ^ (k + 1) =
      p ^ (2 * k + 1) * (1 - p) ^ (k + 3)) :
    ∫ p in (0 : ℝ)..1, wheelKernel k p =
      horner cs 1 - horner cs 0 + d * (2 * Real.pi / (3 * Real.sqrt 3)) := by
  let F : ℝ → ℝ := fun p ↦ horner cs p / (p ^ 2 - p + 1) ^ (k + 1) +
    c * Real.log (p ^ 2 - p + 1) + d * (2 / Real.sqrt 3) * Real.arctan ((2 * p - 1) / Real.sqrt 3)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (wheelKernel k x) x := fun x _ ↦ by
    have hd0_ne : x ^ 2 - x + 1 ≠ 0 := ne_of_gt (d0_pos x)
    have hq_deriv : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t + 1) (2 * x - 1) x :=
      (((((hasDerivAt_id x).pow 2).sub (hasDerivAt_id x)).add_const (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv (by dsimp [id]; ring)
    have ha_deriv : HasDerivAt (fun t : ℝ ↦ (2 * t - 1) / Real.sqrt 3) (2 / Real.sqrt 3) x :=
      (((((hasDerivAt_id x).const_mul 2).sub_const 1).div_const
        (Real.sqrt 3)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv (by ring)
    refine ((((hasDerivAt_horner cs x).div (hq_deriv.pow (k + 1))
      (pow_ne_zero (k + 1) hd0_ne)).add (((Real.hasDerivAt_log hd0_ne).comp x
      hq_deriv).const_mul c)).add (((Real.hasDerivAt_arctan _).comp x ha_deriv).const_mul
      (d * (2 / Real.sqrt 3)))).congr_deriv ?_
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have harc_s : d * (2 / Real.sqrt 3) * (1 / (1 + ((2 * x - 1) / Real.sqrt 3) ^ 2) *
        (2 / Real.sqrt 3)) = d * (x ^ 2 - x + 1)⁻¹ := by
      have hden4 : 1 + ((2 * x - 1) / Real.sqrt 3) ^ 2 = 4 * (x ^ 2 - x + 1) / 3 := by
        rw [div_pow, hsq]; ring
      rw [hden4]
      have hsqrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hsqrt3, hd0_ne]
      rw [hsq]; ring
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    rw [harc_s]
    unfold wheelKernel
    have hterm1 :
        (hornerDeriv cs x * (x ^ 2 - x + 1) ^ (k + 1) -
          horner cs x * (((k + 1 : ℕ) : ℝ) * (x ^ 2 - x + 1) ^ k * (2 * x - 1))) /
          ((x ^ 2 - x + 1) ^ (k + 1)) ^ 2 =
        (hornerDeriv cs x * (x ^ 2 - x + 1) - ((k + 1 : ℕ) : ℝ) * horner cs x * (2 * x - 1)) /
          (x ^ 2 - x + 1) ^ (k + 2) := by
      rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero (k + 1) hd0_ne))
        (pow_ne_zero (k + 2) hd0_ne)]
      calc (hornerDeriv cs x * (x ^ 2 - x + 1) ^ (k + 1) -
              horner cs x * (((k + 1 : ℕ) : ℝ) * (x ^ 2 - x + 1) ^ k * (2 * x - 1))) *
              (x ^ 2 - x + 1) ^ (k + 2)
          = hornerDeriv cs x * ((x ^ 2 - x + 1) ^ (k + 1) * (x ^ 2 - x + 1) ^ (k + 2)) -
              ((k + 1 : ℕ) : ℝ) * horner cs x * (2 * x - 1) *
              ((x ^ 2 - x + 1) ^ k * (x ^ 2 - x + 1) ^ (k + 2)) := by ring
        _ = hornerDeriv cs x * (((x ^ 2 - x + 1) ^ (k + 1)) ^ 2 * (x ^ 2 - x + 1)) -
              ((k + 1 : ℕ) : ℝ) * horner cs x * (2 * x - 1) *
              ((x ^ 2 - x + 1) ^ (k + 1)) ^ 2 := by
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_succ,
              show (k + 1) + (k + 2) = (k + 1) * 2 + 1 by omega,
              show k + (k + 2) = (k + 1) * 2 by omega]
        _ = (hornerDeriv cs x * (x ^ 2 - x + 1) -
              ((k + 1 : ℕ) : ℝ) * horner cs x * (2 * x - 1)) *
              ((x ^ 2 - x + 1) ^ (k + 1)) ^ 2 := by ring
    have hterm2 :
        c * ((x ^ 2 - x + 1)⁻¹ * (2 * x - 1)) + d * (x ^ 2 - x + 1)⁻¹ =
        ((c * (2 * x - 1) + d) * (x ^ 2 - x + 1) ^ (k + 1)) /
          (x ^ 2 - x + 1) ^ (k + 2) := by
      rw [eq_div_iff (pow_ne_zero (k + 2) hd0_ne),
        show (x ^ 2 - x + 1) ^ (k + 2) = (x ^ 2 - x + 1) * (x ^ 2 - x + 1) ^ (k + 1) by
          rw [← pow_succ']]
      calc (c * ((x ^ 2 - x + 1)⁻¹ * (2 * x - 1)) + d * (x ^ 2 - x + 1)⁻¹) *
              ((x ^ 2 - x + 1) * (x ^ 2 - x + 1) ^ (k + 1))
          = (c * (2 * x - 1) + d) * ((x ^ 2 - x + 1)⁻¹ * (x ^ 2 - x + 1)) *
              (x ^ 2 - x + 1) ^ (k + 1) := by ring
        _ = (c * (2 * x - 1) + d) * (x ^ 2 - x + 1) ^ (k + 1) := by
            rw [inv_mul_cancel₀ hd0_ne, mul_one]
    rw [add_assoc, hterm1, hterm2, ← add_div, hId x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_wheelKernel k).intervalIntegrable 0 1)]
  have harctan : Real.arctan (1 / Real.sqrt 3) = Real.pi / 6 := by
    rw [← Real.tan_pi_div_six]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [F]; rw [show (1 : ℝ) ^ 2 - 1 + 1 = 1 by norm_num,
    show (0 : ℝ) ^ 2 - 0 + 1 = 1 by norm_num, one_pow, Real.log_one,
    show (2 * (1 : ℝ) - 1) / Real.sqrt 3 = 1 / Real.sqrt 3 by ring,
    show (2 * (0 : ℝ) - 1) / Real.sqrt 3 = -(1 / Real.sqrt 3) by ring, Real.arctan_neg, harctan]
  ring
private lemma wheelKernel_integrals (C : ℝ) (hC : C = 2 * Real.pi / (3 * Real.sqrt 3)) :
    ∫ p in (0 : ℝ)..1, wheelKernel 0 p = -(4 / 3) + (7 / 6) * C ∧
      ∫ p in (0 : ℝ)..1, wheelKernel 1 p = -1 + (5 / 6) * C ∧
      ∫ p in (0 : ℝ)..1, wheelKernel 2 p = 43 / 6 - (160 / 27) * C ∧
      ∫ p in (0 : ℝ)..1, wheelKernel 3 p = -(44 / 9) + (655 / 162) * C ∧
      ∫ p in (0 : ℝ)..1, wheelKernel 4 p = -(482 / 15) + (1435 / 54) * C ∧
      ∫ p in (0 : ℝ)..1, wheelKernel 5 p = 13217 / 180 - (14756 / 243) * C := by
  subst hC; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_wheelKernel 0 [0, -2 / 3, 1 / 3, -1] (1 / 2) (7 / 6)
      (by intro p; simp only [horner, hornerDeriv]; ring)]; norm_num [horner]
  · rw [integral_wheelKernel 1 [0, -7 / 3, 5, -20 / 3, 9 / 2, -2, 1 / 2] (-3 / 2) (5 / 6)
      (by intro p; simp only [horner, hornerDeriv]; ring)]; norm_num [horner]
  · rw [integral_wheelKernel 2 [0, 160 / 27, -400 / 27, 80 / 3, -680 / 27, 488 / 27, -31 / 6,
      1 / 2, 3 / 2, -1 / 3] 0 (-160 / 27) (by intro p; simp only [horner, hornerDeriv]; ring)]
    norm_num [horner]; ring
  · rw [integral_wheelKernel 3 [0, 280 / 81, -3175 / 162, 4265 / 81, -845 / 9, 9217 / 81,
      -8128 / 81, 4805 / 81, -835 / 36, 8 / 3, 4 / 3, -4 / 3, 1 / 4] (15 / 2) (655 / 162)
      (by intro p; simp only [horner, hornerDeriv]; ring)]; norm_num [horner]
  · rw [integral_wheelKernel 4 [0, -1001 / 27, 532 / 3, -13741 / 27, 104321 / 108, -27307 / 20,
      155365 / 108, -31349 / 27, 4117 / 6, -15665 / 54, 214 / 3, -15 / 2, -1 / 4, -9 / 4, 5 / 4,
      -1 / 5] (-21 / 2) (1435 / 54) (by intro p; simp only [horner, hornerDeriv]; ring)]
    norm_num [horner]
  · rw [integral_wheelKernel 5 [0, 7952 / 243, -36932 / 243, 11872 / 27, -66808 / 81, 93184 / 81,
      -3416 / 3, 64928 / 81, -22859 / 81, -2002 / 27, 249379 / 1215, -167254 / 1215, 10543 / 180,
      -15 / 2, 9 / 4, -61 / 30, 59 / 20, -6 / 5, 1 / 6] (-28) (-14756 / 243)
      (by intro p; simp only [horner, hornerDeriv]; ring)]; norm_num [horner]; ring
private lemma integral_wheel_series_rem (K : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    muWheel α -
        (muWheel 0 + ∑ k ∈ Finset.range K, (-α) ^ (k + 1) * ∫ p in (0 : ℝ)..1, wheelKernel k p) =
      ∫ p in (0 : ℝ)..1, (-α) ^ (K + 1) * wheelKernel K p *
        ((p ^ 2 - p + 1) / (1 - p * (1 - p) * (1 - α * p))) := by
  have hcont : ∀ β : ℝ, 0 ≤ β → ContinuousOn (wheelIntegrand β) (Set.Icc 0 1) := fun β hβ ↦ by
    rw [show wheelIntegrand β = fun p ↦ (1 - p) ^ 3 * (1 - β * p) / (1 - p * (1 - p) * (1 - β * p))
      from funext (wheelIntegrand_apply β)]
    exact fun p hp ↦ ContinuousAt.continuousWithinAt
      (ContinuousAt.div (by fun_prop) (by fun_prop) (ne_of_gt (wheelDen_pos hβ hp)))
  have hterm : ∀ k ∈ Finset.range K,
      IntervalIntegrable (fun p ↦ (-α) ^ (k + 1) * wheelKernel k p) volume 0 1 :=
    fun k _ ↦ ((continuous_wheelKernel k).const_mul ((-α) ^ (k + 1))).intervalIntegrable 0 1
  have hcs : IntervalIntegrable (fun p ↦ ∑ k ∈ Finset.range K, (-α) ^ (k + 1) * wheelKernel k p)
      volume 0 1 := by convert IntervalIntegrable.sum (Finset.range K) hterm using 1; ext p; simp
  have hcongr := intervalIntegral.integral_congr (μ := volume) fun p hp ↦
    wheelIntegrand_series_rem K hα (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hp)
  rw [intervalIntegral.integral_sub ((hcont α hα).intervalIntegrable_of_Icc zero_le_one)
      (((hcont 0 le_rfl).intervalIntegrable_of_Icc zero_le_one).add hcs),
    intervalIntegral.integral_add ((hcont 0 le_rfl).intervalIntegrable_of_Icc zero_le_one) hcs,
    intervalIntegral.integral_finsetSum hterm] at hcongr
  rw [muWheel_apply α, muWheel_apply 0]; linarith [hcongr, (Finset.sum_congr rfl fun k _ ↦
    intervalIntegral.integral_const_mul _ _ : (∑ k ∈ Finset.range K, ∫ p in (0 : ℝ)..1,
      (-α) ^ (k + 1) * wheelKernel k p) = ∑ k ∈ Finset.range K, (-α) ^ (k + 1) *
      ∫ p in (0 : ℝ)..1, wheelKernel k p)]
private lemma wheel_rem_kernel_factor_nonneg (K : ℕ) {α p : ℝ} (hα : 0 ≤ α)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ α ^ (K + 1) * wheelKernel K p *
      ((p ^ 2 - p + 1) / (1 - p * (1 - p) * (1 - α * p))) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hd0 := d0_pos p; have hden := wheelDen_pos hα hp; have hp0 := hp.1
  unfold wheelKernel; positivity

/-- Universal 5-term alternating lower bound for $\mu_{\mathrm{wheel}}(\alpha)$ valid for all
$\alpha \ge 0$. -/
theorem muWheel_lower_series {α : ℝ} (hα : 0 ≤ α) :
    (3 / 2 - 2 * Real.pi / (3 * Real.sqrt 3)) -
        α * (-(4 / 3) + (7 / 6) * (2 * Real.pi / (3 * Real.sqrt 3))) +
        α ^ 2 * (-1 + (5 / 6) * (2 * Real.pi / (3 * Real.sqrt 3))) -
        α ^ 3 * (43 / 6 - (160 / 27) * (2 * Real.pi / (3 * Real.sqrt 3))) +
        α ^ 4 * (-(44 / 9) + (655 / 162) * (2 * Real.pi / (3 * Real.sqrt 3))) -
        α ^ 5 * (-(482 / 15) + (1435 / 54) * (2 * Real.pi / (3 * Real.sqrt 3))) ≤
      muWheel α := by
  have hrem := integral_wheel_series_rem 5 hα
  have hnonneg : 0 ≤ ∫ p in (0 : ℝ)..1, (-α) ^ (5 + 1) * wheelKernel 5 p *
      ((p ^ 2 - p + 1) / (1 - p * (1 - p) * (1 - α * p))) :=
    intervalIntegral.integral_nonneg zero_le_one fun p hp ↦ by
      rw [show (-α) ^ (5 + 1) = α ^ (5 + 1) by ring]; exact wheel_rem_kernel_factor_nonneg 5 hα hp
  obtain ⟨w0, w1, w2, w3, w4, _⟩ := wheelKernel_integrals _ rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hrem
  rw [muWheel_zero_eq, w0, w1, w2, w3, w4] at hrem; linarith

/-- Universal 6-term alternating upper bound for $\mu_{\mathrm{wheel}}(\alpha)$ valid for all
$\alpha \ge 0$. -/
theorem muWheel_upper_series {α : ℝ} (hα : 0 ≤ α) :
    muWheel α ≤
      (3 / 2 - 2 * Real.pi / (3 * Real.sqrt 3)) -
        α * (-(4 / 3) + (7 / 6) * (2 * Real.pi / (3 * Real.sqrt 3))) +
        α ^ 2 * (-1 + (5 / 6) * (2 * Real.pi / (3 * Real.sqrt 3))) -
        α ^ 3 * (43 / 6 - (160 / 27) * (2 * Real.pi / (3 * Real.sqrt 3))) +
        α ^ 4 * (-(44 / 9) + (655 / 162) * (2 * Real.pi / (3 * Real.sqrt 3))) -
        α ^ 5 * (-(482 / 15) + (1435 / 54) * (2 * Real.pi / (3 * Real.sqrt 3))) +
        α ^ 6 * (13217 / 180 - (14756 / 243) * (2 * Real.pi / (3 * Real.sqrt 3))) := by
  have hrem := integral_wheel_series_rem 6 hα
  have hnonneg : 0 ≤ ∫ p in (0 : ℝ)..1, α ^ (6 + 1) * wheelKernel 6 p *
      ((p ^ 2 - p + 1) / (1 - p * (1 - p) * (1 - α * p))) :=
    intervalIntegral.integral_nonneg zero_le_one fun p hp ↦ wheel_rem_kernel_factor_nonneg 6 hα hp
  have hneg : ∫ p in (0 : ℝ)..1, (-α) ^ (6 + 1) * wheelKernel 6 p *
      ((p ^ 2 - p + 1) / (1 - p * (1 - p) * (1 - α * p))) =
      - ∫ p in (0 : ℝ)..1, α ^ (6 + 1) * wheelKernel 6 p *
        ((p ^ 2 - p + 1) / (1 - p * (1 - p) * (1 - α * p))) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext p; ring
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := wheelKernel_integrals _ rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hrem
  rw [muWheel_zero_eq, w0, w1, w2, w3, w4, w5] at hrem; linarith
private lemma pi_sqrt3_const_bounds :
    (24183991523 / 20000000000 : ℝ) < 2 * Real.pi / (3 * Real.sqrt 3) ∧
      2 * Real.pi / (3 * Real.sqrt 3) < 120919957617 / 100000000000 := by
  have hs1 : (173205080756 / 10 ^ 11 : ℝ) < Real.sqrt 3 :=
    (Real.sqrt_sq (by norm_num)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num))
  have hs2 : Real.sqrt 3 < 173205080757 / 10 ^ 11 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_d20]),
    (div_lt_iff₀ (by positivity)).mpr (by linarith [Real.pi_lt_d20])⟩

/-! ### 4. Tight Rational Enclosure of `bridgeCorrectionB1` -/
private def b1Num (p : ℝ) : ℝ := p ^ 2 * (1 - p) ^ 3 * (p ^ 4 - p ^ 3 + p ^ 2 - p + 1)
private def b1Den (p : ℝ) : ℝ :=
  (p ^ 2 - p + 1) ^ 2 * (p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1)
private lemma b1Den_pos (p : ℝ) : 0 < b1Den p := by
  have hq : 0 < p ^ 2 - p + 1 := d0_pos p
  have hs : 0 < p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1 := by
    rw [show p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1 =
      (p - 1 / 2) ^ 2 * ((p ^ 2 - p + 7 / 8) ^ 2 + 115 / 64) + 23 / 64 by ring]; positivity
  unfold b1Den; positivity
private lemma continuous_b1 : Continuous (fun p : ℝ ↦ wheelIntegrand 0 p - cEff p) := by
  rw [show (fun p : ℝ ↦ wheelIntegrand 0 p - cEff p) = fun p ↦ b1Num p / b1Den p
    from funext wheelIntegrand_zero_sub_cEff_eq]
  exact Continuous.div (by unfold b1Num; fun_prop) (by unfold b1Den; fun_prop)
    (fun p ↦ ne_of_gt (b1Den_pos p))
private def listNonneg : List ℝ → Prop
  | [] => True | x :: xs => 0 ≤ x ∧ listNonneg xs
private def bernsteinEval (x y : ℝ) : List ℝ → ℝ
  | [] => 0 | w :: ws => w * y ^ ws.length + x * bernsteinEval x y ws
private lemma bernsteinEval_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ ws : List ℝ, listNonneg ws → 0 ≤ bernsteinEval x y ws
  | [], _ => le_rfl
  | _ :: ws, ⟨hw, hws⟩ =>
    add_nonneg (mul_nonneg hw (pow_nonneg hy ws.length))
      (mul_nonneg hx (bernsteinEval_nonneg hx hy ws hws))
private lemma subinterval_b1_list (a epsLo epsHi : ℝ) (acs blo bhi : List ℝ)
    (hblo : listNonneg blo) (hbhi : listNonneg bhi)
    (hid_lo : ∀ p : ℝ, b1Num p - (hornerDeriv acs (4 * p - 4 * a - 1) - epsLo) * b1Den p =
      bernsteinEval (p - a) (a + 1 / 2 - p) blo)
    (hid_hi : ∀ p : ℝ, (hornerDeriv acs (4 * p - 4 * a - 1) + epsHi) * b1Den p - b1Num p =
      bernsteinEval (p - a) (a + 1 / 2 - p) bhi) :
    (horner acs 1 - horner acs (-1)) / 4 - epsLo / 2 ≤
        ∫ p in a..(a + 1 / 2), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in a..(a + 1 / 2), (wheelIntegrand 0 p - cEff p) ≤
        (horner acs 1 - horner acs (-1)) / 4 + epsHi / 2 := by
  let poly : ℝ → ℝ := fun p ↦ hornerDeriv acs (4 * p - 4 * a - 1)
  have hcont_p : Continuous poly := (continuous_hornerDeriv acs).comp
    (((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const)
  have hint_poly : ∫ p in a..(a + 1 / 2), poly p = (horner acs 1 - horner acs (-1)) / 4 := by
    have hderiv_poly : ∀ x ∈ Set.uIcc a (a + 1 / 2),
        HasDerivAt (fun t : ℝ ↦ horner acs (4 * t - 4 * a - 1) / 4) (poly x) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 4 * t - 4 * a - 1) 4 x :=
        (((((hasDerivAt_id x).const_mul 4).sub_const (4 * a)).sub_const 1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv (by ring)
      exact (((hasDerivAt_horner acs (4 * x - 4 * a - 1)).comp x hlin).div_const 4).congr_deriv
        (by simp only [poly]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_poly
      (hcont_p.intervalIntegrable a (a + 1 / 2)),
      show 4 * (a + 1 / 2) - 4 * a - 1 = 1 by ring, show 4 * a - 4 * a - 1 = -1 by ring, sub_div]
  refine ⟨?_, ?_⟩
  · rw [← hint_poly, show epsLo / 2 = ∫ _ in a..(a + 1 / 2), epsLo by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring,
      ← intervalIntegral.integral_sub (hcont_p.intervalIntegrable a _) intervalIntegrable_const]
    refine intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      ((hcont_p.sub continuous_const).intervalIntegrable a _)
      (continuous_b1.intervalIntegrable a _) fun p hp ↦ ?_
    rw [wheelIntegrand_zero_sub_cEff_eq p]; change poly p - epsLo ≤ b1Num p / b1Den p
    rw [le_div_iff₀ (b1Den_pos p), ← sub_nonneg, hid_lo p]
    exact bernsteinEval_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2) blo hblo
  · rw [← hint_poly, show epsHi / 2 = ∫ _ in a..(a + 1 / 2), epsHi by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring,
      ← intervalIntegral.integral_add (hcont_p.intervalIntegrable a _) intervalIntegrable_const]
    refine intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      (continuous_b1.intervalIntegrable a _)
      ((hcont_p.add continuous_const).intervalIntegrable a _) fun p hp ↦ ?_
    rw [wheelIntegrand_zero_sub_cEff_eq p]; change b1Num p / b1Den p ≤ poly p + epsHi
    rw [div_le_iff₀ (b1Den_pos p), ← sub_nonneg, hid_hi p]
    exact bernsteinEval_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2) bhi hbhi
private lemma b1_tight_subs :
    ((245423636038771679 / 7998691455616942080 : ℝ) ≤
        ∫ p in (0 : ℝ)..(1 / 2), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in (0 : ℝ)..(1 / 2), (wheelIntegrand 0 p - cEff p) ≤
        (245423675147921759 / 7998691455616942080 : ℝ)) ∧
    ((43842777447499097 / 2666230485205647360 : ℝ) ≤
        ∫ p in (1 / 2 : ℝ)..1, (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in (1 / 2 : ℝ)..1, (wheelIntegrand 0 p - cEff p) ≤
        (43842791725442777 / 2666230485205647360 : ℝ)) := by
  have h0 := subinterval_b1_list 0 (23 / 4294967296) (19 / 4294967296)
    [0, 17540493087 / 274877906944, 29818897547 / 549755813888, 104502403 / 412316860416,
      -4755988081 / 274877906944, -21227093 / 5368709120, 30000781 / 12884901888,
      89403621 / 60129542144, 224251 / 2147483648, -4554415 / 19327352832,
      -256617 / 2147483648, -4605 / 738197504, 35465 / 1610612736, 2559 / 218103808,
      1 / 2097152, -61 / 25165824, -135 / 134217728, 1 / 8912896, 1 / 6291456, 1 / 39845888]
    [737 / 512, 37101 / 1024, 480937 / 1024, 6448399 / 2048, 209981069 / 8192,
      1019139401 / 16384, 11171722073 / 32768, 4749041475 / 4096, 119485267579 / 65536,
      914103085383 / 262144, 4959618083625 / 524288, 8054056383837 / 524288,
      3664938772831 / 262144, 53356926999 / 4096, 2569282689259 / 131072,
      2832769344663 / 131072, 210233329127 / 16384, 712067750007 / 131072,
      1162681702259 / 262144, 906135463327 / 262144, 153401915211 / 131072, 5488124387 / 32768,
      16083135439 / 131072, 7181846847 / 131072, 14131331 / 65536, 391916963 / 262144,
      48573689 / 524288, 4365069 / 524288, 76099 / 262144]
    [607 / 512, 31443 / 1024, 363095 / 1024, 6917681 / 2048, 95828659 / 8192,
      1672482679 / 16384, 7783998823 / 32768, 2105373141 / 4096, 146062530629 / 65536,
      1268109947001 / 262144, 2725181416599 / 524288, 3629490342819 / 524288,
      4045087102721 / 262144, 85175844861 / 4096, 1882178322389 / 131072,
      1073820445545 / 131072, 164135980369 / 16384, 1290073794249 / 131072,
      1163886749389 / 262144, 262903955297 / 262144, 98814152277 / 131072, 17650424893 / 32768,
      12421200113 / 131072, 51706305 / 131072, 722687773 / 65536, 71702557 / 262144,
      57197767 / 524288, 3424755 / 524288, 63005 / 262144]
    (by simp only [listNonneg]; norm_num) (by simp only [listNonneg]; norm_num)
    (by intro p; simp only [b1Num, b1Den, hornerDeriv, horner, bernsteinEval, List.length_cons,
      List.length_nil]; ring) (by intro p; simp only [b1Num, b1Den, hornerDeriv, horner,
      bernsteinEval, List.length_cons, List.length_nil]; ring)
  have h1 := subinterval_b1_list (1 / 2) (21 / 4294967296) (25 / 4294967296)
    [0, 5162323981 / 274877906944, -3938418381 / 137438953472, 628354187 / 34359738368,
      -24225751 / 17179869184, -363303909 / 85899345920, 226365247 / 103079215104,
      -1088201 / 7516192768, -14808121 / 34359738368, 513225 / 2147483648, -155997 / 10737418240,
      -271859 / 5905580032, 19939 / 805306368, -281 / 218103808, -621 / 117440512,
      1303 / 503316480, 21 / 67108864, -83 / 142606336, 1 / 25165824, 1 / 19922944]
    [278521 / 1048576, 1920965 / 262144, 116102245 / 1048576, 294907717 / 524288,
      2469785071 / 262144, 898223051 / 65536, 20351475801 / 262144, 74886711451 / 131072,
      589533991327 / 524288, 125909988681 / 131072, 1790956752443 / 524288,
      2945312089959 / 262144, 3966308791341 / 262144, 317111477933 / 32768,
      2698421575721 / 262144, 2773304982599 / 131072, 22368575001873 / 1048576,
      2363563619601 / 262144, 3744414347661 / 1048576, 2649152115797 / 524288,
      417818988593 / 131072, 31084098017 / 65536, 8784316185 / 65536, 5795126441 / 32768,
      8323471 / 16384, 19687479 / 4096, 182617 / 512, 69821 / 2048, 1343 / 1024]
    [330887 / 1048576, 2344891 / 262144, 115587611 / 1048576, 720639803 / 524288,
      758184337 / 262144, 3063008437 / 65536, 42086592551 / 262144, 26482171109 / 131072,
      515412590049 / 524288, 514278264375 / 131072, 3305336046405 / 524288,
      1440331292697 / 262144, 2594067679827 / 262144, 752550012243 / 32768,
      7052397783127 / 262144, 2081938831161 / 131072, 11408681214831 / 1048576,
      4034569111663 / 262144, 13088955986163 / 1048576, 2130933574187 / 524288,
      163857140815 / 131072, 89031358111 / 65536, 32737739111 / 65536, 100807639 / 32768,
      661545457 / 16384, 9590601 / 4096, 279591 / 512, 80323 / 2048, 1601 / 1024]
    (by simp only [listNonneg]; norm_num) (by simp only [listNonneg]; norm_num)
    (by intro p; simp only [b1Num, b1Den, hornerDeriv, horner, bernsteinEval, List.length_cons,
      List.length_nil]; ring) (by intro p; simp only [b1Num, b1Den, hornerDeriv, horner,
      bernsteinEval, List.length_cons, List.length_nil]; ring)
  rw [show (horner [0, 17540493087 / 274877906944, 29818897547 / 549755813888,
      104502403 / 412316860416, -4755988081 / 274877906944, -21227093 / 5368709120,
      30000781 / 12884901888, 89403621 / 60129542144, 224251 / 2147483648,
      -4554415 / 19327352832, -256617 / 2147483648, -4605 / 738197504, 35465 / 1610612736,
      2559 / 218103808, 1 / 2097152, -61 / 25165824, -135 / 134217728, 1 / 8912896,
      1 / 6291456, 1 / 39845888] 1 -
    horner [0, 17540493087 / 274877906944, 29818897547 / 549755813888,
      104502403 / 412316860416, -4755988081 / 274877906944, -21227093 / 5368709120,
      30000781 / 12884901888, 89403621 / 60129542144, 224251 / 2147483648,
      -4554415 / 19327352832, -256617 / 2147483648, -4605 / 738197504, 35465 / 1610612736,
      2559 / 218103808, 1 / 2097152, -61 / 25165824, -135 / 134217728, 1 / 8912896,
      1 / 6291456, 1 / 39845888] (-1)) / 4 - (23 / 4294967296 : ℝ) / 2 =
    245423636038771679 / 7998691455616942080 by norm_num [horner],
    show (horner [0, 17540493087 / 274877906944, 29818897547 / 549755813888,
      104502403 / 412316860416, -4755988081 / 274877906944, -21227093 / 5368709120,
      30000781 / 12884901888, 89403621 / 60129542144, 224251 / 2147483648,
      -4554415 / 19327352832, -256617 / 2147483648, -4605 / 738197504, 35465 / 1610612736,
      2559 / 218103808, 1 / 2097152, -61 / 25165824, -135 / 134217728, 1 / 8912896,
      1 / 6291456, 1 / 39845888] 1 -
    horner [0, 17540493087 / 274877906944, 29818897547 / 549755813888,
      104502403 / 412316860416, -4755988081 / 274877906944, -21227093 / 5368709120,
      30000781 / 12884901888, 89403621 / 60129542144, 224251 / 2147483648,
      -4554415 / 19327352832, -256617 / 2147483648, -4605 / 738197504, 35465 / 1610612736,
      2559 / 218103808, 1 / 2097152, -61 / 25165824, -135 / 134217728, 1 / 8912896,
      1 / 6291456, 1 / 39845888] (-1)) / 4 + (19 / 4294967296 : ℝ) / 2 =
    245423675147921759 / 7998691455616942080 by norm_num [horner],
    show (0 : ℝ) + 1 / 2 = 1 / 2 by norm_num] at h0
  rw [show (horner [0, 5162323981 / 274877906944, -3938418381 / 137438953472,
      628354187 / 34359738368, -24225751 / 17179869184, -363303909 / 85899345920,
      226365247 / 103079215104, -1088201 / 7516192768, -14808121 / 34359738368,
      513225 / 2147483648, -155997 / 10737418240, -271859 / 5905580032, 19939 / 805306368,
      -281 / 218103808, -621 / 117440512, 1303 / 503316480, 21 / 67108864, -83 / 142606336,
      1 / 25165824, 1 / 19922944] 1 -
    horner [0, 5162323981 / 274877906944, -3938418381 / 137438953472,
      628354187 / 34359738368, -24225751 / 17179869184, -363303909 / 85899345920,
      226365247 / 103079215104, -1088201 / 7516192768, -14808121 / 34359738368,
      513225 / 2147483648, -155997 / 10737418240, -271859 / 5905580032, 19939 / 805306368,
      -281 / 218103808, -621 / 117440512, 1303 / 503316480, 21 / 67108864, -83 / 142606336,
      1 / 25165824, 1 / 19922944] (-1)) / 4 - (21 / 4294967296 : ℝ) / 2 =
    43842777447499097 / 2666230485205647360 by norm_num [horner],
    show (horner [0, 5162323981 / 274877906944, -3938418381 / 137438953472,
      628354187 / 34359738368, -24225751 / 17179869184, -363303909 / 85899345920,
      226365247 / 103079215104, -1088201 / 7516192768, -14808121 / 34359738368,
      513225 / 2147483648, -155997 / 10737418240, -271859 / 5905580032, 19939 / 805306368,
      -281 / 218103808, -621 / 117440512, 1303 / 503316480, 21 / 67108864, -83 / 142606336,
      1 / 25165824, 1 / 19922944] 1 -
    horner [0, 5162323981 / 274877906944, -3938418381 / 137438953472,
      628354187 / 34359738368, -24225751 / 17179869184, -363303909 / 85899345920,
      226365247 / 103079215104, -1088201 / 7516192768, -14808121 / 34359738368,
      513225 / 2147483648, -155997 / 10737418240, -271859 / 5905580032, 19939 / 805306368,
      -281 / 218103808, -621 / 117440512, 1303 / 503316480, 21 / 67108864, -83 / 142606336,
      1 / 25165824, 1 / 19922944] (-1)) / 4 + (25 / 4294967296 : ℝ) / 2 =
    43842791725442777 / 2666230485205647360 by norm_num [horner],
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h1
  exact ⟨h0, h1⟩

/-- Tight 8-decimal enclosure $0.0471267019 < B_1 < 0.0471267155$ for the inner-ring bridging
overcount constant, resolving `0.04713...`. -/
theorem bridgeCorrectionB1_tight_bounds :
    (471267019 / 10000000000 : ℝ) < bridgeCorrectionB1 ∧
      bridgeCorrectionB1 < 94253431 / 2000000000 := by
  rw [bridgeCorrectionB1_apply]
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (continuous_b1.intervalIntegrable (0 : ℝ) (1 / 2) (μ := volume))
    (continuous_b1.intervalIntegrable (1 / 2 : ℝ) 1 (μ := volume))
  obtain ⟨s0, s1⟩ := b1_tight_subs; constructor <;> linarith

/-! ### 5. Table 3 `muDerived`, Table 4 `h1Derived`, and OLS Linear Fit -/
/-- The eleven $q$ values in Tables 3 and 4. -/
def tableQ (i : Fin 11) : ℕ := match i.1 with
  | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 12
  | 6 => 13 | 7 => 14 | 8 => 16 | 9 => 18 | _ => 20
theorem tableQ_def (i : Fin 11) :
    tableQ i = match i.1 with
      | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 12
      | 6 => 13 | 7 => 14 | 8 => 16 | 9 => 18 | _ => 20 := by unfold tableQ; rfl
/-- Predictor values $1 / \lambda(q)$ for the Section 4.4 linear fit. -/
noncomputable def derivedSampleX (i : Fin 11) : ℝ := 1 / growthRate (tableQ i)
@[simp] theorem derivedSampleX_apply (i : Fin 11) :
    derivedSampleX i = 1 / growthRate (tableQ i) := by unfold derivedSampleX; rfl
/-- Response values $(H_1 / V)_{\mathrm{derived}}(q)$ for the Section 4.4 linear fit. -/
noncomputable def derivedSampleY (i : Fin 11) : ℝ := h1Derived (tableQ i)
@[simp] theorem derivedSampleY_apply (i : Fin 11) :
    derivedSampleY i = h1Derived (tableQ i) := by unfold derivedSampleY; rfl
private lemma mul_lt_mul_pos {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hab : a < b) (hcd : c < d) : a * c < b * d :=
  mul_lt_mul'' hab hcd (le_of_lt ha) (le_of_lt hc)
private lemma pow_mul_bounds {a alo ahi : ℝ} (c clo chi : ℝ) (halo : 0 < alo) (hlo : alo < a)
    (hhi : a < ahi) (hclo : 0 < clo) (hc1 : clo < c) (hc2 : c < chi) (k : ℕ) (hk : k ≠ 0) :
    alo ^ k * clo < a ^ k * c ∧ a ^ k * c < ahi ^ k * chi :=
  ⟨mul_lt_mul_pos (pow_pos halo k) hclo (pow_lt_pow_left₀ hlo halo.le hk) hc1,
   mul_lt_mul_pos (pow_pos (lt_trans halo hlo) k) (lt_trans hclo hc1)
     (pow_lt_pow_left₀ hhi (lt_trans halo hlo).le hk) hc2⟩
private noncomputable def muLB (x0 : ℝ) : ℝ :=
  29080042383 / 10 ^ 11 - (x0 + 1 / 10 ^ 10) * (3869975277 / 50000000000) +
    (x0 - 1 / 10 ^ 10) ^ 2 * (153326269 / 20000000000) -
    (x0 + 1 / 10 ^ 10) ^ 3 * (831639 / 800000000) +
    (x0 - 1 / 10 ^ 10) ^ 4 * (15878011 / 10 ^ 11) -
    (x0 + 1 / 10 ^ 10) ^ 5 * (515483 / 20000000000) - (94253431 / 2000000000) * (x0 + 1 / 10 ^ 10)
private noncomputable def muUB (x0 : ℝ) : ℝ :=
  14540021193 / 50000000000 - (x0 - 1 / 10 ^ 10) * (154799011 / 2000000000) +
    (x0 + 1 / 10 ^ 10) ^ 2 * (191657837 / 25000000000) -
    (x0 - 1 / 10 ^ 10) ^ 3 * (51977431 / 50000000000) +
    (x0 + 1 / 10 ^ 10) ^ 4 * (793901 / 5000000000) -
    (x0 - 1 / 10 ^ 10) ^ 5 * (2577361 / 10 ^ 11) +
    (x0 + 1 / 10 ^ 10) ^ 6 * (433881 / 10 ^ 11) - (471267019 / 10000000000) * (x0 - 1 / 10 ^ 10)
private lemma derived_err_of_quad {q : ℕ} {x0 mu0 y0 : ℝ}
    (hq : 7 ≤ q) (hx0_pos : 1 / 10 ^ 10 < x0) (hx0_ub : 2 * (x0 + 1 / 10 ^ 10) < q - 4)
    (hquad_lo : 0 < (x0 - 1 / 10 ^ 10) ^ 2 - (q - 4 : ℝ) * (x0 - 1 / 10 ^ 10) + 1)
    (hquad_hi : (x0 + 1 / 10 ^ 10) ^ 2 - (q - 4 : ℝ) * (x0 + 1 / 10 ^ 10) + 1 < 0)
    (hmu_lo : mu0 - 2 / 10 ^ 8 ≤ muLB x0) (hmu_hi : muUB x0 ≤ mu0 + 2 / 10 ^ 8)
    (hy_lo : y0 - 21 / 10 ^ 9 ≤ (mu0 - 2 / 10 ^ 8) - 1 / 4 + (x0 - 1 / 10 ^ 10) / 4)
    (hy_hi : (mu0 + 2 / 10 ^ 8) - 1 / 4 + (x0 + 1 / 10 ^ 10) / 4 ≤ y0 + 21 / 10 ^ 9) :
    |1 / growthRate q - x0| ≤ 1 / 10 ^ 10 ∧
      |muDerived q - mu0| ≤ 2 / 10 ^ 8 ∧ |h1Derived q - y0| ≤ 21 / 10 ^ 9 := by
  set alo : ℝ := x0 - 1 / 10 ^ 10; set ahi : ℝ := x0 + 1 / 10 ^ 10
  have halo0 : 0 < alo := by dsimp [alo]; linarith
  have hadd := growthRate_add_conjGrowthRate q; have hsub := growthRate_sub_conjGrowthRate q
  have hinv : 1 / growthRate q = conjGrowthRate q := by rw [one_div, conjGrowthRate_eq_inv hq]
  have hs1 : Real.sqrt (((q : ℝ) - 4) ^ 2 - 4) < (q : ℝ) - 4 - 2 * alo :=
    (Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg ((q : ℝ) - 4 - 2 * ahi)]) (by
      linarith only [show ((q : ℝ) - 4 - 2 * alo) ^ 2 = ((q : ℝ) - 4) ^ 2 - 4 + 4 * (alo ^ 2 -
        ((q : ℝ) - 4) * alo + 1) by ring, hquad_lo])).trans_eq
      (Real.sqrt_sq (by dsimp only [alo, ahi] at *; linarith))
  have hs2 : (q : ℝ) - 4 - 2 * ahi < Real.sqrt (((q : ℝ) - 4) ^ 2 - 4) :=
    (Real.sqrt_sq (by linarith only [hx0_ub] : 0 ≤ (q : ℝ) - 4 - 2 * ahi)).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith only [show ((q : ℝ) - 4 - 2 * ahi) ^ 2 =
        ((q : ℝ) - 4) ^ 2 - 4 + 4 * (ahi ^ 2 - ((q : ℝ) - 4) * ahi + 1) by ring, hquad_hi]))
  have hlo : alo < 1 / growthRate q := by rw [hinv]; linarith
  have hhi : 1 / growthRate q < ahi := by rw [hinv]; linarith
  set a : ℝ := 1 / growthRate q; have ha_pos : 0 < a := lt_trans halo0 hlo
  have hpi := pi_sqrt3_const_bounds; have hb1 := bridgeCorrectionB1_tight_bounds
  have hS5 := muWheel_lower_series (le_of_lt ha_pos); have hS6 :=
    muWheel_upper_series (le_of_lt ha_pos)
  set C : ℝ := 2 * Real.pi / (3 * Real.sqrt 3)
  have bnd := fun (c clo chi : ℝ) h0 h1 h2 k hk ↦
    pow_mul_bounds c clo chi halo0 hlo hhi h0 h1 h2 k hk
  obtain ⟨t1L, t1H⟩ := bnd (-(4 / 3) + 7 / 6 * C) (154799011 / 2000000000)
    (3869975277 / 50000000000) (by norm_num) (by linarith only [hpi.1])
    (by linarith only [hpi.2]) 1 one_ne_zero
  obtain ⟨t2L, t2H⟩ := bnd (-1 + 5 / 6 * C) (153326269 / 20000000000) (191657837 / 25000000000)
    (by norm_num) (by linarith only [hpi.1]) (by linarith only [hpi.2]) 2 (by norm_num)
  obtain ⟨t3L, t3H⟩ := bnd (43 / 6 - 160 / 27 * C) (51977431 / 50000000000) (831639 / 800000000)
    (by norm_num) (by linarith only [hpi.2]) (by linarith only [hpi.1]) 3 (by norm_num)
  obtain ⟨t4L, t4H⟩ := bnd (-(44 / 9) + 655 / 162 * C) (15878011 / 10 ^ 11) (793901 / 5000000000)
    (by norm_num) (by linarith only [hpi.1]) (by linarith only [hpi.2]) 4 (by norm_num)
  obtain ⟨t5L, t5H⟩ := bnd (-(482 / 15) + 1435 / 54 * C) (2577361 / 10 ^ 11) (515483 / 20000000000)
    (by norm_num) (by linarith only [hpi.1]) (by linarith only [hpi.2]) 5 (by norm_num)
  obtain ⟨tbL, tbH⟩ := bnd bridgeCorrectionB1 (471267019 / 10000000000) (94253431 / 2000000000)
    (by norm_num) hb1.1 hb1.2 1 one_ne_zero
  simp only [pow_one] at t1L t1H tbL tbH
  have t6H := mul_lt_mul_pos (pow_pos ha_pos 6) (by linarith only [hpi.2] : (0 : ℝ) < 13217 / 180 -
    14756 / 243 * C) (pow_lt_pow_left₀ hhi ha_pos.le (by norm_num : 6 ≠ 0))
    (by linarith only [hpi.1] : 13217 / 180 - 14756 / 243 * C < 433881 / 10 ^ 11)
  dsimp only [muLB] at hmu_lo; dsimp only [muUB] at hmu_hi
  dsimp only [C, alo, ahi] at *
  have hm_lo : mu0 - 2 / 10 ^ 8 < muWheel a - bridgeCorrectionB1 * a :=
    by linarith only [hmu_lo, hS5, hpi.2, t1H, t2L, t3H, t4L, t5H, tbH]
  have hm_hi : muWheel a - bridgeCorrectionB1 * a < mu0 + 2 / 10 ^ 8 :=
    by linarith only [hmu_hi, hS6, hpi.1, t1L, t2H, t3L, t4H, t5L, t6H, tbL]
  have hmu_eq : muDerived q = muWheel a - bridgeCorrectionB1 * a := by
    rw [muDerived_apply]; simp only [a]; ring
  have hh1_eq : h1Derived q = muDerived q - 1 / 4 + a / 4 := by
    rw [h1Derived_apply]; simp only [a]; ring
  exact ⟨abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩,
    abs_le.mpr ⟨by linarith only [hm_lo, hmu_eq], by linarith only [hm_hi, hmu_eq]⟩,
    abs_le.mpr ⟨by linarith only [hy_lo, hh1_eq, hm_lo, hmu_eq, hlo],
      by linarith only [hy_hi, hh1_eq, hm_hi, hmu_eq, hhi]⟩⟩
private noncomputable def sRow (i : Fin 11) : ℝ × ℝ × ℝ :=
  [(3819660113 / 10 ^ 10, 244299388 / 10 ^ 9, 89790891 / 10 ^ 9), (2679491924 / 10 ^ 10,
    257964927 / 10 ^ 9, 74952225 / 10 ^ 9), (2087121525 / 10 ^ 10, 265135080 / 10 ^ 9,
    67313118 / 10 ^ 9), (1715728753 / 10 ^ 10, 269655662 / 10 ^ 9, 62548881 / 10 ^ 9),
    (1458980338 / 10 ^ 10, 272792323 / 10 ^ 9, 59266831 / 10 ^ 9), (1270166538 / 10 ^ 10,
    275105113 / 10 ^ 9, 56859276 / 10 ^ 9), (1125178063 / 10 ^ 10, 276884609 / 10 ^ 9,
    55014061 / 10 ^ 9), (1010205144 / 10 ^ 10, 278297902 / 10 ^ 9, 53553031 / 10 ^ 9),
    (839202169 / 10 ^ 10, 280403541 / 10 ^ 9, 51383595 / 10 ^ 9), (717967697 / 10 ^ 10,
    281898981 / 10 ^ 9, 49848173 / 10 ^ 9), (627460668 / 10 ^ 10, 283016822 / 10 ^ 9,
    48703339 / 10 ^ 9)].getD i.1 (0, 0, 0)
private lemma derived_row_err (i : Fin 11) :
    |1 / growthRate (tableQ i) - (sRow i).1| ≤ 1 / 10 ^ 10 ∧
      |muDerived (tableQ i) - (sRow i).2.1| ≤ 2 / 10 ^ 8 ∧
      |h1Derived (tableQ i) - (sRow i).2.2| ≤ 21 / 10 ^ 9 := by
  fin_cases i <;> simp only [tableQ_def, sRow] <;>
    exact derived_err_of_quad (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [muLB]) (by norm_num [muUB]) (by norm_num) (by norm_num)
private lemma mu_table_row (i : Fin 11) (target : ℝ) (h : |(sRow i).2.1 - target| < 498 / 10 ^ 8) :
    |muDerived (tableQ i) - target| < 5 / 1000000 := by
  have hi := abs_sub_le_iff.mp (derived_row_err i).2.1; rw [abs_lt] at h ⊢; constructor <;> linarith
private lemma h1_table_row (i : Fin 11) (target : ℝ) (h : |(sRow i).2.2 - target| < 4997 / 10 ^ 8) :
    |h1Derived (tableQ i) - target| < 5 / 100000 := by
  have hi := abs_sub_le_iff.mp (derived_row_err i).2.2; rw [abs_lt] at h ⊢; constructor <;> linarith

/-- Certified 5-decimal rounding verification for all eleven `derived, eq. (7)` entries
of Table 3. -/
theorem table_mu_derived_enclosures :
    |muDerived 7 - 24430 / 100000| < 5 / 1000000 ∧ |muDerived 8 - 25796 / 100000| < 5 / 1000000 ∧
    |muDerived 9 - 26514 / 100000| < 5 / 1000000 ∧ |muDerived 10 - 26966 / 100000| < 5 / 1000000 ∧
    |muDerived 11 - 27279 / 100000| < 5 / 1000000 ∧ |muDerived 12 - 27511 / 100000| < 5 / 1000000 ∧
    |muDerived 13 - 27688 / 100000| < 5 / 1000000 ∧ |muDerived 14 - 27830 / 100000| < 5 / 1000000 ∧
    |muDerived 16 - 28040 / 100000| < 5 / 1000000 ∧ |muDerived 18 - 28190 / 100000| < 5 / 1000000 ∧
    |muDerived 20 - 28302 / 100000| < 5 / 1000000 := by
  refine ⟨mu_table_row 0 _ ?_, mu_table_row 1 _ ?_, mu_table_row 2 _ ?_, mu_table_row 3 _ ?_,
    mu_table_row 4 _ ?_, mu_table_row 5 _ ?_, mu_table_row 6 _ ?_, mu_table_row 7 _ ?_,
    mu_table_row 8 _ ?_, mu_table_row 9 _ ?_, mu_table_row 10 _ ?_⟩ <;> norm_num [sRow]

/-- Certified 4-decimal rounding verification for all eleven `derived, eq. (8)` entries
of Table 4. -/
theorem table_h1_derived_enclosures :
    |h1Derived 7 - 898 / 10000| < 5 / 100000 ∧ |h1Derived 8 - 750 / 10000| < 5 / 100000 ∧
    |h1Derived 9 - 673 / 10000| < 5 / 100000 ∧ |h1Derived 10 - 625 / 10000| < 5 / 100000 ∧
    |h1Derived 11 - 593 / 10000| < 5 / 100000 ∧ |h1Derived 12 - 569 / 10000| < 5 / 100000 ∧
    |h1Derived 13 - 550 / 10000| < 5 / 100000 ∧ |h1Derived 14 - 536 / 10000| < 5 / 100000 ∧
    |h1Derived 16 - 514 / 10000| < 5 / 100000 ∧ |h1Derived 18 - 498 / 10000| < 5 / 100000 ∧
    |h1Derived 20 - 487 / 10000| < 5 / 100000 := by
  refine ⟨h1_table_row 0 _ ?_, h1_table_row 1 _ ?_, h1_table_row 2 _ ?_, h1_table_row 3 _ ?_,
    h1_table_row 4 _ ?_, h1_table_row 5 _ ?_, h1_table_row 6 _ ?_, h1_table_row 7 _ ?_,
    h1_table_row 8 _ ?_, h1_table_row 9 _ ?_, h1_table_row 10 _ ?_⟩ <;> norm_num [sRow]
private lemma abs_sum_sub_le (f g : Fin 11 → ℝ) {B : ℝ} (h : ∀ i, |f i - g i| ≤ B) :
    |∑ i, f i - ∑ i, g i| ≤ 11 * B := by
  rw [← Finset.sum_sub_distrib]
  exact_mod_cast (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ h i).trans (by simp))

/-- Two-column OLS design matrix $[1, 1/\lambda(q)]$ over the eleven Section 4.4 values,
using canonical `Matrix.lsCoeffs` on `[1, 1/\lambda(q)]` for the linear-fit intercept and slope. -/
noncomputable def derivedOlsDesign : Matrix (Fin 11) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else derivedSampleX i

/-- Pointwise entry evaluation of `derivedOlsDesign`. -/
@[simp] theorem derivedOlsDesign_apply (i : Fin 11) (j : Fin 2) :
    derivedOlsDesign i j = if j = 0 then 1 else derivedSampleX i := by
  unfold derivedOlsDesign; rfl

private lemma derivedSampleX_zero_ne_one : derivedSampleX 0 ≠ derivedSampleX 1 := by
  have h0 := abs_sub_le_iff.mp (derived_row_err 0).1
  have h1 := abs_sub_le_iff.mp (derived_row_err 1).1
  simp only [derivedSampleX_apply]
  have hs0 : (sRow 0).1 = 3819660113 / 10 ^ 10 := by norm_num [sRow]
  have hs1 : (sRow 1).1 = 2679491924 / 10 ^ 10 := by norm_num [sRow]
  linarith

/-- The column Gram matrix `Matrix.colGram derivedOlsDesign` is positive definite. -/
theorem colGram_derivedOlsDesign_posDef : (Matrix.colGram derivedOlsDesign).PosDef := by
  rw [Matrix.colGram_posDef_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro a ha j
  have hpt : ∀ i : Fin 11, a 0 + a 1 * derivedSampleX i = 0 := fun i ↦ by
    simpa [Fin.sum_univ_two, smul_eq_mul, derivedOlsDesign_apply] using congr_fun ha i
  have h0 := hpt 0
  have h1 := hpt 1
  have ha1 : a 1 = 0 := by
    have hmul : a 1 * (derivedSampleX 0 - derivedSampleX 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr derivedSampleX_zero_ne_one)
  have ha0 : a 0 = 0 := by rw [ha1, zero_mul, add_zero] at h0; exact h0
  fin_cases j <;> assumption

private lemma sum_centerVec_sq_eq (x : Fin 11 → ℝ) :
    ∑ i : Fin 11, ProbabilityTheory.centerVec x i ^ 2 =
      ∑ i : Fin 11, x i ^ 2 - 11 * ProbabilityTheory.sampleMean x ^ 2 := by
  have hsum : ∑ i : Fin 11, x i = 11 * ProbabilityTheory.sampleMean x := by
    simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Nat.cast_ofNat]
    ring
  simp only [ProbabilityTheory.centerVec_apply, sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, Nat.cast_ofNat]
  rw [hsum]
  ring

private lemma sum_centerVec_mul_eq (x y : Fin 11 → ℝ) :
    ∑ i : Fin 11, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i =
      ∑ i : Fin 11, x i * y i -
        11 * ProbabilityTheory.sampleMean x * ProbabilityTheory.sampleMean y := by
  have hx : ∑ i : Fin 11, x i = 11 * ProbabilityTheory.sampleMean x := by
    simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hy : ∑ i : Fin 11, y i = 11 * ProbabilityTheory.sampleMean y := by
    simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Nat.cast_ofNat]
    ring
  simp only [ProbabilityTheory.centerVec_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [hx, hy]
  ring

/-- Closed-form expressions for `Matrix.lsCoeffs derivedOlsDesign y` in terms of
`ProbabilityTheory.sampleMean` and `ProbabilityTheory.centerVec`, derived from the 2×2 normal
equations `Matrix.colGram_mulVec_lsCoeffs`. -/
theorem lsCoeffs_derivedOlsDesign_eq (y : Fin 11 → ℝ) :
    Matrix.lsCoeffs derivedOlsDesign y 1 =
      (∑ i, ProbabilityTheory.centerVec derivedSampleX i * ProbabilityTheory.centerVec y i) /
        (∑ i, ProbabilityTheory.centerVec derivedSampleX i ^ 2) ∧
    Matrix.lsCoeffs derivedOlsDesign y 0 =
      ProbabilityTheory.sampleMean y -
        Matrix.lsCoeffs derivedOlsDesign y 1 * ProbabilityTheory.sampleMean derivedSampleX := by
  have hnorm := Matrix.colGram_mulVec_lsCoeffs colGram_derivedOlsDesign_posDef y
  have hsum_x :
      ∑ i : Fin 11, derivedSampleX i = 11 * ProbabilityTheory.sampleMean derivedSampleX := by
    simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hsum_y : ∑ i : Fin 11, y i = 11 * ProbabilityTheory.sampleMean y := by
    simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hrow0 : 11 * Matrix.lsCoeffs derivedOlsDesign y 0 +
      (∑ i : Fin 11, derivedSampleX i) * Matrix.lsCoeffs derivedOlsDesign y 1 =
      ∑ i : Fin 11, y i := by
    have h := congr_fun hnorm 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.colGram_apply,
      Matrix.transpose_apply, derivedOlsDesign_apply, Fin.isValue, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, one_mul, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact h
  have hrow1 : (∑ i : Fin 11, derivedSampleX i) * Matrix.lsCoeffs derivedOlsDesign y 0 +
      (∑ i : Fin 11, derivedSampleX i ^ 2) * Matrix.lsCoeffs derivedOlsDesign y 1 =
      ∑ i : Fin 11, derivedSampleX i * y i := by
    have h := congr_fun hnorm 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.colGram_apply,
      Matrix.transpose_apply, derivedOlsDesign_apply, Fin.isValue, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, mul_one, ← sq] at h
    exact h
  have hβ0 : Matrix.lsCoeffs derivedOlsDesign y 0 =
      ProbabilityTheory.sampleMean y -
        Matrix.lsCoeffs derivedOlsDesign y 1 * ProbabilityTheory.sampleMean derivedSampleX := by
    rw [hsum_x, hsum_y] at hrow0
    have hmul : 11 * Matrix.lsCoeffs derivedOlsDesign y 0 =
        11 * (ProbabilityTheory.sampleMean y -
          Matrix.lsCoeffs derivedOlsDesign y 1 * ProbabilityTheory.sampleMean derivedSampleX) := by
      calc 11 * Matrix.lsCoeffs derivedOlsDesign y 0
          = (11 * Matrix.lsCoeffs derivedOlsDesign y 0 +
              11 * ProbabilityTheory.sampleMean derivedSampleX *
                Matrix.lsCoeffs derivedOlsDesign y 1) -
              11 * (Matrix.lsCoeffs derivedOlsDesign y 1 *
                ProbabilityTheory.sampleMean derivedSampleX) := by ring
        _ = 11 * ProbabilityTheory.sampleMean y -
              11 * (Matrix.lsCoeffs derivedOlsDesign y 1 *
                ProbabilityTheory.sampleMean derivedSampleX) := by rw [hrow0]
        _ = 11 * (ProbabilityTheory.sampleMean y -
              Matrix.lsCoeffs derivedOlsDesign y 1 *
                ProbabilityTheory.sampleMean derivedSampleX) := by ring
    exact mul_left_cancel₀ (by norm_num) hmul
  have hsxx_pos : 0 < ∑ i : Fin 11, ProbabilityTheory.centerVec derivedSampleX i ^ 2 := by
    rw [ProbabilityTheory.sum_sq_centerVec]
    exact sq_pos_of_pos ((ProbabilityTheory.centeredL2Norm_pos_iff_exists_ne derivedSampleX).mpr
      ⟨0, 1, derivedSampleX_zero_ne_one⟩)
  have hslope_mul : Matrix.lsCoeffs derivedOlsDesign y 1 *
      ∑ i : Fin 11, ProbabilityTheory.centerVec derivedSampleX i ^ 2 =
      ∑ i : Fin 11,
        ProbabilityTheory.centerVec derivedSampleX i * ProbabilityTheory.centerVec y i := by
    rw [sum_centerVec_sq_eq, sum_centerVec_mul_eq]
    rw [hsum_x, hβ0] at hrow1
    calc Matrix.lsCoeffs derivedOlsDesign y 1 *
            (∑ i : Fin 11, derivedSampleX i ^ 2 -
              11 * ProbabilityTheory.sampleMean derivedSampleX ^ 2)
        = (11 * ProbabilityTheory.sampleMean derivedSampleX) *
              (ProbabilityTheory.sampleMean y -
                Matrix.lsCoeffs derivedOlsDesign y 1 *
                  ProbabilityTheory.sampleMean derivedSampleX) +
            (∑ i : Fin 11, derivedSampleX i ^ 2) * Matrix.lsCoeffs derivedOlsDesign y 1 -
            11 * ProbabilityTheory.sampleMean derivedSampleX *
              ProbabilityTheory.sampleMean y := by ring
      _ = ∑ i : Fin 11, derivedSampleX i * y i -
            11 * ProbabilityTheory.sampleMean derivedSampleX *
              ProbabilityTheory.sampleMean y := by rw [hrow1]
  exact ⟨eq_div_of_mul_eq (ne_of_gt hsxx_pos) hslope_mul, hβ0⟩

/-- Certified OLS linear fit verification (Section 4.4, line 282): fitting
$(H_1/V)_{\mathrm{derived}}(q)$ against $1/\lambda(q)$ over
$q \in \{7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20\}$ via `Matrix.lsCoeffs derivedOlsDesign`
yields intercept $0.040554\ldots$ and slope $0.128601\ldots$, matching
$0.0406 + 0.1286 / \lambda(q)$ to 4 decimal places. -/
theorem h1Derived_ols_fit_bounds :
    (4055 / 100000 : ℝ) < Matrix.lsCoeffs derivedOlsDesign derivedSampleY 0 ∧
      Matrix.lsCoeffs derivedOlsDesign derivedSampleY 0 < 4065 / 100000 ∧
      (12855 / 100000 : ℝ) < Matrix.lsCoeffs derivedOlsDesign derivedSampleY 1 ∧
      Matrix.lsCoeffs derivedOlsDesign derivedSampleY 1 < 12865 / 100000 := by
  let x := derivedSampleX; let y := derivedSampleY
  let x0 : Fin 11 → ℝ := fun i ↦ (sRow i).1; let y0 : Fin 11 → ℝ := fun i ↦ (sRow i).2.2
  have hx : ∀ i, |x i - x0 i| ≤ 1 / 10 ^ 10 :=
    fun i ↦ by simpa only [x, derivedSampleX_apply] using (derived_row_err i).1
  have hy : ∀ i, |y i - y0 i| ≤ 21 / 10 ^ 9 :=
    fun i ↦ by simpa only [y, derivedSampleY_apply] using (derived_row_err i).2.2
  have hm : ∀ z z0 : Fin 11 → ℝ, ∀ δ, (∀ i, |z i - z0 i| ≤ δ) →
      |ProbabilityTheory.sampleMean z - ProbabilityTheory.sampleMean z0| ≤ δ :=
    fun z z0 δ hz ↦ by
      simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Nat.cast_ofNat]
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 11),
        div_le_iff₀ (by norm_num), mul_comm]
      exact abs_sum_sub_le z z0 hz
  have hd : ∀ z z0 : Fin 11 → ℝ, ∀ δ, (∀ i, |z i - z0 i| ≤ δ) →
      ∀ i, |ProbabilityTheory.centerVec z i - ProbabilityTheory.centerVec z0 i| ≤ 2 * δ :=
    fun z z0 δ hz i ↦ by
      simp only [ProbabilityTheory.centerVec_apply]
      rw [show (z i - ProbabilityTheory.sampleMean z) - (z0 i - ProbabilityTheory.sampleMean z0) =
        (z i - z0 i) - (ProbabilityTheory.sampleMean z - ProbabilityTheory.sampleMean z0) by ring]
      linarith [abs_sub (z i - z0 i)
        (ProbabilityTheory.sampleMean z - ProbabilityTheory.sampleMean z0), hz i, hm z z0 δ hz]
  have hxb0 : ProbabilityTheory.sampleMean x0 = 4337790733 / 27500000000 := by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, x0, sRow]; norm_num
  have hyb0 : ProbabilityTheory.sampleMean y0 = 669233421 / 11000000000 := by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, y0, sRow]; norm_num
  have hu0 : ∀ i, |ProbabilityTheory.centerVec x0 i| ≤ 1 := fun i ↦ by
    rw [ProbabilityTheory.centerVec_apply, hxb0]
    fin_cases i <;> simp only [x0, sRow] <;> norm_num
  have hv0 : ∀ i, |ProbabilityTheory.centerVec y0 i| ≤ 1 := fun i ↦ by
    rw [ProbabilityTheory.centerVec_apply, hyb0]
    fin_cases i <;> simp only [y0, sRow] <;> norm_num
  set sxx := ∑ i : Fin 11, ProbabilityTheory.centerVec x i ^ 2
  set sxy := ∑ i : Fin 11, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i
  have hsxx_pt : ∀ i, |ProbabilityTheory.centerVec x i ^ 2 -
      ProbabilityTheory.centerVec x0 i ^ 2| ≤ 2 * (1 / 10 ^ 10 : ℝ) * (2 + 2 * (1 / 10 ^ 10)) :=
    fun i ↦ by
      set u := ProbabilityTheory.centerVec x i; set u0 := ProbabilityTheory.centerVec x0 i
      rw [show u ^ 2 - u0 ^ 2 = (u - u0) * (u + u0) by ring, abs_mul]
      have habs : |2 * u0| = 2 * |u0| := by rw [abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_mul (hd x x0 (1 / 10 ^ 10) hx i) (by
        rw [show u + u0 = 2 * u0 + (u - u0) by ring]
        linarith [abs_add_le (2 * u0) (u - u0), habs, hu0 i, hd x x0 (1 / 10 ^ 10) hx i] :
        |u + u0| ≤ 2 + 2 * (1 / 10 ^ 10 : ℝ)) (abs_nonneg _) (by positivity)
  have hsxx_err : |sxx - ∑ i, ProbabilityTheory.centerVec x0 i ^ 2| ≤ 5 / 10 ^ 9 :=
    (abs_sum_sub_le _ _ hsxx_pt).trans (by norm_num)
  have hsxy_pt : ∀ i, |ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i -
      ProbabilityTheory.centerVec x0 i * ProbabilityTheory.centerVec y0 i| ≤
      2 * (1 / 10 ^ 10 : ℝ) + 2 * (21 / 10 ^ 9) + 4 * (1 / 10 ^ 10) * (21 / 10 ^ 9) := fun i ↦ by
    set u := ProbabilityTheory.centerVec x i; set u0 := ProbabilityTheory.centerVec x0 i
    set v := ProbabilityTheory.centerVec y i; set v0 := ProbabilityTheory.centerVec y0 i
    rw [show u * v - u0 * v0 = (u - u0) * v0 + u0 * (v - v0) + (u - u0) * (v - v0) by ring]
    linarith [abs_add_le ((u - u0) * v0 + u0 * (v - v0)) ((u - u0) * (v - v0)),
      abs_add_le ((u - u0) * v0) (u0 * (v - v0)),
      show |(u - u0) * v0| ≤ 2 * (1 / 10 ^ 10 : ℝ) by
        rw [abs_mul]; simpa only [mul_one] using mul_le_mul (hd x x0 (1 / 10 ^ 10) hx i) (hv0 i)
          (abs_nonneg _) (by positivity),
      show |u0 * (v - v0)| ≤ 2 * (21 / 10 ^ 9 : ℝ) by
        rw [abs_mul]; simpa only [one_mul] using mul_le_mul (hu0 i) (hd y y0 (21 / 10 ^ 9) hy i)
          (abs_nonneg _) zero_le_one,
      show |(u - u0) * (v - v0)| ≤ 4 * (1 / 10 ^ 10 : ℝ) * (21 / 10 ^ 9) by
        rw [abs_mul]; nlinarith [hd x x0 (1 / 10 ^ 10) hx i, hd y y0 (21 / 10 ^ 9) hy i,
          abs_nonneg (u - u0), abs_nonneg (v - v0)]]
  have hsxy_err : |sxy - ∑ i, ProbabilityTheory.centerVec x0 i * ProbabilityTheory.centerVec y0 i| ≤
      47 / 10 ^ 8 :=
    (abs_sum_sub_le _ _ hsxy_pt).trans (by norm_num)
  have hsxx0 : ∑ i : Fin 11, ProbabilityTheory.centerVec x0 i ^ 2 ∈
      Set.Ioo (9341862 / 10 ^ 8 : ℝ) (9341863 / 10 ^ 8) := by
    simp_rw [ProbabilityTheory.centerVec_apply, hxb0]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, x0, sRow]
    constructor <;> norm_num
  have hsxy0 : ∑ i : Fin 11, ProbabilityTheory.centerVec x0 i * ProbabilityTheory.centerVec y0 i ∈
      Set.Ioo (1201378 / 10 ^ 8 : ℝ) (1201379 / 10 ^ 8) := by
    simp_rw [ProbabilityTheory.centerVec_apply, hxb0, hyb0]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, x0, y0, sRow]
    constructor <;> norm_num
  obtain ⟨hsxx_lo, hsxx_hi⟩ : (9341861 / 10 ^ 8 : ℝ) < sxx ∧ sxx < 9341864 / 10 ^ 8 :=
    ⟨by linarith [(abs_sub_le_iff.mp hsxx_err).2, hsxx0.1],
     by linarith [(abs_sub_le_iff.mp hsxx_err).1, hsxx0.2]⟩
  obtain ⟨hsxy_lo, hsxy_hi⟩ : (1201331 / 10 ^ 8 : ℝ) < sxy ∧ sxy < 1201426 / 10 ^ 8 :=
    ⟨by linarith [(abs_sub_le_iff.mp hsxy_err).2, hsxy0.1],
     by linarith [(abs_sub_le_iff.mp hsxy_err).1, hsxy0.2]⟩
  obtain ⟨hslope_eq, hint_eq⟩ := lsCoeffs_derivedOlsDesign_eq derivedSampleY
  have ⟨hslope_lo, hslope_hi⟩ : (12859 / 100000 : ℝ) <
      Matrix.lsCoeffs derivedOlsDesign derivedSampleY 1 ∧
      Matrix.lsCoeffs derivedOlsDesign derivedSampleY 1 < 12861 / 100000 :=
    ⟨by rw [hslope_eq, lt_div_iff₀ (by linarith)]; nlinarith,
     by rw [hslope_eq, div_lt_iff₀ (by linarith)]; nlinarith⟩
  obtain ⟨hxb_hi, hxb_lo⟩ := abs_sub_le_iff.mp (hm x x0 (1 / 10 ^ 10) hx)
  obtain ⟨hyb_hi, hyb_lo⟩ := abs_sub_le_iff.mp (hm y y0 (21 / 10 ^ 9) hy)
  refine ⟨?_, ?_, by linarith, by linarith⟩ <;>
    · rw [hint_eq]; nlinarith

end Papers.arxiv_2609_30347
