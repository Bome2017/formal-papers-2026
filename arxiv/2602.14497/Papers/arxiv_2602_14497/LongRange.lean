module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, Mark Sellke, "On
   Anti-Confinement Estimates for Self-Repelling Random Walks", arXiv:2602.14497,
   https://arxiv.org/abs/2602.14497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2602_14497.ConvexTilt
public import Papers.arxiv_2602_14497.Model

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Dyadic Variance Recursion and Superdiffusive Behavior for Long-Range Self-Repelling Walks

Formalization of `\label{eq:csat-def}`, and
`\label{thm:long_range_superdiffusive_behavior}` from Tobias Schmidt and Mark Sellke,
"On Anti-Confinement Estimates for Self-Repelling Random Walks" (`arXiv:2602.14497`).

## Formalization notes

- `\label{lemma:Vn_growth}` (`main.tex` lines 1065–1072, `arXiv:2602.14497`): the proof uses the
  explicit formula `\alpha_*(c) = 2^c \mathrm{arctanh}(2^c - 1)`, which is positive on
  `(0, c_{\mathrm{crit}})`, zero at `c = 0`, and negative for `c < 0`. Here `vn_growth` proves
  divergence for `c ∈ (0, cCrit)` and `alphaStar c < α`, while `vn_growth_exists_pos` proves the
  stated existential bound `∃ α₀ > 0, ...` for all `c < cCrit`.
- `\label{thm:long_range_superdiffusive_behavior}` (`main.tex` lines 465 and 683,
  `arXiv:2602.14497`):
  at the critical boundary `\alpha = \alpha_*(c)`, the abstract sequence `V_n = 2^{c(n-1)}` grows
  only at rate `2^{c n}`; at `T = 4`, the omitted adjacent cross-block term `(x_3 - x_1)^2` pushes
  the walk variance strictly above `2^{2 c}`, giving `2^{c_{\mathrm{crit}} n}` growth for all
  `\alpha \ge \alpha_*(c)` (`long_range_superdiffusive_behavior`), and
  `long_range_superdiffusive_behavior_general` records the Wells-rescaled threshold
  `a^{-2k} α_*(c) ≤ α` for arbitrary symmetric compactly supported step laws `ν ≠ δ_0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_14497

/-! ### 1. Critical Exponents and Dyadic Variance Recursion -/

private lemma strictMono_tanh : StrictMono Real.tanh := fun a b hab ↦ by
  by_contra! hle
  have hI (x : ℝ) : Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
  exact not_lt_of_ge (by
    rw [← Real.artanh_tanh b, ← Real.artanh_tanh a]
    exact (Real.artanh_le_artanh_iff (hI b) (hI a)).mpr hle) hab

private lemma tanh_two_pos : 0 < Real.tanh 2 := Real.tanh_zero ▸ strictMono_tanh zero_lt_two

/-- Critical long-range exponent offset `cCrit = Real.logb 2 (1 + Real.tanh 2)`. -/
def cCrit : ℝ := Real.logb 2 (1 + Real.tanh 2)
@[simp] theorem cCrit_def : cCrit = Real.logb 2 (1 + Real.tanh 2) := rfl

private lemma two_rpow_cCrit : (2 : ℝ) ^ cCrit = 1 + Real.tanh 2 :=
  Real.rpow_logb zero_lt_two (by norm_num) (by linarith [tanh_two_pos])

/-- The critical exponent offset `cCrit` lies strictly between `0` and `1`. -/
theorem cCrit_mem_Ioo : cCrit ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht0 := tanh_two_pos; have ht1 := Real.tanh_lt_one 2; rw [cCrit_def]
  refine ⟨Real.logb_pos one_lt_two (by linarith), ?_⟩
  rw [Real.logb_lt_iff_lt_rpow one_lt_two (by linarith), Real.rpow_one]; linarith

/-- Critical coupling threshold `alphaStar c = 2 ^ c * Real.artanh (2 ^ c - 1)` for the dyadic
variance recursion at exponent offset `c`. -/
def alphaStar (c : ℝ) : ℝ := (2 : ℝ) ^ c * Real.artanh ((2 : ℝ) ^ c - 1)
@[simp] theorem alphaStar_def (c : ℝ) :
    alphaStar c = (2 : ℝ) ^ c * Real.artanh ((2 : ℝ) ^ c - 1) := rfl

private lemma two_rpow_sub_one_mem_Ioo {c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) :
    (2 : ℝ) ^ c - 1 ∈ Set.Ioo (0 : ℝ) (Real.tanh 2) :=
  ⟨sub_pos.mpr (by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hc.1),
   sub_lt_iff_lt_add'.mpr (two_rpow_cCrit ▸ Real.rpow_lt_rpow_of_exponent_lt one_lt_two hc.2)⟩

private lemma two_rpow_sub_one_mem_unit {c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) :
    (2 : ℝ) ^ c - 1 ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [(two_rpow_sub_one_mem_Ioo hc).1],
   lt_trans (two_rpow_sub_one_mem_Ioo hc).2 (Real.tanh_lt_one 2)⟩

private lemma artanh_two_rpow_sub_one_lt_two {c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) :
    Real.artanh ((2 : ℝ) ^ c - 1) < 2 :=
  (Real.artanh_lt_artanh (by linarith [(two_rpow_sub_one_mem_Ioo hc).1]) (Real.tanh_lt_one 2)
    (two_rpow_sub_one_mem_Ioo hc).2).trans_eq (Real.artanh_tanh 2)

/-- For every `c ∈ (0, cCrit)`, the critical coupling threshold `alphaStar c` is positive. -/
theorem alphaStar_pos {c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) : 0 < alphaStar c :=
  mul_pos (Real.rpow_pos_of_pos zero_lt_two c)
    (Real.artanh_pos ⟨(two_rpow_sub_one_mem_Ioo hc).1, (two_rpow_sub_one_mem_unit hc).2⟩)

/-- One-indexed dyadic variance recursion sequence `V_n`: `vnSeq α c 0 = 1`, `vnSeq α c 1 = 1`, and
`vnSeq α c (n + 1) = (1 + Real.tanh (min (α * 2 ^ (-c * n) * vnSeq α c n) 2)) * vnSeq α c n` for
all `n ≥ 1`. -/
def vnSeq (α c : ℝ) : ℕ → ℝ
  | 0 => 1 | 1 => 1
  | n + 2 => (1 + Real.tanh (min (α * (2 : ℝ) ^ (-c * ((n + 1 : ℕ) : ℝ)) * vnSeq α c (n + 1)) 2)) *
      vnSeq α c (n + 1)
@[simp] theorem vnSeq_zero (α c : ℝ) : vnSeq α c 0 = 1 := rfl
@[simp] theorem vnSeq_one (α c : ℝ) : vnSeq α c 1 = 1 := rfl

/-- Step equation of `vnSeq` for `1 ≤ n`. -/
theorem vnSeq_succ (α c : ℝ) {n : ℕ} (hn : 1 ≤ n) : vnSeq α c (n + 1) =
    (1 + Real.tanh (min (α * (2 : ℝ) ^ (-c * (n : ℝ)) * vnSeq α c n) 2)) * vnSeq α c n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm 1 k]; rfl

private lemma rpow_neg_c_mul_succ (c : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (-c * ((n + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-c) * (2 : ℝ) ^ (-c * (n : ℝ)) := by
  rw [Nat.cast_add, Nat.cast_one, show -c * ((n : ℝ) + 1) = -c + -c * (n : ℝ) by ring,
    Real.rpow_add zero_lt_two]

/-- Quantitative `((2 : ℝ) ^ cCrit) ^ n` geometric growth for any sequence `W : ℕ → ℝ` satisfying
the dyadic variance recursion inequality from index `n₀ ≥ 1` onward once its rescaled value exceeds
`alphaStar c`. -/
theorem dyadic_variance_seq_geometric_growth {α c : ℝ} (hα : 0 < α) (hc : c ∈ Set.Ioo 0 cCrit)
    {W : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hinit : alphaStar c < α * (2 : ℝ) ^ (-c * ((n₀ - 1 : ℕ) : ℝ)) * W n₀)
    (hrec : ∀ n, n₀ ≤ n →
      (1 + Real.tanh (min (α * (2 : ℝ) ^ (-c * (n : ℝ)) * W n) 2)) * W n ≤ W (n + 1)) :
    ∃ C > 0, ∀ n, n₀ ≤ n → C * ((2 : ℝ) ^ cCrit) ^ n ≤ W n := by
  let y : ℕ → ℝ := fun n ↦ α * (2 : ℝ) ^ (-c * (n : ℝ)) * W n
  let g : ℝ → ℝ := fun u ↦ (2 : ℝ) ^ (-c) * (1 + Real.tanh (min u 2))
  let yStar : ℝ := Real.artanh ((2 : ℝ) ^ c - 1)
  have hg_mono : Monotone g := fun _ _ hu ↦ mul_le_mul_of_nonneg_left
    (by linarith [strictMono_tanh.monotone (min_le_min_right 2 hu)]) (by positivity)
  have hyStar_lt_two : yStar < 2 := artanh_two_rpow_sub_one_lt_two hc
  have hyn₀_gt : yStar < y n₀ := by
    have hn₀_eq : (n₀ : ℝ) = ((n₀ - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hn₀).symm
    have hy_eq : y n₀ = (2 : ℝ) ^ (-c) * (α * (2 : ℝ) ^ (-c * ((n₀ - 1 : ℕ) : ℝ)) * W n₀) := by
      dsimp [y]; rw [hn₀_eq, mul_add, mul_one, Real.rpow_add zero_lt_two]; ring
    have hyStar_eq : yStar = (2 : ℝ) ^ (-c) * alphaStar c := by
      simp [yStar, alphaStar_def, ← mul_assoc, ← Real.rpow_add zero_lt_two]
    rw [hy_eq, hyStar_eq]; exact mul_lt_mul_of_pos_left hinit (Real.rpow_pos_of_pos zero_lt_two _)
  have hyn₀_pos : 0 < y n₀ := lt_trans
    (Real.artanh_pos ⟨(two_rpow_sub_one_mem_Ioo hc).1, (two_rpow_sub_one_mem_unit hc).2⟩) hyn₀_gt
  let q₀ : ℝ := g (y n₀); have hq₀_gt : 1 < q₀ := by
    have hg_yStar : g yStar = 1 := by
      dsimp [g, yStar]; rw [min_eq_left hyStar_lt_two.le,
        Real.tanh_artanh (two_rpow_sub_one_mem_unit hc), add_sub_cancel,
        ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
    rw [← hg_yStar]; exact mul_lt_mul_of_pos_left (by
      linarith [strictMono_tanh ((min_eq_left hyStar_lt_two.le).symm ▸
        lt_min hyn₀_gt hyStar_lt_two)]) (Real.rpow_pos_of_pos zero_lt_two _)
  have hy_step : ∀ n, n₀ ≤ n → g (y n) * y n ≤ y (n + 1) := fun n hn ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hrec n hn)
      (mul_nonneg hα.le (Real.rpow_nonneg zero_le_two (-c * ((n + 1 : ℕ) : ℝ))))
    dsimp [y, g] at h1 ⊢; rw [rpow_neg_c_mul_succ] at h1 ⊢; linarith
  have hy_geom₀ : ∀ m : ℕ, q₀ ^ m * y n₀ ≤ y (n₀ + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hge := le_trans (le_mul_of_one_le_left hyn₀_pos.le (one_le_pow₀ hq₀_gt.le)) ih
      calc q₀ ^ (m + 1) * y n₀ = q₀ * (q₀ ^ m * y n₀) := by rw [pow_succ']; ring
        _ ≤ q₀ * y (n₀ + m) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ g (y (n₀ + m)) * y (n₀ + m) :=
          mul_le_mul_of_nonneg_right (hg_mono hge) (hyn₀_pos.trans_le hge).le
        _ ≤ y (n₀ + (m + 1)) := by rw [← Nat.add_assoc]; exact hy_step _ (Nat.le_add_right n₀ m)
  obtain ⟨m₁, hm₁⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hq₀_gt).atTop_mul_const
    hyn₀_pos).eventually_ge_atTop 2).exists
  let n₁ : ℕ := n₀ + m₁; let qSat : ℝ := (2 : ℝ) ^ (cCrit - c)
  have hqSat_eq : g 2 = qSat := by
    simp only [g, qSat, min_self, ← two_rpow_cCrit, ← Real.rpow_add zero_lt_two]; congr 1; ring
  have hqSat_gt : 1 < qSat := by
    simpa [qSat] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_pos.mpr hc.2)
  have hy_sat : ∀ k : ℕ, 2 * qSat ^ k ≤ y (n₁ + k) := fun k ↦ by
    induction k with
    | zero => simpa [n₁] using hm₁.trans (hy_geom₀ m₁)
    | succ k ih =>
      have hge := le_trans (le_mul_of_one_le_right zero_le_two (one_le_pow₀ hqSat_gt.le)) ih
      calc 2 * qSat ^ (k + 1) = qSat * (2 * qSat ^ k) := by rw [pow_succ']; ring
        _ ≤ g (y (n₁ + k)) * y (n₁ + k) := by
          rw [show g (y (n₁ + k)) = qSat by rw [← hqSat_eq]; simp [g, min_eq_right hge]]
          exact mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ y (n₁ + (k + 1)) := by rw [← Nat.add_assoc]; exact hy_step _ (by omega)
  have hW_pos : ∀ n, n₀ ≤ n → 0 < W n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (pow_pos (by linarith) m) hyn₀_pos)
      (hy_geom₀ m)) (by positivity)
  let C₁ : ℝ := 2 * α⁻¹ * ((2 : ℝ) ^ (c - cCrit)) ^ n₁
  have htail : ∀ n, n₁ ≤ n → C₁ * ((2 : ℝ) ^ cCrit) ^ n ≤ W n := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hinv : α⁻¹ * α * ((2 : ℝ) ^ (c * ((n₁ + k : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-c * ((n₁ + k : ℕ) : ℝ))) = 1 := by
      rw [inv_mul_cancel₀ hα.ne', ← Real.rpow_add zero_lt_two,
        show c * ((n₁ + k : ℕ) : ℝ) + -c * ((n₁ + k : ℕ) : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
    have hW_eq : W (n₁ + k) = α⁻¹ * (2 : ℝ) ^ (c * ((n₁ + k : ℕ) : ℝ)) * y (n₁ + k) := by
      dsimp [y]; linear_combination -W (n₁ + k) * hinv
    have hpow_id : α⁻¹ * (2 : ℝ) ^ (c * ((n₁ + k : ℕ) : ℝ)) * (2 * qSat ^ k) =
        C₁ * ((2 : ℝ) ^ cCrit) ^ (n₁ + k) := by
      have hexp : (2 : ℝ) ^ (c * ((n₁ + k : ℕ) : ℝ)) * (2 : ℝ) ^ ((cCrit - c) * (k : ℝ)) =
          (2 : ℝ) ^ ((c - cCrit) * (n₁ : ℝ)) * (2 : ℝ) ^ (cCrit * ((n₁ + k : ℕ) : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
      dsimp only [C₁, qSat]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (cCrit - c)) k,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (c - cCrit)) n₁,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ cCrit) (n₁ + k),
        ← Real.rpow_mul zero_le_two]; linear_combination (2 * α⁻¹) * hexp
    rw [hW_eq, ← hpow_id]; exact mul_le_mul_of_nonneg_left (hy_sat k) (by positivity)
  let S : Finset ℝ := (Finset.Icc n₀ n₁).image (fun n ↦ W n / ((2 : ℝ) ^ cCrit) ^ n)
  have hS_ne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩
  have hC₀_pos : 0 < S.min' hS_ne := by
    rcases Finset.mem_image.mp (Finset.min'_mem S hS_ne) with ⟨n, hn, hmin⟩
    rw [← hmin]; exact div_pos (hW_pos n (Finset.mem_Icc.mp hn).1) (by positivity)
  refine ⟨min C₁ (S.min' hS_ne), lt_min (by positivity) hC₀_pos, fun n hn ↦ ?_⟩
  by_cases hn₁ : n ≤ n₁
  · exact (le_div_iff₀ (by positivity)).mp (le_trans (min_le_right _ _)
      (Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hn, hn₁⟩))))
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      (htail n (le_of_not_ge hn₁))

/-- For every `c ∈ (0, cCrit)` and `α > alphaStar c`, `vnSeq α c` diverges to `+∞`. -/
theorem vn_growth {α c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) (hα : alphaStar c < α) :
    Filter.Tendsto (vnSeq α c) Filter.atTop Filter.atTop := by
  obtain ⟨C, hC_pos, hge⟩ := dyadic_variance_seq_geometric_growth (lt_trans (alphaStar_pos hc) hα)
    hc le_rfl (by simpa using hα) (fun n hn ↦ (vnSeq_succ α c hn).ge)
  have hbase_gt : 1 < (2 : ℝ) ^ cCrit := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two cCrit_mem_Ioo.1
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono fun n hn ↦ hge n hn)
    (Filter.Tendsto.const_mul_atTop hC_pos (tendsto_pow_atTop_atTop_of_one_lt hbase_gt))

/-- For every `c < cCrit` (including `c ≤ 0`), there exists `α₀ > 0` such that `vnSeq α c`
diverges to `+∞` for all `α > α₀`. -/
theorem vn_growth_exists_pos {c : ℝ} (hc : c < cCrit) :
    ∃ α₀ > 0, ∀ α > α₀, Filter.Tendsto (vnSeq α c) Filter.atTop Filter.atTop := by
  rcases lt_or_ge 0 c with hc_pos | hc_nonpos
  · exact ⟨alphaStar c, alphaStar_pos ⟨hc_pos, hc⟩, fun α hα ↦ vn_growth ⟨hc_pos, hc⟩ hα⟩
  · refine ⟨1, zero_lt_one, fun α hα ↦ ?_⟩
    have hα_pos : 0 < α := zero_lt_one.trans hα; let q : ℝ := 1 + Real.tanh (min α 2)
    have hq_gt : 1 < q := by
      have ht : 0 < Real.tanh (min α 2) := Real.tanh_zero ▸ strictMono_tanh (lt_min hα_pos two_pos)
      dsimp [q]; linarith
    have hge : ∀ k : ℕ, q ^ k ≤ vnSeq α c (k + 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hvn_ge : 1 ≤ vnSeq α c (k + 1) := le_trans (one_le_pow₀ hq_gt.le) ih
        have hr_ge : 1 ≤ (2 : ℝ) ^ (-c * ((k + 1 : ℕ) : ℝ)) :=
          Real.one_le_rpow one_le_two (mul_nonneg (neg_nonneg.mpr hc_nonpos) (Nat.cast_nonneg _))
        have harg : α ≤ α * (2 : ℝ) ^ (-c * ((k + 1 : ℕ) : ℝ)) * vnSeq α c (k + 1) :=
          le_trans (by nlinarith) (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr_ge hα_pos.le) (by linarith))
        have hstep : q ≤ 1 + Real.tanh (min (α * (2 : ℝ) ^ (-c * ((k + 1 : ℕ) : ℝ)) *
            vnSeq α c (k + 1)) 2) := by
          dsimp [q]; linarith [strictMono_tanh.monotone (min_le_min_right 2 harg)]
        rw [vnSeq_succ α c (Nat.succ_pos k), pow_succ']
        exact mul_le_mul hstep ih (pow_nonneg (by linarith) k) (by linarith)
    refine tendsto_atTop_mono' atTop ?_ (Filter.Tendsto.const_mul_atTop
      (inv_pos.mpr (zero_lt_one.trans hq_gt)) (tendsto_pow_atTop_atTop_of_one_lt hq_gt))
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show q⁻¹ * q ^ (1 + k) = q ^ k by rw [add_comm, pow_succ',
      inv_mul_cancel_left₀ (zero_lt_one.trans hq_gt).ne'], add_comm]; exact hge k

/-! ### 2. Even Spin-Monomial Positivity for Normalized Spin Sums -/

/-- Normalized spin sum `(1 / Real.sqrt N) * ∑ j : Fin N, φ j` on `N` spin coordinates. -/
def normSpinSum {N : ℕ} (φ : Fin N → ℝ) : ℝ := (1 / Real.sqrt (N : ℝ)) * ∑ j : Fin N, φ j
@[simp] theorem normSpinSum_apply {N : ℕ} (φ : Fin N → ℝ) :
    normSpinSum φ = (1 / Real.sqrt (N : ℝ)) * ∑ j : Fin N, φ j := rfl

private lemma sum_sq_eq_card_add_offDiag {N : ℕ} (σ : Fin N → ℝ) (hσ : ∀ j : Fin N, σ j ^ 2 = 1) :
    (∑ j : Fin N, σ j) ^ 2 = (N : ℝ) +
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2), σ p.1 * σ p.2 := by
  rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N × Fin N))
    (fun p : Fin N × Fin N ↦ p.1 = p.2) (fun p ↦ σ p.1 * σ p.2)
  have hdiag : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 = p.2),
      σ p.1 * σ p.2 = (N : ℝ) := by
    have heq : (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 = p.2) =
        Finset.univ.image (fun j : Fin N ↦ (j, j)) := by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]; exact ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨_, hr1, hr2⟩ ↦ hr1.symm.trans hr2⟩
    rw [heq, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    simp [fun j : Fin N ↦ show σ j * σ j = 1 by rw [← sq, hσ j]]
  linarith

private def IsEvenMonomialConeFun {N : ℕ} (F : (Fin N → ℝ) → ℝ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (p : Fin m → Fin N → ℕ), (∀ l, 0 ≤ w l) ∧
    (∀ l, Even (∑ i : Fin N, p l i)) ∧ ∀ x, F x = ∑ l, w l * ∏ i : Fin N, x i ^ p l i
private lemma isEvenMonomialConeFun_zero {N : ℕ} :
    IsEvenMonomialConeFun (fun _ : Fin N → ℝ ↦ (0 : ℝ)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun l ↦ l.elim0, fun l ↦ l.elim0, fun _ ↦ by simp⟩
private lemma isEvenMonomialConeFun_pair {N : ℕ} (a b : Fin N) :
    IsEvenMonomialConeFun (fun x : Fin N → ℝ ↦ x a * x b) := by
  refine ⟨1, fun _ ↦ 1, fun _ i ↦ (if i = a then 1 else 0) + (if i = b then 1 else 0),
    fun _ ↦ zero_le_one, fun _ ↦ by simp [Finset.sum_add_distrib], fun x ↦ ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, pow_add,
    Finset.prod_mul_distrib]
  have hpt (c : Fin N) : ∏ i : Fin N, x i ^ (if i = c then 1 else 0) = x c := by
    rw [Finset.prod_eq_single c (fun i _ hi ↦ by simp [hi]) (fun hc ↦ absurd (mem_univ c) hc)]
    simp
  rw [hpt a, hpt b]
private lemma isEvenMonomialConeFun_smul {N : ℕ} {c : ℝ} {F : (Fin N → ℝ) → ℝ} (hc : 0 ≤ c)
    (hF : IsEvenMonomialConeFun F) : IsEvenMonomialConeFun (fun x ↦ c * F x) := by
  rcases hF with ⟨m, w, p, hw, he, hr⟩
  refine ⟨m, fun l ↦ c * w l, p, fun l ↦ mul_nonneg hc (hw l), he, fun x ↦ ?_⟩
  dsimp only; rw [hr, Finset.mul_sum]; simp_rw [mul_assoc]
private lemma isEvenMonomialConeFun_add {N : ℕ} {F G : (Fin N → ℝ) → ℝ}
    (hF : IsEvenMonomialConeFun F) (hG : IsEvenMonomialConeFun G) :
    IsEvenMonomialConeFun (fun x ↦ F x + G x) := by
  rcases hF with ⟨m₁, w₁, p₁, hw₁, he₁, hr₁⟩; rcases hG with ⟨m₂, w₂, p₂, hw₂, he₂, hr₂⟩
  let e := Fintype.equivFin (Fin m₁ ⊕ Fin m₂)
  refine ⟨Fintype.card (Fin m₁ ⊕ Fin m₂), Sum.elim w₁ w₂ ∘ e.symm, Sum.elim p₁ p₂ ∘ e.symm,
    fun l ↦ by cases h : e.symm l with
      | inl a => simpa [h] using hw₁ a | inr b => simpa [h] using hw₂ b,
    fun l ↦ by cases h : e.symm l with
      | inl a => simpa [h] using he₁ a | inr b => simpa [h] using he₂ b, fun x ↦ ?_⟩
  dsimp only; rw [← Fintype.sum_equiv e (fun s ↦ Sum.elim w₁ w₂ s * ∏ i, x i ^ Sum.elim p₁ p₂ s i)
    _ (fun _ ↦ by simp), Fintype.sum_sum_type, hr₁, hr₂]; rfl
private lemma isEvenMonomialConeFun_mul {N : ℕ} {F G : (Fin N → ℝ) → ℝ}
    (hF : IsEvenMonomialConeFun F) (hG : IsEvenMonomialConeFun G) :
    IsEvenMonomialConeFun (fun x ↦ F x * G x) := by
  rcases hF with ⟨m₁, w₁, p₁, hw₁, he₁, hr₁⟩; rcases hG with ⟨m₂, w₂, p₂, hw₂, he₂, hr₂⟩
  let e := Fintype.equivFin (Fin m₁ × Fin m₂)
  refine ⟨Fintype.card (Fin m₁ × Fin m₂), fun l ↦ w₁ (e.symm l).1 * w₂ (e.symm l).2,
    fun l i ↦ p₁ (e.symm l).1 i + p₂ (e.symm l).2 i, fun l ↦ mul_nonneg (hw₁ _) (hw₂ _),
    fun l ↦ by simp_rw [Finset.sum_add_distrib]; exact (he₁ _).add (he₂ _), fun x ↦ ?_⟩
  dsimp only; rw [← Fintype.sum_equiv e (fun q : Fin m₁ × Fin m₂ ↦
    (w₁ q.1 * w₂ q.2) * ∏ i, x i ^ (p₁ q.1 i + p₂ q.2 i)) _ (fun _ ↦ by simp),
    Fintype.sum_prod_type, hr₁, hr₂, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [pow_add, Finset.prod_mul_distrib]; ring
private lemma isEvenMonomialConeFun_pow {N : ℕ} {F : (Fin N → ℝ) → ℝ}
    (hF : IsEvenMonomialConeFun F) (n : ℕ) : IsEvenMonomialConeFun (fun x ↦ F x ^ n) := by
  induction n with
  | zero => exact ⟨1, fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ zero_le_one, fun _ ↦ by simp, fun _ ↦ by simp⟩
  | succ n ih => simpa [pow_succ'] using isEvenMonomialConeFun_mul hF ih

/-- For every `N ≥ 1` and `k ≥ 1`, there exists `G : (Fin N → ℝ) → ℝ` that is a nonnegative linear
combination of even-degree spin monomials (and belongs to `IsGKSMonomialConeFun`) such that
`(normSpinSum σ) ^ (2 * k) - (normSpinSum σ) ^ 2 = G σ` whenever `∀ j, σ j ^ 2 = 1`. -/
theorem gamma_square_polynomial_positivity {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ∃ G : (Fin N → ℝ) → ℝ,
      (∃ (m : ℕ) (w : Fin m → ℝ) (s : Fin m → Finset (Fin N)) (p : Fin m → Fin N → ℕ),
        (∀ l, 0 ≤ w l) ∧ (∀ l, Even (∑ i ∈ s l, p l i)) ∧
        ∀ x, G x = ∑ l, w l * ∏ i ∈ s l, x i ^ p l i) ∧
      IsGKSMonomialConeFun G ∧ ∀ σ : Fin N → ℝ, (∀ j : Fin N, σ j ^ 2 = 1) →
        (normSpinSum σ) ^ (2 * k) - (normSpinSum σ) ^ 2 = G σ := by
  classical
  let offDiag := (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 ≠ p.2
  let R : (Fin N → ℝ) → ℝ := fun φ ↦ (1 / (N : ℝ)) * ∑ p ∈ offDiag, φ p.1 * φ p.2
  let G : (Fin N → ℝ) → ℝ := fun φ ↦
    ((k - 1 : ℕ) : ℝ) * R φ + ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) * R φ ^ m
  have hR_even : IsEvenMonomialConeFun R :=
    isEvenMonomialConeFun_smul (one_div_nonneg.mpr (Nat.cast_nonneg N)) <| by
      induction offDiag using Finset.induction with
      | empty => simpa using isEvenMonomialConeFun_zero
      | @insert p s hp ih =>
        simp only [Finset.sum_insert hp]
        exact isEvenMonomialConeFun_add (isEvenMonomialConeFun_pair p.1 p.2) ih
  have hG_cone_even : IsEvenMonomialConeFun G :=
    isEvenMonomialConeFun_add (isEvenMonomialConeFun_smul (Nat.cast_nonneg _) hR_even) <| by
      induction Finset.Icc 2 k using Finset.induction with
      | empty => simpa using isEvenMonomialConeFun_zero
      | @insert m s hm ih =>
        simp only [Finset.sum_insert hm]; exact isEvenMonomialConeFun_add
          (isEvenMonomialConeFun_smul (Nat.cast_nonneg _) (isEvenMonomialConeFun_pow hR_even m)) ih
  obtain ⟨m, w, p, hw, he, hr⟩ := hG_cone_even
  refine ⟨G, ⟨m, w, fun _ ↦ Finset.univ, p, hw, he, hr⟩,
    isGKSMonomialConeFun_iff.mpr ⟨m, w, fun _ ↦ Finset.univ, p, hw, hr⟩, fun σ hσ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnorm_sq : (normSpinSum σ) ^ 2 = 1 + R σ := by
    rw [normSpinSum_apply, mul_pow, div_pow, one_pow, Real.sq_sqrt hN_pos.le,
      sum_sq_eq_card_add_offDiag σ hσ]
    dsimp [R, offDiag]; have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp
  have hpow : (1 + R σ) ^ k =
      1 + (k : ℝ) * R σ + ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) * R σ ^ m := by
    rw [add_comm 1 (R σ), add_pow, show Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k))
        by ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_one,
      Nat.choose_one_right]; rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
  rw [pow_mul, hnorm_sq, hpow]; dsimp [G]; rw [Nat.cast_sub hk, Nat.cast_one]; ring

/-! ### 3. Reduction From General Even Interaction Exponent `γ = 2 * k` to `γ = 2` -/

private lemma isCompact_support_rademacherMeasure :
    IsCompact TauCeti.Probability.rademacherMeasure.support := by
  rw [TauCeti.Probability.support_rademacherMeasure]
  exact ({(-1 : ℝ), 1} : Set ℝ).toFinite.isCompact
private lemma ae_sq_eq_one_pi_rademacher (T : ℕ) : ∀ᵐ φ ∂Measure.pi
    (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure), ∀ r : Fin T, φ r ^ 2 = 1 := by
  have hm : MeasurableSet {x : ℝ | x ^ 2 ≠ 1} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl
  have hrad0 : TauCeti.Probability.rademacherMeasure {x : ℝ | x ^ 2 ≠ 1} = 0 := by
    rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]; simp
  rw [ae_iff]
  have hsub : {φ : Fin T → ℝ | ¬ ∀ r : Fin T, φ r ^ 2 = 1} ⊆ ⋃ r : Fin T,
      Set.univ.pi (fun s : Fin T ↦ if s = r then {x : ℝ | x ^ 2 ≠ 1} else Set.univ) := by
    intro φ hφ; simp only [Set.mem_ofPred_eq, not_forall] at hφ
    rcases hφ with ⟨r, hr⟩; refine Set.mem_iUnion.mpr ⟨r, ?_⟩
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    intro s; split_ifs with hsr; · (subst hsr; exact hr)
    · trivial
  refine measure_mono_null hsub (measure_iUnion_null fun r ↦ ?_)
  rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ r) (by simpa using hrad0)
private lemma comp_embedding_cone {ι κ : Type*} {F : (ι → ℝ) → ℝ} (hF : IsGKSMonomialConeFun F)
    (e : ι ↪ κ) : IsGKSMonomialConeFun (fun y : κ → ℝ ↦ F (y ∘ e)) := by
  classical
  rcases isGKSMonomialConeFun_iff.mp hF with ⟨n, w, s, p, hw, hr⟩
  refine isGKSMonomialConeFun_iff.mpr ⟨n, w, fun l ↦ (s l).map e,
    fun l idx ↦ if h : ∃ i, e i = idx then p l h.choose else 0, hw, fun y ↦ ?_⟩
  dsimp only; rw [hr (y ∘ e)]; refine Finset.sum_congr rfl fun l _ ↦ congrArg (w l * ·) ?_
  rw [Finset.prod_map]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hex : ∃ i', e i' = e i := ⟨i, rfl⟩; rw [dite_eq_left hex, e.injective hex.choose_spec]; rfl
private lemma normSpinSum_comp_cone {N T : ℕ} (e : Fin N ↪ Fin T) :
    IsGKSMonomialConeFun (fun φ : Fin T → ℝ ↦ normSpinSum (φ ∘ e)) :=
  isGKSMonomialConeFun_smul (by positivity)
    (isGKSMonomialConeFun_sum Finset.univ fun r _ ↦ isGKSMonomialConeFun_proj (e r))
private lemma integral_gksTiltMeasure_congr_ae {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    {H₁ H₂ G₁ G₂ : (ι → ℝ) → ℝ} (hH : H₁ =ᵐ[Measure.pi μ] H₂) (hG : G₁ =ᵐ[Measure.pi μ] G₂) :
    ∫ x, G₁ x ∂gksTiltMeasure μ H₁ = ∫ x, G₂ x ∂gksTiltMeasure μ H₂ := by
  have hnum : (fun x ↦ G₁ x * Real.exp (H₁ x)) =ᵐ[Measure.pi μ] fun x ↦ G₂ x * Real.exp (H₂ x) := by
    filter_upwards [hH, hG] with x hxH hxG; rw [hxH, hxG]
  have hden : (fun x ↦ Real.exp (H₁ x)) =ᵐ[Measure.pi μ] fun x ↦ Real.exp (H₂ x) := by
    filter_upwards [hH] with x hxH; rw [hxH]
  rw [integral_gksTiltMeasure, integral_gksTiltMeasure, integral_congr_ae hnum,
    integral_congr_ae hden]
private def embInterval {T : ℕ} (i m : ℕ) (him : i + m ≤ T) : Fin m ↪ Fin T :=
  ⟨fun r ↦ ⟨i + r.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
private lemma walkDisp1D_eq_sum_emb {T : ℕ} (φ : Fin T → ℝ) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ T) :
    walkDisp1D φ i j = ∑ r : Fin (j - i), φ (embInterval i (j - i) (by omega) r) := by
  rw [walkDisp1D_apply, ← Finset.sum_map Finset.univ (embInterval i (j - i) (by omega)),
    ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(s : ℕ) - i, by omega⟩,
      Fin.ext (by change i + ((s : ℕ) - i) = (s : ℕ); omega)⟩,
    fun ⟨r, hr⟩ ↦ by subst hr; change i ≤ i + r.1 ∧ i + r.1 < j; omega⟩

/-- **Reduction from general even interaction power `γ = 2 * k` to `γ = 2`**: for any `1 ≤ k`,
`0 ≤ α`, `c : ℝ`, and `T : ℕ`, the 1D endpoint mean-square displacement of the simple random walk
under `longRangeWalkMeasure1D` with `(γ, ξ) = (2 * k, k + c)` dominates `(γ, ξ) = (2, 1 + c)`. -/
theorem gamma_two_suffices {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α) (c : ℝ) (T : ℕ) :
    ∫ φ, (walkEndpoint1D φ) ^ 2
        ∂longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure α 2 (1 + c) T ≤
      ∫ φ, (walkEndpoint1D φ) ^ 2 ∂longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure α
        ((2 * k : ℕ) : ℝ) ((k : ℝ) + c) T := by
  classical
  have hm_pair : ∀ p ∈ timePairs T,
      1 ≤ (p.2 : ℕ) - (p.1 : ℕ) ∧ (p.1 : ℕ) + ((p.2 : ℕ) - (p.1 : ℕ)) ≤ T := fun p hp ↦ by
    have hlt : (p.1 : ℕ) < (p.2 : ℕ) := Fin.lt_def.mp (mem_timePairs.mp hp)
    have hle : (p.2 : ℕ) ≤ T := Nat.lt_succ_iff.mp p.2.2; omega
  let G_pair : Fin (T + 1) × Fin (T + 1) → (Fin T → ℝ) → ℝ := fun p ↦
    if hp : p ∈ timePairs T then
      fun φ ↦ (gamma_square_polynomial_positivity (hm_pair p hp).1 hk).choose
        (φ ∘ embInterval p.1 ((p.2 : ℕ) - (p.1 : ℕ)) (hm_pair p hp).2)
    else fun _ ↦ 0
  let H_extra : (Fin T → ℝ) → ℝ := fun φ ↦
    α * ∑ p ∈ timePairs T, ((((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ c)⁻¹ * G_pair p φ
  have hH_extra_cone : IsGKSMonomialConeFun H_extra :=
    isGKSMonomialConeFun_smul hα (isGKSMonomialConeFun_sum (timePairs T) fun p hp ↦
      isGKSMonomialConeFun_smul (by positivity) (by
        dsimp only [G_pair]; rw [dite_eq_left hp]
        exact comp_embedding_cone
          (gamma_square_polynomial_positivity (hm_pair p hp).1 hk).choose_spec.2.1 _))
  have hae : longRangeHamiltonian1D α ((2 * k : ℕ) : ℝ) ((k : ℝ) + c) T =ᵐ[
      Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)]
      fun φ ↦ longRangeHamiltonian1D α 2 (1 + c) T φ + H_extra φ := by
    filter_upwards [ae_sq_eq_one_pi_rademacher T] with φ hφ
    simp only [longRangeHamiltonian1D_apply, H_extra]
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
    set m : ℕ := (p.2 : ℕ) - (p.1 : ℕ); obtain ⟨hm, him⟩ := hm_pair p hp
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hnorm_sq : (normSpinSum (φ ∘ embInterval p.1 m him)) ^ 2 =
        (walkDisp1D φ p.1 p.2) ^ 2 / (m : ℝ) := by
      simp only [normSpinSum_apply, Function.comp_apply]
      rw [← walkDisp1D_eq_sum_emb φ p.1 p.2 (by omega) (by omega), mul_pow, div_pow, one_pow,
        Real.sq_sqrt hm_pos.le, one_div_mul_eq_div]
    have hG_eq : (normSpinSum (φ ∘ embInterval p.1 m him)) ^ (2 * k) -
        (normSpinSum (φ ∘ embInterval p.1 m him)) ^ 2 = G_pair p φ := by
      dsimp only [G_pair]; rw [dite_eq_left hp]
      exact (gamma_square_polynomial_positivity hm hk).choose_spec.2.2 _ (fun _ ↦ hφ _)
    have hmc_ne : (m : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hm_pos c).ne'
    have hmk_ne : (m : ℝ) ^ k ≠ 0 := pow_ne_zero k hm_pos.ne'
    rw [Real.rpow_natCast, (even_two_mul k).pow_abs, pow_mul, Real.rpow_add hm_pos,
      Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      Real.rpow_add hm_pos, Real.rpow_one]
    rw [pow_mul (normSpinSum _), hnorm_sq, div_pow] at hG_eq; rw [← hG_eq]; field_simp; ring
  rw [longRangeWalkMeasure1D_def, longRangeWalkMeasure1D_def,
    integral_gksTiltMeasure_congr_ae _ hae EventuallyEq.rfl]
  have hH2 : IsGKSMonomialConeFun (longRangeHamiltonian1D α 2 (1 + c) T) := by
    simpa using isGKSMonomialConeFun_longRangeHamiltonian1D_even hα 1 (1 + c) T
  exact gksTiltMeasure_expect_mono_add (fun _ ↦ isCompact_support_rademacherMeasure)
    hH2.isGKSConeFun hH_extra_cone.isGKSConeFun
    (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2).isGKSConeFun

/-! ### 4. Dyadic Variance Step and Long-Range Superdiffusive Behavior -/

/-- Normalized endpoint mean-square displacement `(1 / 2 ^ n) * E[(x_{2^n})^2]` of the 1D
quadratic (`γ = 2`, `ξ = 1 + c`) long-range self-repelling simple random walk at `T = 2 ^ n`. -/
def dyadicNormVar (α c : ℝ) (n : ℕ) : ℝ := (1 / ((2 ^ n : ℕ) : ℝ)) *
  ∫ φ, (walkEndpoint1D φ) ^ 2
    ∂longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure α 2 (1 + c) (2 ^ n)
theorem dyadicNormVar_def (α c : ℝ) (n : ℕ) : dyadicNormVar α c n = (1 / ((2 ^ n : ℕ) : ℝ)) *
    ∫ φ, (walkEndpoint1D φ) ^ 2
      ∂longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure α 2 (1 + c) (2 ^ n) := rfl
private lemma longRangeHamiltonian1D_even (α γ ξ : ℝ) (T : ℕ) (ψ : Fin T → ℝ) :
    longRangeHamiltonian1D α γ ξ T (-ψ) = longRangeHamiltonian1D α γ ξ T ψ := by
  simp only [longRangeHamiltonian1D_apply]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hdisp : walkDisp1D (-ψ) p.1 p.2 = -walkDisp1D ψ p.1 p.2 := by
    rw [walkDisp1D_apply, walkDisp1D_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.neg_apply]; split_ifs <;> ring
  rw [hdisp, abs_neg]
private lemma dyadicNormVar_eq_integral_normSpinSum_sq (α c : ℝ) (n : ℕ) :
    dyadicNormVar α c n = ∫ ψ, (normSpinSum ψ) ^ 2
      ∂gksTiltMeasure (fun _ : Fin (2 ^ n) ↦ TauCeti.Probability.rademacherMeasure)
        (longRangeHamiltonian1D α 2 (1 + c) (2 ^ n)) := by
  rw [dyadicNormVar_def, longRangeWalkMeasure1D_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ψ ↦ ?_)
  have hN_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  simp only [normSpinSum_apply, walkEndpoint1D_apply, mul_pow, div_pow, one_pow,
    Real.sq_sqrt hN_pos.le]
private def hypercubeFinset (T : ℕ) : Finset (Fin T → ℝ) :=
  Finset.univ.image fun b : Fin T → Bool ↦ fun r : Fin T ↦ if b r then (1 : ℝ) else -1
private lemma mem_hypercubeFinset_of_sq_eq_one {T : ℕ} {φ : Fin T → ℝ}
    (hφ : ∀ r : Fin T, φ r ^ 2 = 1) : φ ∈ hypercubeFinset T := by
  rw [hypercubeFinset, Finset.mem_image]
  refine ⟨fun r ↦ decide (φ r = 1), Finset.mem_univ _, funext fun r ↦ ?_⟩
  rcases sq_eq_one_iff.mp (hφ r) with h | h <;> simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
private lemma pi_rademacher_compl_hypercube_eq_zero (T : ℕ) :
    (Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure))
      (hypercubeFinset T : Set (Fin T → ℝ))ᶜ = 0 := by
  rw [show (hypercubeFinset T : Set (Fin T → ℝ))ᶜ =
      {φ | ¬ φ ∈ (hypercubeFinset T : Set _)} from rfl, ← ae_iff]
  filter_upwards [ae_sq_eq_one_pi_rademacher T] with φ hφ using
    Finset.mem_coe.mpr (mem_hypercubeFinset_of_sq_eq_one hφ)
private lemma integrable_pi_rademacher {T : ℕ} {f : (Fin T → ℝ) → ℝ} (hf : Measurable f) :
    Integrable f (Measure.pi fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) := by
  refine Integrable.of_bound hf.aestronglyMeasurable (∑ ψ ∈ hypercubeFinset T, ‖f ψ‖) ?_
  filter_upwards [ae_sq_eq_one_pi_rademacher T] with φ hφ
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_hypercubeFinset_of_sq_eq_one hφ)
private lemma integrable_gksTilt_rademacher {T : ℕ} {H G : (Fin T → ℝ) → ℝ}
    (hH : Measurable H) (hG : Measurable G) :
    Integrable G (gksTiltMeasure (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) H) := by
  let P := Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
  have hd : Measurable fun x : Fin T → ℝ ↦
      ENNReal.ofReal (Real.exp (H x) / ∫ y, Real.exp (H y) ∂P) :=
    ((hH.exp).div_const _).ennreal_ofReal
  rw [gksTiltMeasure_def, integrable_withDensity_iff hd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_pi_rademacher (hG.mul hd.ennreal_toReal)
private lemma integrable_of_prod_null_compl {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Finset α) (B : Finset β) (hA : μ (A : Set α)ᶜ = 0) (hB : ν (B : Set β)ᶜ = 0)
    {g : α × β → ℝ} (hg : Measurable g) : Integrable g (μ.prod ν) := by
  classical
  refine Integrable.of_bound hg.aestronglyMeasurable (∑ q ∈ A ×ˢ B, ‖g q‖) ?_; rw [ae_iff]
  have hsub : {q : α × β | ¬ ‖g q‖ ≤ ∑ r ∈ A ×ˢ B, ‖g r‖} ⊆
      ((A : Set α)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (B : Set β)ᶜ) := by
    rintro ⟨a, b⟩ hq; simp only [Set.mem_ofPred_eq, not_le] at hq; by_contra hmem
    simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Finset.mem_coe, Set.mem_univ,
      and_true, true_and, not_or, not_not] at hmem
    exact not_le_of_gt hq
      (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_product.mpr hmem))
  exact measure_mono_null hsub (measure_union_null
    (by rw [Measure.prod_prod, hA, zero_mul]) (by rw [Measure.prod_prod, hB, mul_zero]))
private lemma integral_walkEndpoint1D_sq_pi_rademacher (T : ℕ) : ∫ φ, (walkEndpoint1D φ) ^ 2
    ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) = (T : ℝ) := by
  let P := Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
  let offDiag := (Finset.univ : Finset (Fin T × Fin T)).filter fun p ↦ p.1 ≠ p.2
  have hcongr : (fun φ : Fin T → ℝ ↦ (walkEndpoint1D φ) ^ 2) =ᵐ[P]
      fun φ ↦ (T : ℝ) + ∑ p ∈ offDiag, φ p.1 * φ p.2 := by
    filter_upwards [ae_sq_eq_one_pi_rademacher T] with φ hφ
    rw [walkEndpoint1D_apply, sum_sq_eq_card_add_offDiag φ hφ]
  rw [integral_congr_ae hcongr,
    integral_add (integrable_const _) (integrable_pi_rademacher (by fun_prop)),
    integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_finsetSum offDiag fun _ _ ↦ integrable_pi_rademacher (by fun_prop)]
  have hoff : ∀ p ∈ offDiag, ∫ φ, φ p.1 * φ p.2 ∂P = 0 := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let f : Fin T → ℝ → ℝ := fun r x ↦ if r = p.1 ∨ r = p.2 then x else 1
    have hprod : (fun φ : Fin T → ℝ ↦ φ p.1 * φ p.2) = fun φ ↦ ∏ r : Fin T, f r (φ r) := by
      ext φ; dsimp [f]; rw [← Finset.prod_subset (Finset.subset_univ ({p.1, p.2} : Finset (Fin T)))
        (fun r _ hr ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                         simp [hr.1, hr.2]), Finset.prod_pair hne]; simp
    dsimp only [P]; rw [hprod, integral_fintype_prod_eq_prod f]
    exact Finset.prod_eq_zero (Finset.mem_univ p.1)
      (by simp [f, TauCeti.Probability.integral_id_rademacherMeasure])
  rw [Finset.sum_eq_zero hoff, add_zero]

/-- At dyadic scale `n = 0` (`T = 1`), the normalized endpoint variance equals `1`. -/
theorem dyadicNormVar_zero (α c : ℝ) : dyadicNormVar α c 0 = 1 := by
  rw [dyadicNormVar_def, pow_zero, Nat.cast_one, div_one, one_mul, longRangeWalkMeasure1D_def]
  have hp_single : timePairs 1 = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
    ext ⟨i, j⟩
    simp only [mem_timePairs, Fin.lt_def, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; omega
  have hae : longRangeHamiltonian1D α 2 (1 + c) 1 =ᵐ[
      Measure.pi (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure)] fun _ ↦ α := by
    filter_upwards [ae_sq_eq_one_pi_rademacher 1] with φ hφ
    rw [longRangeHamiltonian1D_apply, hp_single, Finset.sum_singleton]
    have hdisp : walkDisp1D φ 0 1 = φ 0 := by rw [walkDisp1D_apply, Fin.sum_univ_one]; simp
    have habs : |φ 0| ^ (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, hφ 0]
    change α * (|walkDisp1D φ 0 1| ^ (2 : ℝ) / (((1 : ℕ) - 0 : ℕ) : ℝ) ^ (1 + c)) = α
    rw [hdisp, habs]; simp
  rw [integral_gksTiltMeasure_congr_ae _ hae EventuallyEq.rfl, integral_gksTiltMeasure,
    integral_mul_const, integral_const, probReal_univ, one_smul,
    mul_div_cancel_right₀ _ (Real.exp_pos α).ne', integral_walkEndpoint1D_sq_pi_rademacher 1,
    Nat.cast_one]

private lemma one_le_dyadicNormVar {α : ℝ} (hα : 0 ≤ α) (c : ℝ) (n : ℕ) :
    1 ≤ dyadicNormVar α c n := by
  rw [dyadicNormVar_def, longRangeWalkMeasure1D_def]
  have hH_cone : IsGKSMonomialConeFun (longRangeHamiltonian1D α 2 (1 + c) (2 ^ n)) := by
    simpa using isGKSMonomialConeFun_longRangeHamiltonian1D_even hα 1 (1 + c) (2 ^ n)
  have hge := gksTiltMeasure_expect_ge_pi
    (fun _ : Fin (2 ^ n) ↦ isCompact_support_rademacherMeasure) hH_cone.isGKSConeFun
    (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2).isGKSConeFun
  rw [integral_walkEndpoint1D_sq_pi_rademacher] at hge
  have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  calc (1 : ℝ) = (1 / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)

private abbrev leftPrefixEmb {M T : ℕ} (hMT : M ≤ T) : Fin M ↪ Fin T := embInterval 0 M (by omega)
private def rightSuffixEmb {M T : ℕ} (hMT : M ≤ T) : Fin (T - M) ↪ Fin T :=
  embInterval M (T - M) (by omega)
private abbrev rightBlockEmb (N : ℕ) : Fin N ↪ Fin (2 * N) := embInterval N N (by omega)
private lemma splitPrefix_eq {M T : ℕ} (hMT : M ≤ T) (φ : Fin T → ℝ) :
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin M ⊕ Fin (T - M) ↦ ℝ))
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin T ↦ ℝ)
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hMT)))).symm φ) =
      (φ ∘ leftPrefixEmb hMT, φ ∘ rightSuffixEmb hMT) :=
  Prod.ext (funext fun r ↦ congrArg φ (Fin.ext (by simp [embInterval]))) (funext fun r ↦ rfl)
private lemma splitTwoBlocks_eq (N : ℕ) (φ : Fin (2 * N) → ℝ) :
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N ↦ ℝ))
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * N) ↦ ℝ)
        (finSumFinEquiv.trans (finCongr (two_mul N).symm))).symm φ) =
      (φ ∘ leftPrefixEmb (show N ≤ 2 * N by omega), φ ∘ rightBlockEmb N) :=
  Prod.ext (funext fun r ↦ congrArg φ (Fin.ext (by simp [embInterval]))) (funext fun r ↦ rfl)
private lemma walkEndpoint1D_two_mul {N : ℕ} (hN : 0 < N) (φ : Fin (2 * N) → ℝ) :
    walkEndpoint1D φ = Real.sqrt (N : ℝ) *
      (normSpinSum (φ ∘ leftPrefixEmb (show N ≤ 2 * N by omega)) +
        normSpinSum (φ ∘ rightBlockEmb N)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hsplit : walkEndpoint1D φ =
      (∑ r : Fin N, φ (leftPrefixEmb (show N ≤ 2 * N by omega) r)) +
        (∑ r : Fin N, φ (rightBlockEmb N r)) := by
    rw [walkEndpoint1D_apply]
    let e : Fin N ⊕ Fin N ≃ Fin (2 * N) := finSumFinEquiv.trans (finCongr (two_mul N).symm)
    rw [← Fintype.sum_equiv e (fun q ↦ φ (e q)) (fun r ↦ φ r) (fun _ ↦ rfl), Fintype.sum_sum_type]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r _ ↦ congrArg φ (Fin.ext (by simp [e, embInterval])))
      (Finset.sum_congr rfl fun r _ ↦ congrArg φ (Fin.ext (by
        change (finCongr (two_mul N).symm (finSumFinEquiv (Sum.inr r))).1 = N + r.1
        simp only [finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat, finCongr_apply,
          Fin.val_cast, Fin.val_addNat]; exact Nat.add_comm _ _)))
  rw [hsplit]; simp only [normSpinSum_apply, Function.comp_apply]; field_simp
private lemma integral_gksTiltMeasure_split_mul {M K T : ℕ} (hT : M + K = T)
    (eL : Fin M ↪ Fin T) (eR : Fin K ↪ Fin T) (he : ∀ φ : Fin T → ℝ,
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin M ⊕ Fin K ↦ ℝ))
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin T ↦ ℝ)
          (finSumFinEquiv.trans (finCongr hT))).symm φ) = (φ ∘ eL, φ ∘ eR))
    {H₁ F₁ : (Fin M → ℝ) → ℝ} {H₂ F₂ : (Fin K → ℝ) → ℝ}
    (hH₁ : Measurable H₁) (hF₁ : Measurable F₁) (hH₂ : Measurable H₂) (hF₂ : Measurable F₂) :
    ∫ φ, F₁ (φ ∘ eL) * F₂ (φ ∘ eR) ∂gksTiltMeasure
        (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
        (fun φ ↦ H₁ (φ ∘ eL) + H₂ (φ ∘ eR)) =
      (∫ ψ₁, F₁ ψ₁ ∂gksTiltMeasure (fun _ : Fin M ↦ TauCeti.Probability.rademacherMeasure) H₁) *
      (∫ ψ₂, F₂ ψ₂ ∂gksTiltMeasure (fun _ : Fin K ↦ TauCeti.Probability.rademacherMeasure) H₂) := by
  let P_M := Measure.pi (fun _ : Fin M ↦ TauCeti.Probability.rademacherMeasure)
  let P_K := Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.rademacherMeasure)
  let eqv := ((MeasurableEquiv.piCongrLeft (fun _ : Fin T ↦ ℝ)
      (finSumFinEquiv.trans (finCongr hT))).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin M ⊕ Fin K ↦ ℝ))
  have hmp : MeasurePreserving eqv
      (Measure.pi fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) (P_M.prod P_K) :=
    (measurePreserving_sumPiEquivProdPi _).comp (measurePreserving_piCongrLeft
      (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
      (finSumFinEquiv.trans (finCongr hT))).symm
  have hbridge : ∀ {G : (Fin M → ℝ) × (Fin K → ℝ) → ℝ}, Measurable G →
      ∫ φ, G (φ ∘ eL, φ ∘ eR) ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) =
      ∫ q, G q ∂(P_M.prod P_K) := fun hG ↦ by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun φ ↦ congrArg _ (he φ).symm)
  have hnum := hbridge (G := fun q ↦ (F₁ q.1 * Real.exp (H₁ q.1)) * (F₂ q.2 * Real.exp (H₂ q.2)))
    (((hF₁.mul hH₁.exp).comp measurable_fst).mul ((hF₂.mul hH₂.exp).comp measurable_snd))
  have hden := hbridge (G := fun q ↦ Real.exp (H₁ q.1) * Real.exp (H₂ q.2))
    ((hH₁.exp.comp measurable_fst).mul (hH₂.exp.comp measurable_snd))
  rw [integral_gksTiltMeasure, integral_gksTiltMeasure, integral_gksTiltMeasure,
    show (fun φ ↦ (F₁ (φ ∘ eL) * F₂ (φ ∘ eR)) * Real.exp (H₁ (φ ∘ eL) + H₂ (φ ∘ eR))) =
      fun φ ↦ (fun q : (Fin M → ℝ) × (Fin K → ℝ) ↦
        (F₁ q.1 * Real.exp (H₁ q.1)) * (F₂ q.2 * Real.exp (H₂ q.2))) (φ ∘ eL, φ ∘ eR) by
      ext φ; dsimp only; rw [Real.exp_add]; ring, hnum,
    show (fun φ ↦ Real.exp (H₁ (φ ∘ eL) + H₂ (φ ∘ eR))) = fun φ ↦
      (fun q : (Fin M → ℝ) × (Fin K → ℝ) ↦ Real.exp (H₁ q.1) * Real.exp (H₂ q.2))
        (φ ∘ eL, φ ∘ eR) by ext φ; dsimp only; rw [Real.exp_add], hden,
    integral_prod_mul (fun ψ₁ ↦ F₁ ψ₁ * Real.exp (H₁ ψ₁)) (fun ψ₂ ↦ F₂ ψ₂ * Real.exp (H₂ ψ₂)),
    integral_prod_mul (fun ψ₁ ↦ Real.exp (H₁ ψ₁)) (fun ψ₂ ↦ Real.exp (H₂ ψ₂)), div_mul_div_comm]
private lemma walkDisp1D_embInterval {M T : ℕ} (k : ℕ) (hMT : k + M ≤ T)
    (φ : Fin T → ℝ) (i j : ℕ) (hik : k ≤ i) (hij : i ≤ j) (hj : j ≤ k + M) :
    walkDisp1D φ i j = walkDisp1D (φ ∘ embInterval k M hMT) (i - k) (j - k) := by
  rw [walkDisp1D_eq_sum_emb φ i j hij (hj.trans hMT),
    walkDisp1D_eq_sum_emb (φ ∘ embInterval k M hMT) (i - k) (j - k) (by omega) (by omega)]
  exact Finset.sum_nbij' (fun r ↦ ⟨r.1, by omega⟩) (fun s ↦ ⟨s.1, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun r _ ↦
      congrArg φ (Fin.ext (by change i + r.1 = k + ((i - k) + r.1); omega))
private lemma hamiltonian1D_prefix_sum {M T : ℕ} (hMT : M ≤ T) (α γ ξ : ℝ) (φ : Fin T → ℝ) :
    α * ∑ p ∈ (timePairs T).filter (fun p ↦ (p.2 : ℕ) ≤ M),
        |walkDisp1D φ p.1 p.2| ^ γ / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ =
      longRangeHamiltonian1D α γ ξ M (φ ∘ leftPrefixEmb hMT) := by
  rw [longRangeHamiltonian1D_apply]; congr 1
  refine Finset.sum_nbij' (fun p ↦ (⟨min p.1.1 M, by omega⟩, ⟨min p.2.1 M, by omega⟩))
    (fun q ↦ (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩))
    (fun p hp ↦ by simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def] at hp ⊢; omega)
    (fun q hq ↦ by simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def] at hq ⊢; omega)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def] at hp
      exact Prod.ext (Fin.ext (min_eq_left (by omega))) (Fin.ext (min_eq_left hp.2)))
    (fun q _ ↦ Prod.ext (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp q.1.2)))
      (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp q.2.2)))) fun p hp ↦ ?_
  simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def] at hp
  have hdisp := walkDisp1D_embInterval 0 (by omega : 0 + M ≤ T) φ p.1 p.2
    (Nat.zero_le _) hp.1.le (by omega); simp only [Nat.sub_zero] at hdisp
  rw [show (⟨min p.1.1 M, by omega⟩ : Fin (M + 1)).1 = (p.1 : ℕ) from min_eq_left (by omega),
    show (⟨min p.2.1 M, by omega⟩ : Fin (M + 1)).1 = (p.2 : ℕ) from min_eq_left hp.2, hdisp]
private lemma hamiltonian1D_suffix_sum (N : ℕ) (α γ ξ : ℝ) (φ : Fin (2 * N) → ℝ) :
    α * ∑ p ∈ (timePairs (2 * N)).filter (fun p ↦ N ≤ (p.1 : ℕ)),
        |walkDisp1D φ p.1 p.2| ^ γ / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ =
      longRangeHamiltonian1D α γ ξ N (φ ∘ rightBlockEmb N) := by
  rw [longRangeHamiltonian1D_apply]; congr 1
  refine Finset.sum_nbij' (fun p ↦ (⟨p.1.1 - N, by omega⟩, ⟨p.2.1 - N, by omega⟩))
    (fun q ↦ (⟨N + q.1.1, by omega⟩, ⟨N + q.2.1, by omega⟩))
    (fun p hp ↦ by simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def] at hp ⊢; omega)
    (fun q hq ↦ by simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def] at hq ⊢; omega)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def] at hp
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    (fun q _ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))) fun p hp ↦ ?_
  simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def] at hp
  rw [show (p.2 : ℕ) - (p.1 : ℕ) = ((p.2 : ℕ) - N) - ((p.1 : ℕ) - N) by omega,
    walkDisp1D_embInterval N (by omega : N + N ≤ 2 * N) φ p.1 p.2 hp.2 hp.1.le
      (by have := p.2.2; omega)]
private lemma timePairs_two_mul_split (N : ℕ) (f : Fin (2 * N + 1) × Fin (2 * N + 1) → ℝ) :
    ∑ p ∈ timePairs (2 * N), f p =
      (∑ p ∈ (timePairs (2 * N)).filter (fun p ↦ (p.2 : ℕ) ≤ N), f p) +
      (∑ p ∈ (timePairs (2 * N)).filter (fun p ↦ N ≤ (p.1 : ℕ)), f p) +
      (∑ p ∈ (timePairs (2 * N)).filter (fun p ↦ (p.1 : ℕ) < N ∧ N < (p.2 : ℕ)), f p) := by
  have h1 := Finset.sum_filter_add_sum_filter_not (timePairs (2 * N))
    (fun p : Fin (2 * N + 1) × Fin (2 * N + 1) ↦ (p.2 : ℕ) ≤ N) f
  have hfilter : (timePairs (2 * N)).filter (fun p ↦ ¬ (p.2 : ℕ) ≤ N) =
      (timePairs (2 * N)).filter (fun p ↦ N ≤ (p.1 : ℕ)) ∪
        (timePairs (2 * N)).filter (fun p ↦ (p.1 : ℕ) < N ∧ N < (p.2 : ℕ)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, mem_timePairs, Fin.lt_def]; omega
  rw [← h1, hfilter, Finset.sum_union (by rw [Finset.disjoint_filter]; intro _ _ _ _; omega)]; ring
private lemma quad_pair_cone {T : ℕ} (c : ℝ) (p : Fin (T + 1) × Fin (T + 1)) :
    IsGKSMonomialConeFun (fun φ : Fin T → ℝ ↦
      |walkDisp1D φ p.1 p.2| ^ (2 : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c)) := by
  rw [show (fun φ : Fin T → ℝ ↦
        |walkDisp1D φ p.1 p.2| ^ (2 : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c)) =
      fun φ ↦ ((((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c))⁻¹ * (walkDisp1D φ p.1 p.2) ^ 2 by
    ext φ; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, div_eq_inv_mul]]
  exact isGKSMonomialConeFun_smul (by positivity)
    (isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp1D p.1 p.2) 2)
private lemma full_pair_term {N : ℕ} (hN : 0 < N) (α c : ℝ) (φ : Fin (2 * N) → ℝ) :
    α * (|walkDisp1D φ 0 (2 * N)| ^ (2 : ℝ) / (((2 * N : ℕ) : ℝ) ^ (1 + c))) =
      (α / (((2 * N : ℕ) : ℝ) ^ c)) *
        ((1 / 2) * (normSpinSum (φ ∘ leftPrefixEmb (show N ≤ 2 * N by omega))) ^ 2 +
          (1 / 2) * (normSpinSum (φ ∘ rightBlockEmb N)) ^ 2 +
          normSpinSum (φ ∘ leftPrefixEmb (show N ≤ 2 * N by omega)) *
            normSpinSum (φ ∘ rightBlockEmb N)) := by
  have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h0 : walkDisp1D φ 0 (2 * N) = walkEndpoint1D φ := by
    rw [walkDisp1D_apply, walkEndpoint1D_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
  rw [h0, walkEndpoint1D_two_mul hN φ, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    sq_abs, mul_pow, Real.sq_sqrt hN_pos.le, Real.rpow_add h2N_pos, Real.rpow_one]
  have h2N_c_ne : ((2 * N : ℕ) : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos h2N_pos c).ne'
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; ring]; field_simp; ring
private lemma hamiltonian1D_two_mul_decomp {N : ℕ} (hN : 0 < N) (α c : ℝ) :
    let hle : N ≤ 2 * N := by omega
    let eL := leftPrefixEmb hle
    let eR := rightBlockEmb N
    let σ₁ : (Fin (2 * N) → ℝ) → ℝ := fun φ ↦ normSpinSum (φ ∘ eL)
    let σ₂ : (Fin (2 * N) → ℝ) → ℝ := fun φ ↦ normSpinSum (φ ∘ eR)
    let pFull : Fin (2 * N + 1) × Fin (2 * N + 1) := (⟨0, by omega⟩, ⟨2 * N, by omega⟩)
    let crossRest := ((timePairs (2 * N)).filter (fun p ↦ (p.1 : ℕ) < N ∧ N < (p.2 : ℕ))).erase
      pFull
    ∀ φ : Fin (2 * N) → ℝ, longRangeHamiltonian1D α 2 (1 + c) (2 * N) φ =
      longRangeHamiltonian1D α 2 (1 + c) N (φ ∘ eL) + longRangeHamiltonian1D α 2 (1 + c) N
        (φ ∘ eR) + (α / (((2 * N : ℕ) : ℝ) ^ c)) * ((1 / 2) * (σ₁ φ) ^ 2 +
        (1 / 2) * (σ₂ φ) ^ 2 + σ₁ φ * σ₂ φ) + α * ∑ p ∈ crossRest,
        |walkDisp1D φ p.1 p.2| ^ (2 : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) := by
  intro hle eL eR σ₁ σ₂ pFull crossRest φ
  have hpFull_mem : pFull ∈ (timePairs (2 * N)).filter (fun p ↦ (p.1 : ℕ) < N ∧ N < (p.2 : ℕ)) := by
    simp only [Finset.mem_filter, mem_timePairs, Fin.lt_def, pFull]; omega
  rw [longRangeHamiltonian1D_apply, timePairs_two_mul_split N, mul_add, mul_add,
    hamiltonian1D_prefix_sum hle, hamiltonian1D_suffix_sum N, ← Finset.add_sum_erase _ _ hpFull_mem,
    mul_add, show (pFull.2 : ℕ) - (pFull.1 : ℕ) = 2 * N from rfl]
  change _ + _ + (α * (|walkDisp1D φ 0 (2 * N)| ^ (2 : ℝ) / _) + _) = _
  rw [full_pair_term hN α c φ]; dsimp only [σ₁, σ₂, eL, eR, hle, crossRest]; ring
private lemma dyadicSplitTilt_expect_ge {N : ℕ} (hN : 0 < N)
    {H : (Fin N → ℝ) → ℝ} (hH_cone : IsGKSMonomialConeFun H) (hH_even : ∀ ψ, H (-ψ) = H ψ)
    {β V : ℝ} (hβ : 0 ≤ β) (hV : V = ∫ ψ, (normSpinSum ψ) ^ 2
      ∂gksTiltMeasure (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) H) (hβV : β * V ≤ 2) :
    (1 + Real.tanh (β * V)) * V ≤ ∫ φ, (1 / ((2 * N : ℕ) : ℝ)) * (walkEndpoint1D φ) ^ 2
      ∂gksTiltMeasure (fun _ : Fin (2 * N) ↦ TauCeti.Probability.rademacherMeasure)
        (fun φ ↦ H (φ ∘ leftPrefixEmb (by omega : N ≤ 2 * N)) + H (φ ∘ rightBlockEmb N) +
          β * (normSpinSum (φ ∘ leftPrefixEmb (by omega : N ≤ 2 * N)) *
            normSpinSum (φ ∘ rightBlockEmb N))) := by
  let hle : N ≤ 2 * N := Nat.le_mul_of_pos_left N zero_lt_two
  let eL := leftPrefixEmb hle; let eR := rightBlockEmb N
  let σ₁ : (Fin (2 * N) → ℝ) → ℝ := fun φ ↦ normSpinSum (φ ∘ eL)
  let σ₂ : (Fin (2 * N) → ℝ) → ℝ := fun φ ↦ normSpinSum (φ ∘ eR)
  let H_dec : (Fin (2 * N) → ℝ) → ℝ := fun φ ↦ H (φ ∘ eL) + H (φ ∘ eR)
  let H_tilt : (Fin (2 * N) → ℝ) → ℝ := fun φ ↦ H_dec φ + β * (σ₁ φ * σ₂ φ)
  let μ_tilt := gksTiltMeasure (fun _ : Fin (2 * N) ↦ TauCeti.Probability.rademacherMeasure) H_tilt
  let P_N := Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)
  let P_2N := Measure.pi (fun _ : Fin (2 * N) ↦ TauCeti.Probability.rademacherMeasure)
  let μ_N := gksTiltMeasure (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) H
  let θ := μ_N.map normSpinSum; let Ω : Finset ℝ := (hypercubeFinset N).image normSpinSum
  have hsNorm_meas : Measurable (normSpinSum (N := N)) := by unfold normSpinSum; fun_prop
  have hσ₁_cone := normSpinSum_comp_cone eL; have hσ₂_cone := normSpinSum_comp_cone eR
  have hH_dec_cone : IsGKSMonomialConeFun H_dec :=
    isGKSMonomialConeFun_add (comp_embedding_cone hH_cone eL) (comp_embedding_cone hH_cone eR)
  have hβ_cross_cone : IsGKSMonomialConeFun (fun φ ↦ β * (σ₁ φ * σ₂ φ)) :=
    isGKSMonomialConeFun_smul hβ (isGKSMonomialConeFun_mul hσ₁_cone hσ₂_cone)
  have hH_tilt_cone := isGKSMonomialConeFun_add hH_dec_cone hβ_cross_cone
  have hμ_N_prob : IsProbabilityMeasure μ_N := isProbabilityMeasure_gksTiltMeasure
    (fun _ ↦ isCompact_support_rademacherMeasure) hH_cone.isGKSConeFun
  have hθ_prob : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff hsNorm_meas.aemeasurable).mpr hμ_N_prob
  have hσ_sq_ge : ∀ (F₁ F₂ : (Fin N → ℝ) → ℝ), IsGKSMonomialConeFun F₁ → IsGKSMonomialConeFun F₂ →
      V = (∫ ψ, F₁ ψ ∂μ_N) * (∫ ψ, F₂ ψ ∂μ_N) → V ≤ ∫ φ, F₁ (φ ∘ eL) * F₂ (φ ∘ eR) ∂μ_tilt :=
    fun F₁ F₂ hF₁ hF₂ heq ↦ by
      have h1 := gksTiltMeasure_expect_mono_add (fun _ ↦ isCompact_support_rademacherMeasure)
        hH_dec_cone.isGKSConeFun hβ_cross_cone.isGKSConeFun
        (isGKSMonomialConeFun_mul (comp_embedding_cone hF₁ eL)
          (comp_embedding_cone hF₂ eR)).isGKSConeFun
      have h2 := integral_gksTiltMeasure_split_mul (two_mul N).symm eL eR (splitTwoBlocks_eq N)
        hH_cone.measurable hF₁.measurable hH_cone.measurable hF₂.measurable
      rw [← heq] at h2; exact h2.ge.trans h1
  have hnorm_sq_cone : IsGKSMonomialConeFun (fun ψ : Fin N → ℝ ↦ normSpinSum ψ ^ 2) :=
    isGKSMonomialConeFun_pow (normSpinSum_comp_cone (Function.Embedding.refl _)) 2
  have hσ₁_sq_ge : V ≤ ∫ φ, (σ₁ φ) ^ 2 ∂μ_tilt := by
    simpa [σ₁] using hσ_sq_ge (fun ψ ↦ normSpinSum ψ ^ 2) (fun _ ↦ 1) hnorm_sq_cone
      (isGKSMonomialConeFun_const zero_le_one) (by dsimp [μ_N]; simp [hV])
  have hσ₂_sq_ge : V ≤ ∫ φ, (σ₂ φ) ^ 2 ∂μ_tilt := by
    simpa [σ₂] using hσ_sq_ge (fun _ ↦ 1) (fun ψ ↦ normSpinSum ψ ^ 2)
      (isGKSMonomialConeFun_const zero_le_one) hnorm_sq_cone (by dsimp [μ_N]; simp [hV])
  have hcov_ge : V * Real.tanh (β * V) ≤ ∫ φ, σ₁ φ * σ₂ φ ∂μ_tilt := by
    have hμ_N_neg : μ_N.IsNegInvariant := by
      refine ⟨?_⟩; rw [Measure.neg_def]; refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply measurable_neg hs]; dsimp only [μ_N]
      rw [gksTiltMeasure_def, withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
      have hmeas_N : Measurable fun x : Fin N → ℝ ↦
          ENNReal.ofReal (Real.exp (H x) / ∫ y, Real.exp (H y) ∂P_N) :=
        ((hH_cone.measurable.exp).div_const _).ennreal_ofReal
      have h1 : (∫⁻ x in Neg.neg ⁻¹' s,
            ENNReal.ofReal (Real.exp (H x) / ∫ y, Real.exp (H y) ∂P_N) ∂P_N) =
          ∫⁻ x in Neg.neg ⁻¹' s,
            ENNReal.ofReal (Real.exp (H (-x)) / ∫ y, Real.exp (H y) ∂P_N) ∂P_N :=
        setLIntegral_congr_fun (measurable_neg hs) fun x _ ↦ by rw [hH_even x]
      have hP_neg : Measure.map Neg.neg P_N = P_N := by simp [P_N]
      change (∫⁻ x in Neg.neg ⁻¹' s, _ ∂P_N) = ∫⁻ x in s, _ ∂P_N
      rw [h1, ← setLIntegral_map hs hmeas_N measurable_neg, hP_neg]
    have hθ_neg : θ.IsNegInvariant := ⟨by
      rw [Measure.neg_def, Measure.map_map measurable_neg hsNorm_meas, show Neg.neg ∘
        (normSpinSum (N := N)) = normSpinSum ∘ Neg.neg by
          ext; simp [normSpinSum_apply, Finset.sum_neg_distrib],
        ← Measure.map_map hsNorm_meas measurable_neg, Measure.map_neg_eq_self]⟩
    have hθ_supp : θ (Ω : Set ℝ)ᶜ = 0 := by
      rw [Measure.map_apply hsNorm_meas Ω.measurableSet.compl]
      refine measure_mono_null (t := (hypercubeFinset N : Set (Fin N → ℝ))ᶜ)
        (fun ψ hψ hmem ↦ hψ (Finset.mem_image_of_mem normSpinSum hmem)) ?_
      dsimp only [μ_N]; rw [gksTiltMeasure_def, withDensity_apply _
        (hypercubeFinset N).measurableSet.compl,
        Measure.restrict_eq_zero.mpr (pi_rademacher_compl_hypercube_eq_zero N),
        lintegral_zero_measure]
    have hθ_var : ∫ y, y ^ 2 ∂θ = V := by
      rw [integral_map hsNorm_meas.aemeasurable (by fun_prop), hV]
    have hZ_pos : 0 < ∫ ψ, Real.exp (H ψ) ∂P_N :=
      integral_exp_pos (integrable_pi_rademacher hH_cone.measurable.exp)
    let eqv := ((MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * N) ↦ ℝ)
        (finSumFinEquiv.trans (finCongr (two_mul N).symm))).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N ↦ ℝ))
    have hmp : MeasurePreserving eqv P_2N (P_N.prod P_N) :=
      (measurePreserving_sumPiEquivProdPi _).comp (measurePreserving_piCongrLeft
        (fun _ : Fin (2 * N) ↦ TauCeti.Probability.rademacherMeasure)
        (finSumFinEquiv.trans (finCongr (two_mul N).symm))).symm
    have hK_bridge : ∀ (K : ℝ × ℝ → ℝ), Measurable K → ∫ p : ℝ × ℝ, K p ∂(θ.prod θ) =
        (∫ φ, K (σ₁ φ, σ₂ φ) * Real.exp (H (φ ∘ eL) + H (φ ∘ eR)) ∂P_2N) /
          ((∫ ψ, Real.exp (H ψ) ∂P_N) * (∫ ψ, Real.exp (H ψ) ∂P_N)) := fun K hK_meas ↦ by
      have h1 : ∫ p : ℝ × ℝ, K p ∂(θ.prod θ) =
          ∫ ψ₁, (∫ ψ₂, K (normSpinSum ψ₁, normSpinSum ψ₂) ∂μ_N) ∂μ_N := by
        rw [integral_prod K (integrable_of_prod_null_compl Ω Ω hθ_supp hθ_supp hK_meas)]
        simp_rw [show ∀ y : ℝ, ∫ z, K (y, z) ∂θ = ∫ ψ₂, K (y, normSpinSum ψ₂) ∂μ_N from fun y ↦
          integral_map hsNorm_meas.aemeasurable
            (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
        have hf_sm : StronglyMeasurable
            (Function.uncurry fun (y : ℝ) (ψ₂ : Fin N → ℝ) ↦ K (y, normSpinSum ψ₂)) :=
          (hK_meas.comp (measurable_fst.prodMk
            (hsNorm_meas.comp measurable_snd))).stronglyMeasurable
        exact integral_map hsNorm_meas.aemeasurable
          (by simpa [Function.uncurry] using hf_sm.integral_prod_right.aestronglyMeasurable)
      simp_rw [show ∀ ψ₁ : Fin N → ℝ, ∫ ψ₂, K (normSpinSum ψ₁, normSpinSum ψ₂) ∂μ_N =
          (∫ ψ₂, K (normSpinSum ψ₁, normSpinSum ψ₂) * Real.exp (H ψ₂) ∂P_N) /
            ∫ ψ₂, Real.exp (H ψ₂) ∂P_N from
        fun ψ₁ ↦ integral_gksTiltMeasure _ H (fun ψ₂ ↦ K (normSpinSum ψ₁, normSpinSum ψ₂))] at h1
      rw [h1, integral_div]; dsimp only [μ_N]; rw [integral_gksTiltMeasure]
      have hprod_meas : Measurable fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦
          K (normSpinSum q.1, normSpinSum q.2) * Real.exp (H q.2) * Real.exp (H q.1) :=
        ((hK_meas.comp ((hsNorm_meas.comp measurable_fst).prodMk (hsNorm_meas.comp
          measurable_snd))).mul (hH_cone.measurable.exp.comp measurable_snd)).mul
          (hH_cone.measurable.exp.comp measurable_fst)
      have h34 : (∫ ψ₁, (∫ ψ₂, K (normSpinSum ψ₁, normSpinSum ψ₂) * Real.exp (H ψ₂) ∂P_N) *
            Real.exp (H ψ₁) ∂P_N) =
          ∫ φ, K (σ₁ φ, σ₂ φ) * Real.exp (H (φ ∘ eL) + H (φ ∘ eR)) ∂P_2N := by
        rw [← integral_congr_ae (ae_of_all _ fun _ ↦ integral_mul_const _ _),
          ← integral_prod _ (integrable_of_prod_null_compl (hypercubeFinset N)
            (hypercubeFinset N) (pi_rademacher_compl_hypercube_eq_zero N)
            (pi_rademacher_compl_hypercube_eq_zero N) hprod_meas),
          ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hprod_meas.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_)
        dsimp only [σ₁, σ₂, eqv, MeasurableEquiv.coe_trans, Function.comp_apply]
        rw [splitTwoBlocks_eq N φ, Real.exp_add]; ring
      rw [h34, div_div]
    have hcov_eq : ∫ φ, σ₁ φ * σ₂ φ ∂μ_tilt = ∫ p : ℝ × ℝ, p.1 * p.2 ∂twoBlockTiltMeasure θ β := by
      rw [integral_twoBlockTiltMeasure_eq hθ_supp β,
        hK_bridge (fun p ↦ p.1 * p.2 * Real.exp (β * (p.1 * p.2))) (by fun_prop),
        hK_bridge (fun p ↦ Real.exp (β * (p.1 * p.2))) (by fun_prop),
        div_div_div_cancel_right₀ (mul_pos hZ_pos hZ_pos).ne', integral_gksTiltMeasure]
      congr 1 <;> refine integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only [H_tilt, H_dec]; rw [Real.exp_add]; ring)
    rw [hcov_eq]; exact ab_tanh_bound hθ_supp hθ_var hβ hβV
  have hend_eq : (fun φ : Fin (2 * N) → ℝ ↦ (1 / ((2 * N : ℕ) : ℝ)) * (walkEndpoint1D φ) ^ 2) =
      fun φ ↦ ((1 / 2) * (σ₁ φ) ^ 2 + (1 / 2) * (σ₂ φ) ^ 2) + σ₁ φ * σ₂ φ := funext fun φ ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    rw [walkEndpoint1D_two_mul hN φ, mul_pow, Real.sq_sqrt hN_pos.le,
      show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; ring]
    dsimp only [σ₁, σ₂, eL, eR, hle]; field_simp; ring
  have intT {g : (Fin (2 * N) → ℝ) → ℝ} (hg : Measurable g) :=
    integrable_gksTilt_rademacher hH_tilt_cone.measurable hg
  have h1m : Measurable fun φ ↦ (1 / 2 : ℝ) * (σ₁ φ) ^ 2 :=
    measurable_const.mul (hσ₁_cone.measurable.pow_const 2)
  have h2m : Measurable fun φ ↦ (1 / 2 : ℝ) * (σ₂ φ) ^ 2 :=
    measurable_const.mul (hσ₂_cone.measurable.pow_const 2)
  have h_sum1 : ∫ φ, ((1 / 2 : ℝ) * (σ₁ φ) ^ 2 + (1 / 2 : ℝ) * (σ₂ φ) ^ 2) + σ₁ φ * σ₂ φ ∂μ_tilt =
      (∫ φ, (1 / 2 : ℝ) * (σ₁ φ) ^ 2 + (1 / 2 : ℝ) * (σ₂ φ) ^ 2 ∂μ_tilt) +
      ∫ φ, σ₁ φ * σ₂ φ ∂μ_tilt :=
    integral_add (intT (h1m.add h2m)) (intT (hσ₁_cone.measurable.mul hσ₂_cone.measurable))
  have h_sum2 : ∫ φ, (1 / 2 : ℝ) * (σ₁ φ) ^ 2 + (1 / 2 : ℝ) * (σ₂ φ) ^ 2 ∂μ_tilt =
      (∫ φ, (1 / 2 : ℝ) * (σ₁ φ) ^ 2 ∂μ_tilt) + ∫ φ, (1 / 2 : ℝ) * (σ₂ φ) ^ 2 ∂μ_tilt :=
    integral_add (intT h1m) (intT h2m)
  change (1 + Real.tanh (β * V)) * V ≤ _
  rw [hend_eq]; change _ ≤ ∫ φ, ((1 / 2 : ℝ) * (σ₁ φ) ^ 2 + (1 / 2 : ℝ) * (σ₂ φ) ^ 2) +
    σ₁ φ * σ₂ φ ∂μ_tilt
  rw [h_sum1, h_sum2, integral_const_mul, integral_const_mul]; linarith

/-- **Dyadic variance recursion step**: for all `0 ≤ α`, `c : ℝ`, and `n : ℕ`, the normalized
endpoint variance `dyadicNormVar α c (n + 1)` at scale `2 ^ (n + 1)` dominates
`(1 + Real.tanh (min (α * 2 ^ (-c * (n + 1)) * dyadicNormVar α c n) 2)) * dyadicNormVar α c n`. -/
theorem dyadicNormVar_succ_ge {α : ℝ} (hα : 0 ≤ α) (c : ℝ) (n : ℕ) :
    (1 + Real.tanh (min (α * (2 : ℝ) ^ (-c * ((n + 1 : ℕ) : ℝ)) * dyadicNormVar α c n) 2)) *
      dyadicNormVar α c n ≤ dyadicNormVar α c (n + 1) := by
  let N : ℕ := 2 ^ n; have hN_pos : 0 < N := Nat.two_pow_pos n
  have h2N : 2 ^ (n + 1) = 2 * N := by simp [N, pow_succ']
  let hle : N ≤ 2 * N := Nat.le_mul_of_pos_left N zero_lt_two
  let eL := leftPrefixEmb hle; let eR := rightBlockEmb N
  let σ₁ : (Fin (2 * N) → ℝ) → ℝ := fun φ ↦ normSpinSum (φ ∘ eL)
  let σ₂ : (Fin (2 * N) → ℝ) → ℝ := fun φ ↦ normSpinSum (φ ∘ eR)
  let V : ℝ := dyadicNormVar α c n
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one (one_le_dyadicNormVar hα c n)
  let β_full : ℝ := α / (((2 * N : ℕ) : ℝ) ^ c); let β_eff : ℝ := min β_full (2 / V)
  have hβ_nn : 0 ≤ β_eff := le_min (by positivity) (by positivity)
  have hβV_le : β_eff * V ≤ 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hV_pos.le).trans
    (div_mul_cancel₀ 2 hV_pos.ne').le
  have hβV_eq : β_eff * V = min (α * (2 : ℝ) ^ (-c * ((n + 1 : ℕ) : ℝ)) * V) 2 := by
    have hpow_c : (((2 * N : ℕ) : ℝ) ^ c)⁻¹ = (2 : ℝ) ^ (-c * ((n + 1 : ℕ) : ℝ)) := by
      rw [show ((2 * N : ℕ) : ℝ) = (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) by
          rw [← h2N, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast],
        ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
    rw [min_mul_of_nonneg _ _ hV_pos.le, div_mul_cancel₀ 2 hV_pos.ne',
      show β_full * V = α * (2 : ℝ) ^ (-c * ((n + 1 : ℕ) : ℝ)) * V by
        dsimp [β_full]; rw [div_eq_mul_inv, hpow_c]]
  let H_N := longRangeHamiltonian1D α 2 (1 + c) N
  have hH_N_cone : IsGKSMonomialConeFun H_N := by
    simpa [H_N] using isGKSMonomialConeFun_longRangeHamiltonian1D_even hα 1 (1 + c) N
  let H_tilt : (Fin (2 * N) → ℝ) → ℝ := fun φ ↦ H_N (φ ∘ eL) + H_N (φ ∘ eR) + β_eff * (σ₁ φ * σ₂ φ)
  have hσ₁_cone := normSpinSum_comp_cone eL; have hσ₂_cone := normSpinSum_comp_cone eR
  have hH_tilt_cone : IsGKSMonomialConeFun H_tilt := isGKSMonomialConeFun_add
    (isGKSMonomialConeFun_add (comp_embedding_cone hH_N_cone eL) (comp_embedding_cone hH_N_cone eR))
    (isGKSMonomialConeFun_smul hβ_nn (isGKSMonomialConeFun_mul hσ₁_cone hσ₂_cone))
  let pFull : Fin (2 * N + 1) × Fin (2 * N + 1) := (⟨0, by omega⟩, ⟨2 * N, by omega⟩)
  let crossRest := ((timePairs (2 * N)).filter (fun p ↦ (p.1 : ℕ) < N ∧ N < (p.2 : ℕ))).erase pFull
  have hdiff_cone :
      IsGKSMonomialConeFun (fun φ ↦ longRangeHamiltonian1D α 2 (1 + c) (2 * N) φ - H_tilt φ) := by
    rw [show (fun φ ↦ longRangeHamiltonian1D α 2 (1 + c) (2 * N) φ - H_tilt φ) = fun φ ↦
        (α * ∑ p ∈ crossRest, |walkDisp1D φ p.1 p.2| ^ (2 : ℝ) /
          (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c)) + β_full * ((1 / 2) * (σ₁ φ) ^ 2 +
          (1 / 2) * (σ₂ φ) ^ 2) + (β_full - β_eff) * (σ₁ φ * σ₂ φ) by
      ext φ; rw [hamiltonian1D_two_mul_decomp hN_pos α c φ]
      dsimp only [H_tilt, H_N, β_full, σ₁, σ₂, eL, eR, hle, pFull, crossRest]; ring]
    exact isGKSMonomialConeFun_add (isGKSMonomialConeFun_add (isGKSMonomialConeFun_smul hα
      (isGKSMonomialConeFun_sum crossRest fun p _ ↦ quad_pair_cone c p))
      (isGKSMonomialConeFun_smul (by positivity) (isGKSMonomialConeFun_add
        (isGKSMonomialConeFun_smul (by positivity) (isGKSMonomialConeFun_pow hσ₁_cone 2))
        (isGKSMonomialConeFun_smul (by positivity) (isGKSMonomialConeFun_pow hσ₂_cone 2)))))
      (isGKSMonomialConeFun_smul (sub_nonneg.mpr (min_le_left _ _))
        (isGKSMonomialConeFun_mul hσ₁_cone hσ₂_cone))
  have hsplit := dyadicSplitTilt_expect_ge hN_pos hH_N_cone
    (longRangeHamiltonian1D_even α 2 (1 + c) N) hβ_nn
    (dyadicNormVar_eq_integral_normSpinSum_sq α c n) hβV_le
  have h1 := mul_le_mul_of_nonneg_left (gksTiltMeasure_expect_mono
    (fun _ : Fin (2 * N) ↦ isCompact_support_rademacherMeasure) hH_tilt_cone.isGKSConeFun
    hdiff_cone.isGKSConeFun (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D
      2).isGKSConeFun) (by positivity : 0 ≤ (1 / ((2 * N : ℕ) : ℝ)))
  rw [← integral_const_mul] at h1
  conv_rhs => rw [dyadicNormVar_def, h2N, longRangeWalkMeasure1D_def]
  change (1 + Real.tanh (min (α * (2 : ℝ) ^ (-c * ((n + 1 : ℕ) : ℝ)) * V) 2)) * V ≤ _
  rw [← hβV_eq]; exact le_trans hsplit h1
private lemma two_rpow_two_mul_lt_dyadicNormVar_two {c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) :
    (2 : ℝ) ^ (2 * c) < dyadicNormVar (alphaStar c) c 2 := by
  let α : ℝ := alphaStar c; have hα_pos : 0 < α := alphaStar_pos hc
  let V₁ : ℝ := dyadicNormVar α c 1
  have hV₁_ge : (2 : ℝ) ^ c ≤ V₁ := by
    have h0 := dyadicNormVar_succ_ge hα_pos.le c 0
    have harg : α * (2 : ℝ) ^ (-c) = Real.artanh ((2 : ℝ) ^ c - 1) := by
      dsimp [α]; rw [mul_comm ((2 : ℝ) ^ c), mul_assoc, ← Real.rpow_add zero_lt_two,
        add_neg_cancel, Real.rpow_zero, mul_one]
    change (1 + Real.tanh (min (α * (2 : ℝ) ^ (-c * ((0 + 1 : ℕ) : ℝ)) * dyadicNormVar α c 0) 2)) *
      dyadicNormVar α c 0 ≤ V₁ at h0
    rw [Nat.zero_add, Nat.cast_one, mul_one, dyadicNormVar_zero, mul_one, mul_one, harg,
      min_eq_left (artanh_two_rpow_sub_one_lt_two hc).le,
      Real.tanh_artanh (two_rpow_sub_one_mem_unit hc), add_sub_cancel] at h0; exact h0
  have hV₁_pos : 0 < V₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two c) hV₁_ge
  let eL := leftPrefixEmb (by omega : 2 ≤ 4); let eR := rightBlockEmb 2
  let σ₁ : (Fin 4 → ℝ) → ℝ := fun φ ↦ normSpinSum (φ ∘ eL)
  let σ₂ : (Fin 4 → ℝ) → ℝ := fun φ ↦ normSpinSum (φ ∘ eR)
  let β_full : ℝ := α / ((4 : ℕ) : ℝ) ^ c; let β : ℝ := min β_full (2 / V₁)
  have hβV₁_le : β * V₁ ≤ 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hV₁_pos.le).trans
    (div_mul_cancel₀ 2 hV₁_pos.ne').le
  have hβV₁_ge : Real.artanh ((2 : ℝ) ^ c - 1) ≤ β * V₁ := by
    have hβfull_2c : β_full * (2 : ℝ) ^ c = Real.artanh ((2 : ℝ) ^ c - 1) := by
      have hid : (2 : ℝ) ^ c * (2 : ℝ) ^ (-(2 * c)) * (2 : ℝ) ^ c = 1 := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
          show c + -(2 * c) + c = 0 by ring, Real.rpow_zero]
      dsimp [β_full, α]; rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
      linear_combination Real.artanh ((2 : ℝ) ^ c - 1) * hid
    rw [min_mul_of_nonneg _ _ hV₁_pos.le, div_mul_cancel₀ 2 hV₁_pos.ne']
    exact le_min (hβfull_2c ▸ mul_le_mul_of_nonneg_left hV₁_ge (by positivity))
      (artanh_two_rpow_sub_one_lt_two hc).le
  let t : ℝ := α / ((2 : ℕ) : ℝ) ^ c; let X : (Fin 4 → ℝ) → ℝ := fun φ ↦ φ ⟨1, by omega⟩ *
    φ ⟨2, by omega⟩; let H_2 := longRangeHamiltonian1D α 2 (1 + c) 2
  have hH_2_cone : IsGKSMonomialConeFun H_2 := by
    simpa [H_2] using isGKSMonomialConeFun_longRangeHamiltonian1D_even hα_pos.le 1 (1 + c) 2
  let H_split : (Fin 4 → ℝ) → ℝ := fun φ ↦ H_2 (φ ∘ eL) + H_2 (φ ∘ eR) + β * (σ₁ φ * σ₂ φ)
  have hσ₁_cone := normSpinSum_comp_cone eL; have hσ₂_cone := normSpinSum_comp_cone eR
  have hX_cone : IsGKSMonomialConeFun X :=
    isGKSMonomialConeFun_mul (isGKSMonomialConeFun_proj _) (isGKSMonomialConeFun_proj _)
  have hH_split_cone : IsGKSMonomialConeFun H_split := isGKSMonomialConeFun_add
    (isGKSMonomialConeFun_add (comp_embedding_cone hH_2_cone eL) (comp_embedding_cone hH_2_cone eR))
    (isGKSMonomialConeFun_smul (le_min (by positivity) (by positivity))
      (isGKSMonomialConeFun_mul hσ₁_cone hσ₂_cone))
  let pFull : Fin 5 × Fin 5 := (⟨0, by omega⟩, ⟨4, by omega⟩)
  let pMid : Fin 5 × Fin 5 := (⟨1, by omega⟩, ⟨3, by omega⟩)
  let crossRest := (((timePairs 4).filter (fun p ↦ (p.1 : ℕ) < 2 ∧ 2 < (p.2 : ℕ))).erase
    pFull).erase pMid
  let H_rem : (Fin 4 → ℝ) → ℝ := fun φ ↦ (α * ∑ p ∈ crossRest,
      |walkDisp1D φ p.1 p.2| ^ (2 : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c)) +
    β_full * ((1 / 2) * (σ₁ φ) ^ 2 + (1 / 2) * (σ₂ φ) ^ 2) + (β_full - β) * (σ₁ φ * σ₂ φ) +
    (t / 2) * (φ ⟨1, by omega⟩ ^ 2 + φ ⟨2, by omega⟩ ^ 2)
  have hH_rem_cone : IsGKSMonomialConeFun H_rem := isGKSMonomialConeFun_add
    (isGKSMonomialConeFun_add (isGKSMonomialConeFun_add (isGKSMonomialConeFun_smul hα_pos.le
      (isGKSMonomialConeFun_sum crossRest fun p _ ↦ quad_pair_cone c p))
      (isGKSMonomialConeFun_smul (by positivity) (isGKSMonomialConeFun_add
        (isGKSMonomialConeFun_smul (by positivity) (isGKSMonomialConeFun_pow hσ₁_cone 2))
        (isGKSMonomialConeFun_smul (by positivity) (isGKSMonomialConeFun_pow hσ₂_cone 2)))))
      (isGKSMonomialConeFun_smul (sub_nonneg.mpr (min_le_left _ _))
        (isGKSMonomialConeFun_mul hσ₁_cone hσ₂_cone)))
    (isGKSMonomialConeFun_smul (by positivity) (isGKSMonomialConeFun_add
      (isGKSMonomialConeFun_pow (isGKSMonomialConeFun_proj _) 2)
      (isGKSMonomialConeFun_pow (isGKSMonomialConeFun_proj _) 2)))
  have hH4_fun :
      longRangeHamiltonian1D α 2 (1 + c) 4 = fun φ ↦ (H_split φ + t * X φ) + H_rem φ := by
    have hpMid_mem : pMid ∈
        ((timePairs 4).filter (fun p ↦ (p.1 : ℕ) < 2 ∧ 2 < (p.2 : ℕ))).erase pFull := by
      rw [Finset.mem_erase, Finset.mem_filter, mem_timePairs, Fin.lt_def]
      refine ⟨fun h ↦ ?_, by dsimp [pMid]; omega, by dsimp [pMid]; omega, by dsimp [pMid]; omega⟩
      have := congrArg (fun p : Fin 5 × Fin 5 ↦ (p.1 : ℕ)) h; dsimp [pMid, pFull] at this; omega
    ext φ; rw [hamiltonian1D_two_mul_decomp (by omega : 0 < 2) α c φ,
      ← Finset.add_sum_erase _ _ hpMid_mem]
    have hpMid_term : α * (|walkDisp1D φ pMid.1 pMid.2| ^ (2 : ℝ) /
        (((pMid.2 : ℕ) - (pMid.1 : ℕ) : ℕ) : ℝ) ^ (1 + c)) =
        (t / 2) * (φ ⟨1, by omega⟩ ^ 2 + φ ⟨2, by omega⟩ ^ 2) + t * X φ := by
      have hdisp : walkDisp1D φ pMid.1 pMid.2 = φ ⟨1, by omega⟩ + φ ⟨2, by omega⟩ := by
        rw [walkDisp1D_apply, Fin.sum_univ_four]; dsimp [pMid]; simp
      rw [show (pMid.2 : ℕ) - (pMid.1 : ℕ) = 2 from rfl, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, sq_abs, hdisp, Nat.cast_ofNat, Real.rpow_add zero_lt_two, Real.rpow_one]
      have h2c_ne : (2 : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two c).ne'
      dsimp [t, X]; field_simp; ring
    dsimp only [H_split, H_rem, H_2, β_full, σ₁, σ₂, eL, eR, crossRest]
    linear_combination hpMid_term
  let F : (Fin 4 → ℝ) → ℝ := fun φ ↦ (1 / 4) * (walkEndpoint1D φ) ^ 2
  have hF_cone : IsGKSMonomialConeFun F := isGKSMonomialConeFun_smul (by positivity)
    (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2)
  let P_4 := Measure.pi (fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure)
  let μ₀ := gksTiltMeasure (fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure) H_split
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_gksTiltMeasure
    (fun _ ↦ isCompact_support_rademacherMeasure) hH_split_cone.isGKSConeFun
  have h_dens_μ₀ : Measurable fun x : Fin 4 → ℝ ↦
      ENNReal.ofReal (Real.exp (H_split x) / ∫ y, Real.exp (H_split y) ∂P_4) :=
    ((hH_split_cone.measurable.exp).div_const _).ennreal_ofReal
  have hF_μ₀_ge : (2 : ℝ) ^ (2 * c) ≤ ∫ φ, F φ ∂μ₀ := by
    have hsplit := dyadicSplitTilt_expect_ge (by omega : 0 < 2) hH_2_cone
      (longRangeHamiltonian1D_even α 2 (1 + c) 2) (le_min (by positivity) (by positivity))
      (by simpa [V₁, H_2] using dyadicNormVar_eq_integral_normSpinSum_sq α c 1) hβV₁_le
    have ht := strictMono_tanh.monotone hβV₁_ge
    rw [Real.tanh_artanh (two_rpow_sub_one_mem_unit hc)] at ht
    have hprod : (2 : ℝ) ^ (2 * c) ≤ (1 + Real.tanh (β * V₁)) * V₁ := by
      rw [two_mul, Real.rpow_add zero_lt_two]; exact mul_le_mul (by linarith) hV₁_ge
        (Real.rpow_nonneg zero_le_two c) (by linarith [Real.neg_one_lt_tanh (β * V₁)])
    exact hprod.trans (by simpa [F, μ₀, H_split, eL, eR, σ₁, σ₂] using hsplit)
  have hae_X_sq : ∀ᵐ φ ∂P_4, X φ ^ 2 = 1 := by
    filter_upwards [ae_sq_eq_one_pi_rademacher 4] with φ hφ; rw [mul_pow, hφ, hφ, one_mul]
  have hae_X_sq_μ₀ : ∀ᵐ φ ∂μ₀, X φ ^ 2 = 1 := by
    dsimp only [μ₀]; rw [gksTiltMeasure_def, ae_withDensity_iff h_dens_μ₀]
    filter_upwards [hae_X_sq] with φ hφ _ using hφ
  let Z₀ : ℝ := ∫ φ, Real.exp (H_split φ) ∂P_4
  have hZ₀_pos : 0 < Z₀ := integral_exp_pos (integrable_pi_rademacher hH_split_cone.measurable.exp)
  let mF : ℝ := ∫ φ, F φ ∂μ₀; let mX : ℝ := ∫ φ, X φ ∂μ₀; let mFX : ℝ := ∫ φ, F φ * X φ ∂μ₀
  have h_ratio : ∫ φ, F φ ∂gksTiltMeasure (fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure)
        (fun φ ↦ H_split φ + t * X φ) =
      (Real.cosh t * mF + Real.sinh t * mFX) / (Real.cosh t + Real.sinh t * mX) := by
    have hae_expX : (fun φ : Fin 4 → ℝ ↦ Real.exp (t * X φ)) =ᵐ[P_4]
        fun φ ↦ Real.cosh t + Real.sinh t * X φ := by
      filter_upwards [hae_X_sq] with φ hφ; rcases sq_eq_one_iff.mp hφ with h | h
      · rw [h, mul_one, mul_one, Real.cosh_add_sinh]
      · rw [h, mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
    have intP {g : (Fin 4 → ℝ) → ℝ} (hg : Measurable g) (k : ℝ) :
        Integrable (fun φ ↦ k * (g φ * Real.exp (H_split φ))) P_4 :=
      (integrable_pi_rademacher (hg.mul hH_split_cone.measurable.exp)).const_mul k
    have hnum_eq : (fun φ ↦ F φ * Real.exp (H_split φ + t * X φ)) =ᵐ[P_4] fun φ ↦
        Real.cosh t * (F φ * Real.exp (H_split φ)) +
          Real.sinh t * (F φ * X φ * Real.exp (H_split φ)) := by
      filter_upwards [hae_expX] with φ hφ; rw [Real.exp_add, hφ]; ring
    have hden_eq : (fun φ ↦ Real.exp (H_split φ + t * X φ)) =ᵐ[P_4] fun φ ↦
        Real.cosh t * ((1 : ℝ) * Real.exp (H_split φ)) +
          Real.sinh t * (X φ * Real.exp (H_split φ)) := by
      filter_upwards [hae_expX] with φ hφ; rw [Real.exp_add, hφ]; ring
    have hnum_split : ∫ φ, Real.cosh t * (F φ * Real.exp (H_split φ)) +
        Real.sinh t * (F φ * X φ * Real.exp (H_split φ)) ∂P_4 =
        Real.cosh t * ∫ φ, F φ * Real.exp (H_split φ) ∂P_4 +
        Real.sinh t * ∫ φ, (F φ * X φ) * Real.exp (H_split φ) ∂P_4 := by
      have ha := integral_add (intP hF_cone.measurable (Real.cosh t))
        (intP (g := fun φ ↦ F φ * X φ) (hF_cone.measurable.mul hX_cone.measurable) (Real.sinh t))
      exact ha.trans (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))
    have hden_split : ∫ φ, Real.cosh t * ((1 : ℝ) * Real.exp (H_split φ)) +
        Real.sinh t * (X φ * Real.exp (H_split φ)) ∂P_4 =
        Real.cosh t * Z₀ + Real.sinh t * ∫ φ, X φ * Real.exp (H_split φ) ∂P_4 := by
      have hb := integral_add (intP (g := fun _ ↦ (1 : ℝ)) measurable_const (Real.cosh t))
        (intP hX_cone.measurable (Real.sinh t))
      have hd : ∫ φ, Real.cosh t * ((1 : ℝ) * Real.exp (H_split φ)) ∂P_4 = Real.cosh t * Z₀ := by
        rw [integral_const_mul]; simp [Z₀]
      exact hb.trans (congrArg₂ (· + ·) hd (integral_const_mul _ _))
    rw [integral_gksTiltMeasure, integral_congr_ae hnum_eq, integral_congr_ae hden_eq,
      hnum_split, hden_split,
      show mF = (∫ φ, F φ * Real.exp (H_split φ) ∂P_4) / Z₀ from integral_gksTiltMeasure _ _ _,
      show mX = (∫ φ, X φ * Real.exp (H_split φ) ∂P_4) / Z₀ from integral_gksTiltMeasure _ _ _,
      show mFX = (∫ φ, (F φ * X φ) * Real.exp (H_split φ) ∂P_4) / Z₀ from
        integral_gksTiltMeasure _ _ (fun φ ↦ F φ * X φ)]
    have hZ₀_ne : Z₀ ≠ 0 := hZ₀_pos.ne'; field_simp
  have int0 {g : (Fin 4 → ℝ) → ℝ} (hg : Measurable g) :=
    integrable_gksTilt_rademacher hH_split_cone.measurable hg
  have hX_int := int0 hX_cone.measurable
  have hmX_bound : ∀ (s : ℝ) (φ₀ : Fin 4 → ℝ), s ^ 2 = 1 →
      (∀ r : Fin 4, φ₀ r = 1 ∨ φ₀ r = -1) → X φ₀ = -s → s * mX < 1 := fun s φ₀ hs hφ₀ hXφ₀ ↦ by
    have hP_sing : P_4 {φ₀} ≠ 0 := by
      have hr : ∀ r : Fin 4, TauCeti.Probability.rademacherMeasure {φ₀ r} = (2⁻¹ : ℝ≥0∞) := fun r ↦
        by rcases hφ₀ r with h | h <;> simp [TauCeti.Probability.rademacherMeasure_singleton, h]
      dsimp [P_4]; rw [show ({φ₀} : Set (Fin 4 → ℝ)) = Set.univ.pi fun r ↦ {φ₀ r} by
        ext; simp [funext_iff], Measure.pi_pi, Fin.prod_univ_four]; simp [hr]
    have h_atom : 0 < μ₀ {φ₀} := by
      dsimp only [μ₀]; rw [gksTiltMeasure_def, withDensity_apply _ (measurableSet_singleton φ₀),
        lintegral_singleton]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZ₀_pos)).ne' hP_sing
    let diffX : (Fin 4 → ℝ) → ℝ := fun φ ↦ 1 - s * X φ
    have hpos_int : 0 < ∫ φ, diffX φ ∂μ₀ := by
      have hint_pos := integral_pos_iff_support_of_nonneg_ae (f := diffX) (μ := μ₀) (by
          filter_upwards [hae_X_sq_μ₀] with φ hφ; change 0 ≤ 1 - s * X φ
          rcases sq_eq_one_iff.mp hφ with _ | _ <;>
            rcases sq_eq_one_iff.mp hs with _ | _ <;> nlinarith)
        (int0 (measurable_const.sub (measurable_const.mul hX_cone.measurable)))
      rw [hint_pos]; refine lt_of_lt_of_le h_atom (measure_mono (Set.singleton_subset_iff.mpr ?_))
      simp only [Function.mem_support, diffX, hXφ₀]
      rcases sq_eq_one_iff.mp hs with h | h <;> simp [h]
    have hdiff_eq : ∫ φ, diffX φ ∂μ₀ = 1 - s * mX := by
      have hsub := MeasureTheory.integral_sub (integrable_const (1 : ℝ)) (hX_int.const_mul s)
      dsimp only [diffX]; rw [hsub, integral_const, probReal_univ, one_smul, integral_const_mul]
    linarith
  have hmX_lt_one : mX < 1 := by
    linarith [hmX_bound 1 (fun r ↦ if r.1 = 1 then -1 else 1) (by norm_num)
      (fun r ↦ by split_ifs <;> simp) (by simp [X])]
  have hmX_gt_neg_one : -1 < mX := by
    linarith [hmX_bound (-1) (fun _ ↦ 1) (by norm_num) (fun _ ↦ Or.inl rfl) (by simp [X])]
  have hcov_pos : 0 < mFX - mF * mX := by
    let G_off : (Fin 4 → ℝ) → ℝ :=
      fun φ ↦ 2 * (φ 0 * φ 1 + φ 0 * φ 2 + φ 0 * φ 3 + φ 1 * φ 3 + φ 2 * φ 3)
    have hp (a b : Fin 4) :=
      isGKSMonomialConeFun_mul (isGKSMonomialConeFun_proj a) (isGKSMonomialConeFun_proj b)
    have hG_off_cone : IsGKSMonomialConeFun G_off := isGKSMonomialConeFun_smul zero_le_two
      (isGKSMonomialConeFun_add (isGKSMonomialConeFun_add (isGKSMonomialConeFun_add
        (isGKSMonomialConeFun_add (hp 0 1) (hp 0 2)) (hp 0 3)) (hp 1 3)) (hp 2 3))
    have hae_F : F =ᵐ[μ₀] fun φ ↦ 1 + (1 / 2) * X φ + (1 / 4) * G_off φ := by
      change ∀ᵐ φ ∂μ₀, F φ = 1 + (1 / 2) * X φ + (1 / 4) * G_off φ
      dsimp only [μ₀]; rw [gksTiltMeasure_def, ae_withDensity_iff h_dens_μ₀]
      filter_upwards [ae_sq_eq_one_pi_rademacher 4] with φ hφ _
      dsimp only [F, X, G_off]; rw [walkEndpoint1D_apply, Fin.sum_univ_four]
      rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl]
      linear_combination (1 / 4 : ℝ) * (hφ 0 + hφ 1 + hφ 2 + hφ 3)
    have hmF_decomp : mF = 1 + (1 / 2) * mX + (1 / 4) * ∫ φ, G_off φ ∂μ₀ := by
      dsimp only [mF]; rw [integral_congr_ae hae_F,
        integral_add ((integrable_const (1 : ℝ)).fun_add (hX_int.const_mul _))
          ((int0 hG_off_cone.measurable).const_mul _),
        integral_add (integrable_const (1 : ℝ)) (hX_int.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    have hmFX_decomp : mFX = mX + (1 / 2) * 1 + (1 / 4) * ∫ φ, G_off φ * X φ ∂μ₀ := by
      have hX2_one : ∫ φ, X φ ^ 2 ∂μ₀ = 1 := by
        rw [integral_congr_ae hae_X_sq_μ₀, integral_const, probReal_univ, one_smul]
      have hae_FX : (fun φ ↦ F φ * X φ) =ᵐ[μ₀]
          fun φ ↦ X φ + (1 / 2) * X φ ^ 2 + (1 / 4) * (G_off φ * X φ) := by
        filter_upwards [hae_F] with φ hφ; rw [hφ]; ring
      have hadd1 := integral_add
        (hX_int.fun_add ((int0 (hX_cone.measurable.pow_const 2)).const_mul (1 / 2 : ℝ)))
        ((int0 (g := fun φ ↦ G_off φ * X φ)
          (hG_off_cone.measurable.mul hX_cone.measurable)).const_mul (1 / 4 : ℝ))
      have hadd2 := integral_add hX_int
        ((int0 (hX_cone.measurable.pow_const 2)).const_mul (1 / 2 : ℝ))
      dsimp only [mFX]; rw [integral_congr_ae hae_FX]
      change ∫ a, (X a + (1 / 2 : ℝ) * X a ^ 2) + (1 / 4 : ℝ) * (G_off a * X a) ∂μ₀ = _
      rw [hadd1, hadd2, integral_const_mul, integral_const_mul, hX2_one]
    have hgks2 := gksTiltMeasure_expect_mul_ge (fun _ : Fin 4 ↦ isCompact_support_rademacherMeasure)
      hH_split_cone.isGKSConeFun hG_off_cone.isGKSConeFun hX_cone.isGKSConeFun
    rw [hmFX_decomp, hmF_decomp]; nlinarith [show 0 < 1 - mX ^ 2 by nlinarith]
  have hsinh_pos : 0 < Real.sinh t := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (show -t < t by linarith [show 0 < t by positivity])]
  have hden_pos : 0 < Real.cosh t + Real.sinh t * mX := by nlinarith [Real.sinh_lt_cosh t]
  have hstrict_push : mF < ∫ φ, F φ ∂gksTiltMeasure
      (fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure) (fun φ ↦ H_split φ + t * X φ) := by
    rw [h_ratio, lt_div_iff₀ hden_pos]; nlinarith
  have hmono4 := gksTiltMeasure_expect_mono_add
    (fun _ : Fin 4 ↦ isCompact_support_rademacherMeasure)
    (isGKSMonomialConeFun_add hH_split_cone
      (isGKSMonomialConeFun_smul (show 0 ≤ t by positivity) hX_cone)).isGKSConeFun
    hH_rem_cone.isGKSConeFun hF_cone.isGKSConeFun
  rw [dyadicNormVar_def, show (2 ^ 2 : ℕ) = 4 by norm_num, longRangeWalkMeasure1D_def,
    ← integral_const_mul, hH4_fun]
  exact lt_of_lt_of_le (lt_of_le_of_lt hF_μ₀_ge hstrict_push) hmono4

private lemma long_range_superdiffusive_behavior_1d_quad_at {α c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit)
    (hα : alphaStar c ≤ α) : ∃ C > 0, ∀ T : ℕ, 1 ≤ T → C * (T : ℝ) ^ (1 + cCrit) ≤
      ∫ φ, (walkEndpoint1D φ) ^ 2
        ∂longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure α 2 (1 + c) T := by
  have hα_pos : 0 < α := lt_of_lt_of_le (alphaStar_pos hc) hα
  let W : ℕ → ℝ := fun n ↦ dyadicNormVar α c (n - 1)
  have hW_rec : ∀ n : ℕ, 1 ≤ n →
      (1 + Real.tanh (min (α * (2 : ℝ) ^ (-c * (n : ℝ)) * W n) 2)) * W n ≤ W (n + 1) := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; dsimp only [W]
    rw [show 1 + m - 1 = m by omega, show 1 + m + 1 - 1 = m + 1 by omega, add_comm 1 m]
    exact dyadicNormVar_succ_ge hα_pos.le c m
  have hbase_ge : 1 ≤ (2 : ℝ) ^ cCrit := Real.one_le_rpow one_le_two cCrit_mem_Ioo.1.le
  have hdyadic_all : ∃ C₁ > 0, ∀ m : ℕ, C₁ * ((2 : ℝ) ^ cCrit) ^ m ≤ dyadicNormVar α c m := by
    rcases lt_or_eq_of_le hα with hα_gt | rfl
    · obtain ⟨C₁, hC₁_pos, hge⟩ := dyadic_variance_seq_geometric_growth hα_pos hc le_rfl
        (by simpa [W, dyadicNormVar_zero] using hα_gt) hW_rec
      refine ⟨C₁, hC₁_pos, fun m ↦ le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hbase_ge (Nat.le_succ m)) hC₁_pos.le) ?_⟩
      simpa [W] using hge (m + 1) (by omega)
    · have hinit3 : alphaStar c < alphaStar c * (2 : ℝ) ^ (-c * (((3 : ℕ) - 1 : ℕ) : ℝ)) * W 3 := by
        have hid : alphaStar c = (alphaStar c * (2 : ℝ) ^ (-c * 2)) * (2 : ℝ) ^ (2 * c) := by
          rw [mul_assoc, ← Real.rpow_add zero_lt_two, show -c * 2 + 2 * c = 0 by ring,
            Real.rpow_zero, mul_one]
        change alphaStar c < alphaStar c * (2 : ℝ) ^ (-c * ((2 : ℕ) : ℝ)) * dyadicNormVar _ c 2
        simpa using hid.trans_lt (mul_lt_mul_of_pos_left (two_rpow_two_mul_lt_dyadicNormVar_two hc)
          (mul_pos (alphaStar_pos hc) (Real.rpow_pos_of_pos zero_lt_two _)))
      obtain ⟨C₁, hC₁_pos, hge⟩ := dyadic_variance_seq_geometric_growth hα_pos hc
        (by omega : 1 ≤ 3) hinit3 (fun n hn ↦ hW_rec n (by omega))
      refine ⟨min C₁ (1 / ((2 : ℝ) ^ cCrit) ^ 2), lt_min hC₁_pos (by positivity), fun m ↦ ?_⟩
      by_cases hm2 : m < 2
      · calc min C₁ (1 / ((2 : ℝ) ^ cCrit) ^ 2) * ((2 : ℝ) ^ cCrit) ^ m
            ≤ (1 / ((2 : ℝ) ^ cCrit) ^ 2) * ((2 : ℝ) ^ cCrit) ^ 2 := mul_le_mul (min_le_right _ _)
              (pow_le_pow_right₀ hbase_ge (by omega)) (by positivity) (by positivity)
          _ = 1 := one_div_mul_cancel (by positivity)
          _ ≤ dyadicNormVar (alphaStar c) c m := one_le_dyadicNormVar hα_pos.le c m
      · exact le_trans (mul_le_mul (min_le_left _ _) (pow_le_pow_right₀ hbase_ge (Nat.le_succ m))
          (by positivity) hC₁_pos.le) (by simpa [W] using hge (m + 1) (by omega))
  obtain ⟨C₂, hC₂_pos, hdyadic⟩ := hdyadic_all
  refine ⟨C₂ / (2 : ℝ) ^ (1 + cCrit), div_pos hC₂_pos (Real.rpow_pos_of_pos zero_lt_two _), ?_⟩
  intro T hT; let m : ℕ := Nat.log 2 T; have hm_le : 2 ^ m ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : T < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two T
  let e : Fin (2 ^ m) ↪ Fin T := leftPrefixEmb hm_le
  let H_T := longRangeHamiltonian1D α 2 (1 + c) T; let H_M := longRangeHamiltonian1D α 2 (1 + c)
    (2 ^ m); have hH_cone : ∀ K : ℕ, IsGKSMonomialConeFun (longRangeHamiltonian1D α 2 (1 + c) K) :=
    fun K ↦ by simpa using isGKSMonomialConeFun_longRangeHamiltonian1D_even hα_pos.le 1 (1 + c) K
  let H_base : (Fin T → ℝ) → ℝ := fun φ ↦ H_M (φ ∘ e)
  have hH_base_cone : IsGKSMonomialConeFun H_base := comp_embedding_cone (hH_cone _) e
  have hH_diff_cone : IsGKSMonomialConeFun (fun φ ↦ H_T φ - H_base φ) := by
    rw [show (fun φ : Fin T → ℝ ↦ H_T φ - H_base φ) =
        fun φ ↦ α * ∑ p ∈ (timePairs T).filter (fun p ↦ ¬ (p.2 : ℕ) ≤ 2 ^ m),
          |walkDisp1D φ p.1 p.2| ^ (2 : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) by
      ext φ; dsimp only [H_T, H_base, H_M]; rw [longRangeHamiltonian1D_apply,
        ← Finset.sum_filter_add_sum_filter_not (timePairs T) (fun p ↦ (p.2 : ℕ) ≤ 2 ^ m),
        mul_add, hamiltonian1D_prefix_sum hm_le]; ring]
    exact isGKSMonomialConeFun_smul hα_pos.le
      (isGKSMonomialConeFun_sum _ fun p _ ↦ quad_pair_cone c p)
  let F_M : (Fin (2 ^ m) → ℝ) → ℝ := fun ψ ↦ (walkEndpoint1D ψ) ^ 2
  have hF_M_cone : IsGKSMonomialConeFun F_M :=
    isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2
  let F_base : (Fin T → ℝ) → ℝ := fun φ ↦ F_M (φ ∘ e)
  have hF_base_cone : IsGKSMonomialConeFun F_base := comp_embedding_cone hF_M_cone e
  have hF_diff_cone :
      IsGKSMonomialConeFun (fun φ : Fin T → ℝ ↦ (walkEndpoint1D φ) ^ 2 - F_base φ) := by
    let B : (Fin T → ℝ) → ℝ :=
      fun φ ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ 2 ^ m ≤ (r : ℕ)), φ r
    have hB_cone : IsGKSMonomialConeFun B :=
      isGKSMonomialConeFun_sum _ fun r _ ↦ isGKSMonomialConeFun_proj r
    have hsplit_end : ∀ φ : Fin T → ℝ, walkEndpoint1D φ = walkEndpoint1D (φ ∘ e) + B φ := fun φ ↦ by
      rw [walkEndpoint1D_apply, walkEndpoint1D_apply,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin T ↦ (r : ℕ) < 2 ^ m),
        show Finset.univ.filter (fun r : Fin T ↦ ¬ (r : ℕ) < 2 ^ m) =
          Finset.univ.filter (fun r : Fin T ↦ 2 ^ m ≤ (r : ℕ)) by ext; simp]
      congr 1; refine Finset.sum_nbij' (fun s : Fin T ↦
          if hs : (s : ℕ) < 2 ^ m then ⟨s.1, hs⟩ else ⟨0, Nat.two_pow_pos m⟩)
        (fun r : Fin (2 ^ m) ↦ e r) (fun _ _ ↦ Finset.mem_univ _)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e, embInterval]⟩)
        (fun s hs ↦ by ext; simp [(Finset.mem_filter.mp hs).2, e, embInterval])
        (fun r _ ↦ by ext; simp [r.2, e, embInterval]) (fun s hs ↦ by
          change φ s = φ (e (if hs' : (s : ℕ) < 2 ^ m then ⟨s.1, hs'⟩ else _))
          congr 1; ext; simp [(Finset.mem_filter.mp hs).2, e, embInterval])
    rw [show (fun φ : Fin T → ℝ ↦ (walkEndpoint1D φ) ^ 2 - F_base φ) =
        fun φ ↦ 2 * (walkEndpoint1D (φ ∘ e) * B φ) + B φ ^ 2 by
      ext φ; dsimp only [F_base, F_M]; rw [hsplit_end φ]; ring]
    exact isGKSMonomialConeFun_add (isGKSMonomialConeFun_smul zero_le_two (isGKSMonomialConeFun_mul
      (comp_embedding_cone isGKSMonomialConeFun_walkEndpoint1D e) hB_cone))
      (isGKSMonomialConeFun_pow hB_cone 2)
  let μ_T := gksTiltMeasure (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) H_T
  let μ_base := gksTiltMeasure (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) H_base
  have h1 : ∫ φ, F_base φ ∂μ_T ≤ ∫ φ, (walkEndpoint1D φ) ^ 2 ∂μ_T := by
    have hnn := gksTiltMeasure_expect_nonneg (fun _ : Fin T ↦ isCompact_support_rademacherMeasure)
      (hH_cone T).isGKSConeFun hF_diff_cone.isGKSConeFun
    rw [integral_sub (integrable_gksTilt_rademacher (hH_cone T).measurable
        (by simp only [walkEndpoint1D_apply]; fun_prop))
      (integrable_gksTilt_rademacher (hH_cone T).measurable hF_base_cone.measurable)] at hnn
    linarith
  have h2 : ∫ φ, F_base φ ∂μ_base ≤ ∫ φ, F_base φ ∂μ_T := gksTiltMeasure_expect_mono
    (fun _ : Fin T ↦ isCompact_support_rademacherMeasure) hH_base_cone.isGKSConeFun
    hH_diff_cone.isGKSConeFun hF_base_cone.isGKSConeFun
  have h3 : ∫ φ, F_base φ ∂μ_base = ((2 ^ m : ℕ) : ℝ) * dyadicNormVar α c m := by
    have h_mul := integral_gksTiltMeasure_split_mul (Nat.add_sub_of_le hm_le)
      (leftPrefixEmb hm_le) (rightSuffixEmb hm_le) (splitPrefix_eq hm_le)
      (H₁ := H_M) (F₁ := F_M) (H₂ := fun _ ↦ (0 : ℝ)) (F₂ := fun _ ↦ (1 : ℝ))
      (hH_cone _).measurable hF_M_cone.measurable measurable_const measurable_const
    have hprob2 : IsProbabilityMeasure (gksTiltMeasure
        (fun _ : Fin (T - 2 ^ m) ↦ TauCeti.Probability.rademacherMeasure) (fun _ ↦ (0 : ℝ))) :=
      isProbabilityMeasure_gksTiltMeasure (fun _ ↦ isCompact_support_rademacherMeasure)
        isGKSMonomialConeFun_zero.isGKSConeFun
    have hb : (fun φ : Fin T → ℝ ↦ H_M (φ ∘ leftPrefixEmb hm_le) + 0) = H_base := by
      ext φ; simp [H_base, e]
    simp only [hb, mul_one, integral_const, probReal_univ, one_smul] at h_mul
    rw [h_mul, dyadicNormVar_def, longRangeWalkMeasure1D_def]
    have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [F_M, H_M]; field_simp
  have hdyadic_scaled : C₂ * ((2 ^ m : ℕ) : ℝ) ^ (1 + cCrit) ≤
      ((2 ^ m : ℕ) : ℝ) * dyadicNormVar α c m := by
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hrpow : ((2 ^ m : ℕ) : ℝ) ^ (1 + cCrit) = ((2 ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ cCrit) ^ m := by
      rw [Real.rpow_add h2m_pos, Real.rpow_one, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ cCrit) m, ← Real.rpow_mul zero_le_two, mul_comm (m : ℝ)]
    rw [hrpow, ← mul_assoc, mul_comm C₂, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdyadic m) h2m_pos.le
  have hT_compare : C₂ / (2 : ℝ) ^ (1 + cCrit) * (T : ℝ) ^ (1 + cCrit) ≤
      C₂ * ((2 ^ m : ℕ) : ℝ) ^ (1 + cCrit) := by
    have hT_half : (T : ℝ) / 2 ≤ ((2 ^ m : ℕ) : ℝ) := by
      have : (T : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast (show T ≤ 2 * 2 ^ m by have h := Nat.le_of_lt hm_lt; rwa [pow_succ'] at h)
      linarith
    have hrpow_le := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (T : ℝ) / 2) hT_half
      (by linarith [cCrit_mem_Ioo.1] : (0 : ℝ) ≤ 1 + cCrit)
    rw [Real.div_rpow (Nat.cast_nonneg T) zero_le_two _] at hrpow_le
    exact le_trans (by ring_nf; rfl) (mul_le_mul_of_nonneg_left hrpow_le hC₂_pos.le)
  rw [longRangeWalkMeasure1D_def]
  exact le_trans hT_compare (le_trans hdyadic_scaled (le_trans h3.ge (le_trans h2 h1)))

/-- **One-dimensional quadratic superdiffusive lower bound**: for every `c ∈ (0, cCrit)`, there
exists `C > 0` holding uniformly for all `alphaStar c ≤ α` and `T ≥ 1` such that
`C * T ^ (1 + cCrit) ≤ E[(walkEndpoint1D φ) ^ 2]` under `longRangeWalkMeasure1D` with quadratic
parameters `(2, 1 + c)`. -/
theorem long_range_superdiffusive_behavior_1d_quad {c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) :
    ∃ C > 0, ∀ {α : ℝ}, alphaStar c ≤ α → ∀ T : ℕ, 1 ≤ T → C * (T : ℝ) ^ (1 + cCrit) ≤
      ∫ φ, (walkEndpoint1D φ) ^ 2
        ∂longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure α 2 (1 + c) T := by
  obtain ⟨C, hC_pos, hbase⟩ := long_range_superdiffusive_behavior_1d_quad_at hc le_rfl
  refine ⟨C, hC_pos, fun {α} hα T hT ↦ (hbase T hT).trans ?_⟩
  have hα₀ : 0 ≤ alphaStar c := (alphaStar_pos hc).le
  have hdiff : 0 ≤ α - alphaStar c := sub_nonneg.mpr hα
  have hH₁ : IsGKSMonomialConeFun (longRangeHamiltonian1D (alphaStar c) 2 (1 + c) T) := by
    simpa using isGKSMonomialConeFun_longRangeHamiltonian1D_even hα₀ 1 (1 + c) T
  have hHdiff : IsGKSMonomialConeFun
      (fun φ ↦ longRangeHamiltonian1D α 2 (1 + c) T φ -
        longRangeHamiltonian1D (alphaStar c) 2 (1 + c) T φ) := by
    have heq : (fun φ ↦ longRangeHamiltonian1D α 2 (1 + c) T φ -
          longRangeHamiltonian1D (alphaStar c) 2 (1 + c) T φ) =
        longRangeHamiltonian1D (α - alphaStar c) 2 (1 + c) T := by
      ext φ; simp only [longRangeHamiltonian1D_apply]; ring
    rw [heq]
    simpa using isGKSMonomialConeFun_longRangeHamiltonian1D_even hdiff 1 (1 + c) T
  rw [longRangeWalkMeasure1D_def, longRangeWalkMeasure1D_def]
  exact gksTiltMeasure_expect_mono (fun _ ↦ isCompact_support_rademacherMeasure)
    hH₁.isGKSConeFun hHdiff.isGKSConeFun
    (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2).isGKSConeFun

/-- **Superdiffusive behavior for long-range self-repelling simple random walks**: for every
dimension `1 ≤ d`, even interaction exponent `γ = 2 * k` (`1 ≤ k`), and decay offset
`c ∈ (0, cCrit)` (`ξ = k + c`), there exists `C > 0` holding uniformly for all `alphaStar c ≤ α`
and `T ≥ 1` such that `C * T ^ (1 + cCrit) ≤ E[‖x_T‖ ^ 2]` under
`longRangeWalkMeasure TauCeti.Probability.rademacherMeasure`. -/
theorem long_range_superdiffusive_behavior_srw {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) :
    ∃ C > 0, ∀ {α : ℝ}, alphaStar c ≤ α → ∀ T : ℕ, 1 ≤ T → C * (T : ℝ) ^ (1 + cCrit) ≤
      ∫ φ, ‖walkEndpoint φ‖ ^ 2
        ∂longRangeWalkMeasure TauCeti.Probability.rademacherMeasure α ((2 * k : ℕ) : ℝ)
          ((k : ℝ) + c) T d := by
  obtain ⟨C₀, hC₀_pos, h1d⟩ := long_range_superdiffusive_behavior_1d_quad hc
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨(d : ℝ) * C₀, mul_pos hd_pos hC₀_pos, fun {α} hα T hT ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le (alphaStar_pos hc) hα
  have h1 := mul_le_mul_of_nonneg_left ((h1d hα T hT).trans (gamma_two_suffices hk hα_pos.le c T))
    hd_pos.le
  linarith [oneDim_suffices_longRange isCompact_support_rademacherMeasure hα_pos.le k ((k : ℝ) + c)
    T d]

end Papers.arxiv_2602_14497
