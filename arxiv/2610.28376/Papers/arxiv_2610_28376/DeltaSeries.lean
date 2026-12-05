module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.ColouringSpace

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Step-Size Sequence $\delta_k$, Tail Sums $\Delta_k$, and Cauchy Limits in $\mathcal{M}$

This module defines the rapidly decaying modification-length sequence
$\delta_0 = 1$, $\delta_k = 10^{-10^k}$ ($k \ge 1$) and its tail sums
$\Delta_k = \sum_{i = k}^{\infty} \delta_i$, establishes their summability and decay estimates
($\Delta_{k+1} < \delta_k / 400$ and $\Delta_k \to 0$), and proves the generic Cauchy convergence
and $d_{\mathbb{R}}$-limit distance bound in `ColouringSpace` ($\mathcal{M}$) under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».deltaSeq`: the step-size sequence $\delta_k$.
- `Papers.«arxiv-2610.28376».deltaTail`: the tail sum $\Delta_k = \sum_{i=k}^{\infty} \delta_i$.
- `Papers.«arxiv-2610.28376».deltaSeq_succ_le_div_400`,
  `Papers.«arxiv-2610.28376».deltaTail_succ_lt_div_400`,
  `Papers.«arxiv-2610.28376».deltaTail_succ_le_deltaSeq_div_100`,
  `Papers.«arxiv-2610.28376».tendsto_deltaTail_zero`: decay and convergence estimates for
  $\delta_k$ and $\Delta_k$.
- `Papers.«arxiv-2610.28376».distReal_le_of_step_le`,
  `Papers.«arxiv-2610.28376».distReal_le_deltaTail_of_step_le`: telescoping $d_{\mathbb{R}}$
  estimates for step-bounded colouring sequences.
- `Papers.«arxiv-2610.28376».cauchySeq_of_distReal_step_le`,
  `Papers.«arxiv-2610.28376».exists_limit_of_distReal_step_le`,
  `Papers.«arxiv-2610.28376».exists_measurable_limit_of_distReal_step_le`: Cauchy convergence in
  `ColouringSpace` and existence of a measurable limit colouring $g_{\mathrm{lim}}$ with
  $d_{\mathbb{R}}(g_{\mathrm{lim}}, f_k) \le \Delta_{k+1}$.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsections 4.6–4.8
  (`def:constr-0-1`, `lem:well-def`, `thm:constr-0-1-works`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Step-size sequence $\delta_k$ and tail sums $\Delta_k$ -/

/-- Step-size sequence $\delta_0 = 1$ and $\delta_k = 10^{-10^k}$ for $k \ge 1$. -/
noncomputable def deltaSeq (k : ℕ) : ℝ :=
  if k = 0 then 1 else (1 / 10 : ℝ) ^ (10 ^ k)

theorem deltaSeq_def (k : ℕ) :
    deltaSeq k = if k = 0 then 1 else (1 / 10 : ℝ) ^ (10 ^ k) := by
  rfl

@[simp]
theorem deltaSeq_zero : deltaSeq 0 = 1 := by
  simp [deltaSeq]

theorem deltaSeq_succ (k : ℕ) : deltaSeq (k + 1) = (1 / 10 : ℝ) ^ (10 ^ (k + 1)) := by
  simp [deltaSeq]

theorem deltaSeq_of_pos {k : ℕ} (hk : 0 < k) : deltaSeq k = (1 / 10 : ℝ) ^ (10 ^ k) := by
  simp [deltaSeq, hk.ne']

theorem deltaSeq_pos (k : ℕ) : 0 < deltaSeq k := by
  rw [deltaSeq]
  split_ifs <;> positivity

theorem deltaSeq_nonneg (k : ℕ) : 0 ≤ deltaSeq k :=
  (deltaSeq_pos k).le

theorem deltaSeq_le_one (k : ℕ) : deltaSeq k ≤ 1 := by
  rw [deltaSeq]
  split_ifs
  · exact le_rfl
  · exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Strong step decay: $\delta_{k+1} \le 10^{-10} \delta_k$ for every $k \ge 0$. -/
theorem deltaSeq_succ_le_pow_ten_mul (k : ℕ) :
    deltaSeq (k + 1) ≤ (1 / 10 : ℝ) ^ 10 * deltaSeq k := by
  cases k with
  | zero =>
    rw [deltaSeq_succ, deltaSeq_zero, mul_one]
    norm_num
  | succ k =>
    rw [deltaSeq_succ, deltaSeq_succ]
    have h10 : 10 ≤ 10 ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.succ_le_succ (Nat.zero_le k))
    have hexp : 10 ^ (k + 1) + 10 ≤ 10 ^ (k + 1 + 1) := by
      calc 10 ^ (k + 1) + 10
          ≤ 10 ^ (k + 1) + 9 * 10 ^ (k + 1) := by omega
        _ = 10 * 10 ^ (k + 1) := by ring
        _ = 10 ^ (k + 1 + 1) := (pow_succ' 10 (k + 1)).symm
    calc (1 / 10 : ℝ) ^ (10 ^ (k + 1 + 1))
        ≤ (1 / 10 : ℝ) ^ (10 ^ (k + 1) + 10) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      _ = (1 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ) ^ (10 ^ (k + 1)) := by
          rw [pow_add, mul_comm]

/-- Rapid step decay $\delta_{k+1} < \delta_k / 400$ for every $k \ge 0$. -/
theorem deltaSeq_succ_le_div_400 (k : ℕ) : deltaSeq (k + 1) < deltaSeq k / 400 := by
  have hk := deltaSeq_pos k
  have h1 := deltaSeq_succ_le_pow_ten_mul k
  have hlt : (1 / 10 : ℝ) ^ 10 * deltaSeq k < deltaSeq k / 400 := by
    have hcoeff : (1 / 10 : ℝ) ^ 10 < 1 / 400 := by norm_num
    nlinarith
  exact lt_of_le_of_lt h1 hlt

theorem deltaSeq_succ_lt (k : ℕ) : deltaSeq (k + 1) < deltaSeq k :=
  (deltaSeq_succ_le_div_400 k).trans (by linarith [deltaSeq_pos k])

theorem deltaSeq_antitone : Antitone deltaSeq :=
  antitone_nat_of_succ_le fun k ↦ (deltaSeq_succ_lt k).le

/-- Geometric domination of shifted step sizes: $\delta_{k+1+i} \le 10^{-i} \delta_{k+1}$. -/
theorem deltaSeq_add_le_geom (k i : ℕ) :
    deltaSeq (k + 1 + i) ≤ deltaSeq (k + 1) * (1 / 10 : ℝ) ^ i := by
  rw [Nat.add_right_comm k 1 i, deltaSeq_succ, deltaSeq_succ, ← pow_add]
  have hexp : 10 ^ (k + 1) + i ≤ 10 ^ (k + i + 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hpos : 1 ≤ 10 ^ (k + i + 1) := Nat.one_le_pow _ _ (by decide)
      calc 10 ^ (k + 1) + (i + 1)
          ≤ 10 ^ (k + i + 1) + 1 := by omega
        _ ≤ 10 * 10 ^ (k + i + 1) := by omega
        _ = 10 ^ (k + i + 1 + 1) := (pow_succ' 10 (k + i + 1)).symm
        _ = 10 ^ (k + (i + 1) + 1) := by rw [Nat.add_assoc k i 1]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp

theorem summable_deltaSeq : Summable deltaSeq := by
  have hgeom : Summable (fun i : ℕ ↦ deltaSeq 1 * (1 / 10 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (r := (1 / 10 : ℝ))
      (by norm_num) (by norm_num)).mul_left (deltaSeq 1)
  have h1 : Summable (fun i : ℕ ↦ deltaSeq (1 + i)) := by
    refine Summable.of_nonneg_of_le (fun i ↦ deltaSeq_nonneg _) (fun i ↦ ?_) hgeom
    rw [← Nat.zero_add 1]
    exact deltaSeq_add_le_geom 0 i
  have h2 : Summable (fun i : ℕ ↦ deltaSeq (i + 1)) := by
    simpa [Nat.add_comm] using h1
  exact (summable_nat_add_iff 1).mp h2

theorem summable_deltaSeq_shift (k : ℕ) : Summable (fun i : ℕ ↦ deltaSeq (k + i)) := by
  simpa [Nat.add_comm] using (summable_nat_add_iff k).mpr summable_deltaSeq

/-- Tail sum $\Delta_k := \sum_{i = k}^{\infty} \delta_i$. -/
noncomputable def deltaTail (k : ℕ) : ℝ :=
  ∑' i : ℕ, deltaSeq (k + i)

theorem deltaTail_def (k : ℕ) : deltaTail k = ∑' i : ℕ, deltaSeq (k + i) := by
  rfl

theorem deltaTail_eq_add_succ (k : ℕ) : deltaTail k = deltaSeq k + deltaTail (k + 1) := by
  rw [deltaTail, (summable_deltaSeq_shift k).tsum_eq_zero_add, add_zero, deltaTail]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [Nat.add_right_comm k 1 i, Nat.add_assoc]

theorem deltaTail_nonneg (k : ℕ) : 0 ≤ deltaTail k :=
  tsum_nonneg fun i ↦ deltaSeq_nonneg (k + i)

theorem deltaTail_pos (k : ℕ) : 0 < deltaTail k := by
  rw [deltaTail_eq_add_succ]
  exact add_pos_of_pos_of_nonneg (deltaSeq_pos k) (deltaTail_nonneg (k + 1))

theorem deltaSeq_lt_deltaTail (k : ℕ) : deltaSeq k < deltaTail k := by
  rw [deltaTail_eq_add_succ]
  exact lt_add_of_pos_right _ (deltaTail_pos (k + 1))

theorem deltaTail_succ_lt_deltaTail (k : ℕ) : deltaTail (k + 1) < deltaTail k := by
  conv_rhs => rw [deltaTail_eq_add_succ]
  exact lt_add_of_pos_left _ (deltaSeq_pos k)

theorem deltaTail_antitone : Antitone deltaTail :=
  antitone_nat_of_succ_le fun k ↦ (deltaTail_succ_lt_deltaTail k).le

/-- Sharp geometric bound $\Delta_{k+1} \le \frac{10}{9}\,\delta_{k+1}$. -/
theorem deltaTail_succ_le_ten_ninths_mul (k : ℕ) :
    deltaTail (k + 1) ≤ (10 / 9 : ℝ) * deltaSeq (k + 1) := by
  have hgeom : Summable (fun i : ℕ ↦ deltaSeq (k + 1) * (1 / 10 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (r := (1 / 10 : ℝ))
      (by norm_num) (by norm_num)).mul_left (deltaSeq (k + 1))
  have hle : deltaTail (k + 1) ≤ ∑' i : ℕ, deltaSeq (k + 1) * (1 / 10 : ℝ) ^ i :=
    (summable_deltaSeq_shift (k + 1)).tsum_le_tsum (deltaSeq_add_le_geom k) hgeom
  calc deltaTail (k + 1)
      ≤ deltaSeq (k + 1) * ∑' i : ℕ, (1 / 10 : ℝ) ^ i := hle.trans_eq tsum_mul_left
    _ = deltaSeq (k + 1) * (1 - (1 / 10 : ℝ))⁻¹ := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (10 / 9 : ℝ) * deltaSeq (k + 1) := by norm_num; ring

theorem deltaTail_lt_ten_mul_deltaSeq (k : ℕ) :
    deltaTail (k + 1) < 10 * deltaSeq (k + 1) := by
  have h := deltaTail_succ_le_ten_ninths_mul k
  have hd := deltaSeq_pos (k + 1)
  linarith

theorem deltaTail_succ_lt_two_mul_deltaSeq (k : ℕ) :
    deltaTail (k + 1) < 2 * deltaSeq (k + 1) := by
  have h := deltaTail_succ_le_ten_ninths_mul k
  have hd := deltaSeq_pos (k + 1)
  linarith

theorem deltaTail_succ_lt_pow_pred (k : ℕ) :
    deltaTail (k + 1) < (1 / 10 : ℝ) ^ (10 ^ (k + 1) - 1) := by
  have h1 : deltaTail (k + 1) < 10 * deltaSeq (k + 1) := deltaTail_lt_ten_mul_deltaSeq k
  have hpos : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have heq : 10 * deltaSeq (k + 1) = (1 / 10 : ℝ) ^ (10 ^ (k + 1) - 1) := by
    rw [deltaSeq_succ]
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    ring
  exact h1.trans_eq heq

theorem deltaTail_succ_lt_div_400 (k : ℕ) : deltaTail (k + 1) < deltaSeq k / 400 := by
  have h1 := deltaTail_succ_le_ten_ninths_mul k
  have h2 := deltaSeq_succ_le_pow_ten_mul k
  have hk := deltaSeq_pos k
  calc deltaTail (k + 1)
      ≤ (10 / 9 : ℝ) * ((1 / 10 : ℝ) ^ 10 * deltaSeq k) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ < deltaSeq k / 400 := by nlinarith

theorem deltaTail_succ_le_deltaSeq_div_100 (k : ℕ) :
    deltaTail (k + 1) ≤ deltaSeq k / 100 := by
  have h := deltaTail_succ_lt_div_400 k
  have hk := deltaSeq_pos k
  linarith

theorem tendsto_deltaTail_zero : Tendsto deltaTail atTop (𝓝 0) := by
  have h : deltaTail = fun k ↦ ∑' i : ℕ, deltaSeq (i + k) := by
    ext k
    rw [deltaTail_def]
    exact tsum_congr fun i ↦ by rw [Nat.add_comm]
  rw [h]
  exact tendsto_sum_nat_add deltaSeq

theorem sum_Ico_deltaSeq_le_deltaTail (k l : ℕ) :
    ∑ i ∈ Finset.Ico k l, deltaSeq (i + 1) ≤ deltaTail (k + 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have heq : (∑ x ∈ Finset.range (l - k), deltaSeq (k + x + 1)) =
      ∑ x ∈ Finset.range (l - k), deltaSeq (k + 1 + x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Nat.add_right_comm]
  rw [heq, deltaTail]
  exact (summable_deltaSeq_shift (k + 1)).sum_le_tsum (Finset.range (l - k))
    fun _ _ ↦ deltaSeq_nonneg _

/-! ### Generic Cauchy convergence and limit distance bound in `ColouringSpace` -/

/-- Almost-everywhere congruence of the global disagreement measure `distReal`. -/
theorem distReal_congr_ae {f₁ f₂ g₁ g₂ : ℝ → Colour}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    distReal f₁ g₁ = distReal f₂ g₂ := by
  rw [distReal_def, distReal_def]
  refine measure_congr ?_
  filter_upwards [hf, hg] with x hfx hgx
  simp [hfx, hgx]

/-- Telescoping $d_{\mathbb{R}}$ bound for a sequence with step differences bounded by
$\delta_{i+1}$. -/
theorem distReal_le_of_step_le {f : ℕ → (ℝ → Colour)}
    (hstep : ∀ i : ℕ, distReal (f (i + 1)) (f i) ≤ ENNReal.ofReal (deltaSeq (i + 1)))
    {k l : ℕ} (hkl : k ≤ l) :
    distReal (f k) (f l) ≤ ENNReal.ofReal (∑ i ∈ Finset.Ico k l, deltaSeq (i + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero => simp
  | succ d ih =>
    have hkd : k ≤ k + d := Nat.le_add_right k d
    have hstep_d : distReal (f (k + d)) (f (k + (d + 1))) ≤
        ENNReal.ofReal (deltaSeq (k + d + 1)) := by
      rw [distReal_comm, ← Nat.add_assoc]
      exact hstep (k + d)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico k (k + d), deltaSeq (i + 1) :=
      Finset.sum_nonneg fun i _ ↦ deltaSeq_nonneg (i + 1)
    calc distReal (f k) (f (k + (d + 1)))
        ≤ distReal (f k) (f (k + d)) + distReal (f (k + d)) (f (k + (d + 1))) :=
          distReal_triangle _ _ _
      _ ≤ ENNReal.ofReal (∑ i ∈ Finset.Ico k (k + d), deltaSeq (i + 1)) +
            ENNReal.ofReal (deltaSeq (k + d + 1)) :=
          add_le_add (ih hkd) hstep_d
      _ = ENNReal.ofReal ((∑ i ∈ Finset.Ico k (k + d), deltaSeq (i + 1)) +
            deltaSeq (k + d + 1)) :=
          (ENNReal.ofReal_add hsum_nn (deltaSeq_nonneg _)).symm
      _ = ENNReal.ofReal (∑ i ∈ Finset.Ico k (k + (d + 1)), deltaSeq (i + 1)) := by
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hkd]

/-- Tail $d_{\mathbb{R}}$ bound $d_{\mathbb{R}}(f_k, f_l) \le \Delta_{k+1}$ for $k \le l$. -/
theorem distReal_le_deltaTail_of_step_le {f : ℕ → (ℝ → Colour)}
    (hstep : ∀ i : ℕ, distReal (f (i + 1)) (f i) ≤ ENNReal.ofReal (deltaSeq (i + 1)))
    {k l : ℕ} (hkl : k ≤ l) :
    distReal (f k) (f l) ≤ ENNReal.ofReal (deltaTail (k + 1)) :=
  (distReal_le_of_step_le hstep hkl).trans
    (ENNReal.ofReal_le_ofReal (sum_Ico_deltaSeq_le_deltaTail k l))

/-- Metric-space distance bound $d_{\mathcal{M}}(f_k, f_l) \le \Delta_{k+1}$ for $k \le l$. -/
theorem ColouringSpace.dist_mk_le_deltaTail_of_step_le {f : ℕ → (ℝ → Colour)}
    (hf : ∀ k, NullMeasurable (f k) volume)
    (hstep : ∀ i : ℕ, distReal (f (i + 1)) (f i) ≤ ENNReal.ofReal (deltaSeq (i + 1)))
    {k l : ℕ} (hkl : k ≤ l) :
    dist (ColouringSpace.mk (f k) (hf k)) (ColouringSpace.mk (f l) (hf l)) ≤
      deltaTail (k + 1) := by
  have h1 : ENNReal.ofReal
      (dist (ColouringSpace.mk (f k) (hf k)) (ColouringSpace.mk (f l) (hf l))) ≤
      ENNReal.ofReal (deltaTail (k + 1)) := by
    calc ENNReal.ofReal
          (dist (ColouringSpace.mk (f k) (hf k)) (ColouringSpace.mk (f l) (hf l)))
        ≤ distReal (ColouringSpace.mk (f k) (hf k)) (ColouringSpace.mk (f l) (hf l)) :=
          ColouringSpace.ofReal_dist_le_distReal _ _
      _ = distReal (f k) (f l) :=
          distReal_congr_ae (ColouringSpace.coeFn_mk (f k) (hf k))
            (ColouringSpace.coeFn_mk (f l) (hf l))
      _ ≤ ENNReal.ofReal (deltaTail (k + 1)) :=
          distReal_le_deltaTail_of_step_le hstep hkl
  exact (ENNReal.ofReal_le_ofReal_iff (deltaTail_nonneg (k + 1))).mp h1

/-- Any sequence of Lebesgue measurable colourings with $d_{\mathbb{R}}(f_{k+1}, f_k) \le
\delta_{k+1}$ is a Cauchy sequence in `ColouringSpace`. -/
theorem cauchySeq_of_distReal_step_le {f : ℕ → (ℝ → Colour)}
    (hf : ∀ k, NullMeasurable (f k) volume)
    (hstep : ∀ k, distReal (f (k + 1)) (f k) ≤ ENNReal.ofReal (deltaSeq (k + 1))) :
    CauchySeq (fun k ↦ ColouringSpace.mk (f k) (hf k)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := ((tendsto_order.mp tendsto_deltaTail_zero).2 ε hε).exists
  refine ⟨N, fun k hk l hl ↦ ?_⟩
  rcases le_total k l with hkl | hlk
  · calc dist (ColouringSpace.mk (f k) (hf k)) (ColouringSpace.mk (f l) (hf l))
        ≤ deltaTail (k + 1) := ColouringSpace.dist_mk_le_deltaTail_of_step_le hf hstep hkl
      _ ≤ deltaTail N := deltaTail_antitone (by omega)
      _ < ε := hN
  · calc dist (ColouringSpace.mk (f k) (hf k)) (ColouringSpace.mk (f l) (hf l))
        = dist (ColouringSpace.mk (f l) (hf l)) (ColouringSpace.mk (f k) (hf k)) :=
          dist_comm _ _
      _ ≤ deltaTail (l + 1) := ColouringSpace.dist_mk_le_deltaTail_of_step_le hf hstep hlk
      _ ≤ deltaTail N := deltaTail_antitone (by omega)
      _ < ε := hN

/-- Existence of a limit in `ColouringSpace` with $d_{\mathbb{R}}(f_{\mathrm{lim}}, f_k) \le
\Delta_{k+1}$ for all $k \ge 0$. -/
theorem exists_limit_of_distReal_step_le {f : ℕ → (ℝ → Colour)}
    (hf : ∀ k, NullMeasurable (f k) volume)
    (hstep : ∀ k, distReal (f (k + 1)) (f k) ≤ ENNReal.ofReal (deltaSeq (k + 1))) :
    ∃ fLim : ColouringSpace,
      Tendsto (fun k ↦ ColouringSpace.mk (f k) (hf k)) atTop (𝓝 fLim) ∧
        ∀ k, distReal (fLim : ℝ → Colour) (f k) ≤ ENNReal.ofReal (deltaTail (k + 1)) := by
  let u : ℕ → ColouringSpace := fun k ↦ ColouringSpace.mk (f k) (hf k)
  obtain ⟨fLim, htend⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_distReal_step_le hf hstep)
  refine ⟨fLim, htend, fun k ↦ ?_⟩
  have htail : ∀ m ≥ k, distReal (u k) (u m) ≤ ENNReal.ofReal (deltaTail (k + 1)) := by
    intro m hkm
    calc distReal (u k) (u m)
        = distReal (f k) (f m) :=
          distReal_congr_ae (ColouringSpace.coeFn_mk (f k) (hf k))
            (ColouringSpace.coeFn_mk (f m) (hf m))
      _ ≤ ENNReal.ofReal (deltaTail (k + 1)) :=
          distReal_le_deltaTail_of_step_le hstep hkm
  have hlim := ColouringSpace.distReal_le_of_tendsto htend htail
  calc distReal (fLim : ℝ → Colour) (f k)
      = distReal (u k) fLim := by
        rw [distReal_comm]
        exact distReal_congr_ae (ColouringSpace.coeFn_mk (f k) (hf k)).symm EventuallyEq.rfl
    _ ≤ ENNReal.ofReal (deltaTail (k + 1)) := hlim

/-- Measurable-representative version of `exists_limit_of_distReal_step_le`: yields a Borel
measurable colouring $g_{\mathrm{lim}} : \mathbb{R} \to \{R, G, B\}$ such that
$f_k \to g_{\mathrm{lim}}$ in `ColouringSpace` and
$d_{\mathbb{R}}(g_{\mathrm{lim}}, f_k) \le \Delta_{k+1}$ for all $k$. -/
theorem exists_measurable_limit_of_distReal_step_le {f : ℕ → (ℝ → Colour)}
    (hf : ∀ k, NullMeasurable (f k) volume)
    (hstep : ∀ k, distReal (f (k + 1)) (f k) ≤ ENNReal.ofReal (deltaSeq (k + 1))) :
    ∃ gLim : ℝ → Colour, ∃ hgLim : Measurable gLim,
      Tendsto (fun k ↦ ColouringSpace.mk (f k) (hf k)) atTop
        (𝓝 (ColouringSpace.mk gLim hgLim.nullMeasurable)) ∧
        ∀ k, distReal gLim (f k) ≤ ENNReal.ofReal (deltaTail (k + 1)) := by
  obtain ⟨fLim, htend, hdist⟩ := exists_limit_of_distReal_step_le hf hstep
  refine ⟨(fLim : ℝ → Colour), fLim.measurable_coe, ?_, hdist⟩
  simpa [ColouringSpace.mk_coe] using htend

end Papers.arxiv_2610_28376
