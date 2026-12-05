module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09899.RangeMeasures
public import Papers.arxiv_2604_09899.TwoSimilarities.Algorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Similarity Random Moran IFS: Model Bridge and Structural Remarks

Connects the combinatorial/analytic framework `TwoSimConfig` of Section 6 to `MoranIFSFamily`
and `RandomMoranModel`, proving exact equality of `Gfunc`, `supG`, and almost sure
`upperPhiDimMeasure` with `TwoSimConfig.G`, `TwoSimConfig.M`, and the finite algorithm's
minimum, together with the Section 6 mirror symmetry remark and Section 6.3 weakly decreasing
remark.

## Main declarations

- `twoProbVec`, `validProbVecTwoEquivIoo`, `TwoSimConfig.IsStronglySeparated`,
  `TwoSimConfig.toMoranIFSFamily`, `TwoSimConfig.twoProbVecOf`: canonical embedding of a
  strongly separated `TwoSimConfig` into `MoranIFSFamily (Fin cfg.L)` and equivalence with
  `ValidProbVec 2`.
- `TwoSimConfig.maxIndex_singleWeightModel_eq_zero_iff`,
  `TwoSimConfig.Gfunc_singleWeightModel_eq`, `TwoSimConfig.singleSupG_eq_M`,
  `TwoSimConfig.iInf_singleSupG_eq_minAlgorithm`,
  `TwoSimConfig.ae_upperPhiDimMeasure_minAlgorithm`: exact bridge from `TwoSimConfig` to
  `upperPhiDimMeasure` and `sInf_{indep} a.s. dim = M(p*)`.
- `moranSwapIFSFamily`, `moranSwap_supG_eq`, `twoSimReverseConfig`: Section 6 mirror-symmetry
  remark (lines 1616–1623) swapping `(S₀, S₁)` and `(p, 1 - p)` for any `K = 2` model.
- `TwoSimWeakConfig`, `TwoSimWeakConfig.threshold`, `TwoSimWeakConfig.condIdx`,
  `TwoSimWeakConfig.condIdx_ne_succ_of_diff_eq`: Section 6.3 weakly decreasing remark
  (lines 2011–2030).

## Source correspondence

Formalizes Section 6 (`\label{sec:algorithm}`, mirror symmetry at lines 1616–1623, exact
`G_p` identification at lines 1645–1659, and the weakly decreasing remark at lines 2011–2030)
of `RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899.TwoSimilarities

open Papers.arxiv_2604_09899

/-! ### Two-element valid probability vectors and `MoranIFSFamily` embedding -/

section Bridge

/-- Canonical valid probability vector `![p, 1 - p]` in `ValidProbVec 2` for `p ∈ (0, 1)`. -/
def twoProbVec (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : ValidProbVec 2 :=
  ⟨fun i ↦ if (i : ℕ) = 0 then p else 1 - p,
    ⟨fun i ↦ by fin_cases i <;> [exact hp.1; exact sub_pos.mpr hp.2],
      by simp [Fin.sum_univ_two]⟩⟩

lemma twoProbVec_apply {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (i : Fin 2) :
    (twoProbVec p hp).1 i = if (i : ℕ) = 0 then p else 1 - p := by
  dsimp [twoProbVec]

@[simp]
lemma twoProbVec_zero {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : (twoProbVec p hp).1 0 = p := by
  rw [twoProbVec_apply]; simp

@[simp]
lemma twoProbVec_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : (twoProbVec p hp).1 1 = 1 - p := by
  rw [twoProbVec_apply]; simp

/-- Bijection between `ValidProbVec 2` and `Ioo (0 : ℝ) 1`: `q ↦ q 0`. -/
def validProbVecTwoEquivIoo : ValidProbVec 2 ≃ Ioo (0 : ℝ) 1 where
  toFun q := ⟨q.1 0, q.2.1 0, by have := q.2.2; rw [Fin.sum_univ_two] at this; linarith [q.2.1 1]⟩
  invFun p := twoProbVec p.1 p.2
  left_inv q := by
    ext i; fin_cases i
    · rfl
    · have := q.2.2; rw [Fin.sum_univ_two] at this; dsimp [twoProbVec]; linarith
  right_inv _ := by ext; rfl

namespace TwoSimConfig

variable (cfg : TwoSimConfig)

/-- Strong separation condition `a ^ (α i) + a ^ (β i) < 1` for every `i : Fin L`, ensuring
the two child images `[0, a^(α i)]` and `[1 - a^(β i), 1]` in `[0, 1]` are separated by a
positive uniform gap `τ`. -/
def IsStronglySeparated : Prop :=
  ∀ i : Fin cfg.L, cfg.a ^ cfg.α i + cfg.a ^ cfg.β i < 1

@[simp, grind =]
lemma isStronglySeparated_iff :
    cfg.IsStronglySeparated ↔ ∀ i : Fin cfg.L, cfg.a ^ cfg.α i + cfg.a ^ cfg.β i < 1 :=
  Iff.rfl

/-- Canonical `MoranIFSFamily (Fin cfg.L)` attached to a strongly separated `TwoSimConfig`:
for each `i : Fin cfg.L`, child `0` is `x ↦ a ^ (α i) * x` and child `1` is
`x ↦ a ^ (β i) * x + (1 - a ^ (β i))`, with law `Q = ∑ i, ENNReal.ofReal (π i) • dirac i`. -/
noncomputable def toMoranIFSFamily (hsep : cfg.IsStronglySeparated) : MoranIFSFamily (Fin cfg.L) :=
  let _ : Nonempty (Fin cfg.L) := ⟨⟨0, cfg.hL⟩⟩
  let ratios : Fin cfg.L × Fin 2 → ℝ := fun q ↦
    if q.2 = 0 then cfg.a ^ cfg.α q.1 else cfg.a ^ cfg.β q.1
  let A₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ratios
  let sums : Fin cfg.L → ℝ := fun i ↦ cfg.a ^ cfg.α i + cfg.a ^ cfg.β i
  let B₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty sums
  let τ₀ : ℝ := (1 - B₀) / 2
  have hrat_pos : ∀ q : Fin cfg.L × Fin 2, 0 < ratios q := fun q ↦ by
    dsimp [ratios]; split_ifs <;> exact Real.rpow_pos_of_pos cfg.ha_pos _
  have hA_pos : 0 < A₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ hrat_pos q
  have hsum_lt : ∀ i : Fin cfg.L, sums i < 1 := hsep
  have hB_lt : B₀ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hsum_lt i
  have hKA_le_B : (2 : ℝ) * A₀ ≤ B₀ := by
    let i₀ : Fin cfg.L := ⟨0, cfg.hL⟩
    have h1 : A₀ ≤ cfg.a ^ cfg.α i₀ := Finset.inf'_le ratios (Finset.mem_univ (i₀, 0))
    have h2 : A₀ ≤ cfg.a ^ cfg.β i₀ := Finset.inf'_le ratios (Finset.mem_univ (i₀, 1))
    have h3 : sums i₀ ≤ B₀ := Finset.le_sup' sums (Finset.mem_univ i₀)
    dsimp [sums] at h3; linarith
  { K := 2
    two_le_K := le_rfl
    A := A₀
    B := B₀
    τ := τ₀
    A_pos := hA_pos
    K_mul_A_le_B := by norm_num; exact hKA_le_B
    B_lt_one := hB_lt
    τ_pos := half_pos (sub_pos.mpr hB_lt)
    τ_le := le_rfl
    ifs := fun i j ↦
      if j = 0 then
        { ratio := cfg.a ^ cfg.α i
          offset := 0
          sign := 1
          ratio_pos := Real.rpow_pos_of_pos cfg.ha_pos _
          sign_eq := Or.inl rfl
          mapsTo_unit := fun _ ⟨hx0, hx1⟩ ↦ by
            have ha := Real.rpow_pos_of_pos cfg.ha_pos (cfg.α i)
            have hb := Real.rpow_pos_of_pos cfg.ha_pos (cfg.β i)
            have hle := (hsep i).le
            simp only [one_mul, add_zero, mem_Icc]
            exact ⟨mul_nonneg ha.le hx0, mul_le_of_le_one_left hx0 (by linarith) |>.trans hx1⟩ }
      else
        { ratio := cfg.a ^ cfg.β i
          offset := 1 - cfg.a ^ cfg.β i
          sign := 1
          ratio_pos := Real.rpow_pos_of_pos cfg.ha_pos _
          sign_eq := Or.inl rfl
          mapsTo_unit := fun _ ⟨hx0, hx1⟩ ↦ by
            have ha := Real.rpow_pos_of_pos cfg.ha_pos (cfg.α i)
            have hb := Real.rpow_pos_of_pos cfg.ha_pos (cfg.β i)
            have hle := (hsep i).le
            simp only [one_mul, mem_Icc]
            constructor <;> nlinarith }
    measurable_ratio := fun _ ↦ measurable_of_finite _
    measurable_offset := fun _ ↦ measurable_of_finite _
    measurable_sign := fun _ ↦ measurable_of_finite _
    A_le_ratio := fun i j ↦ by
      fin_cases j
      · exact Finset.inf'_le ratios (Finset.mem_univ (i, 0))
      · exact Finset.inf'_le ratios (Finset.mem_univ (i, 1))
    sum_ratio_le_B := fun i ↦ by
      rw [Fin.sum_univ_two]
      exact Finset.le_sup' sums (Finset.mem_univ i)
    separated := fun i j k hjk x hx y hy ↦ by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · have hB_i : cfg.a ^ cfg.α i + cfg.a ^ cfg.β i ≤ B₀ :=
          Finset.le_sup' sums (Finset.mem_univ i)
        have hx1 : cfg.a ^ cfg.α i * x ≤ cfg.a ^ cfg.α i :=
          mul_le_of_le_one_right (Real.rpow_pos_of_pos cfg.ha_pos _).le hx.2
        have hy0 : 1 - cfg.a ^ cfg.β i ≤ cfg.a ^ cfg.β i * y + (1 - cfg.a ^ cfg.β i) := by
          nlinarith [hy.1, Real.rpow_pos_of_pos cfg.ha_pos (cfg.β i)]
        have hgap : τ₀ ≤ (cfg.a ^ cfg.β i * y + (1 - cfg.a ^ cfg.β i)) - cfg.a ^ cfg.α i * x := by
          have : τ₀ ≤ 1 - B₀ := half_le_self (sub_pos.mpr hB_lt).le
          linarith
        have hdist : dist (cfg.a ^ cfg.α i * x) (cfg.a ^ cfg.β i * y + (1 - cfg.a ^ cfg.β i)) =
            |(cfg.a ^ cfg.β i * y + (1 - cfg.a ^ cfg.β i)) - cfg.a ^ cfg.α i * x| := by
          rw [Real.dist_eq, abs_sub_comm]
        change τ₀ ≤ dist (1 * (cfg.a ^ cfg.α i) * x + 0)
            (1 * (cfg.a ^ cfg.β i) * y + (1 - cfg.a ^ cfg.β i))
        rw [one_mul, one_mul, add_zero, hdist]
        exact hgap.trans (le_abs_self _)
      · have hB_i : cfg.a ^ cfg.α i + cfg.a ^ cfg.β i ≤ B₀ :=
          Finset.le_sup' sums (Finset.mem_univ i)
        have hy1 : cfg.a ^ cfg.α i * y ≤ cfg.a ^ cfg.α i :=
          mul_le_of_le_one_right (Real.rpow_pos_of_pos cfg.ha_pos _).le hy.2
        have hx0 : 1 - cfg.a ^ cfg.β i ≤ cfg.a ^ cfg.β i * x + (1 - cfg.a ^ cfg.β i) := by
          nlinarith [hx.1, Real.rpow_pos_of_pos cfg.ha_pos (cfg.β i)]
        have hgap : τ₀ ≤ (cfg.a ^ cfg.β i * x + (1 - cfg.a ^ cfg.β i)) - cfg.a ^ cfg.α i * y := by
          have : τ₀ ≤ 1 - B₀ := half_le_self (sub_pos.mpr hB_lt).le
          linarith
        have hdist : dist (cfg.a ^ cfg.β i * x + (1 - cfg.a ^ cfg.β i)) (cfg.a ^ cfg.α i * y) =
            |(cfg.a ^ cfg.β i * x + (1 - cfg.a ^ cfg.β i)) - cfg.a ^ cfg.α i * y| :=
          Real.dist_eq _ _
        change τ₀ ≤ dist (1 * (cfg.a ^ cfg.β i) * x + (1 - cfg.a ^ cfg.β i))
            (1 * (cfg.a ^ cfg.α i) * y + 0)
        rw [one_mul, one_mul, add_zero, hdist]
        exact hgap.trans (le_abs_self _)
      · exact absurd rfl hjk
    Q := ∑ i : Fin cfg.L, ENNReal.ofReal (cfg.π i) • Measure.dirac i
    isProb_Q := ⟨by
      have hU : (∑ i : Fin cfg.L, ENNReal.ofReal (cfg.π i) • Measure.dirac i) Set.univ =
          ∑ i : Fin cfg.L, ENNReal.ofReal (cfg.π i) := by
        simp [Measure.dirac_apply_of_mem (Set.mem_univ _)]
      rw [hU, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (cfg.hπ_pos i).le), cfg.hπ_sum,
        ENNReal.ofReal_one]⟩ }

lemma toMoranIFSFamily_K (hsep : cfg.IsStronglySeparated) :
    (cfg.toMoranIFSFamily hsep).K = 2 := by
  dsimp [toMoranIFSFamily]

lemma toMoranIFSFamily_ratio_zero (hsep : cfg.IsStronglySeparated) (i : Fin cfg.L) :
    (cfg.toMoranIFSFamily hsep).ratio i ⟨0, by rw [toMoranIFSFamily_K]; decide⟩ =
      cfg.a ^ cfg.α i := by
  rw [MoranIFSFamily.ratio_def]
  dsimp [toMoranIFSFamily]

lemma toMoranIFSFamily_ratio_one (hsep : cfg.IsStronglySeparated) (i : Fin cfg.L) :
    (cfg.toMoranIFSFamily hsep).ratio i ⟨1, by rw [toMoranIFSFamily_K]; decide⟩ =
      cfg.a ^ cfg.β i := by
  rw [MoranIFSFamily.ratio_def]
  dsimp [toMoranIFSFamily]

lemma toMoranIFSFamily_ratio_of_val (hsep : cfg.IsStronglySeparated) (i : Fin cfg.L)
    (j : Fin (cfg.toMoranIFSFamily hsep).K) :
    (cfg.toMoranIFSFamily hsep).ratio i j =
      if (j : ℕ) = 0 then cfg.a ^ cfg.α i else cfg.a ^ cfg.β i := by
  have hj2 : (j : ℕ) < 2 := lt_of_lt_of_eq j.isLt (cfg.toMoranIFSFamily_K hsep)
  interval_cases hj : (j : ℕ)
  · have hj0 : j = ⟨0, by rw [toMoranIFSFamily_K]; decide⟩ := Fin.ext hj
    rw [hj0]; simp [toMoranIFSFamily_ratio_zero]
  · have hj1 : j = ⟨1, by rw [toMoranIFSFamily_K]; decide⟩ := Fin.ext hj
    rw [hj1]; simp [toMoranIFSFamily_ratio_one]

/-- Probability vector `(p, 1 - p)` on `Fin (cfg.toMoranIFSFamily hsep).K`. -/
def twoProbVecOf (hsep : cfg.IsStronglySeparated) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ValidProbVec (cfg.toMoranIFSFamily hsep).K :=
  ⟨fun i ↦ if (i : ℕ) = 0 then p else 1 - p,
    ⟨fun i ↦ by
      by_cases hi : (i : ℕ) = 0
      · simp [hi, hp.1]
      · simp [hi, hp.2], by
      let he : Fin (cfg.toMoranIFSFamily hsep).K ≃ Fin 2 :=
        (Fin.castOrderIso (cfg.toMoranIFSFamily_K hsep)).toEquiv
      rw [← Equiv.sum_comp he.symm, Fin.sum_univ_two]
      have h0 : ((he.symm 0 : Fin (cfg.toMoranIFSFamily hsep).K) : ℕ) = 0 := by
        dsimp [he]; simp
      have h1 : ((he.symm 1 : Fin (cfg.toMoranIFSFamily hsep).K) : ℕ) = 1 := by
        dsimp [he]; simp
      simp [h0, h1]⟩⟩

lemma twoProbVecOf_apply (hsep : cfg.IsStronglySeparated) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (i : Fin (cfg.toMoranIFSFamily hsep).K) :
    (cfg.twoProbVecOf hsep p hp).1 i = if (i : ℕ) = 0 then p else 1 - p := by
  dsimp [twoProbVecOf]

lemma toMoranIFSFamily_Q_real_singleton (hsep : cfg.IsStronglySeparated) (i : Fin cfg.L) :
    (cfg.toMoranIFSFamily hsep).Q.real {i} = cfg.π i := by
  have hQ : (cfg.toMoranIFSFamily hsep).Q {i} = ENNReal.ofReal (cfg.π i) := by
    dsimp [toMoranIFSFamily]
    rw [sum_apply]
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply]
  rw [measureReal_def, hQ, ENNReal.toReal_ofReal (cfg.hπ_pos i).le]

lemma toMoranIFSFamily_Q_singleton_pos (hsep : cfg.IsStronglySeparated) (i : Fin cfg.L) :
    0 < (cfg.toMoranIFSFamily hsep).Q {i} := by
  have h : (cfg.toMoranIFSFamily hsep).Q.real {i} = cfg.π i :=
    cfg.toMoranIFSFamily_Q_real_singleton hsep i
  rw [measureReal_def] at h
  by_contra h0; push Not at h0
  have hzero : (cfg.toMoranIFSFamily hsep).Q {i} = 0 := le_antisymm h0 zero_le
  rw [hzero, ENNReal.toReal_zero] at h
  linarith [cfg.hπ_pos i]

lemma integral_toMoranIFSFamily_Q (hsep : cfg.IsStronglySeparated) (g : Fin cfg.L → ℝ) :
    ∫ i, g i ∂(cfg.toMoranIFSFamily hsep).Q = ∑ i : Fin cfg.L, cfg.π i * g i := by
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, cfg.toMoranIFSFamily_Q_real_singleton hsep i]

lemma naturalWeight_toMoranIFSFamily (hsep : cfg.IsStronglySeparated) (i : Fin cfg.L) :
    let F := cfg.toMoranIFSFamily hsep
    let D := hausdorffDimParam F
    let i0 : Fin F.K := ⟨0, F.K_pos⟩
    naturalWeight F i i0 =
      (cfg.a ^ cfg.α i) ^ D / ((cfg.a ^ cfg.α i) ^ D + (cfg.a ^ cfg.β i) ^ D) := by
  intro F D i0
  have hsum : ∑ j : Fin F.K, F.ratio i j ^ D =
      (cfg.a ^ cfg.α i) ^ D + (cfg.a ^ cfg.β i) ^ D := by
    let he : Fin F.K ≃ Fin 2 := (Fin.castOrderIso (cfg.toMoranIFSFamily_K hsep)).toEquiv
    rw [← Equiv.sum_comp he.symm, Fin.sum_univ_two]
    have h0 : ((he.symm 0 : Fin F.K) : ℕ) = 0 := by dsimp [he]; simp
    have h1 : ((he.symm 1 : Fin F.K) : ℕ) = 1 := by dsimp [he]; simp
    simp [F, cfg.toMoranIFSFamily_ratio_of_val hsep i, h0, h1]
  rw [naturalWeight_def, hsum, cfg.toMoranIFSFamily_ratio_of_val hsep i i0]
  rfl

/-- When `β i - α i ≠ β j - α j`, the natural Gibbs weights at `i` and `j` differ, so any
independent model experiences a uniform gap away from `D`. -/
lemma naturalWeight_ne_of_diff_ne (hsep : cfg.IsStronglySeparated) {i j : Fin cfg.L}
    (hne : cfg.β i - cfg.α i ≠ cfg.β j - cfg.α j) :
    let F := cfg.toMoranIFSFamily hsep
    let i0 : Fin F.K := ⟨0, F.K_pos⟩
    naturalWeight F i i0 ≠ naturalWeight F j i0 := by
  intro F i0
  let D := hausdorffDimParam F
  have hDpos : 0 < D := hausdorffDimParam_pos F
  rw [cfg.naturalWeight_toMoranIFSFamily hsep i, cfg.naturalWeight_toMoranIFSFamily hsep j]
  have ha_pos : 0 < (cfg.a ^ cfg.α i) ^ D :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos cfg.ha_pos _) _
  have hb_pos : 0 < (cfg.a ^ cfg.β i) ^ D :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos cfg.ha_pos _) _
  have ha'_pos : 0 < (cfg.a ^ cfg.α j) ^ D :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos cfg.ha_pos _) _
  have hb'_pos : 0 < (cfg.a ^ cfg.β j) ^ D :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos cfg.ha_pos _) _
  intro heq
  rw [div_eq_div_iff (add_pos ha_pos hb_pos).ne' (add_pos ha'_pos hb'_pos).ne'] at heq
  have hmul : (cfg.a ^ cfg.α i) ^ D * (cfg.a ^ cfg.β j) ^ D =
      (cfg.a ^ cfg.α j) ^ D * (cfg.a ^ cfg.β i) ^ D := by linarith
  have hlog := congrArg Real.log hmul
  rw [Real.log_mul ha_pos.ne' hb'_pos.ne', Real.log_mul ha'_pos.ne' hb_pos.ne',
    Real.log_rpow (Real.rpow_pos_of_pos cfg.ha_pos _),
    Real.log_rpow (Real.rpow_pos_of_pos cfg.ha_pos _),
    Real.log_rpow (Real.rpow_pos_of_pos cfg.ha_pos _),
    Real.log_rpow (Real.rpow_pos_of_pos cfg.ha_pos _),
    Real.log_rpow cfg.ha_pos, Real.log_rpow cfg.ha_pos,
    Real.log_rpow cfg.ha_pos, Real.log_rpow cfg.ha_pos] at hlog
  have hfact : D * Real.log cfg.a * ((cfg.β i - cfg.α i) - (cfg.β j - cfg.α j)) = 0 := by linarith
  have hzero := (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hDpos.ne' cfg.log_a_neg.ne)
  exact hne (sub_eq_zero.mp hzero)

/-! ### Exact equivalence between `Gfunc` / `supG` and `cfg.G` / `cfg.M` -/

lemma maxIndex_singleWeightModel_eq_zero_iff (hsep : cfg.IsStronglySeparated)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : 0 ≤ θ) (i : Fin cfg.L) :
    (maxIndex ((cfg.toMoranIFSFamily hsep).singleWeightModel (cfg.twoProbVecOf hsep p hp)) θ
      (i, ()) : ℕ) = 0 ↔ (i : ℕ) < (cfg.condIdx p θ : ℕ) := by
  let F := cfg.toMoranIFSFamily hsep
  let q := cfg.twoProbVecOf hsep p hp
  let M := F.singleWeightModel q
  let i0 : Fin F.K := ⟨0, F.K_pos⟩
  let i1 : Fin F.K := ⟨1, by rw [cfg.toMoranIFSFamily_K hsep]; decide⟩
  have hp_pos : ∀ k : Fin M.K, 0 < M.weight () k := fun k ↦ q.2.1 k
  have hle_iff : F.ratio i i1 ^ θ / (1 - p) ≤ F.ratio i i0 ^ θ / p ↔ p ≤ cfg.threshold i θ := by
    rw [cfg.toMoranIFSFamily_ratio_of_val hsep i i0, cfg.toMoranIFSFamily_ratio_of_val hsep i i1]
    change (cfg.a ^ cfg.β i) ^ θ / (1 - p) ≤ (cfg.a ^ cfg.α i) ^ θ / p ↔ p ≤ cfg.threshold i θ
    rw [← Real.rpow_mul cfg.ha_pos.le, ← Real.rpow_mul cfg.ha_pos.le,
      div_le_div_iff₀ (sub_pos.mpr hp.2) hp.1, threshold_def,
      le_div_iff₀ (cfg.threshold_denom_pos i θ)]
    have ha_pos := Real.rpow_pos_of_pos cfg.ha_pos (cfg.α i * θ)
    have ha_sub : cfg.a ^ (cfg.β i * θ) =
        cfg.a ^ (cfg.α i * θ) * cfg.a ^ ((cfg.β i - cfg.α i) * θ) := by
      rw [← Real.rpow_add cfg.ha_pos]; congr 1; ring
    rw [ha_sub]
    constructor
    · intro h
      have h1 : cfg.a ^ (cfg.α i * θ) * (p * (1 + cfg.a ^ ((cfg.β i - cfg.α i) * θ))) ≤
          cfg.a ^ (cfg.α i * θ) * 1 := by linarith
      exact le_of_mul_le_mul_left h1 ha_pos
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h ha_pos.le
      linarith
  have hq0 : q.1 i0 = p := by
    rw [cfg.twoProbVecOf_apply]; simp [i0]
  have hq1 : q.1 i1 = 1 - p := by
    rw [cfg.twoProbVecOf_apply]; simp [i1]
  rw [cfg.lt_condIdx_iff hθ i]
  rw [← hle_iff]
  constructor
  · intro h0
    have hm0 : maxIndex M θ (i, ()) = i0 := Fin.ext h0
    have hspec := (maxIndex_spec M θ (p := (i, ())) hp_pos).1 i1
    change F.ratio i i1 ^ θ / q.1 i1 ≤ F.ratio i (maxIndex M θ (i, ())) ^ θ /
      q.1 (maxIndex M θ (i, ())) at hspec
    rw [hm0, hq0, hq1] at hspec
    exact hspec
  · intro hle
    have hm_le : maxIndex M θ (i, ()) ≤ i0 := by
      refine (maxIndex_spec M θ (p := (i, ())) hp_pos).2 i0 fun k ↦ ?_
      have hk2 : (k : ℕ) < 2 := lt_of_lt_of_eq k.isLt (cfg.toMoranIFSFamily_K hsep)
      interval_cases hk : (k : ℕ)
      · have hk0 : k = i0 := Fin.ext hk
        rw [hk0]
      · have hk1 : k = i1 := Fin.ext hk
        rw [hk1]
        change F.ratio i i1 ^ θ / q.1 i1 ≤ F.ratio i i0 ^ θ / q.1 i0
        rwa [hq0, hq1]
    exact Nat.le_zero.mp hm_le

/-- Exact equivalence `Gfunc ((cfg.toMoranIFSFamily hsep).singleWeightModel
(cfg.twoProbVecOf hsep p hp)) θ = cfg.G p θ` (`arXiv:2604.09899v1`, lines 1645–1659). -/
theorem Gfunc_singleWeightModel_eq (hsep : cfg.IsStronglySeparated)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    Gfunc ((cfg.toMoranIFSFamily hsep).singleWeightModel (cfg.twoProbVecOf hsep p hp)) θ =
      cfg.G p θ := by
  let F := cfg.toMoranIFSFamily hsep
  let q := cfg.twoProbVecOf hsep p hp
  let M := F.singleWeightModel q
  have hY_meas : Measurable (Yfunc M θ) :=
    Real.measurable_log.comp (measurable_weight_comp M (measurable_maxIndex M θ))
  have hZ_meas : Measurable (Zfunc M θ) :=
    Real.measurable_log.comp (measurable_ratio_comp M (measurable_maxIndex M θ))
  have hnum : ∫ r, Yfunc M θ r ∂M.P =
      cfg.S (cfg.condIdx p θ) * Real.log p + (1 - cfg.S (cfg.condIdx p θ)) * Real.log (1 - p) := by
    rw [integral_P_singleWeightModel F q (f := Yfunc M θ) hY_meas,
      cfg.integral_toMoranIFSFamily_Q hsep]
    have hpt : ∀ i : Fin cfg.L,
        cfg.π i * Yfunc M θ (i, ()) =
          if (i : ℕ) < (cfg.condIdx p θ : ℕ) then cfg.π i * Real.log p
          else cfg.π i * Real.log (1 - p) := fun i ↦ by
      have hY : Yfunc M θ (i, ()) = Real.log (q.1 (maxIndex M θ (i, ()))) := rfl
      have hq : q.1 (maxIndex M θ (i, ())) =
          if ((maxIndex M θ (i, ()) : Fin F.K) : ℕ) = 0 then p else 1 - p :=
        cfg.twoProbVecOf_apply hsep p hp _
      rw [hY, hq]
      by_cases hcond : (i : ℕ) < (cfg.condIdx p θ : ℕ)
      · have hm : ((maxIndex M θ (i, ()) : Fin F.K) : ℕ) = 0 :=
          (cfg.maxIndex_singleWeightModel_eq_zero_iff hsep hp hθ i).mpr hcond
        simp [hm, hcond]
      · have hm : ((maxIndex M θ (i, ()) : Fin F.K) : ℕ) ≠ 0 := by
          intro h0
          exact hcond ((cfg.maxIndex_singleWeightModel_eq_zero_iff hsep hp hθ i).mp h0)
        simp only [hm, ↓reduceIte, hcond]
    simp_rw [hpt]
    rw [cfg.one_sub_S_eq, cfg.S_def, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hden : ∫ r, Zfunc M θ r ∂M.P = cfg.T (cfg.condIdx p θ) * Real.log cfg.a := by
    rw [integral_P_singleWeightModel F q (f := Zfunc M θ) hZ_meas,
      cfg.integral_toMoranIFSFamily_Q hsep]
    have hpt : ∀ i : Fin cfg.L,
        cfg.π i * Zfunc M θ (i, ()) =
          if (i : ℕ) < (cfg.condIdx p θ : ℕ) then cfg.α i * cfg.π i * Real.log cfg.a
          else cfg.β i * cfg.π i * Real.log cfg.a := fun i ↦ by
      have hZ : Zfunc M θ (i, ()) = Real.log (F.ratio i (maxIndex M θ (i, ()))) := rfl
      have hr : F.ratio i (maxIndex M θ (i, ())) =
          if ((maxIndex M θ (i, ()) : Fin F.K) : ℕ) = 0
          then cfg.a ^ cfg.α i else cfg.a ^ cfg.β i :=
        cfg.toMoranIFSFamily_ratio_of_val hsep i _
      rw [hZ, hr]
      by_cases hcond : (i : ℕ) < (cfg.condIdx p θ : ℕ)
      · have hm : ((maxIndex M θ (i, ()) : Fin F.K) : ℕ) = 0 :=
          (cfg.maxIndex_singleWeightModel_eq_zero_iff hsep hp hθ i).mpr hcond
        simp only [hm, ↓reduceIte, hcond, Real.log_rpow cfg.ha_pos]; ring
      · have hm : ((maxIndex M θ (i, ()) : Fin F.K) : ℕ) ≠ 0 := by
          intro h0
          exact hcond ((cfg.maxIndex_singleWeightModel_eq_zero_iff hsep hp hθ i).mp h0)
        simp only [hm, ↓reduceIte, hcond, Real.log_rpow cfg.ha_pos]; ring
    simp_rw [hpt, cfg.T_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [Gfunc_def, hnum, hden, cfg.G_def, cfg.f_def]

/-- Exact envelope identification
`singleSupG (cfg.toMoranIFSFamily hsep) (cfg.twoProbVecOf hsep p hp) = cfg.M p`. -/
theorem singleSupG_eq_M (hsep : cfg.IsStronglySeparated) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    singleSupG (cfg.toMoranIFSFamily hsep) (cfg.twoProbVecOf hsep p hp) = cfg.M p := by
  rw [singleSupG_def, supG_def, cfg.M_def]
  congr 1; ext y; constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, (cfg.Gfunc_singleWeightModel_eq hsep hp hθ).symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, cfg.Gfunc_singleWeightModel_eq hsep hp hθ⟩

/-- Exact reduction of the independent variational infimum
`⨅ q : ValidProbVec F.K, singleSupG F q` to `cfg.M cfg.minAlgorithm.1`. -/
theorem iInf_singleSupG_eq_minAlgorithm (hsep : cfg.IsStronglySeparated) :
    (⨅ q : ValidProbVec (cfg.toMoranIFSFamily hsep).K,
      singleSupG (cfg.toMoranIFSFamily hsep) q) = cfg.M cfg.minAlgorithm.1 := by
  let F := cfg.toMoranIFSFamily hsep
  have : Nonempty (ValidProbVec F.K) := ⟨cfg.twoProbVecOf hsep (1 / 2) (by norm_num)⟩
  have hspec := cfg.minAlgorithm_spec
  let pstar := cfg.twoProbVecOf hsep cfg.minAlgorithm.1 hspec.2.1
  refine le_antisymm ?_ ?_
  · refine (ciInf_le (bddBelow_range_singleSupG F) pstar).trans_eq ?_
    exact cfg.singleSupG_eq_M hsep hspec.2.1
  · refine le_ciInf fun q ↦ ?_
    let i0 : Fin F.K := ⟨0, F.K_pos⟩
    let i1 : Fin F.K := ⟨1, by rw [cfg.toMoranIFSFamily_K hsep]; decide⟩
    let q0 : ℝ := q.1 i0
    have hsum2 : q.1 i0 + q.1 i1 = 1 := by
      let he : Fin F.K ≃ Fin 2 := (Fin.castOrderIso (cfg.toMoranIFSFamily_K hsep)).toEquiv
      have h := q.2.2
      rw [← Equiv.sum_comp he.symm, Fin.sum_univ_two] at h
      have h0 : he.symm 0 = i0 := Fin.ext (by dsimp [he, i0]; simp)
      have h1 : he.symm 1 = i1 := Fin.ext (by dsimp [he, i1]; simp)
      rwa [h0, h1] at h
    have hq0 : q0 ∈ Ioo (0 : ℝ) 1 := ⟨q.2.1 i0, by linarith [q.2.1 i1]⟩
    have hq_eq : q = cfg.twoProbVecOf hsep q0 hq0 := by
      ext i
      have hi2 : (i : ℕ) < 2 := lt_of_lt_of_eq i.isLt (cfg.toMoranIFSFamily_K hsep)
      rw [cfg.twoProbVecOf_apply]
      interval_cases hi : (i : ℕ)
      · have hi0 : i = i0 := Fin.ext hi
        rw [hi0]
        simp [i0, q0]
      · have hi1 : i = i1 := Fin.ext hi
        rw [hi1]
        simp [i1]
        linarith
    rw [hq_eq, cfg.singleSupG_eq_M hsep hq0]
    by_cases heq : q0 = cfg.minAlgorithm.1
    · rw [heq]
    · exact (hspec.2.2.2 q0 hq0 heq).le

/-- End-to-end measure-level correctness of `TwoSimConfig.minAlgorithm`: the single probability
vector `(p*, 1 - p*)` produced in `≤ L` steps achieves the minimal almost sure upper large
`Φ`-dimension across all independent random Moran models extending `cfg.toMoranIFSFamily hsep`. -/
theorem ae_upperPhiDimMeasure_minAlgorithm (hsep : cfg.IsStronglySeparated) :
    let F := cfg.toMoranIFSFamily hsep
    let pstar := cfg.twoProbVecOf hsep cfg.minAlgorithm.1 cfg.minAlgorithm_spec.2.1
    (∀ᵐ ω ∂(F.singleWeightModel pstar).prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel pstar) ω) =
          ENNReal.ofReal (cfg.M cfg.minAlgorithm.1)) ∧
    ∀ {Φ : ℝ → ℝ}, IsLargeDimFunction Φ →
      sInf { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel (Fin cfg.L)
        (ProbSimplex F.K)), M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
        ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = y } =
        ENNReal.ofReal (cfg.M cfg.minAlgorithm.1) := by
  let F := cfg.toMoranIFSFamily hsep
  let pstar := cfg.twoProbVecOf hsep cfg.minAlgorithm.1 cfg.minAlgorithm_spec.2.1
  constructor
  · filter_upwards [ae_forall_upperPhiDimMeasure_eq_supG (F.singleWeightModel pstar)] with ω hω Φ hΦ
    rw [hω Φ hΦ, ← singleSupG_def, cfg.singleSupG_eq_M hsep cfg.minAlgorithm_spec.2.1]
  · intro Φ hΦ
    rw [sInf_independent_asdim_upperPhiDimMeasure_eq_iInf F hΦ,
      iInf_asUpperPhiDim_eq_ofReal_iInf F, cfg.iInf_singleSupG_eq_minAlgorithm hsep]

end TwoSimConfig

end Bridge

/-! ### Section 6 Mirror Symmetry Remark (lines 1616–1623) -/

section MirrorSymmetry

/-- Swap the two indices `0` and `1` in `Fin 2`. -/
def fin2Swap : Fin 2 ≃ Fin 2 where
  toFun i := if i = 0 then 1 else 0
  invFun i := if i = 0 then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

lemma fin2Swap_zero : fin2Swap 0 = 1 := by decide
lemma fin2Swap_one : fin2Swap 1 = 0 := by decide
lemma fin2Swap_symm : fin2Swap.symm = fin2Swap := by ext i; fin_cases i <;> rfl

/-- Swap child `0` and child `1` in any `K = 2` `MoranIFSFamily 𝒜` (Section 6 remark at
lines 1616–1623 of `arXiv:2604.09899v1`). -/
noncomputable def moranSwapIFSFamily {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (hK : F.K = 2) : MoranIFSFamily 𝒜 where
  K := 2
  two_le_K := le_rfl
  A := F.A
  B := F.B
  τ := F.τ
  A_pos := F.A_pos
  K_mul_A_le_B := hK ▸ F.K_mul_A_le_B
  B_lt_one := F.B_lt_one
  τ_pos := F.τ_pos
  τ_le := hK ▸ F.τ_le
  ifs := fun u i ↦ F.ifs u (Fin.cast hK.symm (fin2Swap i))
  measurable_ratio := fun i ↦ F.measurable_ratio (Fin.cast hK.symm (fin2Swap i))
  measurable_offset := fun i ↦ F.measurable_offset (Fin.cast hK.symm (fin2Swap i))
  measurable_sign := fun i ↦ F.measurable_sign (Fin.cast hK.symm (fin2Swap i))
  A_le_ratio := fun u i ↦ F.A_le_ratio u (Fin.cast hK.symm (fin2Swap i))
  sum_ratio_le_B := fun u ↦ by
    have hsum : ∑ i : Fin 2, (F.ifs u (Fin.cast hK.symm (fin2Swap i))).ratio =
        ∑ j : Fin F.K, (F.ifs u j).ratio := by
      let e : Fin 2 ≃ Fin F.K := fin2Swap.trans (Fin.castOrderIso hK.symm).toEquiv
      have hcongr : ∀ i : Fin 2, (F.ifs u (Fin.cast hK.symm (fin2Swap i))).ratio =
          (F.ifs u (e i)).ratio := fun _ ↦ rfl
      simp_rw [hcongr]
      exact Equiv.sum_comp e (fun j ↦ (F.ifs u j).ratio)
    rw [hsum]; exact F.sum_ratio_le_B u
  separated := fun u {i j} hij x hx y hy ↦ by
    have hij' : Fin.cast hK.symm (fin2Swap i) ≠ Fin.cast hK.symm (fin2Swap j) := by
      intro heq
      exact hij (fin2Swap.injective (Fin.cast_injective _ heq))
    exact F.separated u hij' x hx y hy
  Q := F.Q
  isProb_Q := F.isProb_Q

lemma moranSwapIFSFamily_K {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (hK : F.K = 2) : (moranSwapIFSFamily F hK).K = 2 := by
  dsimp [moranSwapIFSFamily]

lemma moranSwapIFSFamily_ratio {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (hK : F.K = 2) (u : 𝒜) (i : Fin (moranSwapIFSFamily F hK).K) :
    (moranSwapIFSFamily F hK).ratio u i =
      F.ratio u (Fin.cast hK.symm (fin2Swap (Fin.cast (moranSwapIFSFamily_K F hK) i))) := by
  rw [MoranIFSFamily.ratio_def, MoranIFSFamily.ratio_def]
  dsimp [moranSwapIFSFamily]; rfl

lemma moranSwapIFSFamily_Q {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (hK : F.K = 2) : (moranSwapIFSFamily F hK).Q = F.Q := by
  dsimp [moranSwapIFSFamily]

/-- Mirroring `(p, 1 - p) ↦ (1 - p, p)` and swapping `(S₀, S₁) ↦ (S₁, S₀)` leaves `supG`
and the minimal measure dimension unchanged (Section 6 remark, lines 1616–1623). -/
theorem moranSwap_supG_eq {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (hK : F.K = 2) (p : ValidProbVec F.K) :
    let Fs := moranSwapIFSFamily F hK
    let pSwap : ValidProbVec Fs.K :=
      ⟨fun i ↦ p.1 (Fin.cast hK.symm (fin2Swap (Fin.cast (moranSwapIFSFamily_K F hK) i))),
        ⟨fun _ ↦ p.2.1 _, by
          let e : Fin Fs.K ≃ Fin F.K :=
            (Fin.castOrderIso (moranSwapIFSFamily_K F hK)).toEquiv.trans
              (fin2Swap.trans (Fin.castOrderIso hK.symm).toEquiv)
          have hcongr : ∀ i : Fin Fs.K,
              p.1 (Fin.cast hK.symm (fin2Swap (Fin.cast (moranSwapIFSFamily_K F hK) i))) =
                p.1 (e i) := fun _ ↦ rfl
          simp_rw [hcongr]
          rw [Equiv.sum_comp e p.1]
          exact p.2.2⟩⟩
    supG (Fs.singleWeightModel pSwap) = supG (F.singleWeightModel p) := by
  intro Fs pSwap
  let e : Fin Fs.K ≃ Fin F.K :=
    (Fin.castOrderIso (moranSwapIFSFamily_K F hK)).toEquiv.trans
      (fin2Swap.trans (Fin.castOrderIso hK.symm).toEquiv)
  have hp_eq : ∀ i : Fin Fs.K, pSwap.1 i = p.1 (e i) := fun _ ↦ rfl
  have hr_eq : ∀ (u : 𝒜) (i : Fin Fs.K), Fs.ratio u i = F.ratio u (e i) := fun u i ↦ by
    rw [moranSwapIFSFamily_ratio]; rfl
  have hQ_eq : Fs.Q = F.Q := moranSwapIFSFamily_Q F hK
  rw [← supH_eq_supG (Fs.singleWeightModel pSwap), ← supH_eq_supG (F.singleWeightModel p)]
  congr 1; ext y; constructor
  · rintro ⟨χ, hχ, rfl⟩
    have hχ1 : Measurable (fun r : 𝒜 × Unit ↦ χ r) := hχ
    have hχ2 : Measurable (fun r : 𝒜 × Unit ↦ e (χ r)) := (measurable_of_countable e).comp hχ
    refine ⟨fun r ↦ e (χ r), hχ2, ?_⟩
    rw [Hfunc_singleWeightModel_eq Fs pSwap hχ1, Hfunc_singleWeightModel_eq F p hχ2, hQ_eq]
    have h1 : (fun u : 𝒜 ↦ Real.log (pSwap.1 (χ (u, ())))) =
        fun u ↦ Real.log (p.1 (e (χ (u, ())))) := by
      ext u; exact congrArg Real.log (hp_eq (χ (u, ())))
    have h2 : (fun u : 𝒜 ↦ Real.log (Fs.ratio u (χ (u, ())))) =
        fun u ↦ Real.log (F.ratio u (e (χ (u, ())))) := by
      ext u; exact congrArg Real.log (hr_eq u (χ (u, ())))
    change (∫ u, Real.log (pSwap.1 (χ (u, ()))) ∂F.Q) /
        (∫ u, Real.log (Fs.ratio u (χ (u, ()))) ∂F.Q) =
      (∫ u, Real.log (p.1 (e (χ (u, ())))) ∂F.Q) /
        (∫ u, Real.log (F.ratio u (e (χ (u, ())))) ∂F.Q)
    rw [h1, h2]
  · rintro ⟨χ, hχ, rfl⟩
    have hχ1 : Measurable (fun r : 𝒜 × Unit ↦ e.symm (χ r)) :=
      (measurable_of_countable e.symm).comp hχ
    have hχ2 : Measurable χ := hχ
    refine ⟨fun r ↦ e.symm (χ r), hχ1, ?_⟩
    rw [Hfunc_singleWeightModel_eq Fs pSwap hχ1, Hfunc_singleWeightModel_eq F p hχ2, hQ_eq]
    have h1 : (fun u : 𝒜 ↦ Real.log (pSwap.1 (e.symm (χ (u, ()))))) =
        fun u ↦ Real.log (p.1 (χ (u, ()))) := by
      ext u; exact congrArg Real.log ((hp_eq (e.symm (χ (u, ())))).trans
        (congrArg p.1 (e.apply_symm_apply _)))
    have h2 : (fun u : 𝒜 ↦ Real.log (Fs.ratio u (e.symm (χ (u, ()))))) =
        fun u ↦ Real.log (F.ratio u (χ (u, ()))) := by
      ext u; exact congrArg Real.log ((hr_eq u (e.symm (χ (u, ())))).trans
        (congrArg (F.ratio u) (e.apply_symm_apply _)))
    change (∫ u, Real.log (pSwap.1 (e.symm (χ (u, ())))) ∂F.Q) /
        (∫ u, Real.log (Fs.ratio u (e.symm (χ (u, ())))) ∂F.Q) =
      (∫ u, Real.log (p.1 (χ (u, ()))) ∂F.Q) /
        (∫ u, Real.log (F.ratio u (χ (u, ()))) ∂F.Q)
    rw [h1, h2]

/-- Reversed `TwoSimConfig` when `β i - α i < 0` for all `i`: swapping `α ↔ β` and reversing
order yields `0 < α_rev i - β_rev i` (i.e. `0 < β' i - α' i`), matching lines 1616–1623. -/
def twoSimReverseConfig (L : ℕ) (hL : 0 < L) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (α β : Fin L → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (π : Fin L → ℝ) (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1)
    (hanti : StrictAnti (fun i ↦ β i - α i)) (hall_neg : ∀ i, β i - α i < 0) :
    TwoSimConfig where
  L := L
  hL := hL
  a := a
  ha_pos := ha0
  ha_lt_one := ha1
  α := fun i ↦ β i.rev
  β := fun i ↦ α i.rev
  hα := fun i ↦ hβ i.rev
  hβ := fun i ↦ hα i.rev
  π := fun i ↦ π i.rev
  hπ_pos := fun i ↦ hπ_pos i.rev
  hπ_sum := by
    change ∑ i : Fin L, π (Fin.revPerm i) = 1
    rw [Equiv.sum_comp Fin.revPerm π, hπ_sum]
  strictAnti_diff := fun i j hij ↦ by
    change α j.rev - β j.rev < α i.rev - β i.rev
    linarith [hanti (Fin.rev_lt_rev.mpr hij)]
  N := L
  hN_pos := hL
  hN_le := le_rfl
  diff_nonneg := fun i _ ↦ by linarith [hall_neg i.rev]
  diff_neg := fun i hi ↦ by have := i.isLt; omega

end MirrorSymmetry

/-! ### Section 6.3 Weakly Decreasing Remark (lines 2011–2030) -/

section WeaklyDecreasingRemark

/-- Section 6.3 Remark (lines 2011–2030): when `i ↦ β i - α i` is only antitone (weakly
decreasing), any index `j` with `β (j + 1) - α (j + 1) = β j - α j` has an empty threshold
interval `(threshold (j + 1) θ, threshold j θ]`, so `f_{j+1}` (1-indexed `f_j` in the paper)
cannot appear in `G_p(θ)` for any `p` and `θ ≥ 0`. -/
structure TwoSimWeakConfig where
  /-- Number of IFSs. -/
  L : ℕ
  /-- At least one IFS is present. -/
  hL : 0 < L
  /-- Common base `a ∈ (0, 1)`. -/
  a : ℝ
  /-- `0 < a`. -/
  ha_pos : 0 < a
  /-- `a < 1`. -/
  ha_lt_one : a < 1
  /-- Left exponents. -/
  α : Fin L → ℝ
  /-- Right exponents. -/
  β : Fin L → ℝ
  /-- `i ↦ β i - α i` is antitone (weakly decreasing). -/
  antitone_diff : Antitone (fun i ↦ β i - α i)

/-- Threshold function for a weakly decreasing configuration. -/
noncomputable def TwoSimWeakConfig.threshold (cfg : TwoSimWeakConfig) (i : Fin cfg.L)
    (θ : ℝ) : ℝ :=
  1 / (1 + cfg.a ^ ((cfg.β i - cfg.α i) * θ))

/-- Counting index `condIdx p θ` for a weakly decreasing configuration. -/
noncomputable def TwoSimWeakConfig.condIdx (cfg : TwoSimWeakConfig) (p θ : ℝ) :
    Fin (cfg.L + 1) :=
  let _ := Classical.decPred (fun i : Fin cfg.L ↦ p ≤ cfg.threshold i θ)
  ⟨((Finset.univ : Finset (Fin cfg.L)).filter (fun i ↦ p ≤ cfg.threshold i θ)).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin cfg.L))
        (fun i ↦ p ≤ cfg.threshold i θ))⟩

/-- Remark (lines 2015–2023): if `β (j + 1) - α (j + 1) = β j - α j`, then
`threshold (j + 1) θ = threshold j θ`, so the interval `(threshold (j + 1) θ, threshold j θ]` is
empty and `condIdx p θ ≠ j + 1` for every `p : ℝ` and `θ ≥ 0`. -/
theorem TwoSimWeakConfig.condIdx_ne_succ_of_diff_eq (cfg : TwoSimWeakConfig) {j : ℕ}
    (hj : j + 1 < cfg.L)
    (heq : cfg.β ⟨j + 1, hj⟩ - cfg.α ⟨j + 1, hj⟩ =
      cfg.β ⟨j, Nat.lt_of_succ_lt hj⟩ - cfg.α ⟨j, Nat.lt_of_succ_lt hj⟩)
    (p : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (cfg.condIdx p θ : ℕ) ≠ j + 1 := by
  classical
  have hanti : Antitone (fun i : Fin cfg.L ↦ cfg.threshold i θ) := fun i k hik ↦ by
    dsimp only [TwoSimWeakConfig.threshold]
    have ha := cfg.ha_pos
    have hp1 : 0 < 1 + cfg.a ^ ((cfg.β k - cfg.α k) * θ) := by positivity
    have hp2 : 0 < 1 + cfg.a ^ ((cfg.β i - cfg.α i) * θ) := by positivity
    rw [one_div_le_one_div hp1 hp2]
    linarith [Real.rpow_le_rpow_of_exponent_ge cfg.ha_pos cfg.ha_lt_one.le
      (mul_le_mul_of_nonneg_right (cfg.antitone_diff hik) hθ)]
  have hth_eq : cfg.threshold ⟨j + 1, hj⟩ θ = cfg.threshold ⟨j, Nat.lt_of_succ_lt hj⟩ θ := by
    simp [TwoSimWeakConfig.threshold, heq]
  set s := (Finset.univ : Finset (Fin cfg.L)).filter (fun k ↦ p ≤ cfg.threshold k θ)
  have hlt_iff : ∀ i : Fin cfg.L, (i : ℕ) < (cfg.condIdx p θ : ℕ) ↔ p ≤ cfg.threshold i θ := by
    intro i
    change (i : ℕ) < s.card ↔ p ≤ cfg.threshold i θ
    have hsub : s ⊆ (Finset.univ : Finset (Fin cfg.L)).filter
        (fun k : Fin cfg.L ↦ (k : ℕ) < s.card) := by
      intro k hk
      have hk' : p ≤ cfg.threshold k θ := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := Finset.card_le_card (show Finset.Iic k ⊆ s from fun a ha ↦ by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_trans hk' (hanti (Finset.mem_Iic.mp ha)))
      rw [Fin.card_Iic] at hle; omega
    have hs_eq : s = (Finset.univ : Finset (Fin cfg.L)).filter
        (fun k : Fin cfg.L ↦ (k : ℕ) < s.card) := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      have hleL : s.card ≤ cfg.L := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin cfg.L))
          (fun k ↦ p ≤ cfg.threshold k θ)
      have hlt_card : ((Finset.univ : Finset (Fin cfg.L)).filter
          (fun k : Fin cfg.L ↦ (k : ℕ) < s.card)).card = s.card := by
        conv_rhs => rw [← Finset.card_range s.card]
        refine Finset.card_bij (fun (k : Fin cfg.L) _ ↦ (k : ℕ))
          (fun k hk ↦ Finset.mem_range.mpr (by simpa using hk))
          (fun _ _ _ _ he ↦ Fin.ext he)
          (fun b hb ↦ ⟨⟨b, lt_of_lt_of_le (Finset.mem_range.mp hb) hleL⟩, by
            simp [Finset.mem_range.mp hb], rfl⟩)
      omega
    have hi' : i ∈ s ↔ (i : ℕ) < s.card := by conv_lhs => rw [hs_eq]; simp
    exact hi'.symm.trans (by simp [s])
  intro heq_card
  have h1 : p ≤ cfg.threshold ⟨j, Nat.lt_of_succ_lt hj⟩ θ :=
    (hlt_iff ⟨j, Nat.lt_of_succ_lt hj⟩).mp (by rw [heq_card]; simp)
  have h2 : ¬ p ≤ cfg.threshold ⟨j + 1, hj⟩ θ := fun h ↦ by
    have hlt := (hlt_iff ⟨j + 1, hj⟩).mpr h
    have hj_lt : j + 1 < (cfg.condIdx p θ : ℕ) := hlt
    rw [heq_card] at hj_lt
    exact lt_irrefl _ hj_lt
  exact h2 (hth_eq ▸ h1)

end WeaklyDecreasingRemark

end Papers.arxiv_2604_09899.TwoSimilarities
