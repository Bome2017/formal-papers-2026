module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Niels Langeveld, "Coincidence
   of invariant measure for the alternate base transformations", arXiv:2603.12877,
   https://arxiv.org/abs/2603.12877v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.AlternateBase
public import PaperLib.Dynamics.IntervalMap.ParryCoincidence

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Integer-Base Compositions and Pushforward Densities for Alternate Base Transformations

Integer-base reductions for two-base compositions $T_n \circ T_\beta = T_{n\beta}$ and their
invariant measures, explicit pushforward density $f_{\delta, \gamma}$ of $(T_\delta)_* \mu_\gamma$,
right-continuity, left limit at $1$, and the equal-product exclusion principle showing
$(T_{\gamma / n})_* \mu_\gamma \ne (T_{\gamma / m})_* \mu_\gamma$ for distinct integers
$n, m \ge 2$ when $\gamma > 1$ is non-integer.

## Main declarations

- `Papers.arxiv_2603_12877.betaMap_natCast_comp_betaMap`,
  `Papers.arxiv_2603_12877.betaComp_natCast_left`,
  `Papers.arxiv_2603_12877.betaCompMeasure_natCast_left`,
  `Papers.arxiv_2603_12877.betaCompMeasure_natCast_right`,
  `Papers.arxiv_2603_12877.betaCompMeasure_natCast_natCast`,
  `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_natCast_eq`.
- `Papers.arxiv_2603_12877.pushParryDensity`,
  `Papers.arxiv_2603_12877.tendsto_pushParryDensity_nhdsGT`,
  `Papers.arxiv_2603_12877.tendsto_pushParryDensity_nhdsLT_one`,
  `Papers.arxiv_2603_12877.pushParryDensity_zero_sub_lim`,
  `Papers.arxiv_2603_12877.map_betaMap_parryMeasure_eq_withDensity`,
  `Papers.arxiv_2603_12877.map_betaMap_parryMeasure_ne_of_nat_ne`.

## Source correspondence

- `coincidence_of_invariant_measures.tex` (`arXiv:2603.12877`):
  - Section 1, integer-base remark (L140): `betaCompMeasure_natCast_natCast`,
    `pairAlternateBaseMeasure_natCast_eq`.
  - Section 2, integer-left composition $T_{n\circ\beta}(x) = n\beta x \bmod 1$ (L151):
    `betaMap_natCast_comp_betaMap`, `betaComp_natCast_left`, `betaCompMeasure_natCast_left`,
    `betaCompMeasure_natCast_right`.
  - Sections 2–3, pushforward density and equal-product exclusion: `pushParryDensity`,
    `map_betaMap_parryMeasure_eq_withDensity`, `map_betaMap_parryMeasure_ne_of_nat_ne`.

## Formalization notes

All results in this module match the source paper verbatim under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2603_12877

open Dynamics Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-! ### Integer-Base Composition Reductions -/

/-- Integer-base composition identity: $T_m(T_\beta(x)) = T_{m \beta}(x)$ for every
$m \in \mathbb{N}$ and $\beta, x \in \mathbb{R}$. -/
theorem betaMap_natCast_comp_betaMap (m : ℕ) (β x : ℝ) :
    betaMap (m : ℝ) (betaMap β x) = betaMap ((m : ℝ) * β) x := by
  rw [betaMap_apply, betaMap_apply, betaMap_apply, Int.fract_eq_fract]
  refine ⟨-(⌊β * x⌋ * (m : ℤ)), ?_⟩
  simp only [Int.fract, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  ring

/-- Pointwise integer-left reduction: `betaComp (m : ℝ) β = betaMap ((m : ℝ) * β)`. -/
@[simp, grind =]
theorem betaComp_natCast_left (m : ℕ) (β : ℝ) :
    betaComp (m : ℝ) β = betaMap ((m : ℝ) * β) :=
  funext (betaMap_natCast_comp_betaMap m β)

/-- Integer-left component ACIP reduction: for $n \ge 2$ and $\beta > 1$,
`betaCompMeasure (n : ℝ) β = parryMeasure ((n : ℝ) * β)`. -/
theorem betaCompMeasure_natCast_left {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 1 < β) :
    betaCompMeasure (n : ℝ) β = parryMeasure ((n : ℝ) * β) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hnβ : 1 < (n : ℝ) * β := by
    calc (1 : ℝ) < n := hn_gt1
      _ < (n : ℝ) * β := lt_mul_of_one_lt_right hn_pos hβ
  refine ((eq_betaCompMeasure_iff hn_gt1 hβ (μ := parryMeasure ((n : ℝ) * β))).mpr
    ⟨isProbabilityMeasure_parryMeasure hnβ, ?_, ?_⟩).symm
  · rw [betaComp_natCast_left]
    exact measurePreserving_betaMap_parryMeasure hnβ
  · rw [parryMeasure_def]
    exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- Integer-right component ACIP reduction: for $n \ge 2$ and $\beta > 1$,
`betaCompMeasure β (n : ℝ) = (parryMeasure ((n : ℝ) * β)).map (betaMap β)`. -/
theorem betaCompMeasure_natCast_right {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 1 < β) :
    betaCompMeasure β (n : ℝ) = (parryMeasure ((n : ℝ) * β)).map (betaMap β) := by
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  rw [← betaCompMeasure_natCast_left hn hβ]
  exact (map_betaMap_betaCompMeasure hβ hn_gt1).symm

/-- Both-integer component ACIP reduction: for $m, n \ge 2$,
`betaCompMeasure (m : ℝ) (n : ℝ) = volume.restrict (Set.Ico 0 1)`. -/
theorem betaCompMeasure_natCast_natCast {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    betaCompMeasure (m : ℝ) (n : ℝ) = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hmn : 2 ≤ m * n := by nlinarith
  rw [betaCompMeasure_natCast_left hm hn_gt1, ← Nat.cast_mul, parryMeasure_natCast hmn]

/-- Coincidence of pair alternate-base measures for all integer pairs $m, n \ge 2$:
`pairAlternateBaseMeasure (m : ℝ) (n : ℝ) = pairAlternateBaseMeasure 2 2`. -/
theorem pairAlternateBaseMeasure_natCast_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    pairAlternateBaseMeasure (m : ℝ) (n : ℝ) = pairAlternateBaseMeasure 2 2 := by
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    pairAlternateBaseMeasure_eq_iff hm_gt1 hn_gt1 (by norm_num) (by norm_num)]
  exact ⟨(betaCompMeasure_natCast_natCast hn hm).trans
      (betaCompMeasure_natCast_natCast le_rfl le_rfl).symm,
    (betaCompMeasure_natCast_natCast hm hn).trans
      (betaCompMeasure_natCast_natCast le_rfl le_rfl).symm⟩

/-- Coincidence of pair alternate-base measures for all pairs of integers $m, n, m', n' \ge 2$:
`pairAlternateBaseMeasure (m : ℝ) (n : ℝ) = pairAlternateBaseMeasure (m' : ℝ) (n' : ℝ)`. -/
theorem pairAlternateBaseMeasure_natCast_eq_natCast {m n m' n' : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hm' : 2 ≤ m') (hn' : 2 ≤ n') :
    pairAlternateBaseMeasure (m : ℝ) (n : ℝ) = pairAlternateBaseMeasure (m' : ℝ) (n' : ℝ) :=
  (pairAlternateBaseMeasure_natCast_eq hm hn).trans
    (pairAlternateBaseMeasure_natCast_eq hm' hn').symm

/-! ### Pushforward Density of Rényi–Parry Measures -/

private lemma summable_inv_beta_pow {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ ↦ (1 / β) ^ n) :=
  summable_geometric_of_lt_one (by positivity) ((div_lt_one (zero_lt_one.trans hβ)).mpr hβ)

private lemma unnormParryDensity_nonneg' {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    0 ≤ unnormParryDensity γ x := by
  rw [unnormParryDensity_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg (by positivity) _) (by split_ifs <;> norm_num)

private lemma unnormParryDensity_of_one_le' {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx : 1 ≤ x) :
    unnormParryDensity γ x = 0 := by
  rw [unnormParryDensity_def, show (fun n : ℕ ↦ (1 / γ) ^ n *
      (if x < upperBetaOrbit γ n then (1 : ℝ) else 0)) = fun _ ↦ 0 from funext fun n ↦ by
    have hle : upperBetaOrbit γ n ≤ x := (upperBetaOrbit_le_one hγ n).trans hx
    simp [not_lt.mpr hle], tsum_zero]

private lemma pushParry_coeff_le_ceil {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) (k : ℕ) (P : Prop)
    [Decidable P] :
    ((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) + (if P then 1 else 0) ≤ (⌈δ⌉₊ : ℝ) := by
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hceil : Nat.ceil (δ * upperBetaOrbit γ k) ≤ Nat.ceil δ :=
    Nat.ceil_mono (mul_le_of_le_one_right hδ0.le (upperBetaOrbit_le_one hγ0 k))
  have hceil_pos : 1 ≤ Nat.ceil (δ * upperBetaOrbit γ k) :=
    Nat.ceil_pos.mpr (mul_pos hδ0 (upperBetaOrbit_pos hγ0 k))
  split_ifs
  · have hle : Nat.ceil (δ * upperBetaOrbit γ k) - 1 + 1 ≤ Nat.ceil δ := by omega
    exact_mod_cast hle
  · have hle : Nat.ceil (δ * upperBetaOrbit γ k) - 1 ≤ Nat.ceil δ := by omega
    rw [add_zero]
    exact_mod_cast hle

/-- Explicit pushforward density formula for $(T_\delta)_* \mu_\gamma$:
$$f_{\delta, \gamma}(x) = \frac{1}{\delta C_\gamma} \sum_{k=0}^\infty \gamma^{-k}
\Bigl((\lceil \delta b_k(\gamma) \rceil - 1) + \mathbf{1}_{x < T_\delta^*(b_k(\gamma))}\Bigr).$$ -/
noncomputable def pushParryDensity (δ γ x : ℝ) : ℝ :=
  (δ * parryNormConst γ)⁻¹ *
    ∑' k : ℕ, (1 / γ) ^ k *
      (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
        if x < upperBetaMap δ (upperBetaOrbit γ k) then 1 else 0)

lemma pushParryDensity_def (δ γ x : ℝ) :
    pushParryDensity δ γ x = (δ * parryNormConst γ)⁻¹ *
      ∑' k : ℕ, (1 / γ) ^ k *
        (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
          if x < upperBetaMap δ (upperBetaOrbit γ k) then 1 else 0) := rfl

lemma summable_pushParryDensity_term {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) (x : ℝ) :
    Summable (fun k : ℕ ↦ (1 / γ) ^ k *
      (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
        if x < upperBetaMap δ (upperBetaOrbit γ k) then 1 else 0)) :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
    (add_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)))
    (fun k ↦ mul_le_mul_of_nonneg_left (pushParry_coeff_le_ceil hδ hγ k _) (by positivity))
    ((summable_inv_beta_pow hγ).mul_right (⌈δ⌉₊ : ℝ))

private lemma pushParryDensity_eq_branchSum {δ γ x : ℝ} (hδ : 1 < δ) (hγ : 1 < γ)
    (hx : x ∈ Ico (0 : ℝ) 1) :
    pushParryDensity δ γ x = ∑ l : Fin (Nat.ceil δ),
      if (x + (l : ℝ)) / δ < 1 then (1 / δ) * parryDensity γ ((x + (l : ℝ)) / δ) else 0 := by
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hZ_ne : parryNormConst γ ≠ 0 := (parryNormConst_pos_of_one_lt hγ).ne'
  have hdrop : ∀ l : Fin ⌈δ⌉₊, (if (x + (l : ℝ)) / δ < 1 then
      (1 / δ) * parryDensity γ ((x + (l : ℝ)) / δ) else 0) =
      (1 / δ) * (unnormParryDensity γ ((x + (l : ℝ)) / δ) / parryNormConst γ) := fun l ↦ by
    split_ifs with hlt
    · rw [parryDensity_def]
    · rw [unnormParryDensity_of_one_le' hγ0 (not_lt.mp hlt), zero_div, mul_zero]
  simp_rw [hdrop, show ∀ l : Fin ⌈δ⌉₊,
      (1 / δ) * (unnormParryDensity γ ((x + (l : ℝ)) / δ) / parryNormConst γ) =
      (δ * parryNormConst γ)⁻¹ * unnormParryDensity γ ((x + (l : ℝ)) / δ) from fun l ↦ by
        field_simp [hδ0.ne', hZ_ne],
    ← Finset.mul_sum, unnormParryDensity_def]
  rw [← Summable.tsum_finsetSum (fun _ _ ↦ summable_unnormParryDensity_term hγ _),
    pushParryDensity_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hy : upperBetaOrbit γ k ∈ Ioc (0 : ℝ) 1 := upperBetaOrbit_mem_Ioc hγ0 k
  let d : ℕ := Nat.ceil (δ * upperBetaOrbit γ k) - 1
  have hp : 1 ≤ Nat.ceil (δ * upperBetaOrbit γ k) := Nat.ceil_pos.mpr (mul_pos hδ0 hy.1)
  have hd1 : d + 1 ≤ Nat.ceil δ := by
    have := Nat.ceil_mono (mul_le_of_le_one_right hδ0.le hy.2); omega
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ ↦
      if (x + (l : ℝ)) / δ < upperBetaOrbit γ k then (1 : ℝ) else 0),
    ← Finset.sum_subset (Finset.range_mono hd1) fun l _ hnot ↦ by
      have hdl : ⌈δ * upperBetaOrbit γ k⌉₊ ≤ l := by
        simp only [Finset.mem_range, not_lt] at hnot; omega
      have hge : upperBetaOrbit γ k ≤ (x + l) / δ :=
        (le_div_iff₀' hδ0).mpr ((Nat.ceil_le.mp hdl).trans (by linarith [hx.1]))
      simp [not_lt.mpr hge],
    Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun l hl ↦ by
      have hlt : ((l + 1 : ℕ) : ℝ) < δ * upperBetaOrbit γ k :=
        Nat.lt_ceil.mp (by simp only [Finset.mem_range] at hl; omega)
      push_cast at hlt
      simp [(div_lt_iff₀' hδ0).mpr (by linarith [hx.2] : x + l < δ * upperBetaOrbit γ k)]]
  have htop : ((x + (d : ℝ)) / δ < upperBetaOrbit γ k) ↔
      (x < upperBetaMap δ (upperBetaOrbit γ k)) := by
    rw [div_lt_iff₀' hδ0, upperBetaMap_apply]; dsimp [d]; constructor <;> intro h <;> linarith
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, htop, d]

lemma pushParryDensity_nonneg {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) (x : ℝ) :
    0 ≤ pushParryDensity δ γ x := by
  rw [pushParryDensity_def]
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans hδ).le
    (parryNormConst_pos_of_one_lt hγ).le)) (tsum_nonneg fun k ↦ mul_nonneg (by positivity)
    (add_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)))

lemma antitone_pushParryDensity {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) :
    Antitone (pushParryDensity δ γ) := fun x y hxy ↦ by
  rw [pushParryDensity_def, pushParryDensity_def]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k ↦ ?_)
    (summable_pushParryDensity_term hδ hγ y) (summable_pushParryDensity_term hδ hγ x))
    (inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans hδ).le (parryNormConst_pos_of_one_lt hγ).le))
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  split_ifs with hy hx
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt hxy hy) hx
  · norm_num
  · exact le_rfl

lemma measurable_pushParryDensity {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) :
    Measurable (pushParryDensity δ γ) :=
  (antitone_pushParryDensity hδ hγ).measurable

lemma integrableOn_pushParryDensity_Ico {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) :
    IntegrableOn (pushParryDensity δ γ) (Ico (0 : ℝ) 1) volume := by
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  let C : ℝ := (δ * parryNormConst γ)⁻¹ * (⌈δ⌉₊ : ℝ) * (γ / (γ - 1))
  have hbdd : ∀ x ∈ Ico (0 : ℝ) 1, ‖pushParryDensity δ γ x‖ ≤ C := fun x _ ↦ by
    rw [Real.norm_of_nonneg (pushParryDensity_nonneg hδ hγ x), pushParryDensity_def]
    have hsum_le : ∑' k : ℕ, (1 / γ) ^ k *
        (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
          if x < upperBetaMap δ (upperBetaOrbit γ k) then 1 else 0) ≤
        (⌈δ⌉₊ : ℝ) * (γ / (γ - 1)) := by
      have htsum : ∑' k : ℕ, (1 / γ) ^ k * (⌈δ⌉₊ : ℝ) = (⌈δ⌉₊ : ℝ) * (γ / (γ - 1)) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) ((div_lt_one hγ0).mpr hγ),
          mul_comm]
        congr 1; field_simp [hγ0.ne', (sub_pos.mpr hγ).ne']
      rw [← htsum]
      exact Summable.tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_left (pushParry_coeff_le_ceil hδ hγ k _) (by positivity))
        (summable_pushParryDensity_term hδ hγ x) ((summable_inv_beta_pow hγ).mul_right (⌈δ⌉₊ : ℝ))
    calc (δ * parryNormConst γ)⁻¹ * ∑' k : ℕ, (1 / γ) ^ k *
          (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
            if x < upperBetaMap δ (upperBetaOrbit γ k) then 1 else 0)
        ≤ (δ * parryNormConst γ)⁻¹ * ((⌈δ⌉₊ : ℝ) * (γ / (γ - 1))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (mul_nonneg hδ0.le
            (parryNormConst_pos_of_one_lt hγ).le))
      _ = C := by dsimp [C]; ring
  exact (integrableOn_const (hs := by simp) (hC := by simp)).mono'
    (measurable_pushParryDensity hδ hγ).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ico).mono hbdd)

/-- Right-continuity of `pushParryDensity δ γ` at every $x \in \mathbb{R}$. -/
theorem tendsto_pushParryDensity_nhdsGT {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) (x : ℝ) :
    Tendsto (pushParryDensity δ γ) (nhdsWithin x (Ioi x)) (nhds (pushParryDensity δ γ x)) := by
  rw [show pushParryDensity δ γ = fun y ↦ (δ * parryNormConst γ)⁻¹ *
      ∑' k : ℕ, (1 / γ) ^ k *
        (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
          if y < upperBetaMap δ (upperBetaOrbit γ k) then 1 else 0) from
    funext (pushParryDensity_def δ γ)]
  refine Tendsto.const_mul _ (tendsto_tsum_of_dominated_convergence
    ((summable_inv_beta_pow hγ).mul_right (⌈δ⌉₊ : ℝ)) (fun k ↦ ?_)
    (Eventually.of_forall fun y k ↦ ?_))
  · by_cases hlt : x < upperBetaMap δ (upperBetaOrbit γ k)
    · refine tendsto_const_nhds.congr' (mem_of_superset (Ioo_mem_nhdsGT hlt) fun y hy ↦ ?_)
      simp only [mem_ofPred_eq, hlt, hy.2, ↓reduceIte]
    · refine tendsto_const_nhds.congr' (mem_of_superset self_mem_nhdsWithin fun y hy ↦ ?_)
      simp only [mem_ofPred_eq, hlt, not_lt.mpr ((not_lt.mp hlt).trans hy.le), ↓reduceIte]
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (add_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)))]
    exact mul_le_mul_of_nonneg_left (pushParry_coeff_le_ceil hδ hγ k _) (by positivity)

/-- Left limit at $1$ of `pushParryDensity δ γ`:
$\lim_{x \to 1^-} f_{\delta, \gamma}(x) = \frac{1}{\delta C_\gamma} \sum_{k=0}^\infty \gamma^{-k}
\bigl((\lceil \delta b_k(\gamma) \rceil - 1) + \mathbf{1}_{T_\delta^*(b_k(\gamma)) = 1}\bigr)$. -/
theorem tendsto_pushParryDensity_nhdsLT_one {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) :
    Tendsto (pushParryDensity δ γ) (nhdsWithin 1 (Iio 1))
      (nhds ((δ * parryNormConst γ)⁻¹ *
        ∑' k : ℕ, (1 / γ) ^ k *
          (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
            if upperBetaMap δ (upperBetaOrbit γ k) = 1 then 1 else 0))) := by
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  rw [show pushParryDensity δ γ = fun y ↦ (δ * parryNormConst γ)⁻¹ *
      ∑' k : ℕ, (1 / γ) ^ k *
        (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
          if y < upperBetaMap δ (upperBetaOrbit γ k) then 1 else 0) from
    funext (pushParryDensity_def δ γ)]
  refine Tendsto.const_mul _ (tendsto_tsum_of_dominated_convergence
    ((summable_inv_beta_pow hγ).mul_right (⌈δ⌉₊ : ℝ)) (fun k ↦ ?_)
    (Eventually.of_forall fun y k ↦ ?_))
  · have hmem : upperBetaMap δ (upperBetaOrbit γ k) ∈ Ioc (0 : ℝ) 1 :=
      upperBetaMap_mem_Ioc hδ0 (upperBetaOrbit_pos hγ0 k)
    rcases eq_or_lt_of_le hmem.2 with heq1 | hlt1
    · simp only [heq1, ↓reduceIte]
      refine tendsto_const_nhds.congr' (mem_of_superset self_mem_nhdsWithin fun y hy ↦ ?_)
      simp only [mem_ofPred_eq, hy.out, ↓reduceIte]
    · simp only [hlt1.ne, ↓reduceIte]
      refine tendsto_const_nhds.congr' (mem_of_superset (Ioo_mem_nhdsLT hlt1) fun y hy ↦ ?_)
      simp only [mem_ofPred_eq, not_lt.mpr hy.1.le, ↓reduceIte]
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (add_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)))]
    exact mul_le_mul_of_nonneg_left (pushParry_coeff_le_ceil hδ hγ k _) (by positivity)

/-- Endpoint difference of `pushParryDensity δ γ`:
$f_{\delta, \gamma}(0) - \lim_{x \to 1^-} f_{\delta, \gamma}(x) =
\frac{1}{\delta C_\gamma} \sum_{k : T_\delta^*(b_k(\gamma)) < 1} \gamma^{-k}$. -/
theorem pushParryDensity_zero_sub_lim {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) :
    pushParryDensity δ γ 0 -
        ((δ * parryNormConst γ)⁻¹ *
          ∑' k : ℕ, (1 / γ) ^ k *
            (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
              if upperBetaMap δ (upperBetaOrbit γ k) = 1 then 1 else 0)) =
      (δ * parryNormConst γ)⁻¹ *
        ∑' k : ℕ, (1 / γ) ^ k *
          if upperBetaMap δ (upperBetaOrbit γ k) < 1 then 1 else 0 := by
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hs0 : Summable (fun k : ℕ ↦ (1 / γ) ^ k *
      (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
        if (0 : ℝ) < upperBetaMap δ (upperBetaOrbit γ k) then 1 else 0)) :=
    summable_pushParryDensity_term hδ hγ 0
  have hs1 : Summable (fun k : ℕ ↦ (1 / γ) ^ k *
      (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
        if upperBetaMap δ (upperBetaOrbit γ k) = 1 then 1 else 0)) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
      (add_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)))
      (fun k ↦ mul_le_mul_of_nonneg_left (pushParry_coeff_le_ceil hδ hγ k _) (by positivity))
      ((summable_inv_beta_pow hγ).mul_right (⌈δ⌉₊ : ℝ))
  rw [pushParryDensity_def, ← mul_sub, ← Summable.tsum_sub hs0 hs1]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hmem := upperBetaMap_mem_Ioc hδ0 (upperBetaOrbit_pos hγ0 k)
  rcases eq_or_lt_of_le hmem.2 with heq1 | hlt1
  · simp only [heq1, zero_lt_one, lt_irrefl, ↓reduceIte]; ring
  · simp only [hmem.1, hlt1, hlt1.ne, ↓reduceIte]; ring

/-- Exact pushforward density identity for Rényi–Parry maps:
$(T_\delta)_* \mu_\gamma = f_{\delta, \gamma} \, \mathrm{Leb}_{[0, 1)}$. -/
theorem map_betaMap_parryMeasure_eq_withDensity {δ γ : ℝ} (hδ : 1 < δ) (hγ : 1 < γ) :
    (parryMeasure γ).map (betaMap δ) =
      (volume.restrict (Ico (0 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (pushParryDensity δ γ x) := by
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hterm_meas : ∀ l : ℕ, Measurable fun x : ℝ ↦ ENNReal.ofReal
      (if (x + (l : ℝ)) / δ < 1 then (1 / δ) * parryDensity γ ((x + (l : ℝ)) / δ) else 0) :=
    fun l ↦ (Measurable.ite
      (measurableSet_lt ((measurable_id.add measurable_const).div_const δ) measurable_const)
      (measurable_const.mul ((antitone_parryDensity hγ).measurable.comp
        ((measurable_id.add measurable_const).div_const δ)))
      measurable_const).ennreal_ofReal
  have hbranch : ∀ (B : Set ℝ), MeasurableSet B → B ⊆ Ico (0 : ℝ) 1 → ∀ l : ℕ,
      (∫⁻ y in (betaMap δ ⁻¹' B) ∩ betaBranch δ l, ENNReal.ofReal (parryDensity γ y) ∂volume) =
        ∫⁻ x in B, ENNReal.ofReal (if (x + (l : ℝ)) / δ < 1 then
          (1 / δ) * parryDensity γ ((x + (l : ℝ)) / δ) else 0) ∂volume := by
    intro B hB hBI l
    let gl : ℝ → ℝ≥0∞ := B.indicator fun x ↦ ENNReal.ofReal
      (if (x + (l : ℝ)) / δ < 1 then (1 / δ) * parryDensity γ ((x + (l : ℝ)) / δ) else 0)
    have hgl : Measurable gl := (hterm_meas l).indicator hB
    have hm : ∀ y, y ∈ (betaMap δ ⁻¹' B) ∩ betaBranch δ l ↔ δ * y - l ∈ B ∧ y < 1 := fun y ↦
      ⟨fun hy ↦ ⟨betaMap_eq_on_betaBranch δ l hy.2 ▸ hy.1,
        (betaBranch_of_pos hδ0 l ▸ hy.2).2.trans_le (min_le_right _ _)⟩,
      fun ⟨hxB, hy1⟩ ↦
        have hyBr : y ∈ betaBranch δ l := (betaBranch_of_pos hδ0 l).symm ▸
          ⟨(div_le_iff₀' hδ0).mpr (by linarith [(hBI hxB).1]),
            lt_min ((lt_div_iff₀' hδ0).mpr (by linarith [(hBI hxB).2])) hy1⟩
        ⟨by rw [mem_preimage, betaMap_eq_on_betaBranch δ l hyBr]; exact hxB, hyBr⟩⟩
    have hpt : ∀ y, indicator ((betaMap δ ⁻¹' B) ∩ betaBranch δ l)
        (fun y ↦ ENNReal.ofReal (parryDensity γ y)) y = ENNReal.ofReal δ * gl (δ * y - l) := by
      intro y
      have harg : (δ * y - l + l) / δ = y := by rw [sub_add_cancel, mul_div_cancel_left₀ y hδ0.ne']
      by_cases hy : y ∈ (betaMap δ ⁻¹' B) ∩ betaBranch δ l
      · obtain ⟨hxB, hy1⟩ := (hm y).mp hy
        simp only [indicator_of_mem hy, gl, indicator_of_mem hxB, harg, hy1, ↓reduceIte,
          ← ENNReal.ofReal_mul hδ0.le, ← mul_assoc, mul_one_div_cancel hδ0.ne', one_mul]
      · rw [indicator_of_notMem hy]; dsimp [gl]; by_cases hxB : δ * y - l ∈ B
        · have hn : ¬ y < 1 := fun h1 ↦ hy ((hm y).mpr ⟨hxB, h1⟩)
          rw [indicator_of_mem hxB, harg]; simp [hn]
        · simp [indicator_of_notMem hxB]
    rw [← lintegral_indicator ((hB.preimage (measurable_betaMap δ)).inter
        (betaBranch_of_pos hδ0 l ▸ measurableSet_Ico))]
    simp_rw [hpt]
    rw [lintegral_const_mul (ENNReal.ofReal δ) (f := fun y ↦ gl (δ * y - l))
        (hgl.comp ((measurable_const_mul δ).sub measurable_const)),
      ← lintegral_map (f := fun z ↦ gl (z - l)) (hgl.comp (measurable_id.sub measurable_const))
        (measurable_const_mul δ), Real.map_volume_mul_left hδ0.ne', lintegral_smul_measure,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hδ0),
      show (∫⁻ z, gl (z - l) ∂volume) = ∫⁻ x, gl x ∂volume by
        simpa [sub_eq_add_neg] using lintegral_add_right_eq_self gl (-l),
      ← mul_assoc, ← ENNReal.ofReal_mul hδ0.le, mul_inv_cancel₀ hδ0.ne', ENNReal.ofReal_one,
      one_mul, lintegral_indicator hB]
  ext A hA
  rw [Measure.map_apply (measurable_betaMap δ) hA, parryMeasure_def,
    withDensity_apply _ (hA.preimage (measurable_betaMap δ)),
    Measure.restrict_restrict (hA.preimage (measurable_betaMap δ)),
    withDensity_apply _ hA, Measure.restrict_restrict hA]
  let B : Set ℝ := A ∩ Ico 0 1
  have hB : MeasurableSet B := hA.inter measurableSet_Ico
  have hlhs : (betaMap δ ⁻¹' A) ∩ Ico 0 1 =
      ⋃ l ∈ (Finset.univ : Finset (Fin ⌈δ⌉₊)), (betaMap δ ⁻¹' B) ∩ betaBranch δ l.1 := by
    ext y
    exact ⟨fun ⟨hyA, hyI⟩ ↦ let ⟨l, hly⟩ := mem_iUnion.mp ((iUnion_fin_betaBranch hδ0) ▸ hyI)
      mem_biUnion (Finset.mem_univ l) ⟨⟨hyA, betaMap_mem_Ico δ y⟩, hly⟩,
      fun hy ↦ let ⟨l, _, ⟨hyA, _⟩, hly⟩ := mem_iUnion₂.mp hy
       ⟨hyA, betaBranch_subset_Ico δ l.1 hly⟩⟩
  have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin ⌈δ⌉₊)))
      (fun l : Fin ⌈δ⌉₊ ↦ (betaMap δ ⁻¹' B) ∩ betaBranch δ l.1) := fun _ _ _ _ hk ↦
    (pairwise_disjoint_betaBranch δ (Fin.val_ne_of_ne hk)).mono inter_subset_right
      inter_subset_right
  rw [hlhs, lintegral_biUnion_finset hdisj fun l _ ↦ (hB.preimage (measurable_betaMap δ)).inter
    (betaBranch_of_pos hδ0 l.1 ▸ measurableSet_Ico)]
  simp_rw [hbranch B hB inter_subset_right]
  rw [← lintegral_finsetSum' _ fun l _ ↦ (hterm_meas l.1).aemeasurable]
  refine setLIntegral_congr_fun hB fun x hxB ↦ ?_
  rw [pushParryDensity_eq_branchSum hδ hγ hxB.2, ENNReal.ofReal_sum_of_nonneg fun l _ ↦ by
    split_ifs
    · exact mul_nonneg (by positivity) (div_nonneg (unnormParryDensity_nonneg' hγ0.le _)
        (parryNormConst_pos_of_one_lt hγ).le)
    · exact le_rfl]

/-- **Equal-Product Exclusion**: let $\gamma > 1$ be a real non-integer and let $n, m \ge 2$ be
distinct integers such that $\gamma / n > 1$ and $\gamma / m > 1$. Then
$(T_{\gamma / n})_* \mu_\gamma \ne (T_{\gamma / m})_* \mu_\gamma$. -/
theorem map_betaMap_parryMeasure_ne_of_nat_ne {γ : ℝ} (hγ : 1 < γ)
    (hγ_not_nat : ∀ k : ℕ, γ ≠ k) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hnm : n ≠ m)
    (hδn : 1 < γ / n) (hδm : 1 < γ / m) :
    (parryMeasure γ).map (betaMap (γ / n)) ≠ (parryMeasure γ).map (betaMap (γ / m)) := by
  suffices hlt_ne : ∀ {a b : ℕ}, 2 ≤ a → 2 ≤ b → b < a → 1 < γ / a → 1 < γ / b →
      (parryMeasure γ).map (betaMap (γ / a)) ≠ (parryMeasure γ).map (betaMap (γ / b)) by
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · exact (hlt_ne hm hn hlt hδm hδn).symm
    · exact hlt_ne hn hm hgt hδn hδm
  intro a b ha hb hba hδa hδb hmap
  let δ : ℝ := γ / a
  let ε : ℝ := γ / b
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [map_betaMap_parryMeasure_eq_withDensity hδa hγ,
    map_betaMap_parryMeasure_eq_withDensity hδb hγ] at hmap
  have hdens : EqOn (pushParryDensity δ γ) (pushParryDensity ε γ) (Ico (0 : ℝ) 1) :=
    eqOn_Ico_of_withDensity_eq_of_tendsto_nhdsGT
      (fun x _ ↦ pushParryDensity_nonneg hδa hγ x)
      (fun x _ ↦ pushParryDensity_nonneg hδb hγ x)
      (integrableOn_pushParryDensity_Ico hδa hγ)
      (integrableOn_pushParryDensity_Ico hδb hγ)
      (fun x _ ↦ tendsto_pushParryDensity_nhdsGT hδa hγ x)
      (fun x _ ↦ tendsto_pushParryDensity_nhdsGT hδb hγ x) hmap
  have h0 : pushParryDensity δ γ 0 = pushParryDensity ε γ 0 := hdens ⟨le_rfl, zero_lt_one⟩
  have hlim_eq :
      (δ * parryNormConst γ)⁻¹ * ∑' k : ℕ, (1 / γ) ^ k *
          (((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
            if upperBetaMap δ (upperBetaOrbit γ k) = 1 then 1 else 0) =
      (ε * parryNormConst γ)⁻¹ * ∑' k : ℕ, (1 / γ) ^ k *
          (((Nat.ceil (ε * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) +
            if upperBetaMap ε (upperBetaOrbit γ k) = 1 then 1 else 0) := by
    have hcongr_nhds : pushParryDensity δ γ =ᶠ[nhdsWithin 1 (Iio 1)] pushParryDensity ε γ := by
      refine mem_of_superset (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)) fun y hy ↦ ?_
      exact hdens ⟨hy.1.le, hy.2⟩
    have ht1 := tendsto_pushParryDensity_nhdsLT_one hδa hγ
    have ht2 := (tendsto_pushParryDensity_nhdsLT_one hδb hγ).congr' hcongr_nhds.symm
    exact tendsto_nhds_unique ht1 ht2
  have hsub_eq :
      (δ * parryNormConst γ)⁻¹ * ∑' k : ℕ, (1 / γ) ^ k *
          (if upperBetaMap δ (upperBetaOrbit γ k) < 1 then 1 else 0) =
      (ε * parryNormConst γ)⁻¹ * ∑' k : ℕ, (1 / γ) ^ k *
          (if upperBetaMap ε (upperBetaOrbit γ k) < 1 then 1 else 0) := by
    rw [← pushParryDensity_zero_sub_lim hδa hγ, ← pushParryDensity_zero_sub_lim hδb hγ,
      h0, hlim_eq]
  let S_a : ℝ := ∑' k : ℕ, (1 / γ) ^ k *
    (if upperBetaMap δ (upperBetaOrbit γ k) < 1 then 1 else 0)
  let S_b : ℝ := ∑' k : ℕ, (1 / γ) ^ k *
    (if upperBetaMap ε (upperBetaOrbit γ k) < 1 then 1 else 0)
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hZγ_ne : parryNormConst γ ≠ 0 := (parryNormConst_pos_of_one_lt hγ).ne'
  have hmul_S : (a : ℝ) * S_a = (b : ℝ) * S_b := by
    have hmul' : (γ * parryNormConst γ) * ((δ * parryNormConst γ)⁻¹ * S_a) =
        (γ * parryNormConst γ) * ((ε * parryNormConst γ)⁻¹ * S_b) :=
      congr_arg ((γ * parryNormConst γ) * ·) hsub_eq
    have hL : (γ * parryNormConst γ) * ((δ * parryNormConst γ)⁻¹ * S_a) = (a : ℝ) * S_a := by
      dsimp only [δ]; field_simp [hγ0.ne', hZγ_ne, ha_pos.ne']
    have hR : (γ * parryNormConst γ) * ((ε * parryNormConst γ)⁻¹ * S_b) = (b : ℝ) * S_b := by
      dsimp only [ε]; field_simp [hγ0.ne', hZγ_ne, hb_pos.ne']
    rwa [hL, hR] at hmul'
  have hδ_not_nat : ∀ r : ℕ, δ ≠ r := fun r hr ↦ by
    apply hγ_not_nat (a * r)
    rw [show γ = (a : ℝ) * δ by dsimp only [δ]; field_simp [ha_pos.ne'], hr]
    push_cast; ring
  have hk0 : upperBetaMap δ (upperBetaOrbit γ 0) < 1 := by
    rw [upperBetaOrbit_zero]
    have hmem := upperBetaMap_mem_Ioc (zero_lt_one.trans hδa) zero_lt_one
    refine lt_of_le_of_ne hmem.2 fun h1 ↦ ?_
    rw [upperBetaMap_apply, mul_one] at h1
    have hc_pos : 1 ≤ Nat.ceil δ := Nat.ceil_pos.mpr (zero_lt_one.trans hδa)
    have hsub : ((Nat.ceil δ - 1 : ℕ) : ℝ) = (Nat.ceil δ : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    have hnat : δ = (Nat.ceil δ : ℕ) := by linarith
    exact hδ_not_nat (Nat.ceil δ) hnat
  have hstep_lt : ∀ k : ℕ, upperBetaMap δ (upperBetaOrbit γ k) = 1 →
      upperBetaMap δ (upperBetaOrbit γ (k + 1)) < 1 := by
    intro k hk1
    have hk_pos : 0 < upperBetaOrbit γ k := upperBetaOrbit_pos hγ0 k
    have hδ0 : 0 < δ := zero_lt_one.trans hδa
    have hc_pos : 1 ≤ Nat.ceil (δ * upperBetaOrbit γ k) :=
      Nat.ceil_pos.mpr (mul_pos hδ0 hk_pos)
    have hδbk : δ * upperBetaOrbit γ k = (Nat.ceil (δ * upperBetaOrbit γ k) : ℝ) := by
      rw [upperBetaMap_apply] at hk1
      have hcast : ((Nat.ceil (δ * upperBetaOrbit γ k) - 1 : ℕ) : ℝ) =
          (Nat.ceil (δ * upperBetaOrbit γ k) : ℝ) - 1 := by
        rw [Nat.cast_sub hc_pos, Nat.cast_one]
      linarith
    have hγ_eq_aδ : γ = (a : ℝ) * δ := by dsimp only [δ]; field_simp [ha_pos.ne']
    have hγbk : γ * upperBetaOrbit γ k =
        ((a * Nat.ceil (δ * upperBetaOrbit γ k) : ℕ) : ℝ) := by
      calc γ * upperBetaOrbit γ k = (a : ℝ) * (δ * upperBetaOrbit γ k) := by
            rw [hγ_eq_aδ]; ring
        _ = (a : ℝ) * (Nat.ceil (δ * upperBetaOrbit γ k) : ℝ) := by nth_rw 1 [hδbk]
        _ = ((a * Nat.ceil (δ * upperBetaOrbit γ k) : ℕ) : ℝ) := by push_cast; ring
    have hbk1 : upperBetaOrbit γ (k + 1) = 1 := by
      rw [upperBetaOrbit_succ, upperBetaMap_apply, hγbk]
      have hceil_nat : Nat.ceil (((a * Nat.ceil (δ * upperBetaOrbit γ k) : ℕ) : ℝ)) =
          a * Nat.ceil (δ * upperBetaOrbit γ k) := Nat.ceil_natCast _
      rw [hceil_nat]
      have hapos : 1 ≤ a * Nat.ceil (δ * upperBetaOrbit γ k) :=
        Nat.mul_pos (by omega) hc_pos
      rw [Nat.cast_sub hapos, Nat.cast_one]
      ring
    rw [hbk1]
    simpa [upperBetaOrbit_zero] using hk0
  have h_pair : ∀ j : ℕ,
      (if upperBetaMap δ (upperBetaOrbit γ (2 * j + 1)) < 1 then (1 / γ) ^ (2 * j + 1) else 0) +
        (if upperBetaMap δ (upperBetaOrbit γ (2 * j + 2)) < 1 then (1 / γ) ^ (2 * j + 2) else 0) ≥
        (1 / γ) ^ (2 * j + 2) := fun j ↦ by
    have hmem1 := upperBetaMap_mem_Ioc (zero_lt_one.trans hδa) (upperBetaOrbit_pos hγ0 (2 * j + 1))
    rcases eq_or_lt_of_le hmem1.2 with h1 | h1
    · have h2 : upperBetaMap δ (upperBetaOrbit γ (2 * j + 2)) < 1 := hstep_lt (2 * j + 1) h1
      dsimp only [δ] at h2 ⊢
      simp only [h1, lt_irrefl, h2, ↓reduceIte, zero_add]
      exact le_refl _
    · have hpow_le : (1 / γ) ^ (2 * j + 2) ≤ (1 / γ) ^ (2 * j + 1) := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hγ0).mpr hγ.le)
      dsimp only [δ]
      simp only [h1, ↓reduceIte]
      have hnn : 0 ≤ (if upperBetaMap (γ / (a : ℝ)) (upperBetaOrbit γ (2 * j + 2)) < 1 then
          (1 / γ) ^ (2 * j + 2) else 0) := by split_ifs <;> positivity
      linarith
  have hs_a : Summable (fun k : ℕ ↦ (1 / γ) ^ k *
      if upperBetaMap δ (upperBetaOrbit γ k) < 1 then 1 else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num))
      (fun _ ↦ mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num))
      (summable_inv_beta_pow hγ)
  have hs_b : Summable (fun k : ℕ ↦ (1 / γ) ^ k *
      if upperBetaMap ε (upperBetaOrbit γ k) < 1 then 1 else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num))
      (fun _ ↦ mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num))
      (summable_inv_beta_pow hγ)
  have hSb_le : S_b ≤ γ / (γ - 1) := by
    have htsum_b : ∑' k : ℕ, (1 / γ) ^ k = γ / (γ - 1) := by
      rw [tsum_geometric_of_lt_one (by positivity) ((div_lt_one hγ0).mpr hγ)]
      field_simp [hγ0.ne', (sub_pos.mpr hγ).ne']
    rw [← htsum_b]
    exact Summable.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right (by positivity)
      (by split_ifs <;> norm_num)) hs_b (summable_inv_beta_pow hγ)
  have hSa_ge : γ ^ 2 / (γ ^ 2 - 1) ≤ S_a := by
    have h1 : S_a = 1 + ∑' k : ℕ, (1 / γ) ^ (k + 1) *
        (if upperBetaMap δ (upperBetaOrbit γ (k + 1)) < 1 then 1 else 0) := by
      dsimp only [S_a]
      rw [hs_a.tsum_eq_zero_add]
      simp only [pow_zero, one_mul, hk0, ↓reduceIte]
    let f_tail : ℕ → ℝ := fun k ↦ (1 / γ) ^ (k + 1) *
      (if upperBetaMap δ (upperBetaOrbit γ (k + 1)) < 1 then 1 else 0)
    have htail_s : Summable f_tail := hs_a.comp_injective (add_left_injective 1)
    have heven : Summable (fun j : ℕ ↦ f_tail (2 * j)) :=
      htail_s.comp_injective fun i j h ↦ by omega
    have hodd : Summable (fun j : ℕ ↦ f_tail (2 * j + 1)) :=
      htail_s.comp_injective fun i j h ↦ by omega
    have hpair_s : Summable (fun j : ℕ ↦ f_tail (2 * j) + f_tail (2 * j + 1)) := heven.add hodd
    have htail_eq : ∑' k : ℕ, f_tail k = ∑' j : ℕ, (f_tail (2 * j) + f_tail (2 * j + 1)) := by
      rw [← tsum_even_add_odd heven hodd, Summable.tsum_add heven hodd]
    have hgeom2 : Summable (fun j : ℕ ↦ (1 / γ) ^ (2 * j + 2)) :=
      (summable_inv_beta_pow hγ).comp_injective fun i j h ↦ by omega
    have hgeom2_val : ∑' j : ℕ, (1 / γ) ^ (2 * j + 2) = 1 / (γ ^ 2 - 1) := by
      have hrew : (fun j : ℕ ↦ (1 / γ) ^ (2 * j + 2)) =
          fun j ↦ (1 / γ) ^ 2 * ((1 / γ) ^ 2) ^ j := by
        ext j; rw [pow_add, pow_mul, mul_comm]
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
        (pow_lt_one₀ (by positivity) ((div_lt_one hγ0).mpr hγ) (by norm_num))]
      have hγ2 : γ ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hγ0.ne', hγ2]
    have htail_ge : 1 / (γ ^ 2 - 1) ≤ ∑' k : ℕ, f_tail k := by
      rw [htail_eq, ← hgeom2_val]
      refine Summable.tsum_le_tsum (fun j ↦ ?_) hgeom2 hpair_s
      have hp := h_pair j
      dsimp only [f_tail]
      simpa only [show 2 * j + 1 + 1 = 2 * j + 2 by omega, mul_ite, mul_one, mul_zero] using hp
    have hγ2_eq : 1 + 1 / (γ ^ 2 - 1) = γ ^ 2 / (γ ^ 2 - 1) := by
      have hγ2 : γ ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hγ2]; ring
    linarith [h1, htail_ge, hγ2_eq]
  have hineq1 : (a : ℝ) * (γ ^ 2 / (γ ^ 2 - 1)) ≤ (b : ℝ) * (γ / (γ - 1)) := by
    calc (a : ℝ) * (γ ^ 2 / (γ ^ 2 - 1)) ≤ (a : ℝ) * S_a :=
          mul_le_mul_of_nonneg_left hSa_ge ha_pos.le
      _ = (b : ℝ) * S_b := hmul_S
      _ ≤ (b : ℝ) * (γ / (γ - 1)) := mul_le_mul_of_nonneg_left hSb_le hb_pos.le
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ2_pos : 0 < γ ^ 2 - 1 := by nlinarith
  have hineq2 : (a : ℝ) * γ ≤ (b : ℝ) * (γ + 1) := by
    have hmul' := mul_le_mul_of_nonneg_right hineq1 hγ2_pos.le
    have hL : (a : ℝ) * (γ ^ 2 / (γ ^ 2 - 1)) * (γ ^ 2 - 1) = γ * ((a : ℝ) * γ) := by
      field_simp [hγ2_pos.ne']
    have hR : (b : ℝ) * (γ / (γ - 1)) * (γ ^ 2 - 1) = γ * ((b : ℝ) * (γ + 1)) := by
      have hfac : γ ^ 2 - 1 = (γ - 1) * (γ + 1) := by ring
      rw [hfac]; field_simp [hγ_sub.ne']
    rw [hL, hR] at hmul'
    exact le_of_mul_le_mul_left hmul' hγ0
  have ha_sub_b : (1 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
    have hsub1 : 1 ≤ a - b := by omega
    rw [← Nat.cast_sub hba.le]
    exact_mod_cast hsub1
  have hγ_gt_a : (a : ℝ) < γ := by
    have hlt1 : (a : ℝ) < (a : ℝ) * δ := lt_mul_of_one_lt_right ha_pos hδa
    have hmul_a : (a : ℝ) * δ = γ := by dsimp only [δ]; field_simp [ha_pos.ne']
    linarith
  have hcontra : (b : ℝ) < γ := by
    have : (b : ℝ) < (a : ℝ) := by exact_mod_cast hba
    linarith
  nlinarith

end Papers.arxiv_2603_12877
