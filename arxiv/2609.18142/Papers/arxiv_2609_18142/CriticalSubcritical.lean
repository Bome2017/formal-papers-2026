/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ji, Kai Sheng, "Sharp Born--Infeld
   Sobolev inequality and extremal functions on the lattice graph $\mathbb Z^N$",
   arXiv:2609.18142, https://arxiv.org/abs/2609.18142. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18142.Functional

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical, Subcritical, and Sharp Positivity Theory for the Lattice Born--Infeld Inequality

This module formalizes the threshold characterization, sharp Sobolev lower bound, subcritical
vanishing, and critical constant identification and nonattainment for the discrete Born--Infeld
Sobolev inequality on the integer lattice graph $\mathbb{Z}^N$ ($N \ge 3$):

1. **Quantitative Sobolev lower bound**: `Papers.arxiv_2609_18142.lower_bound_optimalConst` proves
   that
   for $\alpha \ge 2^*$, the optimal Born--Infeld Sobolev constant satisfies
   $C_{N,\alpha} \ge \kappa_{p_\alpha} \mathcal{S}_{p_\alpha} > 0$.
2. **Subcritical vanishing and positivity criterion**:
   `Papers.arxiv_2609_18142.optimalConst_subcritical_eq_zero`,
   `Papers.arxiv_2609_18142.optimalConst_pos_iff`,
   and `Papers.arxiv_2609_18142.thm_subcritical` show that for $\alpha > 2$, $C_{N,\alpha} = 0$
   when
   $2 < \alpha < 2^*$ and $0 < \kappa_{p_\alpha} \mathcal{S}_{p_\alpha} \le C_{N,\alpha} \le 2N$
   when $\alpha \ge 2^*$.
3. **Critical constant and nonattainment**: `Papers.arxiv_2609_18142.optimalConst_criticalExp`,
   `Papers.arxiv_2609_18142.strict_ineq_optimalConst_criticalExp`,
   `Papers.arxiv_2609_18142.not_attained_optimalConst_criticalExp`, and
   `Papers.arxiv_2609_18142.thm_main`
   prove that $C_{N,2^*} = \frac{1}{2} \mathcal{S}_2$ via small-gradient dominated convergence and
   that $C_{N,2^*}$ is strictly never attained on $X \setminus \{0\}$.

## Main declarations

- `Papers.arxiv_2609_18142.lower_bound_optimalConst`
- `Papers.arxiv_2609_18142.optimalConst_subcritical_eq_zero`
- `Papers.arxiv_2609_18142.optimalConst_pos_iff`, `Papers.arxiv_2609_18142.thm_subcritical`
- `Papers.arxiv_2609_18142.optimalConst_criticalExp`,
  `Papers.arxiv_2609_18142.strict_ineq_optimalConst_criticalExp`,
  `Papers.arxiv_2609_18142.not_attained_optimalConst_criticalExp`,
  `Papers.arxiv_2609_18142.thm_main`

## Source correspondence

Formalizes Section 3 of
`Sharp_Born-Infeld_Sobolev_Inequality_and_Extremal_Functions_on_the_Lattice_Graph_ZN.tex`
(`arXiv:2609.18142`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_18142

open DiscreteSobolev

/-! ### 1. Lower bound in the critical and supercritical regimes (`lem:estimate`) -/

section LowerBound

private lemma tsum_toFun_rpow_pos_of_ne_zero {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα : 0 < α)
    {u : LatticeD1p N 2 one_le_two}
    (hℓp : Memℓp (LatticeD1p.toFun one_le_two (by exact_mod_cast (by omega : 2 < N)) u)
      (ENNReal.ofReal α))
    (hu0 : u ≠ 0) :
    0 < ∑' x : Fin N → ℤ,
      |LatticeD1p.toFun one_le_two
        (by exact_mod_cast (by omega : 2 < N)) u x| ^ α := by
  have hex : ∃ x₀ : Fin N → ℤ,
      LatticeD1p.toFun one_le_two
        (by exact_mod_cast (by omega : 2 < N)) u x₀ ≠ 0 := by
    by_contra! hall
    exact hu0 (LatticeD1p.toFun_injective one_le_two
      (by exact_mod_cast (by omega : 2 < N))
      (by rw [LatticeD1p.toFun_zero]; exact funext hall))
  obtain ⟨x₀, hx₀⟩ := hex
  have hsumm : Summable fun x : Fin N → ℤ ↦
      |LatticeD1p.toFun one_le_two
        (by exact_mod_cast (by omega : 2 < N)) u x| ^ α :=
    (memℓp_iff_summable_rpow hα _).mp hℓp
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hx₀) α).trans_le
    (hsumm.le_tsum x₀ fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

private lemma kappa_sobolev_mul_tsum_le_bornInfeldEnergy {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N ≤ α) {u : LatticeD1p N 2 one_le_two}
    (hu : u ∈ admissibleSet N) :
    have hp1 : 1 ≤ pAlpha N α :=
      one_le_two.trans ((two_le_pAlpha_iff hN ((criticalExp_pos hN).trans_le hα)).mpr hα)
    have hpN : pAlpha N α < (N : ℝ) :=
      pAlpha_lt_N (by omega) ((criticalExp_pos hN).trans_le hα)
    kappaConst (pAlpha N α) * latticeSobolevConst N (pAlpha N α) hp1 hpN *
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun one_le_two
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ^
          ((N : ℝ) / ((N : ℝ) + α)) ≤
      bornInfeldEnergy u := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans_le hα
  have hp2 : 2 ≤ pAlpha N α := (two_le_pAlpha_iff hN hα0).mpr hα
  have hp1 : 1 ≤ pAlpha N α := one_le_two.trans hp2
  have hpN : pAlpha N α < (N : ℝ) := pAlpha_lt_N (by omega) hα0
  obtain ⟨w, hw_fun, hw_norm⟩ := exists_latticeD1p_pAlpha_of_mem_admissibleSet hN hα hu
  have hconj : TauCeti.sobolevConjugate N (pAlpha N α) = α :=
    sobolevConjugate_pAlpha (by omega) hα0
  have htsum_eq : ∑' x : Fin N → ℤ,
      |LatticeD1p.toFun one_le_two
        (by exact_mod_cast (by omega : 2 < N)) u x| ^ α =
      ‖LatticeD1p.toLpStar hp1 hpN w‖ ^ α := by
    calc ∑' x : Fin N → ℤ,
          |LatticeD1p.toFun one_le_two
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ α
        = ∑' x : Fin N → ℤ,
            |LatticeD1p.toFun hp1 hpN w x| ^
              TauCeti.sobolevConjugate N (pAlpha N α) := by
          rw [hw_fun, hconj]
      _ = ‖LatticeD1p.toLpStar hp1 hpN w‖ ^
            TauCeti.sobolevConjugate N (pAlpha N α) :=
          (LatticeD1p.norm_toLpStar_rpow_eq_tsum hp1 hpN w).symm
      _ = ‖LatticeD1p.toLpStar hp1 hpN w‖ ^ α :=
          congrArg (‖LatticeD1p.toLpStar hp1 hpN w‖ ^ ·) hconj
  have hrpow_eq :
      (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun one_le_two
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ^
        ((N : ℝ) / ((N : ℝ) + α)) =
      ‖LatticeD1p.toLpStar hp1 hpN w‖ ^ pAlpha N α := by
    rw [htsum_eq, ← Real.rpow_mul (lp.norm_nonneg' _), ← pAlpha_div_self N hα0.ne',
      mul_div_cancel₀ _ hα0.ne']
  have hsob : kappaConst (pAlpha N α) * latticeSobolevConst N (pAlpha N α) hp1 hpN *
      ‖LatticeD1p.toLpStar hp1 hpN w‖ ^ pAlpha N α ≤
      kappaConst (pAlpha N α) * ‖w‖ ^ pAlpha N α := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (latticeSobolevConst_mul_norm_toLpStar_rpow_le hp1 hpN w) (kappaConst_pos hp2).le
  have hbi : kappaConst (pAlpha N α) * ‖w‖ ^ pAlpha N α ≤ bornInfeldEnergy u := by
    rw [hw_norm, ← latticeEdgeEnergySum_mul_left, bornInfeldEnergy_def]
    refine latticeEdgeEnergySum_mono_of_nonneg
      (fun x y ↦ mul_nonneg (kappaConst_pos hp2).le (Real.rpow_nonneg (abs_nonneg _) _))
      (fun x y hxy ↦ ?_) (summable_bornInfeldDensity hu)
    have hadm := hu x y hxy
    have hs : |LatticeD1p.edgeDiff u x y| ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _, by nlinarith [abs_nonneg (LatticeD1p.edgeDiff u x y)]⟩
    have hexp : (|LatticeD1p.edgeDiff u x y| ^ 2) ^ (pAlpha N α / 2) =
        |LatticeD1p.edgeDiff u x y| ^ pAlpha N α := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    simpa only [hexp] using kappaConst_mul_rpow_le_one_sub_sqrt hp2 hs
  rw [hrpow_eq]
  exact hsob.trans hbi

/-- For `3 ≤ N` and `criticalExp N ≤ α`, the optimal Born--Infeld Sobolev constant satisfies the
strictly positive lower bound `0 < κ_{p_α} * S_{p_α} ≤ optimalConst hN α`. -/
theorem lower_bound_optimalConst {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα : criticalExp N ≤ α) :
    have hp1 : 1 ≤ pAlpha N α :=
      one_le_two.trans ((two_le_pAlpha_iff hN ((criticalExp_pos hN).trans_le hα)).mpr hα)
    have hpN : pAlpha N α < (N : ℝ) :=
      pAlpha_lt_N (by omega) ((criticalExp_pos hN).trans_le hα)
    0 < kappaConst (pAlpha N α) * latticeSobolevConst N (pAlpha N α) hp1 hpN ∧
      kappaConst (pAlpha N α) * latticeSobolevConst N (pAlpha N α) hp1 hpN ≤
        optimalConst hN α := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans_le hα
  have hp2 : 2 ≤ pAlpha N α := (two_le_pAlpha_iff hN hα0).mpr hα
  have hp1 : 1 ≤ pAlpha N α := one_le_two.trans hp2
  have hpN : pAlpha N α < (N : ℝ) := pAlpha_lt_N (by omega) hα0
  refine ⟨mul_pos (kappaConst_pos hp2) (latticeSobolevConst_pos hp1 hpN), ?_⟩
  rw [optimalConst_def]
  refine le_csInf (optimalConst_set_nonempty hN α) ?_
  rintro _ ⟨u, hu, hℓp, hu0, rfl⟩
  have hden_pos : 0 <
      (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun one_le_two
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ^
        ((N : ℝ) / ((N : ℝ) + α)) :=
    Real.rpow_pos_of_pos (tsum_toFun_rpow_pos_of_ne_zero hN hα0 hℓp hu0) _
  exact (le_div_iff₀ hden_pos).mpr (kappa_sobolev_mul_tsum_le_bornInfeldEnergy hN hα hu)

end LowerBound

/-! ### 2. Subcritical vanishing and positivity criterion (`thm:subcritical`) -/

section Subcritical

/-- In the subcritical range `2 < α < criticalExp N` (`3 ≤ N`), the optimal Born--Infeld Sobolev
constant vanishes: `optimalConst hN α = 0`. -/
theorem optimalConst_subcritical_eq_zero {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα2 : 2 < α) (hαcrit : α < criticalExp N) :
    optimalConst hN α = 0 := by
  have hα0 : 0 < α := (by norm_num : (0 : ℝ) < 2).trans hα2
  have hp_lt2 : pAlpha N α < 2 :=
    lt_of_not_ge (mt (two_le_pAlpha_iff hN hα0).mp (not_le.mpr hαcrit))
  refine le_antisymm ?_ (optimalConst_nonneg hN α)
  let φ : (Fin N → ℤ) →₀ ℝ := Finsupp.single (0 : Fin N → ℤ) (1 : ℝ)
  let u₀ : LatticeD1p N 2 one_le_two := LatticeD1p.ofCc N 2 one_le_two φ
  have hu₀_adm : u₀ ∈ admissibleSet N := (bornInfeldEnergy_single_zero N).1
  have htoFun₀ : LatticeD1p.toFun one_le_two
      (by exact_mod_cast (by omega : 2 < N)) u₀ = φ :=
    LatticeD1p.toFun_ofCc one_le_two (by exact_mod_cast (by omega : 2 < N)) φ
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrArg (LatticeD1p.toFun one_le_two
      (by exact_mod_cast (by omega : 2 < N))) h0) 0
    simp [htoFun₀, φ] at hval
  have hbound : ∀ k : ℕ,
      optimalConst hN α ≤ ‖u₀‖ ^ 2 * ((k : ℝ) + 1) ^ (pAlpha N α - 2) := fun k ↦ by
    let t : ℝ := (k : ℝ) + 1
    have ht1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    let c : ℝ := t⁻¹
    have hc0 : 0 < c := inv_pos.mpr ht0
    have hc_abs : |c| ≤ 1 := by
      rw [abs_of_pos hc0]
      exact inv_le_one_of_one_le₀ ht1
    have hu_adm : c • u₀ ∈ admissibleSet N := smul_mem_admissibleSet_of_abs_le_one hu₀_adm hc_abs
    have hu_ne : c • u₀ ≠ 0 := smul_ne_zero hc0.ne' hu₀_ne
    have htoFun_k : LatticeD1p.toFun one_le_two
        (by exact_mod_cast (by omega : 2 < N)) (c • u₀) = c • (φ : (Fin N → ℤ) → ℝ) := by
      rw [LatticeD1p.toFun_smul, htoFun₀]
    have hℓp : Memℓp (LatticeD1p.toFun one_le_two
        (by exact_mod_cast (by omega : 2 < N)) (c • u₀)) (ENNReal.ofReal α) := by
      have hsupp : Function.support (c • (φ : (Fin N → ℤ) → ℝ)) ⊆ φ.support := by
        intro x hx
        simp only [Pi.smul_apply, smul_eq_mul, Function.mem_support, ne_eq] at hx
        exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hx)
      rw [htoFun_k]
      exact (memℓp_zero (φ.support.finite_toSet.subset hsupp)).of_exponent_ge bot_le
    have htsum : ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun one_le_two
          (by exact_mod_cast (by omega : 2 < N)) (c • u₀) x| ^ α = c ^ α := by
      rw [htoFun_k, tsum_eq_single (0 : Fin N → ℤ)]
      · simp [φ, abs_of_pos hc0]
      · intro x hx
        simp [φ, hx, Real.zero_rpow hα0.ne']
    have hden : (c ^ α) ^ ((N : ℝ) / ((N : ℝ) + α)) = t ^ (-pAlpha N α) := by
      have hexp : α * ((N : ℝ) / ((N : ℝ) + α)) = pAlpha N α := by rw [pAlpha_def]; ring
      rw [← Real.rpow_mul hc0.le, hexp]
      dsimp [c]
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
    have hnum : bornInfeldEnergy (c • u₀) ≤ c ^ 2 * ‖u₀‖ ^ 2 := by
      calc bornInfeldEnergy (c • u₀) ≤ ‖c • u₀‖ ^ 2 := bornInfeldEnergy_le_norm_sq hu_adm
        _ = c ^ 2 * ‖u₀‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg hc0.le]
            ring
    have hle := optimalConst_le_div hN hu_adm hℓp hu_ne
    rw [htsum, hden] at hle
    have hquot : c ^ 2 * ‖u₀‖ ^ 2 / t ^ (-pAlpha N α) = ‖u₀‖ ^ 2 * t ^ (pAlpha N α - 2) := by
      have hc2 : c ^ 2 = t ^ (-2 : ℝ) := by
        dsimp [c]
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_two, inv_pow]
      rw [hc2, mul_comm (t ^ (-2 : ℝ)), mul_div_assoc, ← Real.rpow_sub ht0]
      congr 2; ring
    exact hle.trans ((div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos ht0 _).le).trans_eq
      hquot)
  have htend_base : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend_pow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (pAlpha N α - 2)) atTop (𝓝 0) := by
    have hneg : pAlpha N α - 2 = -(2 - pAlpha N α) := by ring
    rw [hneg]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp_lt2)).comp htend_base
  have htend_rhs : Tendsto (fun k : ℕ ↦ ‖u₀‖ ^ 2 * ((k : ℝ) + 1) ^ (pAlpha N α - 2))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using htend_pow.const_mul (‖u₀‖ ^ 2)
  exact ge_of_tendsto' htend_rhs hbound

/-- For `3 ≤ N` and `2 < α`, the optimal Born--Infeld Sobolev constant `optimalConst hN α` is
strictly positive if and only if `criticalExp N ≤ α`. -/
theorem optimalConst_pos_iff {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα2 : 2 < α) :
    0 < optimalConst hN α ↔ criticalExp N ≤ α := by
  constructor
  · intro hpos
    by_contra! hlt
    rw [optimalConst_subcritical_eq_zero hN hα2 hlt] at hpos
    exact lt_irrefl 0 hpos
  · intro hα
    obtain ⟨hpos, hle⟩ := lower_bound_optimalConst hN hα
    exact hpos.trans_le hle

/-- Complete positivity characterization and two-sided quantitative bounds for `optimalConst hN α`
(`3 ≤ N`, `2 < α`): `0 < optimalConst hN α ↔ criticalExp N ≤ α`, and whenever
`criticalExp N ≤ α`, `0 < κ_{p_α} * S_{p_α} ≤ optimalConst hN α ≤ 2 * N`. -/
theorem thm_subcritical {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα2 : 2 < α) :
    (0 < optimalConst hN α ↔ criticalExp N ≤ α) ∧
      ∀ hα : criticalExp N ≤ α,
        have hp1 : 1 ≤ pAlpha N α :=
          one_le_two.trans ((two_le_pAlpha_iff hN ((criticalExp_pos hN).trans_le hα)).mpr hα)
        have hpN : pAlpha N α < (N : ℝ) :=
          pAlpha_lt_N (by omega) ((criticalExp_pos hN).trans_le hα)
        0 < kappaConst (pAlpha N α) * latticeSobolevConst N (pAlpha N α) hp1 hpN ∧
          kappaConst (pAlpha N α) * latticeSobolevConst N (pAlpha N α) hp1 hpN ≤
            optimalConst hN α ∧
          optimalConst hN α ≤ 2 * (N : ℝ) := by
  refine ⟨optimalConst_pos_iff hN hα2, fun hα ↦ ?_⟩
  obtain ⟨hpos, hlow⟩ := lower_bound_optimalConst hN hα
  exact ⟨hpos, hlow, optimalConst_le_two_mul_dim hN ((by norm_num : (0 : ℝ) < 2).trans hα2)⟩

end Subcritical

/-! ### 3. Critical constant evaluation and nonattainment (`thm:main`) -/

section Critical

private lemma latticeSobolevConst_congr_p {N : ℕ} {p q : ℝ} (hpq : p = q)
    (hp1 : 1 ≤ p) (hpN : p < N) (hq1 : 1 ≤ q) (hqN : q < N) :
    latticeSobolevConst N p hp1 hpN = latticeSobolevConst N q hq1 hqN := by
  subst hpq
  rfl

private lemma norm_toLpStar_sq_eq_tsum_criticalExp_rpow {N : ℕ} (hN : 3 ≤ N)
    (u : LatticeD1p N 2 one_le_two) :
    ‖LatticeD1p.toLpStar one_le_two (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2 =
      (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun one_le_two
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ criticalExp N) ^
        ((N : ℝ) / ((N : ℝ) + criticalExp N)) := by
  have htsum : ∑' x : Fin N → ℤ,
      |LatticeD1p.toFun one_le_two
        (by exact_mod_cast (by omega : 2 < N)) u x| ^ criticalExp N =
      ‖LatticeD1p.toLpStar one_le_two
        (by exact_mod_cast (by omega : 2 < N)) u‖ ^ criticalExp N := by
    simpa only [← criticalExp_eq_sobolevConjugate] using
      (LatticeD1p.norm_toLpStar_rpow_eq_tsum one_le_two
        (by exact_mod_cast (by omega : 2 < N)) u).symm
  have hexp : criticalExp N * ((N : ℝ) / ((N : ℝ) + criticalExp N)) = 2 := by
    rw [show criticalExp N * ((N : ℝ) / ((N : ℝ) + criticalExp N)) = pAlpha N (criticalExp N) by
      rw [pAlpha_def]; ring, pAlpha_criticalExp hN]
  rw [htsum, ← Real.rpow_mul (lp.norm_nonneg' _), hexp, Real.rpow_two]

private lemma rescaledStep_pos_and_mem {N : ℕ}
    (u : LatticeD1p N 2 one_le_two) (n : ℕ) :
    0 < (((n : ℝ) + 1) * (‖u‖ + 1))⁻¹ ∧
      (((n : ℝ) + 1) * (‖u‖ + 1))⁻¹ • u ∈ admissibleSet N := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := zero_lt_one.trans_le hn1
  have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
  have hu1_pos : 0 < ‖u‖ + 1 := by linarith
  have hprod_pos : 0 < ((n : ℝ) + 1) * (‖u‖ + 1) := mul_pos hn_pos hu1_pos
  have hε_pos : 0 < (((n : ℝ) + 1) * (‖u‖ + 1))⁻¹ := inv_pos.mpr hprod_pos
  refine ⟨hε_pos, mem_admissibleSet_of_norm_le_one ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hε_pos.le, inv_mul_eq_div, div_le_one hprod_pos]
  nlinarith

private lemma tendsto_rescaled_bornInfeldEnergy {N : ℕ}
    (u : LatticeD1p N 2 one_le_two) :
    let ε : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) * (‖u‖ + 1))⁻¹
    Tendsto (fun n ↦ (ε n) ^ (-2 : ℝ) * bornInfeldEnergy (ε n • u))
      atTop (𝓝 ((1 / 2 : ℝ) * ‖u‖ ^ 2)) := by
  intro ε
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ (rescaledStep_pos_and_mem u n).1
  have hε_adm : ∀ n : ℕ, ε n • u ∈ admissibleSet N := fun n ↦ (rescaledStep_pos_and_mem u n).2
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have hu1_pos : 0 < ‖u‖ + 1 := by linarith [norm_nonneg u]
    have hmul : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (‖u‖ + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hu1_pos
    exact tendsto_inv_atTop_zero.comp hmul
  let d : (Fin N → ℤ) × Fin N → ℝ := fun q ↦ |LatticeD1p.fwdVal u q.1 q.2|
  obtain ⟨hsumm_edge, hnorm_edge⟩ := LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u
  have hsym_sq : ∀ x y : Fin N → ℤ,
      |LatticeD1p.edgeDiff u x y| ^ (2 : ℝ) =
        |LatticeD1p.edgeDiff u y x| ^ (2 : ℝ) :=
    fun x y ↦ by rw [LatticeD1p.edgeDiff_swap, abs_neg]
  have hd_summ : Summable fun q : (Fin N → ℤ) × Fin N ↦ d q ^ 2 := by
    have hfwd := (summable_latticeEdgeEnergy_iff_fwd
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsym_sq).mp hsumm_edge
    simpa only [LatticeD1p.edgeDiff_add_single, Real.rpow_two, d] using hfwd
  have hnorm_tsum : ‖u‖ ^ 2 = ∑' q : (Fin N → ℤ) × Fin N, d q ^ 2 := by
    rw [← Real.rpow_two, hnorm_edge,
      latticeEdgeEnergySum_eq_tsum_fwd
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsym_sq]
    exact tsum_congr fun q ↦ by
      simp only [LatticeD1p.edgeDiff_add_single, Real.rpow_two, d]
  let f : ℕ → ((Fin N → ℤ) × Fin N) → ℝ := fun n q ↦
    d q ^ 2 / (1 + √(1 - (ε n) ^ 2 * d q ^ 2))
  have htsum_eq : ∀ n : ℕ,
      (ε n) ^ (-2 : ℝ) * bornInfeldEnergy (ε n • u) = ∑' q, f n q := fun n ↦ by
    have hsym_bi : ∀ x y : Fin N → ℤ,
        (1 - √(1 - |LatticeD1p.edgeDiff (ε n • u) x y| ^ 2)) =
          (1 - √(1 - |LatticeD1p.edgeDiff (ε n • u) y x| ^ 2)) :=
      fun x y ↦ by rw [LatticeD1p.edgeDiff_swap, abs_neg]
    have hnonneg_bi : ∀ x y : Fin N → ℤ,
        0 ≤ 1 - √(1 - |LatticeD1p.edgeDiff (ε n • u) x y| ^ 2) := fun x y ↦ by
      have hsq0 : 0 ≤ (|LatticeD1p.edgeDiff (ε n • u) x y|) ^ 2 := sq_nonneg _
      have hle : √(1 - |LatticeD1p.edgeDiff (ε n • u) x y| ^ 2) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
      linarith
    rw [bornInfeldEnergy_def, latticeEdgeEnergySum_eq_tsum_fwd hnonneg_bi hsym_bi,
      ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    have hadj : (SimpleGraph.intLatticeGraph N).Adj q.1 (q.1 + Pi.single q.2 (1 : ℤ)) := by
      rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def]
      simp only [Combinatorics.Grid.intAxisPoint_def]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q.2, Finset.mem_univ q.2, rfl⟩)
    have hle1 : |LatticeD1p.edgeDiff (ε n • u) q.1 (q.1 + Pi.single q.2 (1 : ℤ))| ≤ 1 :=
      hε_adm n q.1 _ hadj
    rw [LatticeD1p.edgeDiff_add_single, LatticeD1p.fwdVal_smul, abs_mul,
      abs_of_pos (hε_pos n)] at hle1 ⊢
    have hsq_le : (ε n) ^ 2 * d q ^ 2 ≤ 1 := by
      have hd_nn : 0 ≤ d q := abs_nonneg _
      change ε n * d q ≤ 1 at hle1
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (hε_pos n).le hd_nn) hle1
    have hsqrt_sq : √(1 - (ε n) ^ 2 * d q ^ 2) ^ 2 = 1 - (ε n) ^ 2 * d q ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hden_pos : 0 < 1 + √(1 - (ε n) ^ 2 * d q ^ 2) := by positivity
    have he_inv : (ε n) ^ (-2 : ℝ) = ((ε n) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (hε_pos n).le, Real.rpow_two]
    dsimp [f, d]
    rw [mul_pow, he_inv]
    field_simp [(hε_pos n).ne', hden_pos.ne']
    nlinarith [hsqrt_sq]
  have hpt : ∀ q, Tendsto (fun n ↦ f n q) atTop (𝓝 ((1 / 2 : ℝ) * d q ^ 2)) := fun q ↦ by
    have hrad : Tendsto (fun n ↦ 1 - (ε n) ^ 2 * d q ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n ↦ (ε n) ^ 2 * d q ^ 2) atTop (𝓝 0) := by
        simpa using (hε_tend.pow 2).mul_const (d q ^ 2)
      simpa using tendsto_const_nhds.sub h0
    have hden : Tendsto (fun n ↦ 1 + √(1 - (ε n) ^ 2 * d q ^ 2)) atTop (𝓝 2) := by
      have h1 : (1 : ℝ) + √1 = 2 := by norm_num
      exact h1 ▸ tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp hrad)
    have hlim := tendsto_const_nhds (x := d q ^ 2).div hden (by norm_num)
    exact (show d q ^ 2 / 2 = (1 / 2 : ℝ) * d q ^ 2 by ring) ▸ hlim
  have hdom : ∀ᶠ n in atTop, ∀ q, ‖f n q‖ ≤ d q ^ 2 := Eventually.of_forall fun n q ↦ by
    have hf_nonneg : 0 ≤ f n q := div_nonneg (sq_nonneg _) (by positivity)
    rw [Real.norm_of_nonneg hf_nonneg]
    exact div_le_self (sq_nonneg _) (by linarith [Real.sqrt_nonneg (1 - (ε n) ^ 2 * d q ^ 2)])
  have htend := tendsto_tsum_of_dominated_convergence hd_summ hpt hdom
  rw [hnorm_tsum, ← tsum_mul_left]
  exact htend.congr fun n ↦ (htsum_eq n).symm

/-- At the discrete Sobolev critical exponent `criticalExp N = 2 * N / (N - 2)` (`3 ≤ N`), the
optimal Born--Infeld Sobolev constant equals half the critical discrete Sobolev constant:
`optimalConst hN (criticalExp N) = (1 / 2) * S_2`. -/
theorem optimalConst_criticalExp {N : ℕ} (hN : 3 ≤ N) :
    optimalConst hN (criticalExp N) =
      (1 / 2 : ℝ) * latticeSobolevConst N 2
        (by norm_num) (by exact_mod_cast (by omega : 2 < N)) := by
  refine le_antisymm ?_ ?_
  · have htwo_le :
        2 * optimalConst hN (criticalExp N) ≤
          latticeSobolevConst N 2
            one_le_two (by exact_mod_cast (by omega : 2 < N)) := by
      rw [latticeSobolevConst_def]
      let φ₀ : (Fin N → ℤ) →₀ ℝ := Finsupp.single (0 : Fin N → ℤ) (1 : ℝ)
      let u₀ : LatticeD1p N 2 one_le_two :=
        LatticeD1p.ofCc N 2 one_le_two φ₀
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
        have hval := congrFun (congrArg (LatticeD1p.toFun one_le_two
          (by exact_mod_cast (by omega : 2 < N))) h0) 0
        simp [u₀, φ₀] at hval
      refine le_csInf ⟨_, u₀, hu₀_ne, rfl⟩ ?_
      rintro _ ⟨u, hu0, rfl⟩
      have hcpos : 0 < criticalExp N := criticalExp_pos hN
      have hden_u_pos : 0 <
          ‖LatticeD1p.toLpStar one_le_two
            (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2 := by
        rw [norm_toLpStar_sq_eq_tsum_criticalExp_rpow hN u]
        exact Real.rpow_pos_of_pos
          (tsum_toFun_rpow_pos_of_ne_zero hN hcpos
            (memℓp_toFun_of_criticalExp_le hN le_rfl u) hu0) _
      let ε : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) * (‖u‖ + 1))⁻¹
      have hle_n : ∀ n : ℕ,
          optimalConst hN (criticalExp N) ≤
            ((ε n) ^ (-2 : ℝ) * bornInfeldEnergy (ε n • u)) /
              ‖LatticeD1p.toLpStar one_le_two
                (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2 := fun n ↦ by
        have hε_pos : 0 < ε n := (rescaledStep_pos_and_mem u n).1
        have hε_adm : ε n • u ∈ admissibleSet N := (rescaledStep_pos_and_mem u n).2
        have hε_ne : ε n • u ≠ 0 := smul_ne_zero hε_pos.ne' hu0
        have hℓp := memℓp_toFun_of_criticalExp_le hN le_rfl (ε n • u)
        have hopt := optimalConst_le_div hN hε_adm hℓp hε_ne
        have hscale_den :
            (∑' x : Fin N → ℤ,
              |LatticeD1p.toFun one_le_two
                (by exact_mod_cast (by omega : 2 < N)) (ε n • u) x| ^ criticalExp N) ^
              ((N : ℝ) / ((N : ℝ) + criticalExp N)) =
            (ε n) ^ 2 *
              ‖LatticeD1p.toLpStar one_le_two
                (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2 := by
          have htsum_smul : ∑' x : Fin N → ℤ,
              |LatticeD1p.toFun one_le_two
                (by exact_mod_cast (by omega : 2 < N)) (ε n • u) x| ^ criticalExp N =
              (ε n) ^ criticalExp N *
                ∑' x : Fin N → ℤ,
                  |LatticeD1p.toFun one_le_two
                    (by exact_mod_cast (by omega : 2 < N)) u x| ^ criticalExp N := by
            rw [← tsum_mul_left]
            refine tsum_congr fun x ↦ ?_
            rw [LatticeD1p.toFun_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
              abs_of_pos hε_pos, Real.mul_rpow hε_pos.le (abs_nonneg _)]
          have hexp : criticalExp N * ((N : ℝ) / ((N : ℝ) + criticalExp N)) = 2 := by
            rw [show criticalExp N * ((N : ℝ) / ((N : ℝ) + criticalExp N)) =
              pAlpha N (criticalExp N) by rw [pAlpha_def]; ring, pAlpha_criticalExp hN]
          rw [htsum_smul, Real.mul_rpow (Real.rpow_nonneg hε_pos.le _)
            (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul hε_pos.le, hexp, Real.rpow_two,
            norm_toLpStar_sq_eq_tsum_criticalExp_rpow hN u]
        rw [hscale_den] at hopt
        refine hopt.trans_eq ?_
        have he_inv : (ε n) ^ (-2 : ℝ) = ((ε n) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hε_pos.le, Real.rpow_two]
        rw [he_inv]
        field_simp [hε_pos.ne', hden_u_pos.ne']
      have htend_quot := (tendsto_rescaled_bornInfeldEnergy u).div_const
        (‖LatticeD1p.toLpStar one_le_two
          (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2)
      have hhalf_le := ge_of_tendsto' htend_quot hle_n
      rw [mul_div_assoc] at hhalf_le
      simp only [Real.rpow_two]
      linarith
    linarith
  · have hlow := (lower_bound_optimalConst hN (le_rfl : criticalExp N ≤ criticalExp N)).2
    have hcongr := latticeSobolevConst_congr_p (N := N) (pAlpha_criticalExp hN)
      (one_le_two.trans ((two_le_pAlpha_iff hN ((criticalExp_pos hN).trans_le le_rfl)).mpr le_rfl))
      (pAlpha_lt_N (by omega) ((criticalExp_pos hN).trans_le le_rfl))
      one_le_two (by exact_mod_cast (by omega : 2 < N))
    have hkappa : kappaConst (pAlpha N (criticalExp N)) = 1 / 2 := by
      rw [pAlpha_criticalExp hN, kappaConst_two]
    rwa [hcongr, hkappa] at hlow

/-- Strict Born--Infeld Sobolev inequality at `criticalExp N` (`3 ≤ N`) for every nonzero
`u ∈ admissibleSet N`:
`optimalConst hN (criticalExp N) * (∑' x, |u x| ^ criticalExp N) ^ (N / (N + criticalExp N))`
is strictly less than `bornInfeldEnergy u`. -/
theorem strict_ineq_optimalConst_criticalExp {N : ℕ} (hN : 3 ≤ N)
    {u : LatticeD1p N 2 (by norm_num)} (hu : u ∈ admissibleSet N) (hu0 : u ≠ 0) :
    optimalConst hN (criticalExp N) *
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ criticalExp N) ^
          ((N : ℝ) / ((N : ℝ) + criticalExp N)) <
      bornInfeldEnergy u := by
  rw [optimalConst_criticalExp hN, ← norm_toLpStar_sq_eq_tsum_criticalExp_rpow hN u]
  have hsob :
      latticeSobolevConst N 2 one_le_two (by exact_mod_cast (by omega : 2 < N)) *
        ‖LatticeD1p.toLpStar one_le_two
          (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2 ≤
        ‖u‖ ^ 2 := by
    simpa only [Real.rpow_two] using
      latticeSobolevConst_mul_norm_toLpStar_rpow_le
        one_le_two (by exact_mod_cast (by omega : 2 < N)) u
  calc (1 / 2 : ℝ) *
        latticeSobolevConst N 2 (by norm_num) (by exact_mod_cast (by omega : 2 < N)) *
        ‖LatticeD1p.toLpStar one_le_two
          (by exact_mod_cast (by omega : 2 < N)) u‖ ^ 2
      ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by linarith
    _ < bornInfeldEnergy u := half_norm_sq_lt_bornInfeldEnergy hu hu0

/-- Nonattainment of the critical Born--Infeld Sobolev constant `optimalConst hN (criticalExp N)`
(`3 ≤ N`) on `admissibleSet N \ {0}`. -/
theorem not_attained_optimalConst_criticalExp {N : ℕ} (hN : 3 ≤ N) :
    ¬ ∃ u ∈ admissibleSet N,
      u ≠ 0 ∧
      bornInfeldEnergy u /
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ criticalExp N) ^
          ((N : ℝ) / ((N : ℝ) + criticalExp N)) =
        optimalConst hN (criticalExp N) := by
  rintro ⟨u, hu, hu0, heq⟩
  have hden_pos : 0 <
      (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ criticalExp N) ^
        ((N : ℝ) / ((N : ℝ) + criticalExp N)) :=
    Real.rpow_pos_of_pos
      (tsum_toFun_rpow_pos_of_ne_zero hN (criticalExp_pos hN)
        (memℓp_toFun_of_criticalExp_le hN le_rfl u) hu0) _
  have hprod : bornInfeldEnergy u =
      optimalConst hN (criticalExp N) *
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ criticalExp N) ^
          ((N : ℝ) / ((N : ℝ) + criticalExp N)) :=
    (div_eq_iff hden_pos.ne').mp heq
  exact lt_irrefl _ (hprod ▸ strict_ineq_optimalConst_criticalExp hN hu hu0)

/-- At the critical exponent `criticalExp N` (`3 ≤ N`), `optimalConst hN (criticalExp N)` equals
`(1 / 2) * S_2` and is not attained by any nonzero function in `admissibleSet N`. -/
theorem thm_main {N : ℕ} (hN : 3 ≤ N) :
    optimalConst hN (criticalExp N) =
      (1 / 2 : ℝ) * latticeSobolevConst N 2
        (by norm_num) (by exact_mod_cast (by omega : 2 < N)) ∧
    ¬ ∃ u ∈ admissibleSet N,
      u ≠ 0 ∧
      bornInfeldEnergy u /
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ criticalExp N) ^
          ((N : ℝ) / ((N : ℝ) + criticalExp N)) =
        optimalConst hN (criticalExp N) :=
  ⟨optimalConst_criticalExp hN, not_attained_optimalConst_criticalExp hN⟩

end Critical

end Papers.arxiv_2609_18142
