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

public import PaperLib.Analysis.Sobolev.Discrete.Rearrangement
public import PaperLib.Analysis.Sobolev.Discrete.Sobolev

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Functional Setup, Born--Infeld Energy, and Symmetric Compactness on `ℤ^N`

This module formalizes the variational framework and preliminary estimates for the sharp
Born--Infeld Sobolev inequality on the integer lattice graph $\mathbb{Z}^N$ ($N \ge 3$):

1. **Critical and dual-scaling exponents**: the discrete Sobolev critical exponent
   `Papers.arxiv_2609_18142.criticalExp` ($2^* = 2N / (N - 2)$) and the associated Sobolev
   pre-exponent
   `Papers.arxiv_2609_18142.pAlpha` ($p_\alpha = N\alpha / (N + \alpha)$), together with
   conjugation,
   monotonicity, and right-hand limit identities.
2. **Pointwise lower-bound constant $\kappa_p$**: `Papers.arxiv_2609_18142.kappaConst`, the exact
   closed
   formula for $p > 2$ via weighted arithmetic--geometric mean optimization, evaluation
   $\kappa_2 = 1 / 2$, the lower bound $\kappa_p \ge 1 / 2$, and $\kappa_p \to 1 / 2$ as
   $p \to 2^+$.
3. **Admissible gradient-constraint set $X$**: `Papers.arxiv_2609_18142.admissibleSet`, scaling
   into $X$,
   prescribed $\ell^\alpha$-norm witnesses via discrete cube indicators, and weak closedness in
   $D^{1,2}(\mathbb{Z}^N)$.
4. **Born--Infeld energy $J(u)$**: `Papers.arxiv_2609_18142.bornInfeldEnergy`, edge-sum
   summability,
   evaluation $J(\mathbf{1}_{\{0\}}) = 2N$, quadratic coercivity and upper bounds on $X$, weak
   lower semicontinuity, and embedding of $X$ into $D^{1,p_\alpha}(\mathbb{Z}^N)$ for
   $\alpha \ge 2^*$.
5. **Optimal Born--Infeld Sobolev constant $C_{N,\alpha}$**:
   `Papers.arxiv_2609_18142.optimalConst`,
   nonnegativity, variational quotient bounds, and dimensional upper bound $C_{N,\alpha} \le 2N$.
6. **Schwarz-symmetric cone $\Sigma$ and compact embedding**:
   `Papers.arxiv_2609_18142.symmetricCone` and
   compact embedding into $\ell^\alpha(\mathbb{Z}^N)$ for $\alpha > 2^*$.

## Main declarations

- `Papers.arxiv_2609_18142.criticalExp`, `Papers.arxiv_2609_18142.pAlpha`,
  `Papers.arxiv_2609_18142.criticalExp_eq_sobolevConjugate`,
  `Papers.arxiv_2609_18142.sobolevConjugate_pAlpha`,
  `Papers.arxiv_2609_18142.pAlpha_criticalExp`,
  `Papers.arxiv_2609_18142.tendsto_pAlpha_nhdsGT_criticalExp`.
- `Papers.arxiv_2609_18142.kappaConst`, `Papers.arxiv_2609_18142.kappaConst_two`,
  `Papers.arxiv_2609_18142.kappaConst_eq_formula`,
  `Papers.arxiv_2609_18142.kappaConst_mul_rpow_le_one_sub_sqrt`,
  `Papers.arxiv_2609_18142.half_le_kappaConst`,
  `Papers.arxiv_2609_18142.tendsto_kappaConst_nhdsGT_two`.
- `Papers.arxiv_2609_18142.admissibleSet`,
  `Papers.arxiv_2609_18142.exists_mem_admissibleSet_tsum_rpow_eq`,
  `Papers.arxiv_2609_18142.isClosed_weak_admissibleSet`.
- `Papers.arxiv_2609_18142.bornInfeldEnergy`,
  `Papers.arxiv_2609_18142.bornInfeldEnergy_single_zero`,
  `Papers.arxiv_2609_18142.half_norm_sq_le_bornInfeldEnergy`,
  `Papers.arxiv_2609_18142.bornInfeldEnergy_le_norm_sq`,
  `Papers.arxiv_2609_18142.bornInfeldEnergy_weak_lsc`,
  `Papers.arxiv_2609_18142.exists_latticeD1p_pAlpha_of_mem_admissibleSet`.
- `Papers.arxiv_2609_18142.optimalConst`, `Papers.arxiv_2609_18142.optimalConst_nonneg`,
  `Papers.arxiv_2609_18142.optimalConst_le_div`,
  `Papers.arxiv_2609_18142.optimalConst_le_two_mul_dim`.
- `Papers.arxiv_2609_18142.symmetricCone`,
  `Papers.arxiv_2609_18142.compact_embedding_symmetricCone`.

## Source correspondence

Formalizes the definitions, notation, and preliminary lemmas of Sections 1 and 2 of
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

/-! ### 1. Critical exponent `2*` and Sobolev pre-exponent `p_α` -/

section Exponents

/-- The discrete Sobolev critical exponent `2* = 2 * N / (N - 2)` on `ℤ^N`. -/
noncomputable def criticalExp (N : ℕ) : ℝ :=
  2 * (N : ℝ) / ((N : ℝ) - 2)

/-- Definitional unfolding of `Papers.arxiv_2609_18142.criticalExp`. -/
lemma criticalExp_def (N : ℕ) :
    criticalExp N = 2 * (N : ℝ) / ((N : ℝ) - 2) := rfl

/-- `criticalExp N` coincides with `TauCeti.sobolevConjugate N 2`. -/
theorem criticalExp_eq_sobolevConjugate (N : ℕ) :
    criticalExp N = TauCeti.sobolevConjugate N 2 := by
  rw [criticalExp_def, TauCeti.sobolevConjugate_def, mul_comm]

/-- For `3 ≤ N`, the critical exponent satisfies `2 < criticalExp N`. -/
theorem two_lt_criticalExp {N : ℕ} (hN : 3 ≤ N) : 2 < criticalExp N := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [criticalExp_def, lt_div_iff₀ (by linarith)]
  linarith

/-- For `3 ≤ N`, `0 < criticalExp N`. -/
theorem criticalExp_pos {N : ℕ} (hN : 3 ≤ N) : 0 < criticalExp N :=
  (by norm_num : (0 : ℝ) < 2).trans (two_lt_criticalExp hN)

/-- The exponent `p_α = N * α / (N + α)` whose Sobolev conjugate in dimension `N` is `α`. -/
noncomputable def pAlpha (N : ℕ) (α : ℝ) : ℝ :=
  (N : ℝ) * α / ((N : ℝ) + α)

/-- Definitional unfolding of `Papers.arxiv_2609_18142.pAlpha`. -/
lemma pAlpha_def (N : ℕ) (α : ℝ) :
    pAlpha N α = (N : ℝ) * α / ((N : ℝ) + α) := rfl

/-- Strict positivity of `pAlpha N α` for `1 ≤ N` and `0 < α`. -/
theorem pAlpha_pos {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) : 0 < pAlpha N α := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [pAlpha_def]
  positivity

/-- For `3 ≤ N` and `0 < α`, `2 ≤ pAlpha N α` holds if and only if `criticalExp N ≤ α`. -/
theorem two_le_pAlpha_iff {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα : 0 < α) :
    2 ≤ pAlpha N α ↔ criticalExp N ≤ α := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [pAlpha_def, criticalExp_def, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- For `3 ≤ N` and `0 < α`, `2 < pAlpha N α` holds if and only if `criticalExp N < α`. -/
theorem two_lt_pAlpha_iff {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα : 0 < α) :
    2 < pAlpha N α ↔ criticalExp N < α := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [pAlpha_def, criticalExp_def, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- For `1 ≤ N` and `0 < α`, `pAlpha N α < N`. -/
theorem pAlpha_lt_N {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) : pAlpha N α < (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [pAlpha_def, div_lt_iff₀ (by linarith)]
  nlinarith

/-- For `0 < α`, `pAlpha N α < α`. -/
theorem pAlpha_lt_self {N : ℕ} {α : ℝ} (hα : 0 < α) : pAlpha N α < α := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [pAlpha_def, div_lt_iff₀ (by linarith)]
  nlinarith

/-- Ratio identity `pAlpha N α / α = N / (N + α)` for `α ≠ 0`. -/
@[simp, grind =]
theorem pAlpha_div_self (N : ℕ) {α : ℝ} (hα : α ≠ 0) :
    pAlpha N α / α = (N : ℝ) / ((N : ℝ) + α) := by
  rw [pAlpha_def, mul_div_right_comm, mul_div_cancel_right₀ _ hα]

/-- For `1 ≤ N` and `0 < α`, the Sobolev conjugate of `pAlpha N α` in dimension `N` is `α`. -/
theorem sobolevConjugate_pAlpha {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    TauCeti.sobolevConjugate N (pAlpha N α) = α := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : (N : ℝ) + α ≠ 0 := by linarith
  have hsub : (N : ℝ) - (N : ℝ) * α / ((N : ℝ) + α) ≠ 0 := by
    intro h0
    have h1 := (sub_eq_zero.mp h0).symm
    rw [div_eq_iff hden] at h1
    nlinarith
  rw [TauCeti.sobolevConjugate_def, pAlpha_def]
  field_simp [hN0.ne', hden, hsub]
  ring

/-- At the critical exponent `α = criticalExp N` (`3 ≤ N`), `pAlpha N (criticalExp N) = 2`. -/
@[simp]
theorem pAlpha_criticalExp {N : ℕ} (hN : 3 ≤ N) : pAlpha N (criticalExp N) = 2 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hden : (N : ℝ) + 2 * (N : ℝ) / ((N : ℝ) - 2) ≠ 0 := by
    have hpos : 0 < 2 * (N : ℝ) / ((N : ℝ) - 2) := div_pos (by linarith) (by linarith)
    linarith
  rw [pAlpha_def, criticalExp_def]
  field_simp [hN2, hN0, hden]
  ring

/-- Strict monotonicity of `α ↦ pAlpha N α` on `(0, ∞)` for `1 ≤ N`. -/
theorem pAlpha_strictMonoOn {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (pAlpha N) (Set.Ioi 0) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  rw [pAlpha_def, pAlpha_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (sq_pos_of_pos hN0) (sub_pos.mpr hab)]

/-- Right-hand continuity `pAlpha N α → 2` as `α → (criticalExp N)⁺` for `3 ≤ N`. -/
theorem tendsto_pAlpha_nhdsGT_criticalExp {N : ℕ} (hN : 3 ≤ N) :
    Tendsto (pAlpha N) (𝓝[>] (criticalExp N)) (𝓝 2) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hcpos : 0 < criticalExp N := criticalExp_pos hN
  have hcont : ContinuousAt (pAlpha N) (criticalExp N) := by
    rw [funext (pAlpha_def N)]
    exact (continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.add continuousAt_id) (by linarith)
  simpa only [pAlpha_criticalExp hN] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end Exponents

/-! ### 2. Pointwise Born--Infeld constant `κ_p` (`kappaConst`) -/

section KappaConst

private lemma half_mul_le_one_sub_sqrt {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * s ≤ 1 - √(1 - s) := by
  have hsq : √(1 - s) ≤ 1 - (1 / 2 : ℝ) * s := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith [hs.2], ?_⟩
    nlinarith [sq_nonneg s]
  linarith

private lemma half_mul_lt_one_sub_sqrt {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 / 2 : ℝ) * s < 1 - √(1 - s) := by
  have hlt : √(1 - s) < 1 - (1 / 2 : ℝ) * s := by
    refine (Real.sqrt_lt' (by linarith)).mpr ?_
    nlinarith [sq_pos_of_pos hs0]
  linarith

private lemma one_sub_sqrt_le_self {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 - √(1 - s) ≤ s := by
  have hle : 1 - s ≤ √(1 - s) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hs.1, hs.2]
  linarith

private lemma one_sub_sqrt_nonneg (r : ℝ) : 0 ≤ 1 - √(1 - r ^ 2) := by
  have hle : √(1 - r ^ 2) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    nlinarith [sq_nonneg r]
  linarith

private lemma sq_abs_le_one {r : ℝ} (hr : |r| ≤ 1) : |r| ^ 2 ≤ 1 := by
  nlinarith [abs_nonneg r]

/-- The optimal pointwise lower-bound constant
`κ_p = inf_{0 < s ≤ 1} (1 - √(1 - s)) / s ^ (p / 2)`. -/
noncomputable def kappaConst (p : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ s ∈ Set.Ioc (0 : ℝ) 1, r = (1 - √(1 - s)) / s ^ (p / 2)}

/-- Definitional unfolding of `Papers.arxiv_2609_18142.kappaConst`. -/
lemma kappaConst_def (p : ℝ) :
    kappaConst p = sInf {r : ℝ | ∃ s ∈ Set.Ioc (0 : ℝ) 1, r = (1 - √(1 - s)) / s ^ (p / 2)} :=
  rfl

private lemma kappaConst_set_nonempty (p : ℝ) :
    {r : ℝ | ∃ s ∈ Set.Ioc (0 : ℝ) 1, r = (1 - √(1 - s)) / s ^ (p / 2)}.Nonempty :=
  ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

private lemma half_le_kappaConst_quotient {p s : ℝ} (hp : 2 ≤ p) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ (1 - √(1 - s)) / s ^ (p / 2) := by
  have hsp_pos : 0 < s ^ (p / 2) := Real.rpow_pos_of_pos hs.1 _
  have hsp_le : s ^ (p / 2) ≤ s := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith : (1 : ℝ) ≤ p / 2)
  rw [le_div_iff₀ hsp_pos]
  linarith [half_mul_le_one_sub_sqrt ⟨hs.1.le, hs.2⟩]

private lemma kappaConst_bddBelow {p : ℝ} (hp : 2 ≤ p) :
    BddBelow {r : ℝ | ∃ s ∈ Set.Ioc (0 : ℝ) 1, r = (1 - √(1 - s)) / s ^ (p / 2)} :=
  ⟨1 / 2, by rintro _ ⟨s, hs, rfl⟩; exact half_le_kappaConst_quotient hp hs⟩

/-- For every `2 ≤ p`, `1 / 2 ≤ kappaConst p`. -/
theorem half_le_kappaConst {p : ℝ} (hp : 2 ≤ p) : (1 / 2 : ℝ) ≤ kappaConst p := by
  rw [kappaConst_def]
  refine le_csInf (kappaConst_set_nonempty p) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact half_le_kappaConst_quotient hp hs

/-- Strict positivity of `kappaConst p` for `2 ≤ p`. -/
theorem kappaConst_pos {p : ℝ} (hp : 2 ≤ p) : 0 < kappaConst p :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_kappaConst hp)

/-- Pointwise Born--Infeld inequality `kappaConst p * s ^ (p / 2) ≤ 1 - √(1 - s)` for `2 ≤ p`
and `s ∈ [0, 1]`. -/
theorem kappaConst_mul_rpow_le_one_sub_sqrt {p s : ℝ} (hp : 2 ≤ p) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    kappaConst p * s ^ (p / 2) ≤ 1 - √(1 - s) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [Real.zero_rpow (by linarith : p / 2 ≠ 0), mul_zero, sub_zero, Real.sqrt_one, sub_self]
  · have hsp_pos : 0 < s ^ (p / 2) := Real.rpow_pos_of_pos hs_pos _
    have hle : kappaConst p ≤ (1 - √(1 - s)) / s ^ (p / 2) :=
      csInf_le (kappaConst_bddBelow hp) ⟨s, ⟨hs_pos, hs.2⟩, rfl⟩
    exact (le_div_iff₀ hsp_pos).mp hle

/-- At `p = 2`, `kappaConst 2 = 1 / 2`. -/
@[simp]
theorem kappaConst_two : kappaConst 2 = 1 / 2 := by
  refine le_antisymm ?_ (half_le_kappaConst le_rfl)
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] 0, kappaConst 2 ≤ 1 / (1 + √(1 - s)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs_mem : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hle : kappaConst 2 ≤ (1 - √(1 - s)) / s ^ ((2 : ℝ) / 2) :=
      csInf_le (kappaConst_bddBelow le_rfl) ⟨s, hs_mem, rfl⟩
    refine hle.trans_eq ?_
    have h1 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h1, Real.rpow_one]
    have hpos : 0 < 1 + √(1 - s) := by positivity
    have hprod : (1 - √(1 - s)) * (1 + √(1 - s)) = s := by
      have hsq : √(1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith [hs.2])
      nlinarith
    rw [div_eq_div_iff hs.1.ne' hpos.ne', one_mul, hprod]
  have htend : Tendsto (fun s : ℝ ↦ 1 / (1 + √(1 - s))) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ 1 / (1 + √(1 - s))) 0 := by
      refine continuousAt_const.div (continuousAt_const.add ?_) (by positivity)
      exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id)
    have hval : (1 : ℝ) / (1 + √(1 - 0)) = 1 / 2 := by norm_num
    exact hval ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend hbound

private lemma kappaConst_formula_le_quotient {p s : ℝ} (hp : 2 < p)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    (p - 1) / p * (((p - 1) ^ 2 / (p * (p - 2))) ^ ((p - 2) / 2)) ≤
      (1 - √(1 - s)) / s ^ (p / 2) := by
  set t : ℝ := √(1 - s)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 1 - s := Real.sq_sqrt (by linarith [hs.2])
  have ht1 : t < 1 := by nlinarith [hs.1]
  have hs_eq : s = (1 - t) * (1 + t) := by nlinarith
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h1pt_pos : 0 < 1 + t := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  set θ : ℝ := (p - 2) / (2 * (p - 1))
  set η : ℝ := p / (2 * (p - 1))
  have hθ : 0 < θ := div_pos hp2 (by positivity)
  have hη : 0 < η := div_pos hp0 (by positivity)
  have hθη : θ + η = 1 := by dsimp [θ, η]; field_simp [hp1.ne']; ring
  let A : ℝ := (1 - t) / θ
  let B : ℝ := (1 + t) / η
  have hAB_sum : θ * A + η * B = 2 := by
    dsimp [A, B]
    rw [mul_div_cancel₀ _ hθ.ne', mul_div_cancel₀ _ hη.ne']
    ring
  have hamgm : A ^ θ * B ^ η ≤ 2 :=
    (Real.geom_mean_le_arith_mean2_weighted hθ.le hη.le (div_nonneg h1t_pos.le hθ.le)
      (div_nonneg h1pt_pos.le hη.le) hθη).trans_eq hAB_sum
  have hamgm_pow : (A ^ θ * B ^ η) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow (by positivity) hamgm hp1.le
  have hlhs_pow : (A ^ θ * B ^ η) ^ (p - 1) =
      ((1 - t) ^ ((p - 2) / 2) * (1 + t) ^ (p / 2)) *
        (θ ^ (-(p - 2) / 2) * η ^ (-p / 2)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (div_nonneg h1t_pos.le hθ.le),
      ← Real.rpow_mul (div_nonneg h1pt_pos.le hη.le)]
    have he1 : θ * (p - 1) = (p - 2) / 2 := by dsimp [θ]; field_simp [hp1.ne']
    have he2 : η * (p - 1) = p / 2 := by dsimp [η]; field_simp [hp1.ne']
    rw [he1, he2, Real.div_rpow h1t_pos.le hθ.le, Real.div_rpow h1pt_pos.le hη.le,
      div_eq_mul_inv ((1 - t) ^ ((p - 2) / 2)), div_eq_mul_inv ((1 + t) ^ (p / 2)),
      ← Real.rpow_neg hθ.le, ← Real.rpow_neg hη.le,
      show -((p - 2) / 2) = -(p - 2) / 2 by ring, show -(p / 2) = -p / 2 by ring]
    ring
  have hweights : (2 : ℝ) ^ (p - 1) / (θ ^ (-(p - 2) / 2) * η ^ (-p / 2)) =
      (p / (p - 1)) * ((p * (p - 2) / (p - 1) ^ 2) ^ ((p - 2) / 2)) := by
    have h1 : θ ^ (-(p - 2) / 2) = ((2 * (p - 1)) / (p - 2)) ^ ((p - 2) / 2) := by
      dsimp [θ]
      rw [show -(p - 2) / 2 = -((p - 2) / 2) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div]
    have h2 : η ^ (-p / 2) = ((2 * (p - 1)) / p) ^ (p / 2) := by
      dsimp [η]
      rw [show -p / 2 = -(p / 2) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div]
    rw [h1, h2, Real.div_rpow (by positivity) hp2.le, Real.div_rpow (by positivity) hp0.le,
      Real.mul_rpow (by norm_num) hp1.le, Real.mul_rpow (by norm_num) hp1.le]
    have h2exp : (2 : ℝ) ^ ((p - 2) / 2) * (2 : ℝ) ^ (p / 2) = (2 : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hp1exp : (p - 1) ^ ((p - 2) / 2) * (p - 1) ^ (p / 2) =
        (p - 1) * ((p - 1) ^ 2) ^ ((p - 2) / 2) := by
      rw [← Real.rpow_add hp1, ← Real.rpow_natCast (p - 1) 2, ← Real.rpow_mul hp1.le,
        ← Real.rpow_one_add' hp1.le (by linarith)]
      congr 1; push_cast; ring
    have hpexp : p ^ (p / 2) = p * p ^ ((p - 2) / 2) := by
      rw [← Real.rpow_one_add' hp0.le (by linarith)]; congr 1; ring
    have hprod_den : (2 : ℝ) ^ ((p - 2) / 2) * (p - 1) ^ ((p - 2) / 2) / (p - 2) ^ ((p - 2) / 2) *
        ((2 : ℝ) ^ (p / 2) * (p - 1) ^ (p / 2) / p ^ (p / 2)) =
        (2 : ℝ) ^ (p - 1) * (p - 1) * ((p - 1) ^ 2) ^ ((p - 2) / 2) /
          (p * (p ^ ((p - 2) / 2) * (p - 2) ^ ((p - 2) / 2))) := by
      calc _ = ((2 : ℝ) ^ ((p - 2) / 2) * (2 : ℝ) ^ (p / 2)) *
            ((p - 1) ^ ((p - 2) / 2) * (p - 1) ^ (p / 2)) /
            ((p - 2) ^ ((p - 2) / 2) * p ^ (p / 2)) := by ring
        _ = _ := by rw [h2exp, hp1exp, hpexp]; ring
    rw [hprod_den, ← Real.mul_rpow hp0.le hp2.le,
      Real.div_rpow (mul_nonneg hp0.le hp2.le) (sq_nonneg _)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := by positivity
    field_simp [h2pos.ne', hp1.ne', hp0.ne',
      (Real.rpow_pos_of_pos (sq_pos_of_pos hp1) ((p - 2) / 2)).ne',
      (Real.rpow_pos_of_pos (mul_pos hp0 hp2) ((p - 2) / 2)).ne']
  have hprod_le : (1 - t) ^ ((p - 2) / 2) * (1 + t) ^ (p / 2) ≤
      (p / (p - 1)) * ((p * (p - 2) / (p - 1) ^ 2) ^ ((p - 2) / 2)) := by
    rw [← hweights, le_div_iff₀ (by positivity)]
    exact hlhs_pow ▸ hamgm_pow
  have hquot_eq : (1 - t) / s ^ (p / 2) =
      1 / ((1 - t) ^ ((p - 2) / 2) * (1 + t) ^ (p / 2)) := by
    rw [hs_eq, Real.mul_rpow h1t_pos.le h1pt_pos.le]
    have h1t_split : (1 - t) ^ (p / 2) = (1 - t) * (1 - t) ^ ((p - 2) / 2) := by
      rw [← Real.rpow_one_add' h1t_pos.le (by linarith)]; congr 1; ring
    rw [h1t_split]
    field_simp [h1t_pos.ne', (Real.rpow_pos_of_pos h1t_pos ((p - 2) / 2)).ne',
      (Real.rpow_pos_of_pos h1pt_pos (p / 2)).ne']
  have hinv_eq : 1 / ((p / (p - 1)) * ((p * (p - 2) / (p - 1) ^ 2) ^ ((p - 2) / 2))) =
      (p - 1) / p * (((p - 1) ^ 2 / (p * (p - 2))) ^ ((p - 2) / 2)) := by
    rw [Real.div_rpow (mul_nonneg hp0.le hp2.le) (sq_nonneg _),
      Real.div_rpow (sq_nonneg _) (mul_nonneg hp0.le hp2.le)]
    field_simp [hp0.ne', hp1.ne',
      (Real.rpow_pos_of_pos (sq_pos_of_pos hp1) ((p - 2) / 2)).ne',
      (Real.rpow_pos_of_pos (mul_pos hp0 hp2) ((p - 2) / 2)).ne']
  rw [hquot_eq, ← hinv_eq]
  exact one_div_le_one_div_of_le (by positivity) hprod_le

/-- Closed-form formula for `kappaConst p` when `2 < p`:
`kappaConst p = (p - 1) / p * (((p - 1) ^ 2 / (p * (p - 2))) ^ ((p - 2) / 2))`. -/
theorem kappaConst_eq_formula {p : ℝ} (hp : 2 < p) :
    kappaConst p = (p - 1) / p * (((p - 1) ^ 2 / (p * (p - 2))) ^ ((p - 2) / 2)) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  refine le_antisymm ?_ ?_
  · let s₀ : ℝ := p * (p - 2) / (p - 1) ^ 2
    have hdiff : 1 - s₀ = 1 / (p - 1) ^ 2 := by
      dsimp [s₀]; field_simp [hp1.ne']; ring
    have hs₀_pos : 0 < s₀ := div_pos (mul_pos hp0 hp2) (sq_pos_of_pos hp1)
    have hs₀_le1 : s₀ ≤ 1 := by linarith [show 0 ≤ 1 / (p - 1) ^ 2 by positivity]
    have hle := csInf_le (kappaConst_bddBelow hp.le) ⟨s₀, ⟨hs₀_pos, hs₀_le1⟩, rfl⟩
    refine hle.trans_eq ?_
    have hsqrt : √(1 - s₀) = 1 / (p - 1) := by
      rw [hdiff, one_div, Real.sqrt_inv, Real.sqrt_sq hp1.le, one_div]
    have hnum : 1 - √(1 - s₀) = (p - 2) / (p - 1) := by
      rw [hsqrt]; field_simp [hp1.ne']; ring
    have hs₀_pow : s₀ ^ (p / 2) = s₀ * s₀ ^ ((p - 2) / 2) := by
      rw [← Real.rpow_one_add' hs₀_pos.le (by linarith)]; congr 1; ring
    have hinv_pow : 1 / s₀ ^ ((p - 2) / 2) =
        ((p - 1) ^ 2 / (p * (p - 2))) ^ ((p - 2) / 2) := by
      dsimp [s₀]
      rw [one_div, ← Real.inv_rpow hs₀_pos.le, inv_div]
    rw [hnum, hs₀_pow, div_mul_eq_div_mul_one_div, hinv_pow]
    congr 1
    dsimp [s₀]
    field_simp [hp0.ne', hp1.ne', hp2.ne']
  · rw [kappaConst_def]
    refine le_csInf (kappaConst_set_nonempty p) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact kappaConst_formula_le_quotient hp hs

/-- Right-hand continuity `kappaConst p → 1 / 2` as `p → 2⁺`. -/
theorem tendsto_kappaConst_nhdsGT_two :
    Tendsto kappaConst (𝓝[>] 2) (𝓝 (1 / 2)) := by
  let g : ℝ → ℝ := fun p ↦
    (p - 1) / p * Real.exp (((p - 2) / 2) * Real.log ((p - 1) ^ 2 / p) -
      (1 / 2) * ((p - 2) * Real.log (p - 2)))
  have heq : kappaConst =ᶠ[𝓝[>] 2] g := by
    filter_upwards [self_mem_nhdsWithin] with p (hp : 2 < p)
    have hp2 : 0 < p - 2 := sub_pos.mpr hp
    have hp1 : 0 < p - 1 := by linarith
    have hp0 : 0 < p := by linarith
    rw [kappaConst_eq_formula hp]
    congr 1
    have hratio_pos : 0 < (p - 1) ^ 2 / (p * (p - 2)) := by positivity
    rw [Real.rpow_def_of_pos hratio_pos]
    congr 1
    have hlog : Real.log ((p - 1) ^ 2 / (p * (p - 2))) =
        Real.log ((p - 1) ^ 2 / p) - Real.log (p - 2) := by
      rw [← div_div, Real.log_div (by positivity) hp2.ne']
    rw [hlog]
    ring
  have hg_cont : ContinuousAt g 2 := by
    have h1 : ContinuousAt (fun p : ℝ ↦ (p - 1) / p) 2 :=
      (continuousAt_id.sub continuousAt_const).div continuousAt_id (by norm_num)
    have h2 : ContinuousAt (fun p : ℝ ↦ ((p - 2) / 2) * Real.log ((p - 1) ^ 2 / p)) 2 := by
      refine ((continuousAt_id.sub continuousAt_const).div_const 2).mul ?_
      refine Real.continuousAt_log ?_ |>.comp ?_
      · norm_num
      · exact ((continuousAt_id.sub continuousAt_const).pow 2).div continuousAt_id (by norm_num)
    have h3 : ContinuousAt (fun p : ℝ ↦ (1 / 2 : ℝ) * ((p - 2) * Real.log (p - 2))) 2 :=
      continuousAt_const.mul
        (Real.continuous_mul_log.continuousAt.comp (continuousAt_id.sub continuousAt_const))
    exact h1.mul (Real.continuous_exp.continuousAt.comp (h2.sub h3))
  have hg_two : g 2 = 1 / 2 := by
    dsimp [g]
    norm_num
  exact (hg_two ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

end KappaConst

/-! ### 3. Admissible set `X` (`admissibleSet`) -/

section AdmissibleSet

/-- The admissible Born--Infeld gradient-constraint set
`X = {u ∈ D^{1,2}(ℤ^N) : ∀ x ~ y, |∇_{xy} u| ≤ 1}`. -/
def admissibleSet (N : ℕ) : Set (LatticeD1p N 2 (by norm_num)) :=
  {u | ∀ x y : Fin N → ℤ, (SimpleGraph.intLatticeGraph N).Adj x y →
    |LatticeD1p.edgeDiff u x y| ≤ 1}

/-- Definitional unfolding of `Papers.arxiv_2609_18142.admissibleSet`. -/
lemma admissibleSet_def (N : ℕ) :
    admissibleSet N =
      {u | ∀ x y : Fin N → ℤ, (SimpleGraph.intLatticeGraph N).Adj x y →
        |LatticeD1p.edgeDiff u x y| ≤ 1} :=
  rfl

@[simp, grind =]
lemma mem_admissibleSet_iff {N : ℕ} {u : LatticeD1p N 2 (by norm_num)} :
    u ∈ admissibleSet N ↔
      ∀ x y : Fin N → ℤ, (SimpleGraph.intLatticeGraph N).Adj x y →
        |LatticeD1p.edgeDiff u x y| ≤ 1 :=
  Iff.rfl

/-- The zero function belongs to `admissibleSet N`. -/
theorem zero_mem_admissibleSet (N : ℕ) :
    (0 : LatticeD1p N 2 (by norm_num)) ∈ admissibleSet N := by
  intro x y _
  simp

/-- Any `u ∈ D^{1,2}(ℤ^N)` with `‖u‖ ≤ 1` belongs to `admissibleSet N`. -/
theorem mem_admissibleSet_of_norm_le_one {N : ℕ} {u : LatticeD1p N 2 (by norm_num)}
    (hu : ‖u‖ ≤ 1) : u ∈ admissibleSet N :=
  fun x y _ ↦ (LatticeD1p.abs_edgeDiff_le_norm u x y).trans hu

/-- Scalar multiples `c • u` with `|c| ≤ 1` remain in `admissibleSet N`. -/
theorem smul_mem_admissibleSet_of_abs_le_one {N : ℕ} {u : LatticeD1p N 2 (by norm_num)}
    (hu : u ∈ admissibleSet N) {c : ℝ} (hc : |c| ≤ 1) :
    c • u ∈ admissibleSet N := by
  intro x y hxy
  rw [LatticeD1p.edgeDiff_smul, abs_mul]
  nlinarith [abs_nonneg c, abs_nonneg (LatticeD1p.edgeDiff u x y), hc, hu x y hxy]

/-- `admissibleSet N` is symmetric under negation. -/
theorem neg_mem_admissibleSet {N : ℕ} {u : LatticeD1p N 2 (by norm_num)}
    (hu : u ∈ admissibleSet N) : -u ∈ admissibleSet N := by
  simpa using smul_mem_admissibleSet_of_abs_le_one hu (c := -1) (by norm_num)

/-- Every `u ∈ D^{1,2}(ℤ^N)` scales into `admissibleSet N` for sufficiently small `ε > 0`. -/
theorem exists_smul_mem_admissibleSet {N : ℕ} (u : LatticeD1p N 2 (by norm_num)) :
    ∃ ε : ℝ, 0 < ε ∧ ε • u ∈ admissibleSet N := by
  refine ⟨(‖u‖ + 1)⁻¹, inv_pos.mpr (by positivity), mem_admissibleSet_of_norm_le_one ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_eq_div,
    div_le_one (by positivity)]
  linarith

/-- For any `u ∈ D^{1,2}(ℤ^N)`, `ε • u ∈ admissibleSet N` for all `ε` near `0`. -/
theorem eventually_smul_mem_admissibleSet {N : ℕ} (u : LatticeD1p N 2 (by norm_num)) :
    ∀ᶠ ε : ℝ in 𝓝 0, ε • u ∈ admissibleSet N := by
  have hpos : 0 < (‖u‖ + 1)⁻¹ := inv_pos.mpr (by positivity)
  filter_upwards [Metric.ball_mem_nhds 0 hpos] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  refine mem_admissibleSet_of_norm_le_one ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |ε| * ‖u‖ ≤ (‖u‖ + 1)⁻¹ * ‖u‖ :=
        mul_le_mul_of_nonneg_right hε.le (norm_nonneg u)
    _ ≤ (‖u‖ + 1)⁻¹ * (‖u‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- For `3 ≤ N`, `2 < α`, and `0 < t`, there exists `u ∈ admissibleSet N` lying in `ℓ^α(ℤ^N)`
with `∑' x, |u x| ^ α = t ^ α` (constructed via discrete cube indicators). -/
theorem exists_mem_admissibleSet_tsum_rpow_eq {N : ℕ} (hN : 3 ≤ N) {α t : ℝ}
    (hα : 2 < α) (ht : 0 < t) :
    ∃ u ∈ admissibleSet N,
      Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
        (ENNReal.ofReal α) ∧
      ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u x| ^ α =
          t ^ α := by
  have hα0 : 0 < α := (by norm_num : (0 : ℝ) < 2).trans hα
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let n : ℕ := Nat.ceil (t ^ (α / (N : ℝ))) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let c : ℝ := t * (n : ℝ) ^ (-(N : ℝ) / α)
  have hc_pos : 0 < c := mul_pos ht (Real.rpow_pos_of_pos hnR_pos _)
  have hc_le_one : c ≤ 1 := by
    have h1 : t ^ (α / (N : ℝ)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : t ≤ (n : ℝ) ^ ((N : ℝ) / α) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) h1 (div_nonneg hN0.le hα0.le)
      rwa [← Real.rpow_mul ht.le, div_mul_div_cancel₀ hN0.ne', div_self hα0.ne',
        Real.rpow_one] at hpow
    dsimp [c]
    rw [show -(N : ℝ) / α = -((N : ℝ) / α) by ring, Real.rpow_neg hnR_pos.le, ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos hnR_pos _)]
    exact h2
  let B : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N ↦ Finset.Ico (0 : ℤ) (n : ℤ)
  have hB_card : B.card = n ^ N := by
    rw [Fintype.card_piFinset]
    simp
  let φ : (Fin N → ℤ) →₀ ℝ :=
    Finsupp.onFinset B (fun x ↦ if x ∈ B then c else 0) (fun x hx ↦ by
      by_contra hnot; simp [hnot] at hx)
  have hφ_apply : ∀ x, φ x = if x ∈ B then c else 0 := fun x ↦ rfl
  let u : LatticeD1p N 2 (by norm_num) := LatticeD1p.ofCc N 2 (by norm_num) φ
  have hu_adm : u ∈ admissibleSet N := by
    intro x y hxy
    rw [LatticeD1p.edgeDiff_ofCc φ hxy, hφ_apply, hφ_apply]
    split_ifs <;> simp [abs_of_pos hc_pos, hc_le_one]
  have htoFun : LatticeD1p.toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u = φ :=
    LatticeD1p.toFun_ofCc (by norm_num) (by exact_mod_cast (by omega : 2 < N)) φ
  refine ⟨u, hu_adm, ?_, ?_⟩
  · rw [htoFun]
    exact (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le
  · rw [htoFun, tsum_eq_sum (s := B)]
    · have hconst : ∀ x ∈ B, |φ x| ^ α = t ^ α * ((n : ℝ) ^ N)⁻¹ := fun x hx ↦ by
        rw [hφ_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h, abs_of_pos hc_pos]
        dsimp [c]
        rw [Real.mul_rpow ht.le (Real.rpow_nonneg hnR_pos.le _), ← Real.rpow_mul hnR_pos.le,
          div_mul_cancel₀ _ hα0.ne', Real.rpow_neg hnR_pos.le, Real.rpow_natCast]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hB_card, nsmul_eq_mul, Nat.cast_pow]
      field_simp [(pow_pos hnR_pos N).ne']
    · intro x hx
      rw [hφ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx, abs_zero, Real.zero_rpow hα0.ne']

private noncomputable def edgeDiffCLM {N : ℕ} (x y : Fin N → ℤ) :
    LatticeD1p N 2 (by norm_num) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ LatticeD1p.edgeDiff u x y
      map_add' := fun u v ↦ LatticeD1p.edgeDiff_add u v x y
      map_smul' := fun c u ↦ by simp [LatticeD1p.edgeDiff_smul] }
    1
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [Real.norm_eq_abs, one_mul] using LatticeD1p.abs_edgeDiff_le_norm u x y)

@[simp]
private lemma edgeDiffCLM_apply {N : ℕ} (x y : Fin N → ℤ)
    (u : LatticeD1p N 2 (by norm_num)) :
    edgeDiffCLM x y u = LatticeD1p.edgeDiff u x y := rfl

private lemma tendsto_edgeDiff_of_tendsto_weakSpace {N : ℕ} {α : Type*} {l : Filter α}
    {u : α → LatticeD1p N 2 (by norm_num)} {v : LatticeD1p N 2 (by norm_num)}
    (h : Tendsto (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ∘ u) l
      (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) v)))
    (x y : Fin N → ℤ) :
    Tendsto (fun a ↦ LatticeD1p.edgeDiff (u a) x y) l
      (𝓝 (LatticeD1p.edgeDiff v x y)) := by
  let f : StrongDual ℝ (LatticeD1p N 2 (by norm_num)) := edgeDiffCLM x y
  have hcont : Continuous fun w : WeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ↦
      (topDualPairing ℝ (LatticeD1p N 2 (by norm_num))).flip w f :=
    WeakBilin.eval_continuous (topDualPairing ℝ (LatticeD1p N 2 (by norm_num))).flip f
  exact (hcont.tendsto _).comp h

/-- `admissibleSet N` is weakly closed in `D^{1,2}(ℤ^N)`: its image under `toWeakSpace` is closed
in `WeakSpace ℝ (LatticeD1p N 2 _)`. -/
theorem isClosed_weak_admissibleSet (N : ℕ) :
    IsClosed (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) '' admissibleSet N) := by
  let E := LatticeD1p N 2 (by norm_num)
  let e := toWeakSpace ℝ E
  have heq : e '' admissibleSet N =
      ⋂ (x : Fin N → ℤ) (y : Fin N → ℤ) (_ : (SimpleGraph.intLatticeGraph N).Adj x y),
        {w : WeakSpace ℝ E |
          |(topDualPairing ℝ E).flip w (edgeDiffCLM x y)| ≤ 1} := by
    ext w
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩ x y hxy
      exact hu x y hxy
    · intro hw
      refine ⟨e.symm w, fun x y hxy ↦ ?_, e.apply_symm_apply w⟩
      exact hw x y hxy
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le
    (continuous_abs.comp (WeakBilin.eval_continuous (topDualPairing ℝ E).flip (edgeDiffCLM x y)))
    continuous_const

/-- Any weak limit of elements in `admissibleSet N` along a nontrivial filter lies in
`admissibleSet N`. -/
theorem mem_admissibleSet_of_tendsto_weakSpace {N : ℕ} {α : Type*} {l : Filter α} [NeBot l]
    {u : α → LatticeD1p N 2 (by norm_num)} {v : LatticeD1p N 2 (by norm_num)}
    (hu : ∀ᶠ a in l, u a ∈ admissibleSet N)
    (h : Tendsto (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ∘ u) l
      (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) v))) :
    v ∈ admissibleSet N := by
  have hmem := (isClosed_weak_admissibleSet N).mem_of_tendsto h
    (hu.mono fun a ha ↦ Set.mem_image_of_mem _ ha)
  rcases hmem with ⟨w, hw, hwv⟩
  exact (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num))).injective hwv ▸ hw

end AdmissibleSet

/-! ### 4. Born--Infeld energy `J(u)` (`bornInfeldEnergy`) -/

section BornInfeldEnergy

/-- The discrete Born--Infeld energy functional
`J(u) = (1 / 2) * ∑_x ∑_{y ~ x} (1 - √(1 - |∇_{xy} u| ^ 2))`. -/
noncomputable def bornInfeldEnergy {N : ℕ} (u : LatticeD1p N 2 (by norm_num)) : ℝ :=
  latticeEdgeEnergySum N
    (fun x y ↦ 1 - √(1 - |LatticeD1p.edgeDiff u x y| ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2609_18142.bornInfeldEnergy`. -/
lemma bornInfeldEnergy_def {N : ℕ} (u : LatticeD1p N 2 (by norm_num)) :
    bornInfeldEnergy u =
      latticeEdgeEnergySum N
        (fun x y ↦ 1 - √(1 - |LatticeD1p.edgeDiff u x y| ^ 2)) :=
  rfl

/-- `bornInfeldEnergy` vanishes at `0`. -/
@[simp]
theorem bornInfeldEnergy_zero (N : ℕ) :
    bornInfeldEnergy (0 : LatticeD1p N 2 (by norm_num)) = 0 := by
  rw [bornInfeldEnergy_def]
  simp

/-- `bornInfeldEnergy` is even (`J(-u) = J(u)`). -/
@[simp]
theorem bornInfeldEnergy_neg {N : ℕ} (u : LatticeD1p N 2 (by norm_num)) :
    bornInfeldEnergy (-u) = bornInfeldEnergy u := by
  simp only [bornInfeldEnergy_def, LatticeD1p.edgeDiff_neg, abs_neg]

/-- Nonnegativity of `bornInfeldEnergy`. -/
theorem bornInfeldEnergy_nonneg {N : ℕ} (u : LatticeD1p N 2 (by norm_num)) :
    0 ≤ bornInfeldEnergy u := by
  rw [bornInfeldEnergy_def]
  exact latticeEdgeEnergySum_nonneg fun x y ↦ one_sub_sqrt_nonneg _

private lemma norm_sq_eq_latticeEdgeEnergySum {N : ℕ}
    (u : LatticeD1p N 2 (by norm_num)) :
    Summable (fun x : Fin N → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |LatticeD1p.edgeDiff u x y| ^ 2) ∧
      ‖u‖ ^ 2 =
        latticeEdgeEnergySum N (fun x y ↦ |LatticeD1p.edgeDiff u x y| ^ 2) := by
  obtain ⟨hsumm, hnorm⟩ := LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u
  simpa only [Real.rpow_two] using And.intro hsumm hnorm

/-- Vertex-sum summability of the Born--Infeld edge density for `u ∈ admissibleSet N`. -/
theorem summable_bornInfeldDensity {N : ℕ} {u : LatticeD1p N 2 (by norm_num)}
    (hu : u ∈ admissibleSet N) :
    Summable (fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        (1 - √(1 - |LatticeD1p.edgeDiff u x y| ^ 2))) := by
  refine (norm_sq_eq_latticeEdgeEnergySum u).1.of_nonneg_of_le
    (fun x ↦ Finset.sum_nonneg fun y _ ↦ one_sub_sqrt_nonneg _) fun x ↦ ?_
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
  exact one_sub_sqrt_le_self ⟨sq_nonneg _, sq_abs_le_one (hu x y hxy)⟩

/-- The Kronecker delta `Finsupp.single 0 1` embeds into `admissibleSet N` and has Born--Infeld
energy `2 * N`. -/
theorem bornInfeldEnergy_single_zero (N : ℕ) :
    let u := LatticeD1p.ofCc N 2 (by norm_num) (Finsupp.single (0 : Fin N → ℤ) (1 : ℝ))
    u ∈ admissibleSet N ∧ bornInfeldEnergy u = 2 * (N : ℝ) := by
  intro u
  let φ : (Fin N → ℤ) →₀ ℝ := Finsupp.single (0 : Fin N → ℤ) (1 : ℝ)
  have hu_adm : u ∈ admissibleSet N := by
    intro x y hxy
    rw [LatticeD1p.edgeDiff_ofCc φ hxy]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [φ, hx, hy]
  refine ⟨hu_adm, ?_⟩
  have hsym : ∀ x y : Fin N → ℤ,
      (1 - √(1 - |LatticeD1p.edgeDiff u x y| ^ 2)) =
        (1 - √(1 - |LatticeD1p.edgeDiff u y x| ^ 2)) :=
    fun x y ↦ by rw [LatticeD1p.edgeDiff_swap, abs_neg]
  rw [bornInfeldEnergy_def,
    latticeEdgeEnergySum_eq_tsum_fwd (fun _ _ ↦ one_sub_sqrt_nonneg _) hsym]
  let S : Finset ((Fin N → ℤ) × Fin N) :=
    Finset.univ.biUnion fun i : Fin N ↦ {(0, i), (-Pi.single i (1 : ℤ), i)}
  have hvanish : ∀ q : (Fin N → ℤ) × Fin N, q ∉ S →
      1 - √(1 - |LatticeD1p.edgeDiff u q.1 (q.1 + Pi.single q.2 (1 : ℤ))| ^ 2) = 0 := by
    rintro ⟨x, i⟩ hq
    have hx0 : x ≠ 0 := fun h ↦ hq (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h]⟩)
    have hx1 : x + Pi.single i (1 : ℤ) ≠ 0 := fun h ↦ hq (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, by simp [eq_neg_of_add_eq_zero_left h]⟩)
    rw [LatticeD1p.edgeDiff_add_single]
    change 1 - √(1 - |LatticeD1p.fwdVal (LatticeD1p.ofCc N 2 _ φ) x i| ^ 2) = 0
    rw [LatticeD1p.fwdVal_ofCc]
    simp [PaperLib.DiscreteBox.fwdDiff_def, φ, hx0, hx1]
  rw [tsum_eq_sum hvanish, Finset.sum_biUnion]
  · have hi : ∀ i : Fin N,
        (∑ q ∈ ({(0, i), (-Pi.single i (1 : ℤ), i)} : Finset ((Fin N → ℤ) × Fin N)),
          (1 - √(1 - |LatticeD1p.edgeDiff u q.1
            (q.1 + Pi.single q.2 (1 : ℤ))| ^ 2))) = 2 := by
      intro i
      have hne : (0 : Fin N → ℤ) ≠ -Pi.single i (1 : ℤ) := fun h ↦ by
        have h' := congr_fun h i; simp at h'
      rw [Finset.sum_pair (fun h ↦ hne (Prod.mk.inj h).1)]
      simp only [LatticeD1p.edgeDiff_add_single]
      change (1 - √(1 - |LatticeD1p.fwdVal (LatticeD1p.ofCc N 2 _ φ) 0 i| ^ 2)) +
        (1 - √(1 - |LatticeD1p.fwdVal (LatticeD1p.ofCc N 2 _ φ)
          (-Pi.single i (1 : ℤ)) i| ^ 2)) = 2
      rw [LatticeD1p.fwdVal_ofCc, LatticeD1p.fwdVal_ofCc]
      have hpos_ne : Pi.single i (1 : ℤ) ≠ (0 : Fin N → ℤ) := fun h ↦ hne (by simp [h])
      simp [PaperLib.DiscreteBox.fwdDiff_def, φ, hpos_ne, hne.symm]
      norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqi hqj
    rcases hqi with rfl | rfl <;> rcases hqj with h | h <;> exact hij (Prod.mk.inj h).2

/-- Quadratic coercivity lower bound `(1 / 2) * ‖u‖ ^ 2 ≤ bornInfeldEnergy u` on
`admissibleSet N`. -/
theorem half_norm_sq_le_bornInfeldEnergy {N : ℕ} {u : LatticeD1p N 2 (by norm_num)}
    (hu : u ∈ admissibleSet N) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ bornInfeldEnergy u := by
  obtain ⟨hsumm_sq, hnorm_sq⟩ := norm_sq_eq_latticeEdgeEnergySum u
  rw [hnorm_sq, ← latticeEdgeEnergySum_mul_left, bornInfeldEnergy_def]
  refine latticeEdgeEnergySum_mono (fun x y hxy ↦ ?_)
    (by simpa only [← Finset.mul_sum] using hsumm_sq.mul_left (1 / 2 : ℝ))
    (summable_bornInfeldDensity hu)
  exact half_mul_le_one_sub_sqrt ⟨sq_nonneg _, sq_abs_le_one (hu x y hxy)⟩

/-- Strict quadratic lower bound `(1 / 2) * ‖u‖ ^ 2 < bornInfeldEnergy u` for nonzero
`u ∈ admissibleSet N`. -/
theorem half_norm_sq_lt_bornInfeldEnergy {N : ℕ} {u : LatticeD1p N 2 (by norm_num)}
    (hu : u ∈ admissibleSet N) (hu0 : u ≠ 0) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 < bornInfeldEnergy u := by
  have hex : ∃ q : (Fin N → ℤ) × Fin N, LatticeD1p.fwdVal u q.1 q.2 ≠ 0 := by
    by_contra! hall
    apply hu0
    apply Subtype.ext; ext q
    exact hall q
  obtain ⟨q₀, hq₀⟩ := hex
  have hsym1 : ∀ x y : Fin N → ℤ,
      (1 / 2 : ℝ) * |LatticeD1p.edgeDiff u x y| ^ 2 =
        (1 / 2 : ℝ) * |LatticeD1p.edgeDiff u y x| ^ 2 :=
    fun x y ↦ by rw [LatticeD1p.edgeDiff_swap, abs_neg]
  have hsym2 : ∀ x y : Fin N → ℤ,
      (1 - √(1 - |LatticeD1p.edgeDiff u x y| ^ 2)) =
        (1 - √(1 - |LatticeD1p.edgeDiff u y x| ^ 2)) :=
    fun x y ↦ by rw [LatticeD1p.edgeDiff_swap, abs_neg]
  obtain ⟨hsumm_sq, hnorm_sq⟩ := norm_sq_eq_latticeEdgeEnergySum u
  rw [hnorm_sq, ← latticeEdgeEnergySum_mul_left,
    latticeEdgeEnergySum_eq_tsum_fwd (fun _ _ ↦ by positivity) hsym1,
    bornInfeldEnergy_def,
    latticeEdgeEnergySum_eq_tsum_fwd (fun _ _ ↦ one_sub_sqrt_nonneg _) hsym2]
  have hfwd1 : Summable (fun q : (Fin N → ℤ) × Fin N ↦
      (1 / 2 : ℝ) * |LatticeD1p.edgeDiff u q.1 (q.1 + Pi.single q.2 (1 : ℤ))| ^ 2) :=
    (summable_latticeEdgeEnergy_iff_fwd (fun _ _ ↦ by positivity) hsym1).mp
      (by simpa only [← Finset.mul_sum] using hsumm_sq.mul_left (1 / 2 : ℝ))
  have hfwd2 : Summable (fun q : (Fin N → ℤ) × Fin N ↦
      1 - √(1 - |LatticeD1p.edgeDiff u q.1 (q.1 + Pi.single q.2 (1 : ℤ))| ^ 2)) :=
    (summable_latticeEdgeEnergy_iff_fwd (fun _ _ ↦ one_sub_sqrt_nonneg _) hsym2).mp
      (summable_bornInfeldDensity hu)
  have hadj : ∀ q : (Fin N → ℤ) × Fin N,
      (SimpleGraph.intLatticeGraph N).Adj q.1 (q.1 + Pi.single q.2 (1 : ℤ)) := fun q ↦ by
    rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def]
    simp only [Combinatorics.Grid.intAxisPoint_def]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q.2, Finset.mem_univ q.2, rfl⟩)
  refine Summable.tsum_lt_tsum (i := q₀) (fun q ↦ ?_) ?_ hfwd1 hfwd2
  · exact half_mul_le_one_sub_sqrt ⟨sq_nonneg _, sq_abs_le_one (hu _ _ (hadj q))⟩
  · have hpos : 0 < |LatticeD1p.edgeDiff u q₀.1
        (q₀.1 + Pi.single q₀.2 (1 : ℤ))| ^ 2 := by
      rw [LatticeD1p.edgeDiff_add_single]
      exact sq_pos_of_pos (abs_pos.mpr hq₀)
    exact half_mul_lt_one_sub_sqrt hpos (sq_abs_le_one (hu _ _ (hadj q₀)))

/-- Quadratic upper bound `bornInfeldEnergy u ≤ ‖u‖ ^ 2` on `admissibleSet N`. -/
theorem bornInfeldEnergy_le_norm_sq {N : ℕ} {u : LatticeD1p N 2 (by norm_num)}
    (hu : u ∈ admissibleSet N) :
    bornInfeldEnergy u ≤ ‖u‖ ^ 2 := by
  obtain ⟨hsumm_sq, hnorm_sq⟩ := norm_sq_eq_latticeEdgeEnergySum u
  rw [hnorm_sq, bornInfeldEnergy_def]
  refine latticeEdgeEnergySum_mono (fun x y hxy ↦ ?_)
    (summable_bornInfeldDensity hu) hsumm_sq
  exact one_sub_sqrt_le_self ⟨sq_nonneg _, sq_abs_le_one (hu x y hxy)⟩

private lemma bornInfeldVertexSum_tendsto_of_weak {N : ℕ}
    {u : ℕ → LatticeD1p N 2 (by norm_num)} {v : LatticeD1p N 2 (by norm_num)}
    (hweak : Tendsto (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ∘ u) atTop
      (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) v)))
    (s : Finset (Fin N → ℤ)) :
    Tendsto
      (fun n ↦ ∑ x ∈ s, (1 / 2 : ℝ) * ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        (1 - √(1 - |LatticeD1p.edgeDiff (u n) x y| ^ 2)))
      atTop
      (𝓝 (∑ x ∈ s, (1 / 2 : ℝ) * ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        (1 - √(1 - |LatticeD1p.edgeDiff v x y| ^ 2)))) := by
  have hpt_cont : Continuous (fun t : ℝ ↦ 1 - √(1 - |t| ^ 2)) :=
    continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub (continuous_abs.pow 2)))
  refine tendsto_finsetSum s fun x _ ↦ Tendsto.const_mul (1 / 2 : ℝ) ?_
  refine tendsto_finsetSum _ fun y _ ↦ ?_
  exact (hpt_cont.tendsto _).comp (tendsto_edgeDiff_of_tendsto_weakSpace hweak x y)

/-- Weak sequential lower semicontinuity of `bornInfeldEnergy` on `admissibleSet N`
(valued in `EReal` so no upper-bound assumption on the sequence is needed). -/
theorem bornInfeldEnergy_weak_lsc {N : ℕ}
    {u : ℕ → LatticeD1p N 2 (by norm_num)} {v : LatticeD1p N 2 (by norm_num)}
    (hu : ∀ n, u n ∈ admissibleSet N)
    (hweak : Tendsto (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ∘ u) atTop
      (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) v))) :
    v ∈ admissibleSet N ∧
      (bornInfeldEnergy v : EReal) ≤
        Filter.liminf (fun n ↦ (bornInfeldEnergy (u n) : EReal)) atTop := by
  have hv : v ∈ admissibleSet N :=
    mem_admissibleSet_of_tendsto_weakSpace (Eventually.of_forall hu) hweak
  refine ⟨hv, ?_⟩
  let g : LatticeD1p N 2 (by norm_num) → (Fin N → ℤ) → ℝ := fun w x ↦
    (1 / 2 : ℝ) * ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
      (1 - √(1 - |LatticeD1p.edgeDiff w x y| ^ 2))
  have hg_nonneg : ∀ w x, 0 ≤ g w x := fun w x ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ one_sub_sqrt_nonneg _)
  have hg_hasSum : ∀ {w}, w ∈ admissibleSet N → HasSum (g w) (bornInfeldEnergy w) := fun hw ↦ by
    rw [bornInfeldEnergy_def, latticeEdgeEnergySum_def]
    exact (summable_bornInfeldDensity hw).hasSum.mul_left (1 / 2 : ℝ)
  have hfin_le : ∀ s : Finset (Fin N → ℤ),
      ((∑ x ∈ s, g v x : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ (bornInfeldEnergy (u n) : EReal)) atTop := by
    intro s
    have hsum_tend := bornInfeldVertexSum_tendsto_of_weak hweak s
    have hereal_tend : Tendsto (fun n ↦ ((∑ x ∈ s, g (u n) x : ℝ) : EReal)) atTop
        (𝓝 ((∑ x ∈ s, g v x : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hsum_tend
    rw [← hereal_tend.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    exact EReal.coe_le_coe_iff.mpr
      ((hg_hasSum (hu n)).summable.sum_le_tsum s (fun x _ ↦ hg_nonneg (u n) x) |>.trans_eq
        (hg_hasSum (hu n)).tsum_eq)
  have hv_tend := (continuous_coe_real_ereal.tendsto _).comp (hg_hasSum hv)
  exact le_of_tendsto' hv_tend hfin_le

/-- Real-valued weak sequential lower semicontinuity of `bornInfeldEnergy` on `admissibleSet N`
when the energies `bornInfeldEnergy (u n)` are eventually bounded above. -/
theorem bornInfeldEnergy_le_liminf_of_bddAbove {N : ℕ}
    {u : ℕ → LatticeD1p N 2 (by norm_num)} {v : LatticeD1p N 2 (by norm_num)}
    (hu : ∀ n, u n ∈ admissibleSet N)
    (hweak : Tendsto (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ∘ u) atTop
      (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) v)))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ bornInfeldEnergy (u n))) :
    bornInfeldEnergy v ≤ Filter.liminf (fun n ↦ bornInfeldEnergy (u n)) atTop := by
  have hv : v ∈ admissibleSet N :=
    mem_admissibleSet_of_tendsto_weakSpace (Eventually.of_forall hu) hweak
  let g : LatticeD1p N 2 (by norm_num) → (Fin N → ℤ) → ℝ := fun w x ↦
    (1 / 2 : ℝ) * ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
      (1 - √(1 - |LatticeD1p.edgeDiff w x y| ^ 2))
  have hg_nonneg : ∀ w x, 0 ≤ g w x := fun w x ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ one_sub_sqrt_nonneg _)
  have hg_hasSum : ∀ {w}, w ∈ admissibleSet N → HasSum (g w) (bornInfeldEnergy w) := fun hw ↦ by
    rw [bornInfeldEnergy_def, latticeEdgeEnergySum_def]
    exact (summable_bornInfeldDensity hw).hasSum.mul_left (1 / 2 : ℝ)
  refine le_of_tendsto' (hg_hasSum hv) fun s ↦ ?_
  have hsum_tend := bornInfeldVertexSum_tendsto_of_weak hweak s
  rw [← hsum_tend.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    hsum_tend.isBoundedUnder_ge hbdd.isCoboundedUnder_ge
  exact ((hg_hasSum (hu n)).summable.sum_le_tsum s fun x _ ↦ hg_nonneg (u n) x).trans_eq
    (hg_hasSum (hu n)).tsum_eq

/-- If `u n ∈ admissibleSet N` converges weakly to `v` and `bornInfeldEnergy (u n) → c`, then
`v ∈ admissibleSet N` and `bornInfeldEnergy v ≤ c`. -/
theorem bornInfeldEnergy_le_of_tendsto_weakSpace {N : ℕ}
    {u : ℕ → LatticeD1p N 2 (by norm_num)} {v : LatticeD1p N 2 (by norm_num)}
    {c : ℝ} (hu : ∀ n, u n ∈ admissibleSet N)
    (hweak : Tendsto (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ∘ u) atTop
      (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) v)))
    (hlim : Tendsto (fun n ↦ bornInfeldEnergy (u n)) atTop (𝓝 c)) :
    v ∈ admissibleSet N ∧ bornInfeldEnergy v ≤ c := by
  refine ⟨(bornInfeldEnergy_weak_lsc hu hweak).1, ?_⟩
  rw [← hlim.liminf_eq]
  exact bornInfeldEnergy_le_liminf_of_bddAbove hu hweak hlim.isBoundedUnder_le

/-- For `3 ≤ N` and `criticalExp N ≤ α`, every `u ∈ D^{1,2}(ℤ^N)` (and in particular every
`u ∈ admissibleSet N`) belongs to `ℓ^α(ℤ^N)`. -/
theorem memℓp_toFun_of_criticalExp_le {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα : criticalExp N ≤ α)
    (u : LatticeD1p N 2 (by norm_num)) :
    Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
      (ENNReal.ofReal α) := by
  have h1 : (1 : ℝ) ≤ TauCeti.sobolevConjugate N 2 := by
    rw [← criticalExp_eq_sobolevConjugate]; linarith [two_lt_criticalExp hN]
  have hle : TauCeti.sobolevConjugate N 2 ≤ α := by
    rwa [← criticalExp_eq_sobolevConjugate]
  exact memℓp_of_le_exponent h1 hle
    (LatticeD1p.memℓp_toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)

/-- For `3 ≤ N` and `criticalExp N ≤ α`, every `u ∈ admissibleSet N` induces an element
`w : LatticeD1p N (pAlpha N α) _` representing the same lattice function with `D^{1,p_α}` energy
equal to the `p_α`-th power edge energy of `u`. -/
theorem exists_latticeD1p_pAlpha_of_mem_admissibleSet {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N ≤ α) {u : LatticeD1p N 2 (by norm_num)}
    (hu : u ∈ admissibleSet N) :
    have hp1 : 1 ≤ pAlpha N α :=
      (by norm_num : (1 : ℝ) ≤ 2).trans
        ((two_le_pAlpha_iff hN ((criticalExp_pos hN).trans_le hα)).mpr hα)
    have hpN : pAlpha N α < (N : ℝ) :=
      pAlpha_lt_N (by omega) ((criticalExp_pos hN).trans_le hα)
    ∃ w : LatticeD1p N (pAlpha N α) hp1,
      LatticeD1p.toFun hp1 hpN w =
        LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u ∧
      ‖w‖ ^ pAlpha N α =
        latticeEdgeEnergySum N
          (fun x y ↦ |LatticeD1p.edgeDiff u x y| ^ pAlpha N α) := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans_le hα
  have hp2 : 2 ≤ pAlpha N α := (two_le_pAlpha_iff hN hα0).mpr hα
  have hp1 : 1 ≤ pAlpha N α := (by norm_num : (1 : ℝ) ≤ 2).trans hp2
  have hpN : pAlpha N α < (N : ℝ) := pAlpha_lt_N (by omega) hα0
  let f : (Fin N → ℤ) → ℝ :=
    LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u
  have hmem : Memℓp f (ENNReal.ofReal (TauCeti.sobolevConjugate N (pAlpha N α))) := by
    rw [sobolevConjugate_pAlpha (by omega) hα0]
    exact memℓp_toFun_of_criticalExp_le hN hα u
  have henergy : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |f y - f x| ^ pAlpha N α := by
    refine (LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u).1.of_nonneg_of_le
      (fun x ↦ Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun x ↦ ?_
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
    have hdiff : f y - f x = LatticeD1p.edgeDiff u x y :=
      (LatticeD1p.edgeDiff_eq_sub_toFun (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) u hxy).symm
    rw [hdiff]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (hu x y hxy) (by norm_num) hp2
  obtain ⟨w, hw_fun, hw_norm⟩ :=
    exists_latticeD1p_of_memℓp_of_summable_edgeEnergy hp1 hpN hmem henergy
  refine ⟨w, hw_fun, hw_norm.trans ?_⟩
  refine latticeEdgeEnergySum_congr fun x y hxy ↦ ?_
  rw [LatticeD1p.edgeDiff_eq_sub_toFun (by norm_num)
    (by exact_mod_cast (by omega : 2 < N)) u hxy]

end BornInfeldEnergy

/-! ### 5. Optimal Born--Infeld Sobolev constant `C_{N,α}` (`optimalConst`) -/

section OptimalConst

/-- The optimal Born--Infeld Sobolev constant `C_{N,α}` (`3 ≤ N`):
`inf_{u ∈ (X ∩ ℓ^α) \ {0}} J(u) / (∑_x |u(x)| ^ α) ^ (N / (N + α))`. -/
noncomputable def optimalConst {N : ℕ} (hN : 3 ≤ N) (α : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ admissibleSet N,
    Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
      (ENNReal.ofReal α) ∧
    u ≠ 0 ∧
    r = bornInfeldEnergy u /
      (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ^ ((N : ℝ) / ((N : ℝ) + α))}

/-- Definitional unfolding of `Papers.arxiv_2609_18142.optimalConst`. -/
lemma optimalConst_def {N : ℕ} (hN : 3 ≤ N) (α : ℝ) :
    optimalConst hN α =
      sInf {r : ℝ | ∃ u ∈ admissibleSet N,
        Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
          (ENNReal.ofReal α) ∧
        u ≠ 0 ∧
        r = bornInfeldEnergy u /
          (∑' x : Fin N → ℤ,
            |LatticeD1p.toFun (by norm_num)
              (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ^ ((N : ℝ) / ((N : ℝ) + α))} :=
  rfl

/-- Lower-boundedness (by `0`) of the variational quotient set defining `optimalConst`. -/
theorem optimalConst_bddBelow {N : ℕ} (hN : 3 ≤ N) (α : ℝ) :
    BddBelow {r : ℝ | ∃ u ∈ admissibleSet N,
      Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
        (ENNReal.ofReal α) ∧
      u ≠ 0 ∧
      r = bornInfeldEnergy u /
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ^ ((N : ℝ) / ((N : ℝ) + α))} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, _, _, _, rfl⟩
  exact div_nonneg (bornInfeldEnergy_nonneg u)
    (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)

/-- Nonemptiness of the variational quotient set defining `optimalConst` (`3 ≤ N`). -/
theorem optimalConst_set_nonempty {N : ℕ} (hN : 3 ≤ N) (α : ℝ) :
    {r : ℝ | ∃ u ∈ admissibleSet N,
      Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
        (ENNReal.ofReal α) ∧
      u ≠ 0 ∧
      r = bornInfeldEnergy u /
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ^
            ((N : ℝ) / ((N : ℝ) + α))}.Nonempty := by
  let φ : (Fin N → ℤ) →₀ ℝ := Finsupp.single (0 : Fin N → ℤ) (1 : ℝ)
  let u₀ : LatticeD1p N 2 (by norm_num) := LatticeD1p.ofCc N 2 (by norm_num) φ
  have hu₀_adm : u₀ ∈ admissibleSet N := (bornInfeldEnergy_single_zero N).1
  have htoFun : LatticeD1p.toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u₀ = φ :=
    LatticeD1p.toFun_ofCc (by norm_num) (by exact_mod_cast (by omega : 2 < N)) φ
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrArg (LatticeD1p.toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N))) h0) 0
    simp [htoFun, φ] at hval
  exact ⟨_, u₀, hu₀_adm, htoFun ▸ (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le,
    hu₀_ne, rfl⟩

/-- Nonnegativity of `optimalConst hN α`. -/
theorem optimalConst_nonneg {N : ℕ} (hN : 3 ≤ N) (α : ℝ) : 0 ≤ optimalConst hN α := by
  rw [optimalConst_def]
  exact Real.sInf_nonneg fun _ ⟨u, _, _, _, hr⟩ ↦ hr ▸ div_nonneg (bornInfeldEnergy_nonneg u)
    (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)

/-- Variational upper bound for `optimalConst hN α` on any nonzero `u ∈ X ∩ ℓ^α(ℤ^N)`. -/
theorem optimalConst_le_div {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    {u : LatticeD1p N 2 (by norm_num)} (hu : u ∈ admissibleSet N)
    (hℓp : Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
      (ENNReal.ofReal α))
    (hu0 : u ≠ 0) :
    optimalConst hN α ≤
      bornInfeldEnergy u /
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ^ ((N : ℝ) / ((N : ℝ) + α)) :=
  csInf_le (optimalConst_bddBelow hN α) ⟨u, hu, hℓp, hu0, rfl⟩

/-- Sharp Born--Infeld Sobolev inequality on `X ∩ ℓ^α(ℤ^N)` (`3 ≤ N`, `0 < α`):
`optimalConst hN α * (∑' x, |u x| ^ α) ^ (N / (N + α)) ≤ bornInfeldEnergy u`. -/
theorem optimalConst_mul_rpow_le_bornInfeldEnergy {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα : 0 < α)
    {u : LatticeD1p N 2 (by norm_num)} (hu : u ∈ admissibleSet N)
    (hℓp : Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
      (ENNReal.ofReal α)) :
    optimalConst hN α *
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ α) ^ ((N : ℝ) / ((N : ℝ) + α)) ≤
      bornInfeldEnergy u := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hu0 : u = 0
  · subst hu0
    have hexp : (N : ℝ) / ((N : ℝ) + α) ≠ 0 := (div_pos hN0 (by linarith)).ne'
    simp [Real.zero_rpow hα.ne', Real.zero_rpow hexp]
  · have hex : ∃ x₀ : Fin N → ℤ,
        LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x₀ ≠ 0 := by
      by_contra! hall
      exact hu0 (LatticeD1p.toFun_injective (by norm_num)
        (by exact_mod_cast (by omega : 2 < N))
        (by rw [LatticeD1p.toFun_zero]; exact funext hall))
    obtain ⟨x₀, hx₀⟩ := hex
    have hsumm : Summable fun x : Fin N → ℤ ↦
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α :=
      (memℓp_iff_summable_rpow hα _).mp hℓp
    have htsum_pos : 0 < ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α :=
      (Real.rpow_pos_of_pos (abs_pos.mpr hx₀) α).trans_le
        (hsumm.le_tsum x₀ fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    exact (le_div_iff₀ (Real.rpow_pos_of_pos htsum_pos _)).mp (optimalConst_le_div hN hu hℓp hu0)

/-- Dimensional upper bound `optimalConst hN α ≤ 2 * N` (`3 ≤ N`, `0 < α`), obtained by testing
against `Finsupp.single 0 1`. -/
theorem optimalConst_le_two_mul_dim {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα : 0 < α) :
    optimalConst hN α ≤ 2 * (N : ℝ) := by
  let φ : (Fin N → ℤ) →₀ ℝ := Finsupp.single (0 : Fin N → ℤ) (1 : ℝ)
  let u₀ : LatticeD1p N 2 (by norm_num) := LatticeD1p.ofCc N 2 (by norm_num) φ
  obtain ⟨hu₀_adm, hu₀_J⟩ := bornInfeldEnergy_single_zero N
  have htoFun : LatticeD1p.toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u₀ = φ :=
    LatticeD1p.toFun_ofCc (by norm_num) (by exact_mod_cast (by omega : 2 < N)) φ
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrArg (LatticeD1p.toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N))) h0) 0
    simp [htoFun, φ] at hval
  have hℓp : Memℓp (LatticeD1p.toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u₀) (ENNReal.ofReal α) :=
    htoFun ▸ (memℓp_zero φ.hasFiniteSupport).of_exponent_ge bot_le
  have htsum : ∑' x : Fin N → ℤ,
      |LatticeD1p.toFun (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) u₀ x| ^ α = 1 := by
    rw [htoFun, tsum_eq_single (0 : Fin N → ℤ)]
    · simp [φ]
    · intro x hx
      simp [φ, hx, Real.zero_rpow hα.ne']
  have hle := optimalConst_le_div hN hu₀_adm hℓp hu₀_ne
  rwa [hu₀_J, htsum, Real.one_rpow, div_one] at hle

end OptimalConst

/-! ### 6. Schwarz-symmetric cone `Σ` (`symmetricCone`) and compact embedding -/

section SymmetricCone

/-- The cone `Σ` of nonnegative discrete Schwarz-symmetric functions in `D^{1,2}(ℤ^N)` (`3 ≤ N`). -/
def symmetricCone {N : ℕ} (hN : 3 ≤ N) : Set (LatticeD1p N 2 (by norm_num)) :=
  {u | IsLatticeSchwarzSymm
    (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)}

/-- Definitional unfolding of `Papers.arxiv_2609_18142.symmetricCone`. -/
lemma symmetricCone_def {N : ℕ} (hN : 3 ≤ N) :
    symmetricCone hN =
      {u | IsLatticeSchwarzSymm
        (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)} :=
  rfl

@[simp, grind =]
lemma mem_symmetricCone_iff {N : ℕ} {hN : 3 ≤ N}
    {u : LatticeD1p N 2 (by norm_num)} :
    u ∈ symmetricCone hN ↔
      IsLatticeSchwarzSymm
        (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u) :=
  Iff.rfl

/-- The zero function belongs to `symmetricCone hN`. -/
theorem zero_mem_symmetricCone {N : ℕ} (hN : 3 ≤ N) :
    (0 : LatticeD1p N 2 (by norm_num)) ∈ symmetricCone hN := by
  rw [mem_symmetricCone_iff, LatticeD1p.toFun_zero, isLatticeSchwarzSymm_def]
  exact ⟨IsDiscreteRearrangeable.of_finite_support (fun _ ↦ le_rfl) (by simp),
    latticeSchwarzRearr_zero N⟩

/-- Every element of `symmetricCone hN` is pointwise nonnegative on `ℤ^N`. -/
theorem toFun_nonneg_of_mem_symmetricCone {N : ℕ} {hN : 3 ≤ N}
    {u : LatticeD1p N 2 (by norm_num)} (hu : u ∈ symmetricCone hN) (x : Fin N → ℤ) :
    0 ≤ LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u x :=
  ((isLatticeSchwarzSymm_def _).mp hu).1.nonneg x

/-- Compact embedding `Σ ↪ ℓ^α(ℤ^N)` for `criticalExp N < α` (`3 ≤ N`): any `D^{1,2}`-bounded
sequence in `symmetricCone hN` admits a strictly monotone subsequence converging in `ℓ^α` to a
Schwarz-symmetric `ℓ^{2*}` limit `v`, which coincides with `toFun w` whenever the subsequence
converges weakly to `w` in `D^{1,2}(ℤ^N)`. -/
theorem compact_embedding_symmetricCone {N : ℕ} (hN : 3 ≤ N) {α M : ℝ}
    (hα : criticalExp N < α) {u : ℕ → LatticeD1p N 2 (by norm_num)}
    (hu_symm : ∀ n, u n ∈ symmetricCone hN) (hu_bdd : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : (Fin N → ℤ) → ℝ),
      StrictMono φ ∧
      IsLatticeSchwarzSymm v ∧
      Memℓp v (ENNReal.ofReal (criticalExp N)) ∧
      (∀ k, Memℓp (fun x ↦
        LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) (u (φ k)) x - v x)
        (ENNReal.ofReal α)) ∧
      Tendsto (fun k ↦ ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) (u (φ k)) x - v x| ^ α) atTop (𝓝 0) ∧
      (∀ w : LatticeD1p N 2 (by norm_num),
        Tendsto (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ∘ u ∘ φ) atTop
          (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) w)) →
        LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) w = v ∧
          w ∈ symmetricCone hN) := by
  have hp_pos : 0 < criticalExp N := criticalExp_pos hN
  have hα_pos : 0 < α := hp_pos.trans hα
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hu_bdd 0)
  have hC_pos : 0 < discreteSobolevConst N 2 :=
    discreteSobolevConst_pos (by norm_num) (by exact_mod_cast (by omega : 2 < N))
  let f : ℕ → (Fin N → ℤ) → ℝ := fun n ↦
    LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) (u n)
  let C : ℝ := (discreteSobolevConst N 2 * M) ^ criticalExp N
  have hf_summ : ∀ n, Summable (fun x ↦ |f n x| ^ criticalExp N) := fun n ↦ by
    rw [criticalExp_eq_sobolevConjugate]
    exact (memℓp_iff_summable_rpow (criticalExp_eq_sobolevConjugate N ▸ hp_pos) _).mp
      (LatticeD1p.memℓp_toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) (u n))
  have hf_bd : ∀ n, ∑' x : Fin N → ℤ, |f n x| ^ criticalExp N ≤ C := fun n ↦ by
    have h1 : ∑' x : Fin N → ℤ, |f n x| ^ criticalExp N =
        ‖LatticeD1p.toLpStar (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) (u n)‖ ^ criticalExp N := by
      simpa only [← criticalExp_eq_sobolevConjugate] using
        (LatticeD1p.norm_toLpStar_rpow_eq_tsum (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) (u n)).symm
    rw [h1]
    exact Real.rpow_le_rpow (lp.norm_nonneg' _)
      ((LatticeD1p.norm_toLpStar_le (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) (u n)).trans
        (mul_le_mul_of_nonneg_left (hu_bdd n) hC_pos.le))
      hp_pos.le
  obtain ⟨φ, v, hφ, hv_symm, hv_summ, _, hdiff_summ, htend⟩ :=
    exists_subseq_tendsto_tsum_rpow_of_isLatticeSchwarzSymm hp_pos hα hu_symm hf_summ hf_bd
  refine ⟨φ, v, hφ, hv_symm, (memℓp_iff_summable_rpow hp_pos v).mpr hv_summ,
    fun k ↦ (memℓp_iff_summable_rpow hα_pos _).mpr (hdiff_summ k), htend, ?_⟩
  intro w hw_weak
  have hw_eq : LatticeD1p.toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) w = v := by
    ext x
    have hpt_w : Tendsto (fun k ↦ f (φ k) x) atTop
        (𝓝 (LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) w x)) :=
      LatticeD1p.tendsto_toFun_of_tendsto_weakSpace (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) hw_weak x
    have hpt_rpow : Tendsto (fun k ↦ |f (φ k) x - v x| ^ α) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (fun k ↦ (hdiff_summ k).le_tsum x fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) htend
    have hpt_abs : Tendsto (fun k ↦ |f (φ k) x - v x|) atTop (𝓝 0) := by
      have h :=
        (Real.continuous_rpow_const (one_div_nonneg.mpr hα_pos.le)).continuousAt.tendsto.comp
          hpt_rpow
      simpa only [Function.comp_def, ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hα_pos.ne', Real.rpow_one,
        Real.zero_rpow (one_div_pos.mpr hα_pos).ne'] using h
    have hpt_v : Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (v x)) := by
      have hsub : Tendsto (fun k ↦ f (φ k) x - v x) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hpt_abs)
      simpa only [sub_add_cancel, zero_add] using hsub.add_const (v x)
    exact tendsto_nhds_unique hpt_w hpt_v
  exact ⟨hw_eq, by rw [mem_symmetricCone_iff, hw_eq]; exact hv_symm⟩

end SymmetricCone

end Papers.arxiv_2609_18142
