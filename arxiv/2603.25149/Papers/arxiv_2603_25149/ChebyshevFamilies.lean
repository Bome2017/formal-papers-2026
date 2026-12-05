/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Liang, Jianfeng Huang, "Bifurcation
   of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric
   zones", arXiv:2603.25149, https://arxiv.org/abs/2603.25149. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25149.Defs
public import PaperLib.Analysis.Approximation.KernelAndreiefECT
public import PaperLib.Analysis.Approximation.TrigonometricECT

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Families for First- and Second-Order Abel Melnikov Functions

Formalization of Section 3 of `arXiv:2603.25149` inside `namespace Papers.arxiv_2603_25149`:
Karlin–Studden discrete and smooth Wronskian characterizations, external trigonometric ECT systems
(`[HL2022]`, `[HP2020]`, Kauffman's constant-adjoining theorem), mixed trigonometric-secular ECT
systems, single- and two-interval basis-integral Chebyshev systems on both connected components
`(-∞, -2)` and `(0, ∞)` of `reducedAnnulus p`, and the seven-step gauge/diffeomorphism reduction
for the `θ₁ = π` second-order Melnikov family.

## Main declarations

* Karlin–Studden, Kauffman, `[HL2022]`, `[HP2020]`, and trigonometric ECT systems:
  `lem0_1_ct`, `lem0_1_ct_injective`, `lem0_1_ect`, `lem0_1_ect_card`, `lem0_1_ect_iff`,
  `lem0_1_ect_ct`, `lem3_1_hl2022`, `lem3_2_hp2020`, `lem3_3_kauffman`, `lem3_3_kauffman_ect`,
  `prop3_2_ect`, `prop3_3_ect`, `prop3_3_ndw`.
* Basis-integral tuples and connected-component Chebyshev systems:
  `trigThetaSinIntegralTuple`, `prop35TupleSplit`, `prop35TupleI`, `prop35TuplePi`,
  `prop35TupleCos`, `prop35TupleII`, `prop35TupleIII`,
  `hasNonvanishingWronskiansOn_trigThetaSinIntegralTuple`,
  `hasNonvanishingWronskiansOn_cons_one_trigThetaSinIntegralTuple`,
  `hasNonvanishingWronskiansOn_prop35TupleSplit`,
  `hasNonvanishingWronskiansOn_cons_one_prop35TupleSplit`,
  `prop3_5_i`, `prop3_5_i_cons_one`, `prop3_5_i_pi`, `prop3_5_i_pi_cons_one`,
  `prop3_5_i_cos`, `prop3_5_i_cos_cons_one`, `prop3_5_ii`, `prop3_5_ii_cons_one`,
  `prop3_5_iii`, `prop3_5_iii_cons_one`.
* Seven-step `θ₁ = π` Chebyshev family:
  `prop37Tuple`, `prop3_7_hasNonvanishingWronskiansOn`, `prop3_7_isCTSystemOn`.

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`):
  * `\label{lem0-1}`: `lem0_1_ct`, `lem0_1_ct_injective`, `lem0_1_ect`, `lem0_1_ect_card`,
    `lem0_1_ect_iff`, `lem0_1_ect_ct`.
  * `\label{lem3-1}`: `lem3_1_hl2022`, `lem3_1_hl2022_ct`.
  * `\label{lem3-2}`: `lem3_2_hp2020`, `lem3_2_hp2020_ct`.
  * `\label{lem3-3}`: `lem3_3_kauffman`, `lem3_3_kauffman_ect`.
  * `\label{prop3-2}`: `prop3_2_ect`, `prop3_2_ct`.
  * `\label{prop3-3}`: `prop3_3_ect`, `prop3_3_ndw`, `prop3_3_ct`.
  * `\label{prop3-5}`: `prop3_5_i`, `prop3_5_i_cons_one`, `prop3_5_i_pi`, `prop3_5_i_pi_cons_one`,
    `prop3_5_i_cos`, `prop3_5_i_cos_cons_one`, `prop3_5_ii`, `prop3_5_ii_cons_one`,
    `prop3_5_iii`, `prop3_5_iii_cons_one` (with `ϑ = 0` and `ϑ = π` covered by the general
    single-block theorems).
  * `\label{prop3-7}`: `prop37Tuple`, `prop3_7_hasNonvanishingWronskiansOn`, `prop3_7_isCTSystemOn`.

## Formalization Notes

* In `\label{prop3-3}`, the source states `k₀ > n₀ ≥ 1` and `k₀ > l₀ ≥ 0`, omitting `n₀ ≤ l₀`
  (when `l₀ < n₀`, `sin ((l₀ + 1) * θ)` is repeated, so the Wronskian vanishes identically); we
  prove the repaired form under `n₀ ≤ l₀ ≤ k₀`.
* In `\label{prop3-5}` and `\label{prop3-7}`, the source writes `β ∉ ℤ_{≤ 2}` (which should be
  `β ∉ ℤ_{≥ 0}`), uses `ρ^β` and `(ρ + 2)^β` without absolute values (real-valued on `(-∞, -2)`
  only via `|ρ|^β` and `|ρ + 2|^β`), and states the Chebyshev property on `reducedAnnulus p`
  (which can be disconnected when `p` is even); we formalize the sharp `∀ j : ℕ, β ≠ j` condition
  with `|·| ^ β` on each connected component `reducedNegComponent = Iio (-2)` and
  `reducedPosComponent = Ioi 0`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2603_25149

/-! ### 1. Karlin–Studden, Kauffman, and Trigonometric ECT Systems -/

section KarlinStuddenAndTrig

/-- Karlin–Studden discrete-Wronskian criterion (`lem0-1(i)`): a tuple is a CT-system on `S`
if and only if every leading prefix has nonvanishing discrete Wronskians on strictly increasing
tuples in `S`. -/
theorem lem0_1_ct {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ} :
    Real.IsCTSystemOn u S ↔ Real.HasNonvanishingDiscreteWronskiansOn u S :=
  Real.isCTSystemOn_iff_hasNonvanishingDiscreteWronskiansOn

/-- Pairwise-distinct node formulation of the Karlin–Studden CT-system criterion (`lem0-1(i)`). -/
theorem lem0_1_ct_injective {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ} :
    Real.IsCTSystemOn u S ↔
      ∀ (k : ℕ) (hk : k ≤ n) (t : Fin k → ℝ), (∀ i, t i ∈ S) → Function.Injective t →
        Real.discreteWronskian (fun i : Fin k ↦ u ⟨i.1, lt_of_lt_of_le i.2 hk⟩) t ≠ 0 :=
  Real.isCTSystemOn_iff_hasNonvanishingDiscreteWronskiansOn.trans
    Real.hasNonvanishingDiscreteWronskiansOn_iff_injective

/-- Karlin–Studden zero-multiplicity bound (`lem0-1(ii)`): a tuple with nonvanishing leading
principal Wronskians on `(a, b)` has total zero multiplicity at most `n - 1` on `(a, b)` for
every nontrivial linear combination. -/
theorem lem0_1_ect {n : ℕ} {a b : ℝ} {u : Fin n → ℝ → ℝ}
    (hu : Real.HasNonvanishingWronskiansOn u (Ioo a b)) {c : Fin n → ℝ} (hc : c ≠ 0)
    {Z : Finset ℝ} (hZ : ↑Z ⊆ Ioo a b) (m : ℝ → ℕ)
    (hm : ∀ x ∈ Z, ∀ j < m x, iteratedDeriv j (fun t ↦ ∑ i, c i * u i t) x = 0) :
    ∑ x ∈ Z, m x ≤ n - 1 :=
  hu.sum_zero_multiplicity_le hc hZ m hm

/-- Karlin–Studden distinct-zero bound (`lem0-1(ii)`): a tuple with nonvanishing leading
principal Wronskians on `(a, b)` has strictly fewer than `n` distinct zeros in `(a, b)` for every
nontrivial linear combination. -/
theorem lem0_1_ect_card {n : ℕ} {a b : ℝ} {u : Fin n → ℝ → ℝ}
    (hu : Real.HasNonvanishingWronskiansOn u (Ioo a b)) {c : Fin n → ℝ} (hc : c ≠ 0)
    {Z : Finset ℝ} (hZ : ↑Z ⊆ Ioo a b) (hzero : ∀ x ∈ Z, (∑ i, c i * u i x) = 0) :
    Z.card < n :=
  hu.card_zeros_lt hc hZ hzero

/-- Karlin–Studden analytic equivalence (`lem0-1(ii)`): on `(a, b)` (`a < b`), an analytic
`n`-tuple has nonvanishing leading principal Wronskians iff every nontrivial prefix linear
combination is not identically zero and has analytic vanishing-order sum at most `k - 1`. -/
theorem lem0_1_ect_iff {n : ℕ} {a b : ℝ} (hab : a < b) {u : Fin n → ℝ → ℝ}
    (hu_an : ∀ i, AnalyticOnNhd ℝ (u i) (Ioo a b)) :
    Real.HasNonvanishingWronskiansOn u (Ioo a b) ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n) (c : Fin k → ℝ), c ≠ 0 →
        (∃ t ∈ Ioo a b, (∑ i, c i * u ⟨i.1, lt_of_lt_of_le i.2 hk⟩ t) ≠ 0) ∧
          ∀ Z : Finset ℝ, ↑Z ⊆ Ioo a b →
            ∑ x ∈ Z, analyticOrderNatAt
              (fun t ↦ ∑ i, c i * u ⟨i.1, lt_of_lt_of_le i.2 hk⟩ t) x ≤ k - 1 :=
  Real.hasNonvanishingWronskiansOn_iff_analyticZeroOrderSum hab hu_an

/-- Every tuple with nonvanishing leading principal Wronskians on `(a, b)` is a CT-system on
`(a, b)`. -/
theorem lem0_1_ect_ct {n : ℕ} {a b : ℝ} {u : Fin n → ℝ → ℝ}
    (hu : Real.HasNonvanishingWronskiansOn u (Ioo a b)) : Real.IsCTSystemOn u (Ioo a b) :=
  hu.isCTSystemOn

/-- The `[HL2022]` trigonometric system `(1, cos θ, ..., cos nθ, sin nθ, ..., sin θ)` has
nonvanishing leading principal Wronskians on `(0, π)`. -/
theorem lem3_1_hl2022 (n : ℕ) :
    Real.HasNonvanishingWronskiansOn (Real.trigHL2022Tuple n) (Ioo 0 π) :=
  Real.hasNonvanishingWronskiansOn_trigHL2022_Ioo_pi n

/-- The `[HL2022]` trigonometric system is a CT-system on `(0, π)`. -/
theorem lem3_1_hl2022_ct (n : ℕ) : Real.IsCTSystemOn (Real.trigHL2022Tuple n) (Ioo 0 π) :=
  Real.isCTSystemOn_trigHL2022_Ioo_pi n

/-- The `[HP2020]` secular trigonometric system `(1, θ, sin θ, cos θ, θ cos θ, ..., θ cos nθ)`
has nonvanishing leading principal Wronskians on `(0, π)`. -/
theorem lem3_2_hp2020 (n : ℕ) :
    Real.HasNonvanishingWronskiansOn (Real.trigHP2020Tuple n) (Ioo 0 π) :=
  Real.hasNonvanishingWronskiansOn_trigHP2020_Ioo_pi n

/-- The `[HP2020]` secular trigonometric system is a CT-system on `(0, π)`. -/
theorem lem3_2_hp2020_ct (n : ℕ) : Real.IsCTSystemOn (Real.trigHP2020Tuple n) (Ioo 0 π) :=
  Real.isCTSystemOn_trigHP2020_Ioo_pi n

/-- Kauffman's constant-adjoining theorem (`lem3-3`) for `HasNonvanishingWronskiansOn`: adjoining
`1` preserves nonvanishing leading principal Wronskians on `S` iff the componentwise derivatives
have nonvanishing leading principal Wronskians on `S`. -/
theorem lem3_3_kauffman {n : ℕ} {f : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ j x, x ∈ S → ContDiffAt ℝ n (f j) x) :
    Real.HasNonvanishingWronskiansOn (Fin.cons (fun _ ↦ 1) f) S ↔
      Real.HasNonvanishingWronskiansOn (fun j ↦ deriv (f j)) S :=
  Real.hasNonvanishingWronskiansOn_cons_one_iff hf

/-- Kauffman's constant-adjoining theorem (`lem3-3`) for `IsECTSystemOn`. -/
theorem lem3_3_kauffman_ect {n : ℕ} {f : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ j x, x ∈ S → ContDiffAt ℝ n (f j) x) :
    Real.IsECTSystemOn (Fin.cons (fun _ ↦ 1) f) S ↔
      Real.IsECTSystemOn (fun j ↦ deriv (f j)) S :=
  Real.isECTSystemOn_cons_one_iff hf

/-- The full secular sine system `(1, cos θ, sin θ, θ sin θ, ..., cos nθ, sin nθ, θ sin nθ)` has
nonvanishing leading principal Wronskians on `(0, π)`. -/
theorem prop3_2_ect (n : ℕ) :
    Real.HasNonvanishingWronskiansOn (Real.trigThetaSinTuple n n n) (Ioo 0 π) :=
  Real.hasNonvanishingWronskiansOn_trigThetaSinTuple_Ioo_pi n n n le_rfl le_rfl

/-- The full secular sine system `Real.trigThetaSinTuple n n n` is a CT-system on `(0, π)`. -/
theorem prop3_2_ct (n : ℕ) : Real.IsCTSystemOn (Real.trigThetaSinTuple n n n) (Ioo 0 π) :=
  Real.isCTSystemOn_trigThetaSinTuple_Ioo_pi n n n le_rfl le_rfl

/-- Repaired mixed secular sine system (`prop3-3`): under `n₀ ≤ l₀ ≤ k₀`,
`Real.trigThetaSinTuple n₀ k₀ l₀` has nonvanishing leading principal Wronskians on `(0, π)`. -/
theorem prop3_3_ect (n₀ k₀ l₀ : ℕ) (hnl : n₀ ≤ l₀) (hlk : l₀ ≤ k₀) :
    Real.HasNonvanishingWronskiansOn (Real.trigThetaSinTuple n₀ k₀ l₀) (Ioo 0 π) :=
  Real.hasNonvanishingWronskiansOn_trigThetaSinTuple_Ioo_pi n₀ k₀ l₀ hnl hlk

/-- Repaired mixed secular sine system (`prop3-3`): under `n₀ ≤ l₀ ≤ k₀`,
`Real.trigThetaSinTuple n₀ k₀ l₀` has nonvanishing discrete Wronskians on `(0, π)`. -/
theorem prop3_3_ndw (n₀ k₀ l₀ : ℕ) (hnl : n₀ ≤ l₀) (hlk : l₀ ≤ k₀) :
    Real.HasNonvanishingDiscreteWronskiansOn (Real.trigThetaSinTuple n₀ k₀ l₀) (Ioo 0 π) :=
  Real.hasNonvanishingDiscreteWronskiansOn_trigThetaSinTuple_Ioo_pi n₀ k₀ l₀ hnl hlk

/-- Repaired mixed secular sine system (`prop3-3`) is a CT-system on `(0, π)`. -/
theorem prop3_3_ct (n₀ k₀ l₀ : ℕ) (hnl : n₀ ≤ l₀) (hlk : l₀ ≤ k₀) :
    Real.IsCTSystemOn (Real.trigThetaSinTuple n₀ k₀ l₀) (Ioo 0 π) :=
  Real.isCTSystemOn_trigThetaSinTuple_Ioo_pi n₀ k₀ l₀ hnl hlk

end KarlinStuddenAndTrig

/-! ### 2. Shared Private Helpers for Power-Affine Kernel Derivatives & Gauges -/

section PrivateHelpers

private lemma hasNonvanishingWronskiansOn_cast {M N : ℕ} (h : M = N)
    {u : Fin M → ℝ → ℝ} {S : Set ℝ} (hu : Real.HasNonvanishingWronskiansOn u S) :
    Real.HasNonvanishingWronskiansOn (fun i : Fin N ↦ u (Fin.cast h.symm i)) S := by
  subst h; exact hu

private lemma forall_sub_one_ne_nat {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) : ∀ j : ℕ, β - 1 ≠ j :=
  fun j h ↦ hβ (j + 1) (by push_cast; linarith)

private lemma ne_zero_of_forall_ne_nat {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) : β ≠ 0 := by
  simpa using hβ 0

private lemma isOpen_of_component {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) : IsOpen C := by
  rcases hC with rfl | rfl
  · rw [reducedNegComponent_def]; exact isOpen_Iio
  · rw [reducedPosComponent_def]; exact isOpen_Ioi

private lemma convex_of_component {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) : Convex ℝ C := by
  rcases hC with rfl | rfl
  · rw [reducedNegComponent_def]; exact convex_Iio (-2)
  · rw [reducedPosComponent_def]; exact convex_Ioi 0

private lemma continuous_trigThetaSinTuple (n₀ k₀ l₀ : ℕ)
    (j : Fin (2 * n₀ + k₀ + (k₀ - l₀) + 1)) :
    Continuous (Real.trigThetaSinTuple n₀ k₀ l₀ j) := by
  rw [Real.trigThetaSinTuple_def]
  dsimp only
  split_ifs
  · exact continuous_const
  · exact (Real.contDiff_trigCos _ (m := ⊤)).continuous
  · exact (Real.contDiff_trigSin _ (m := ⊤)).continuous
  · exact (Real.contDiff_trigThetaSin _ (m := ⊤)).continuous
  · exact (Real.contDiff_trigCos _ (m := ⊤)).continuous
  · exact (Real.contDiff_trigSin _ (m := ⊤)).continuous

private lemma continuous_trigHL2022Tuple (n : ℕ) (j : Fin (2 * n + 1)) :
    Continuous (Real.trigHL2022Tuple n j) := by
  rw [Real.trigHL2022Tuple_def]
  dsimp only
  split_ifs
  · exact continuous_const
  · exact (Real.contDiff_trigCos _ (m := ⊤)).continuous
  · exact (Real.contDiff_trigSin _ (m := ⊤)).continuous

private lemma contDiffAt_abs_rpow_affine (a b γ : ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hne : ∀ ρ ∈ U, a + ρ * b ≠ 0) (K : ℕ) {ρ : ℝ} (hρ : ρ ∈ U) :
    ContDiffAt ℝ K (fun y ↦ |a + y * b| ^ γ) ρ := by
  have hcd := Real.contDiffOn_rpow_affine (K := K) (A := fun _ : ℝ ↦ a) (B := fun _ : ℝ ↦ b)
    (E' := Set.univ) (U := U) contDiffOn_const contDiffOn_const (fun _ _ y hy ↦ hne y hy) γ
  have h1 : ContDiffOn ℝ K (fun y ↦ |a + y * b| ^ γ) U :=
    hcd.comp (f := fun y : ℝ ↦ ((0 : ℝ), y))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy ↦ ⟨trivial, hy⟩
  exact (h1 ρ hρ).contDiffAt (hU.mem_nhds hρ)

private lemma deriv_abs_rpow_affine_of_pos {a b γ ρ : ℝ} (hpos : 0 < a + ρ * b) :
    deriv (fun y ↦ |a + y * b| ^ γ) ρ = γ * b * |a + ρ * b| ^ (γ - 1) := by
  have hlin : HasDerivAt (fun y ↦ a + y * b) b ρ := by
    simpa using ((hasDerivAt_id ρ).mul_const b).const_add a
  have hc := (hasDerivAt_abs_rpow (α := γ) hpos.ne').comp ρ hlin
  refine hc.deriv.trans ?_
  rw [abs_of_pos hpos, Real.rpow_sub_one hpos.ne']
  field_simp [hpos.ne']

private lemma deriv_abs_rpow_affine_of_neg {a b γ ρ : ℝ} (hneg : a + ρ * b < 0) :
    deriv (fun y ↦ |a + y * b| ^ γ) ρ = -(γ * b) * |a + ρ * b| ^ (γ - 1) := by
  have hlin : HasDerivAt (fun y ↦ a + y * b) b ρ := by
    simpa using ((hasDerivAt_id ρ).mul_const b).const_add a
  have hc := (hasDerivAt_abs_rpow (α := γ) hneg.ne).comp ρ hlin
  refine hc.deriv.trans ?_
  rw [abs_of_neg hneg, Real.rpow_sub_one (neg_pos.mpr hneg).ne']
  field_simp [hneg.ne]

private lemma contDiffAt_kernelIntegral_rpow_affine {a c : ℝ} (hac : a ≤ c)
    {g A B : ℝ → ℝ} (hg : ContinuousOn g (Icc a c))
    (hA : ∀ K : ℕ, ContDiffOn ℝ K A Set.univ) (hB : ∀ K : ℕ, ContDiffOn ℝ K B Set.univ)
    {U : Set ℝ} (hU : IsOpen U) (hAB : ∀ θ ∈ Set.univ, ∀ ρ ∈ U, A θ + ρ * B θ ≠ 0)
    (γ : ℝ) (K : ℕ) {ρ : ℝ} (hρ : ρ ∈ U) :
    ContDiffAt ℝ K (fun y ↦ ∫ θ in a..c, g θ * |A θ + y * B θ| ^ γ) ρ := by
  have hG := Real.contDiffOn_rpow_affine (K := K) (hA K) (hB K) hAB γ
  have hcd := Real.contDiffOn_intervalIntegral_mul_kernel hac isOpen_univ hU (subset_univ _)
    (hg.intervalIntegrable_of_Icc hac) hG
  exact (hcd ρ hρ).contDiffAt (hU.mem_nhds hρ)

private lemma deriv_kernelIntegral_rpow_affine_of_pos {a c : ℝ} (hac : a ≤ c)
    {g A B : ℝ → ℝ} (hg : ContinuousOn g (Icc a c))
    (hA : ContDiffOn ℝ 1 A Set.univ) (hB : ContDiffOn ℝ 1 B Set.univ)
    {U : Set ℝ} (hU : IsOpen U) (hAB : ∀ θ ∈ Set.univ, ∀ ρ ∈ U, A θ + ρ * B θ ≠ 0)
    {γ ρ : ℝ} (hρ : ρ ∈ U) (hpos : ∀ θ ∈ Icc a c, 0 < A θ + ρ * B θ) :
    deriv (fun y ↦ ∫ θ in a..c, g θ * |A θ + y * B θ| ^ γ) ρ =
      γ * ∫ θ in a..c, (g θ * B θ) * |A θ + ρ * B θ| ^ (γ - 1) := by
  have hG := Real.contDiffOn_rpow_affine (K := 1) hA hB hAB γ
  have hid := Real.iteratedDeriv_intervalIntegral_mul_kernel (K := 1) (r := 1) le_rfl hac
    isOpen_univ hU (subset_univ _) (hg.intervalIntegrable_of_Icc hac) hG hρ
  rw [iteratedDeriv_one] at hid
  rw [hid, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hac] at hθ
  have hθ_pos := hpos θ hθ
  rw [Real.iteratedDeriv_rpow_affine 1 hθ_pos.ne', Finset.prod_range_one, Nat.cast_zero, sub_zero,
    pow_one, abs_of_pos hθ_pos, Real.rpow_sub_one hθ_pos.ne']
  field_simp [hθ_pos.ne']

private lemma deriv_kernelIntegral_rpow_affine_of_neg {a c : ℝ} (hac : a ≤ c)
    {g A B : ℝ → ℝ} (hg : ContinuousOn g (Icc a c))
    (hA : ContDiffOn ℝ 1 A Set.univ) (hB : ContDiffOn ℝ 1 B Set.univ)
    {U : Set ℝ} (hU : IsOpen U) (hAB : ∀ θ ∈ Set.univ, ∀ ρ ∈ U, A θ + ρ * B θ ≠ 0)
    {γ ρ : ℝ} (hρ : ρ ∈ U) (hneg : ∀ θ ∈ Icc a c, A θ + ρ * B θ < 0) :
    deriv (fun y ↦ ∫ θ in a..c, g θ * |A θ + y * B θ| ^ γ) ρ =
      (-γ) * ∫ θ in a..c, (g θ * B θ) * |A θ + ρ * B θ| ^ (γ - 1) := by
  have hG := Real.contDiffOn_rpow_affine (K := 1) hA hB hAB γ
  have hid := Real.iteratedDeriv_intervalIntegral_mul_kernel (K := 1) (r := 1) le_rfl hac
    isOpen_univ hU (subset_univ _) (hg.intervalIntegrable_of_Icc hac) hG hρ
  rw [iteratedDeriv_one] at hid
  rw [hid, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hac] at hθ
  have hθ_neg := hneg θ hθ
  rw [Real.iteratedDeriv_rpow_affine 1 hθ_neg.ne, Finset.prod_range_one, Nat.cast_zero, sub_zero,
    pow_one, abs_of_neg hθ_neg, Real.rpow_sub_one (neg_pos.mpr hθ_neg).ne']
  field_simp [hθ_neg.ne]

private lemma contDiffOn_one_sub_cos (K : ℕ) : ContDiffOn ℝ K (fun θ ↦ 1 - cos θ) Set.univ :=
  (contDiff_const.sub contDiff_cos).contDiffOn

private lemma contDiffOn_one_add_cos (K : ℕ) : ContDiffOn ℝ K (fun θ ↦ 1 + cos θ) Set.univ :=
  (contDiff_const.add contDiff_cos).contDiffOn

private lemma one_sub_cos_add_rho_ne_zero {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    ∀ θ ∈ Set.univ, ∀ ρ ∈ C, (1 - cos θ) + ρ * 1 ≠ 0 := fun θ _ ρ hρ ↦ by
  rw [show (1 - cos θ) + ρ * 1 = 1 + ρ - cos θ by ring]
  exact one_add_sub_cos_ne_zero (hC.elim (fun h ↦ Or.inl (h ▸ hρ)) (fun h ↦ Or.inr (h ▸ hρ)))

private lemma det_one_sub_cos_one_ne_zero :
    ∀ θ₁ ∈ Ioo 0 π, ∀ θ₂ ∈ Ioo 0 π, θ₁ < θ₂ →
      (1 - cos θ₁) * (1 : ℝ) - (1 - cos θ₂) * 1 ≠ 0 := fun θ₁ h₁ θ₂ h₂ hlt ↦ by
  have hcos : cos θ₂ < cos θ₁ :=
    Real.strictAntiOn_cos (Ioo_subset_Icc_self h₁) (Ioo_subset_Icc_self h₂) hlt
  linarith

private lemma deriv_integral_one_add_sub_cos_component {a c : ℝ} (hac : a ≤ c) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a c)) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) {β ρ : ℝ} (hρ : ρ ∈ C) :
    deriv (fun y ↦ ∫ θ in a..c, g θ * |1 + y - cos θ| ^ β) ρ =
      (if C = reducedPosComponent then β else -β) *
        ∫ θ in a..c, g θ * |1 + ρ - cos θ| ^ (β - 1) := by
  have heq : (fun y ↦ ∫ θ in a..c, g θ * |1 + y - cos θ| ^ β) =
      fun y ↦ ∫ θ in a..c, g θ * |(1 - cos θ) + y * 1| ^ β := by
    ext y; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show 1 + y - cos θ = (1 - cos θ) + y * 1 by ring]
  have heq_out : (∫ θ in a..c, (g θ * (1 : ℝ)) * |(1 - cos θ) + ρ * 1| ^ (β - 1)) =
      ∫ θ in a..c, g θ * |1 + ρ - cos θ| ^ (β - 1) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [mul_one, show (1 - cos θ) + ρ * 1 = 1 + ρ - cos θ by ring]
  rw [heq]
  rcases hC with rfl | rfl
  · have hpos : ¬ (reducedNegComponent = reducedPosComponent) := by
      intro h
      have hmem : (-3 : ℝ) ∈ reducedPosComponent := h ▸ (by rw [reducedNegComponent_def]; norm_num)
      rw [reducedPosComponent_def, mem_Ioi] at hmem; norm_num at hmem
    rw [ite_eq_right hpos, deriv_kernelIntegral_rpow_affine_of_neg hac hg (contDiffOn_one_sub_cos 1)
      contDiffOn_const (isOpen_of_component (Or.inl rfl))
      (one_sub_cos_add_rho_ne_zero (Or.inl rfl)) hρ
      (fun θ _ ↦ by
        rw [show (1 - cos θ) + ρ * 1 = 1 + ρ - cos θ by ring]
        exact one_add_sub_cos_neg hρ), heq_out]
  · rw [ite_eq_left rfl, deriv_kernelIntegral_rpow_affine_of_pos hac hg (contDiffOn_one_sub_cos 1)
      contDiffOn_const (isOpen_of_component (Or.inr rfl))
      (one_sub_cos_add_rho_ne_zero (Or.inr rfl)) hρ
      (fun θ _ ↦ by
        rw [show (1 - cos θ) + ρ * 1 = 1 + ρ - cos θ by ring]
        exact one_add_sub_cos_pos hρ), heq_out]

private lemma contDiffAt_integral_one_add_sub_cos_component {a c : ℝ} (hac : a ≤ c) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a c)) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) (β : ℝ) (K : ℕ) {ρ : ℝ} (hρ : ρ ∈ C) :
    ContDiffAt ℝ K (fun y ↦ ∫ θ in a..c, g θ * |1 + y - cos θ| ^ β) ρ := by
  have heq : (fun y ↦ ∫ θ in a..c, g θ * |1 + y - cos θ| ^ β) =
      fun y ↦ ∫ θ in a..c, g θ * |(1 - cos θ) + y * 1| ^ β := by
    ext y; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show 1 + y - cos θ = (1 - cos θ) + y * 1 by ring]
  rw [heq]
  exact contDiffAt_kernelIntegral_rpow_affine hac hg contDiffOn_one_sub_cos
    (fun _ ↦ contDiffOn_const) (isOpen_of_component hC) (one_sub_cos_add_rho_ne_zero hC) β K hρ

/-- Helper: `IsReducedComponent` implies convexity. -/
theorem IsReducedComponent.convex {p : ℤ} {C : Set ℝ} (hC : IsReducedComponent p C) :
    Convex ℝ C :=
  convex_of_component (isReducedComponent_iff.mp hC).2

end PrivateHelpers

/-! ### 3. Basis-Integral Tuples and Connected-Component Chebyshev Systems (`prop3-5`) -/

section Prop35

/-- Single-interval basis integral tuple on `[a, c]` induced by `Real.trigThetaSinTuple n₀ k₀ l₀`
against the power kernel `|1 + ρ - cos θ| ^ β`. -/
def trigThetaSinIntegralTuple (a c : ℝ) (n₀ k₀ l₀ : ℕ) (β : ℝ) :
    Fin (2 * n₀ + k₀ + (k₀ - l₀) + 1) → ℝ → ℝ :=
  fun j ρ ↦ ∫ θ in a..c, Real.trigThetaSinTuple n₀ k₀ l₀ j θ * |1 + ρ - cos θ| ^ β

theorem trigThetaSinIntegralTuple_def (a c : ℝ) (n₀ k₀ l₀ : ℕ) (β : ℝ) :
    trigThetaSinIntegralTuple a c n₀ k₀ l₀ β =
      fun j ρ ↦ ∫ θ in a..c, Real.trigThetaSinTuple n₀ k₀ l₀ j θ * |1 + ρ - cos θ| ^ β := by rfl

@[simp, grind =]
theorem trigThetaSinIntegralTuple_apply (a c : ℝ) (n₀ k₀ l₀ : ℕ) (β : ℝ)
    (j : Fin (2 * n₀ + k₀ + (k₀ - l₀) + 1)) (ρ : ℝ) :
    trigThetaSinIntegralTuple a c n₀ k₀ l₀ β j ρ =
      ∫ θ in a..c, Real.trigThetaSinTuple n₀ k₀ l₀ j θ * |1 + ρ - cos θ| ^ β := by rfl

theorem trigThetaSinIntegralTuple_zero (a c : ℝ) (n₀ k₀ l₀ : ℕ) (β ρ : ℝ) :
    trigThetaSinIntegralTuple a c n₀ k₀ l₀ β 0 ρ = integCos 0 a c ρ β := by
  rw [trigThetaSinIntegralTuple_apply, integCos_apply]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [Real.trigThetaSinTuple_apply]

theorem trigThetaSinIntegralTuple_eq_kernelIntegralFamily (a c : ℝ) (n₀ k₀ l₀ : ℕ) (β : ℝ) :
    trigThetaSinIntegralTuple a c n₀ k₀ l₀ β =
      fun j ↦ Real.kernelIntegralFamily (fun _ : Fin 1 ↦ a) (fun _ ↦ c)
        (fun _ ↦ 2 * n₀ + k₀ + (k₀ - l₀) + 1) (fun _ ↦ Real.trigThetaSinTuple n₀ k₀ l₀)
        (fun θ ρ ↦ |1 + ρ - cos θ| ^ β)
        (Fin.cast (Fin.sum_univ_one (fun _ : Fin 1 ↦ 2 * n₀ + k₀ + (k₀ - l₀) + 1)).symm j) := by
  ext j ρ
  let len : Fin 1 → ℕ := fun _ ↦ 2 * n₀ + k₀ + (k₀ - l₀) + 1
  have hcast : Fin.cast (Fin.sum_univ_one len).symm j =
      finSigmaFinEquiv (n := len) ⟨0, j⟩ := by
    apply Fin.ext
    rw [Fin.val_cast, finSigmaFinEquiv_apply]
    simp [len]
  rw [hcast, Real.kernelIntegralFamily_finSigmaFinEquiv, trigThetaSinIntegralTuple_apply]

/-- General single-interval basis-integral Chebyshev theorem (`prop3-5` boundary case): for
`0 ≤ a < c ≤ π`, `n₀ ≤ l₀ ≤ k₀`, and `∀ j : ℕ, β ≠ j`, `trigThetaSinIntegralTuple a c n₀ k₀ l₀ β`
has nonvanishing leading principal Wronskians on each connected component
`C ∈ {Iio (-2), Ioi 0}`. -/
theorem hasNonvanishingWronskiansOn_trigThetaSinIntegralTuple {a c : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hc : c ≤ π) {n₀ k₀ l₀ : ℕ} (hnl : n₀ ≤ l₀) (hlk : l₀ ≤ k₀) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j)
    {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (trigThetaSinIntegralTuple a c n₀ k₀ l₀ β) C := by
  let len : Fin 1 → ℕ := fun _ ↦ 2 * n₀ + k₀ + (k₀ - l₀) + 1
  have hkern := Real.hasNonvanishingWronskiansOn_powerAffineKernelIntegral
    (B_num := 1) (a := fun _ ↦ a) (c := fun _ ↦ c) (fun _ ↦ hac)
    (fun b₁ b₂ h ↦ (h.ne (Subsingleton.elim b₁ b₂)).elim)
    len (E' := Set.univ) (E₀ := Ioo 0 π) (U := C)
    isOpen_univ (isOpen_of_component hC) isPreconnected_Ioo (subset_univ _)
    (fun _ ↦ Ioo_subset_Ioo ha hc) (fun _ ↦ subset_univ _)
    (fun _ j ↦ (continuous_trigThetaSinTuple n₀ k₀ l₀ j).continuousOn)
    (fun _ ↦ (prop3_3_ndw n₀ k₀ l₀ hnl hlk).mono (Ioo_subset_Ioo ha hc))
    (A := fun θ ↦ 1 - cos θ) (B := fun _ ↦ 1) (contDiffOn_one_sub_cos _)
    contDiffOn_const (fun j _ ↦ hβ j) (one_sub_cos_add_rho_ne_zero hC)
    det_one_sub_cos_one_ne_zero
  have hcast := hasNonvanishingWronskiansOn_cast (Fin.sum_univ_one len) hkern
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun j ρ _ ↦ ?_
  have hfin : Fin.cast (Fin.sum_univ_one len).symm j = finSigmaFinEquiv (n := len) ⟨0, j⟩ := by
    apply Fin.ext; simp [finSigmaFinEquiv_apply, len]
  change Real.kernelIntegralFamily (fun _ : Fin 1 ↦ a) (fun _ ↦ c) len
      (fun _ ↦ Real.trigThetaSinTuple n₀ k₀ l₀) (fun θ ρ ↦ |(1 - cos θ) + ρ * 1| ^ β)
      (Fin.cast (Fin.sum_univ_one len).symm j) ρ =
    trigThetaSinIntegralTuple a c n₀ k₀ l₀ β j ρ
  rw [hfin, Real.kernelIntegralFamily_finSigmaFinEquiv, trigThetaSinIntegralTuple_apply]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show (1 - cos θ) + ρ * 1 = 1 + ρ - cos θ by ring]

/-- Constant-adjoined single-interval basis-integral Chebyshev theorem (`prop3-5` boundary case):
adjoining `1` to `trigThetaSinIntegralTuple a c n₀ k₀ l₀ β` preserves
`HasNonvanishingWronskiansOn` on each connected component `C ∈ {Iio (-2), Ioi 0}`. -/
theorem hasNonvanishingWronskiansOn_cons_one_trigThetaSinIntegralTuple {a c : ℝ} (ha : 0 ≤ a)
    (hac : a < c) (hc : c ≤ π) {n₀ k₀ l₀ : ℕ} (hnl : n₀ ≤ l₀) (hlk : l₀ ≤ k₀) {β : ℝ}
    (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn
      (Fin.cons (fun _ ↦ 1) (trigThetaSinIntegralTuple a c n₀ k₀ l₀ β)) C := by
  have hcd : ∀ j ρ, ρ ∈ C →
      ContDiffAt ℝ (2 * n₀ + k₀ + (k₀ - l₀) + 1)
        (trigThetaSinIntegralTuple a c n₀ k₀ l₀ β j) ρ := fun j ρ hρ ↦ by
    have heq : trigThetaSinIntegralTuple a c n₀ k₀ l₀ β j =
        fun y ↦ ∫ θ in a..c, Real.trigThetaSinTuple n₀ k₀ l₀ j θ * |1 + y - cos θ| ^ β :=
      funext (trigThetaSinIntegralTuple_apply a c n₀ k₀ l₀ β j)
    rw [heq]
    exact contDiffAt_integral_one_add_sub_cos_component hac.le
      (continuous_trigThetaSinTuple n₀ k₀ l₀ j).continuousOn hC β _ hρ
  rw [lem3_3_kauffman hcd]
  let fac : ℝ := if C = reducedPosComponent then β else -β
  have hfac : fac ≠ 0 := by
    dsimp only [fac]; split_ifs
    · exact ne_zero_of_forall_ne_nat hβ
    · exact neg_ne_zero.mpr (ne_zero_of_forall_ne_nat hβ)
  have hprev := (hasNonvanishingWronskiansOn_trigThetaSinIntegralTuple ha hac hc hnl hlk
    (forall_sub_one_ne_nat hβ) hC).const_mul (c := fun _ ↦ fac) (fun _ ↦ hfac)
  refine hprev.congr_of_isOpen (isOpen_of_component hC) fun j ρ hρ ↦ ?_
  have heq : trigThetaSinIntegralTuple a c n₀ k₀ l₀ β j =
      fun y ↦ ∫ θ in a..c, Real.trigThetaSinTuple n₀ k₀ l₀ j θ * |1 + y - cos θ| ^ β :=
    funext (trigThetaSinIntegralTuple_apply a c n₀ k₀ l₀ β j)
  rw [heq, deriv_integral_one_add_sub_cos_component hac.le
    (continuous_trigThetaSinTuple n₀ k₀ l₀ j).continuousOn hC hρ, trigThetaSinIntegralTuple_apply]

/-- Two-interval basis integral tuple on `[0, ϑ]` and `[ϑ, π]` corresponding to `(equa49-0)`–
`(equa49-2)` in `prop3-5`. -/
def prop35TupleSplit (ϑ : ℝ) (n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ : ℕ) (β : ℝ) :
    Fin ((2 * n₀₁ + k₀₁ + (k₀₁ - l₀₁) + 1) + (2 * n₀₂ + k₀₂ + (k₀₂ - l₀₂) + 1)) → ℝ → ℝ :=
  Fin.append (trigThetaSinIntegralTuple 0 ϑ n₀₁ k₀₁ l₀₁ β)
    (trigThetaSinIntegralTuple ϑ π n₀₂ k₀₂ l₀₂ β)

theorem prop35TupleSplit_def (ϑ : ℝ) (n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ : ℕ) (β : ℝ) :
    prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β =
      Fin.append (trigThetaSinIntegralTuple 0 ϑ n₀₁ k₀₁ l₀₁ β)
        (trigThetaSinIntegralTuple ϑ π n₀₂ k₀₂ l₀₂ β) := by rfl

@[simp, grind =]
theorem prop35TupleSplit_apply_left (ϑ : ℝ) (n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ : ℕ) (β : ℝ)
    (i : Fin (2 * n₀₁ + k₀₁ + (k₀₁ - l₀₁) + 1)) (ρ : ℝ) :
    prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β (Fin.castAdd _ i) ρ =
      trigThetaSinIntegralTuple 0 ϑ n₀₁ k₀₁ l₀₁ β i ρ := by
  rw [prop35TupleSplit_def, Fin.append_left]

@[simp, grind =]
theorem prop35TupleSplit_apply_right (ϑ : ℝ) (n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ : ℕ) (β : ℝ)
    (j : Fin (2 * n₀₂ + k₀₂ + (k₀₂ - l₀₂) + 1)) (ρ : ℝ) :
    prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β (Fin.natAdd _ j) ρ =
      trigThetaSinIntegralTuple ϑ π n₀₂ k₀₂ l₀₂ β j ρ := by
  rw [prop35TupleSplit_def, Fin.append_right]

private lemma prop35TupleSplit_eq_kernelIntegralFamily (ϑ : ℝ)
    (n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ : ℕ) (β : ℝ) :
    let len : Fin 2 → ℕ :=
      ![2 * n₀₁ + k₀₁ + (k₀₁ - l₀₁) + 1, 2 * n₀₂ + k₀₂ + (k₀₂ - l₀₂) + 1]
    let f : ∀ b : Fin 2, Fin (len b) → ℝ → ℝ := fun b ↦
      match b with
      | ⟨0, _⟩ => Real.trigThetaSinTuple n₀₁ k₀₁ l₀₁
      | ⟨1, _⟩ => Real.trigThetaSinTuple n₀₂ k₀₂ l₀₂
    prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β =
      fun q ↦ Real.kernelIntegralFamily ![0, ϑ] ![ϑ, π] len f
        (fun θ ρ ↦ |(1 - cos θ) + ρ * 1| ^ β) (Fin.cast (Fin.sum_univ_two len).symm q) := by
  intro len f
  ext q ρ
  have hlen0 : len 0 = 2 * n₀₁ + k₀₁ + (k₀₁ - l₀₁) + 1 := rfl
  have hlen1 : len 1 = 2 * n₀₂ + k₀₂ + (k₀₂ - l₀₂) + 1 := rfl
  by_cases hq : q.1 < len 0
  · let i : Fin (len 0) := ⟨q.1, hq⟩
    have hleft : Fin.castAdd (2 * n₀₂ + k₀₂ + (k₀₂ - l₀₂) + 1) (Fin.cast hlen0 i) = q :=
      Fin.ext rfl
    have hcast : Fin.cast (Fin.sum_univ_two len).symm q =
        finSigmaFinEquiv (n := len) ⟨0, i⟩ := by
      apply Fin.ext; simp [finSigmaFinEquiv_apply, i]; rfl
    conv_lhs => rw [← hleft, prop35TupleSplit_apply_left]
    rw [hcast, Real.kernelIntegralFamily_finSigmaFinEquiv, trigThetaSinIntegralTuple_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show (1 - cos θ) + ρ * 1 = 1 + ρ - cos θ by ring]; rfl
  · have hq_ge : len 0 ≤ q.1 := le_of_not_gt hq
    let j : Fin (len 1) := ⟨q.1 - len 0, by omega⟩
    have hright : Fin.natAdd (2 * n₀₁ + k₀₁ + (k₀₁ - l₀₁) + 1) (Fin.cast hlen1 j) = q :=
      Fin.ext (by simp [j, hlen0]; omega)
    have hcast : Fin.cast (Fin.sum_univ_two len).symm q =
        finSigmaFinEquiv (n := len) ⟨1, j⟩ := by
      apply Fin.ext
      have hsum1 : (∑ r : Fin (1 : Fin 2).1, len (Fin.castLE (by decide) r)) = len 0 := by
        simp
      change q.1 = (finSigmaFinEquiv (n := len) ⟨1, j⟩).1
      rw [finSigmaFinEquiv_apply, hsum1]
      dsimp only [j]; omega
    conv_lhs => rw [← hright, prop35TupleSplit_apply_right]
    rw [hcast, Real.kernelIntegralFamily_finSigmaFinEquiv, trigThetaSinIntegralTuple_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show (1 - cos θ) + ρ * 1 = 1 + ρ - cos θ by ring]; rfl

/-- General two-interval basis-integral Chebyshev theorem (`prop3-5`): for `0 < ϑ < π`,
`n₀₁ ≤ l₀₁ ≤ k₀₁`, `n₀₂ ≤ l₀₂ ≤ k₀₂`, and `∀ j : ℕ, β ≠ j`, `prop35TupleSplit` has nonvanishing
leading principal Wronskians on each connected component `C ∈ {Iio (-2), Ioi 0}`. -/
theorem hasNonvanishingWronskiansOn_prop35TupleSplit {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑπ : ϑ < π)
    {n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ : ℕ} (h1 : n₀₁ ≤ l₀₁) (h2 : l₀₁ ≤ k₀₁)
    (h3 : n₀₂ ≤ l₀₂) (h4 : l₀₂ ≤ k₀₂) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j)
    {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β) C := by
  let a : Fin 2 → ℝ := ![0, ϑ]
  let c : Fin 2 → ℝ := ![ϑ, π]
  let len : Fin 2 → ℕ := ![2 * n₀₁ + k₀₁ + (k₀₁ - l₀₁) + 1, 2 * n₀₂ + k₀₂ + (k₀₂ - l₀₂) + 1]
  let f : ∀ b : Fin 2, Fin (len b) → ℝ → ℝ := fun b ↦
    match b with
    | ⟨0, _⟩ => Real.trigThetaSinTuple n₀₁ k₀₁ l₀₁
    | ⟨1, _⟩ => Real.trigThetaSinTuple n₀₂ k₀₂ l₀₂
  have hab : ∀ b, a b < c b := fun b ↦ by fin_cases b <;> assumption
  have hord : ∀ b₁ b₂ : Fin 2, b₁ < b₂ → c b₁ ≤ a b₂ := fun b₁ b₂ hb ↦ by
    fin_cases b₁ <;> fin_cases b₂ <;> simp_all [a, c]
  have hsub_E₀ : ∀ b, Ioo (a b) (c b) ⊆ Ioo 0 π := fun b ↦ by
    fin_cases b
    · exact Ioo_subset_Ioo le_rfl hϑπ.le
    · exact Ioo_subset_Ioo hϑ0.le le_rfl
  have hf_cont : ∀ b j, ContinuousOn (f b j) (Icc (a b) (c b)) := fun b j ↦ by
    fin_cases b
    · exact (continuous_trigThetaSinTuple n₀₁ k₀₁ l₀₁ j).continuousOn
    · exact (continuous_trigThetaSinTuple n₀₂ k₀₂ l₀₂ j).continuousOn
  have hf_ndw : ∀ b, Real.HasNonvanishingDiscreteWronskiansOn (f b) (Ioo (a b) (c b)) := fun b ↦ by
    fin_cases b
    · exact (prop3_3_ndw n₀₁ k₀₁ l₀₁ h1 h2).mono (hsub_E₀ 0)
    · exact (prop3_3_ndw n₀₂ k₀₂ l₀₂ h3 h4).mono (hsub_E₀ 1)
  have hkern := Real.hasNonvanishingWronskiansOn_powerAffineKernelIntegral
    hab hord len isOpen_univ (isOpen_of_component hC) isPreconnected_Ioo (subset_univ _)
    hsub_E₀ (fun _ ↦ subset_univ _) hf_cont hf_ndw (contDiffOn_one_sub_cos _)
    contDiffOn_const (fun j _ ↦ hβ j) (one_sub_cos_add_rho_ne_zero hC)
    det_one_sub_cos_one_ne_zero
  have hcast := hasNonvanishingWronskiansOn_cast (Fin.sum_univ_two len) hkern
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun q ρ _ ↦ ?_
  rw [prop35TupleSplit_eq_kernelIntegralFamily]

/-- Constant-adjoined two-interval basis-integral Chebyshev theorem (`prop3-5`): adjoining `1` to
`prop35TupleSplit` preserves `HasNonvanishingWronskiansOn` on each connected component
`C ∈ {Iio (-2), Ioi 0}`. -/
theorem hasNonvanishingWronskiansOn_cons_one_prop35TupleSplit {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑπ : ϑ < π)
    {n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ : ℕ} (h1 : n₀₁ ≤ l₀₁) (h2 : l₀₁ ≤ k₀₁)
    (h3 : n₀₂ ≤ l₀₂) (h4 : l₀₂ ≤ k₀₂) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j)
    {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn
      (Fin.cons (fun _ ↦ 1) (prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β)) C := by
  let L₁ : ℕ := 2 * n₀₁ + k₀₁ + (k₀₁ - l₀₁) + 1
  let L₂ : ℕ := 2 * n₀₂ + k₀₂ + (k₀₂ - l₀₂) + 1
  have hcd_one : ∀ {a c : ℝ} (hac : a ≤ c) {n₀ k₀ l₀ : ℕ} (j : Fin _) (K : ℕ) {ρ : ℝ},
      ρ ∈ C → ContDiffAt ℝ K (trigThetaSinIntegralTuple a c n₀ k₀ l₀ β j) ρ := by
    intro a c hac n₀ k₀ l₀ j K ρ hρ
    have heq : trigThetaSinIntegralTuple a c n₀ k₀ l₀ β j =
        fun y ↦ ∫ θ in a..c, Real.trigThetaSinTuple n₀ k₀ l₀ j θ * |1 + y - cos θ| ^ β :=
      funext (trigThetaSinIntegralTuple_apply a c n₀ k₀ l₀ β j)
    rw [heq]
    exact contDiffAt_integral_one_add_sub_cos_component hac
      (continuous_trigThetaSinTuple n₀ k₀ l₀ j).continuousOn hC β K hρ
  have hcd : ∀ q ρ, ρ ∈ C →
      ContDiffAt ℝ (L₁ + L₂) (prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β q) ρ := by
    intro q ρ hρ
    by_cases hq : q.1 < L₁
    · have hleft : Fin.castAdd L₂ (⟨q.1, hq⟩ : Fin L₁) = q := Fin.ext rfl
      have hfn : prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β q =
          trigThetaSinIntegralTuple 0 ϑ n₀₁ k₀₁ l₀₁ β ⟨q.1, hq⟩ :=
        funext fun y ↦ by conv_lhs => rw [← hleft, prop35TupleSplit_apply_left]
      rw [hfn]; exact hcd_one hϑ0.le _ _ hρ
    · have hq_ge : L₁ ≤ q.1 := le_of_not_gt hq
      let j : Fin L₂ := ⟨q.1 - L₁, by omega⟩
      have hright : Fin.natAdd L₁ j = q := Fin.ext (by simp [j, hq_ge])
      have hfn : prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β q =
          trigThetaSinIntegralTuple ϑ π n₀₂ k₀₂ l₀₂ β j :=
        funext fun y ↦ by conv_lhs => rw [← hright, prop35TupleSplit_apply_right]
      rw [hfn]; exact hcd_one hϑπ.le _ _ hρ
  rw [lem3_3_kauffman hcd]
  let fac : ℝ := if C = reducedPosComponent then β else -β
  have hfac : fac ≠ 0 := by
    dsimp only [fac]; split_ifs
    · exact ne_zero_of_forall_ne_nat hβ
    · exact neg_ne_zero.mpr (ne_zero_of_forall_ne_nat hβ)
  have hprev := (hasNonvanishingWronskiansOn_prop35TupleSplit hϑ0 hϑπ h1 h2 h3 h4
    (forall_sub_one_ne_nat hβ) hC).const_mul (c := fun _ ↦ fac) (fun _ ↦ hfac)
  refine hprev.congr_of_isOpen (isOpen_of_component hC) fun q ρ hρ ↦ ?_
  by_cases hq : q.1 < L₁
  · have hleft : Fin.castAdd L₂ (⟨q.1, hq⟩ : Fin L₁) = q := Fin.ext rfl
    have hfn : prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β q =
        fun y ↦ ∫ θ in (0 : ℝ)..ϑ,
          Real.trigThetaSinTuple n₀₁ k₀₁ l₀₁ ⟨q.1, hq⟩ θ * |1 + y - cos θ| ^ β :=
      funext fun y ↦ by
        conv_lhs => rw [← hleft, prop35TupleSplit_apply_left, trigThetaSinIntegralTuple_apply]
    rw [hfn, deriv_integral_one_add_sub_cos_component hϑ0.le
      (continuous_trigThetaSinTuple n₀₁ k₀₁ l₀₁ ⟨q.1, hq⟩).continuousOn hC hρ]
    conv_lhs => rw [← hleft, prop35TupleSplit_apply_left, trigThetaSinIntegralTuple_apply]
  · have hq_ge : L₁ ≤ q.1 := le_of_not_gt hq
    let j : Fin L₂ := ⟨q.1 - L₁, by omega⟩
    have hright : Fin.natAdd L₁ j = q := Fin.ext (by simp [j, hq_ge])
    have hfn : prop35TupleSplit ϑ n₀₁ k₀₁ l₀₁ n₀₂ k₀₂ l₀₂ β q =
        fun y ↦ ∫ θ in ϑ..π,
          Real.trigThetaSinTuple n₀₂ k₀₂ l₀₂ j θ * |1 + y - cos θ| ^ β :=
      funext fun y ↦ by
        conv_lhs => rw [← hright, prop35TupleSplit_apply_right, trigThetaSinIntegralTuple_apply]
    rw [hfn, deriv_integral_one_add_sub_cos_component hϑπ.le
      (continuous_trigThetaSinTuple n₀₂ k₀₂ l₀₂ j).continuousOn hC hρ]
    conv_lhs => rw [← hright, prop35TupleSplit_apply_right, trigThetaSinIntegralTuple_apply]

/-! #### Explicit Specializations `(equa49-0)`, `(equa49-1)`, `(equa49-2)` and Single-Block Cases -/

/-- Basis integral tuple `(equa49-0)` of length `3 * n + 2`:
`(C₀^{J₁}, ..., Cₙ^{J₁}, Sₙ^{J₁}, ..., S₁^{J₁}, C₀^{J₂}, ..., Cₙ^{J₂})`. -/
def prop35TupleI (ϑ : ℝ) (n : ℕ) (β : ℝ) : Fin (3 * n + 2) → ℝ → ℝ :=
  fun i ↦ prop35TupleSplit ϑ 0 n 0 0 n n β (Fin.cast (by omega) i)

theorem prop35TupleI_def (ϑ : ℝ) (n : ℕ) (β : ℝ) :
    prop35TupleI ϑ n β = fun i ↦ prop35TupleSplit ϑ 0 n 0 0 n n β (Fin.cast (by omega) i) := by
  rfl

@[simp, grind =]
theorem prop35TupleI_apply (ϑ : ℝ) (n : ℕ) (β : ℝ) (i : Fin (3 * n + 2)) (ρ : ℝ) :
    prop35TupleI ϑ n β i ρ = prop35TupleSplit ϑ 0 n 0 0 n n β (Fin.cast (by omega) i) ρ := by
  rfl

/-- `prop3-5(i)` on each connected component `C ∈ {Iio (-2), Ioi 0}` for `0 < ϑ < π`. -/
theorem prop3_5_i {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑπ : ϑ < π) (n : ℕ) {β : ℝ}
    (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (prop35TupleI ϑ n β) C := by
  have h := hasNonvanishingWronskiansOn_prop35TupleSplit hϑ0 hϑπ
    (n₀₁ := 0) (k₀₁ := n) (l₀₁ := 0) (n₀₂ := 0) (k₀₂ := n) (l₀₂ := n)
    le_rfl (Nat.zero_le n) (Nat.zero_le n) le_rfl hβ hC
  exact hasNonvanishingWronskiansOn_cast (by omega :
    (2 * 0 + n + (n - 0) + 1) + (2 * 0 + n + (n - n) + 1) = 3 * n + 2) h

/-- Constant-adjoined `prop3-5(i)` of length `3 * n + 3` on each connected component
`C ∈ {Iio (-2), Ioi 0}`. -/
theorem prop3_5_i_cons_one {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑπ : ϑ < π) (n : ℕ) {β : ℝ}
    (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (Fin.cons (fun _ ↦ 1) (prop35TupleI ϑ n β)) C := by
  have h := hasNonvanishingWronskiansOn_cons_one_prop35TupleSplit hϑ0 hϑπ
    (n₀₁ := 0) (k₀₁ := n) (l₀₁ := 0) (n₀₂ := 0) (k₀₂ := n) (l₀₂ := n)
    le_rfl (Nat.zero_le n) (Nat.zero_le n) le_rfl hβ hC
  have hcast := hasNonvanishingWronskiansOn_cast (by omega :
    (2 * 0 + n + (n - 0) + 1) + (2 * 0 + n + (n - n) + 1) + 1 = 3 * n + 3) h
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun i ρ _ ↦ ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    have hsucc : Fin.cast (by omega : 3 * n + 3 =
        (2 * 0 + n + (n - 0) + 1) + (2 * 0 + n + (n - n) + 1) + 1) j.succ =
        (Fin.cast (by omega) j).succ := Fin.ext rfl
    rw [hsucc, Fin.cons_succ, Fin.cons_succ, prop35TupleI_apply]

/-- Single-block `[0, π]` tuple `(C₀^{[0,π]}, ..., Cₙ^{[0,π]}, Sₙ^{[0,π]}, ..., S₁^{[0,π]})`
for `θ₁ = π` (`prop3-5(i)` at `ϑ = π`). -/
def prop35TuplePi (n : ℕ) (β : ℝ) : Fin (2 * n + 1) → ℝ → ℝ :=
  fun i ↦ trigThetaSinIntegralTuple 0 π 0 n 0 β (Fin.cast (by omega) i)

theorem prop35TuplePi_def (n : ℕ) (β : ℝ) :
    prop35TuplePi n β = fun i ↦ trigThetaSinIntegralTuple 0 π 0 n 0 β (Fin.cast (by omega) i) :=
  by rfl

@[simp, grind =]
theorem prop35TuplePi_apply (n : ℕ) (β : ℝ) (i : Fin (2 * n + 1)) (ρ : ℝ) :
    prop35TuplePi n β i ρ =
      trigThetaSinIntegralTuple 0 π 0 n 0 β (Fin.cast (by omega) i) ρ := by rfl

/-- Single-block `ϑ = π` specialization of `prop3-5(i)` on `C ∈ {Iio (-2), Ioi 0}`. -/
theorem prop3_5_i_pi (n : ℕ) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (prop35TuplePi n β) C := by
  have h := hasNonvanishingWronskiansOn_trigThetaSinIntegralTuple le_rfl Real.pi_pos le_rfl
    (n₀ := 0) (k₀ := n) (l₀ := 0) le_rfl (Nat.zero_le n) hβ hC
  exact hasNonvanishingWronskiansOn_cast (by omega : 2 * 0 + n + (n - 0) + 1 = 2 * n + 1) h

/-- Constant-adjoined `ϑ = π` specialization of `prop3-5(i)` of length `2 * n + 2`. -/
theorem prop3_5_i_pi_cons_one (n : ℕ) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (Fin.cons (fun _ ↦ 1) (prop35TuplePi n β)) C := by
  have h := hasNonvanishingWronskiansOn_cons_one_trigThetaSinIntegralTuple le_rfl Real.pi_pos
    le_rfl (n₀ := 0) (k₀ := n) (l₀ := 0) le_rfl (Nat.zero_le n) hβ hC
  have hcast := hasNonvanishingWronskiansOn_cast (by omega :
    2 * 0 + n + (n - 0) + 1 + 1 = 2 * n + 2) h
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun i ρ _ ↦ ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    have hsucc : Fin.cast (by omega : 2 * n + 2 = 2 * 0 + n + (n - 0) + 1 + 1) j.succ =
        (Fin.cast (by omega) j).succ := Fin.ext rfl
    rw [hsucc, Fin.cons_succ, Fin.cons_succ, prop35TuplePi_apply]

/-- Pure cosine integral tuple `(C₀^{[0,π]}, ..., Cₙ^{[0,π]})` of length `n + 1`
(corresponding to `ϑ = 0` in `prop3-5(i)`/`(ii)` and `θ₁ = 2π`). -/
def prop35TupleCos (n : ℕ) (β : ℝ) : Fin (n + 1) → ℝ → ℝ :=
  fun i ↦ trigThetaSinIntegralTuple 0 π 0 n n β (Fin.cast (by omega) i)

theorem prop35TupleCos_def (n : ℕ) (β : ℝ) :
    prop35TupleCos n β =
      fun i ↦ trigThetaSinIntegralTuple 0 π 0 n n β (Fin.cast (by omega) i) := by rfl

@[simp, grind =]
theorem prop35TupleCos_apply (n : ℕ) (β : ℝ) (i : Fin (n + 1)) (ρ : ℝ) :
    prop35TupleCos n β i ρ = integCos i.1 0 π ρ β := by
  rw [prop35TupleCos_def]
  dsimp only
  rw [trigThetaSinIntegralTuple_apply, integCos_apply]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hi := i.isLt
  rw [Real.trigThetaSinTuple_apply]
  by_cases hi0 : i.1 = 0
  · simp [hi0]
  · simp only [Fin.val_cast, hi0, ↓reduceIte, Nat.mul_zero, Nat.zero_add,
      show ¬ i.1 - 1 < 0 by omega, show i.1 - 1 < n by omega,
      show i.1 - 1 - 0 + 1 = i.1 by omega, Real.trigCos_apply]

/-- Pure cosine integral family `(C₀^{[0,π]}, ..., Cₙ^{[0,π]})` has nonvanishing Wronskians on
`C ∈ {Iio (-2), Ioi 0}`. -/
theorem prop3_5_i_cos (n : ℕ) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (prop35TupleCos n β) C := by
  have h := hasNonvanishingWronskiansOn_trigThetaSinIntegralTuple le_rfl Real.pi_pos le_rfl
    (n₀ := 0) (k₀ := n) (l₀ := n) (Nat.zero_le n) le_rfl hβ hC
  exact hasNonvanishingWronskiansOn_cast (by omega : 2 * 0 + n + (n - n) + 1 = n + 1) h

/-- Constant-adjoined pure cosine integral family `(1, C₀^{[0,π]}, ..., Cₙ^{[0,π]})` has
nonvanishing Wronskians on `C ∈ {Iio (-2), Ioi 0}`. -/
theorem prop3_5_i_cos_cons_one (n : ℕ) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (Fin.cons (fun _ ↦ 1) (prop35TupleCos n β)) C := by
  have h := hasNonvanishingWronskiansOn_cons_one_trigThetaSinIntegralTuple le_rfl Real.pi_pos
    le_rfl (n₀ := 0) (k₀ := n) (l₀ := n) (Nat.zero_le n) le_rfl hβ hC
  have hcast := hasNonvanishingWronskiansOn_cast (by omega :
    2 * 0 + n + (n - n) + 1 + 1 = n + 2) h
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun i ρ _ ↦ ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    have hsucc : Fin.cast (by omega : n + 2 = 2 * 0 + n + (n - n) + 1 + 1) j.succ =
        (Fin.cast (by omega) j).succ := Fin.ext rfl
    rw [hsucc, Fin.cons_succ, Fin.cons_succ, prop35TupleCos_def]

/-- Basis integral tuple `(equa49-1)` of length `m + 3 * n + 1` (for `1 ≤ m ≤ n`, equal to
`7 * m - 2` at `n = 2 * m - 1`). -/
def prop35TupleII (ϑ : ℝ) (m n : ℕ) (β : ℝ) : Fin (m + 3 * n + 1) → ℝ → ℝ := fun i ρ ↦
  if h : 1 ≤ m ∧ m ≤ n then
    prop35TupleSplit ϑ (m - 1) n (m - 1) 0 n n β (Fin.cast (by omega) i) ρ
  else 0

theorem prop35TupleII_def (ϑ : ℝ) (m n : ℕ) (β : ℝ) :
    prop35TupleII ϑ m n β = fun i ρ ↦
      if h : 1 ≤ m ∧ m ≤ n then
        prop35TupleSplit ϑ (m - 1) n (m - 1) 0 n n β (Fin.cast (by omega) i) ρ
      else 0 := by rfl

@[simp, grind =]
theorem prop35TupleII_apply {ϑ : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (β : ℝ)
    (i : Fin (m + 3 * n + 1)) (ρ : ℝ) :
    prop35TupleII ϑ m n β i ρ =
      prop35TupleSplit ϑ (m - 1) n (m - 1) 0 n n β (Fin.cast (by omega) i) ρ :=
  dite_eq_left ⟨hm, hmn⟩

/-- `prop3-5(ii)` on each connected component `C ∈ {Iio (-2), Ioi 0}` for `0 < ϑ < π` and
`1 ≤ m ≤ n`. -/
theorem prop3_5_ii {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑπ : ϑ < π) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (prop35TupleII ϑ m n β) C := by
  have h := hasNonvanishingWronskiansOn_prop35TupleSplit hϑ0 hϑπ
    (n₀₁ := m - 1) (k₀₁ := n) (l₀₁ := m - 1) (n₀₂ := 0) (k₀₂ := n) (l₀₂ := n)
    le_rfl (by omega) (Nat.zero_le n) le_rfl hβ hC
  have hcast := hasNonvanishingWronskiansOn_cast (by omega :
    (2 * (m - 1) + n + (n - (m - 1)) + 1) + (2 * 0 + n + (n - n) + 1) = m + 3 * n + 1) h
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun i ρ _ ↦ ?_
  rw [prop35TupleII_apply hm hmn]

/-- Constant-adjoined `prop3-5(ii)` of length `m + 3 * n + 2` (`7 * m - 1` at `n = 2 * m - 1`) on
each connected component `C ∈ {Iio (-2), Ioi 0}`. -/
theorem prop3_5_ii_cons_one {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑπ : ϑ < π) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (Fin.cons (fun _ ↦ 1) (prop35TupleII ϑ m n β)) C := by
  have h := hasNonvanishingWronskiansOn_cons_one_prop35TupleSplit hϑ0 hϑπ
    (n₀₁ := m - 1) (k₀₁ := n) (l₀₁ := m - 1) (n₀₂ := 0) (k₀₂ := n) (l₀₂ := n)
    le_rfl (by omega) (Nat.zero_le n) le_rfl hβ hC
  have hcast := hasNonvanishingWronskiansOn_cast (by omega :
    (2 * (m - 1) + n + (n - (m - 1)) + 1) + (2 * 0 + n + (n - n) + 1) + 1 = m + 3 * n + 2) h
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun i ρ _ ↦ ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    have hsucc : Fin.cast (by omega : m + 3 * n + 2 =
        (2 * (m - 1) + n + (n - (m - 1)) + 1) + (2 * 0 + n + (n - n) + 1) + 1) j.succ =
        (Fin.cast (by omega) j).succ := Fin.ext rfl
    rw [hsucc, Fin.cons_succ, Fin.cons_succ, prop35TupleII_apply hm hmn]

/-- Basis integral tuple `(equa49-2)` of length `3 * m + 3 * n - 1` (for `1 ≤ m ≤ n`, equal to
`9 * m - 4` at `n = 2 * m - 1`). -/
def prop35TupleIII (ϑ : ℝ) (m n : ℕ) (β : ℝ) : Fin (3 * m + 3 * n - 1) → ℝ → ℝ := fun i ρ ↦
  if h : 1 ≤ m ∧ m ≤ n then
    prop35TupleSplit ϑ (m - 1) n (m - 1) (m - 1) n n β (Fin.cast (by omega) i) ρ
  else 0

theorem prop35TupleIII_def (ϑ : ℝ) (m n : ℕ) (β : ℝ) :
    prop35TupleIII ϑ m n β = fun i ρ ↦
      if h : 1 ≤ m ∧ m ≤ n then
        prop35TupleSplit ϑ (m - 1) n (m - 1) (m - 1) n n β (Fin.cast (by omega) i) ρ
      else 0 := by rfl

@[simp, grind =]
theorem prop35TupleIII_apply {ϑ : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (β : ℝ)
    (i : Fin (3 * m + 3 * n - 1)) (ρ : ℝ) :
    prop35TupleIII ϑ m n β i ρ =
      prop35TupleSplit ϑ (m - 1) n (m - 1) (m - 1) n n β (Fin.cast (by omega) i) ρ :=
  dite_eq_left ⟨hm, hmn⟩

/-- `prop3-5(iii)` on each connected component `C ∈ {Iio (-2), Ioi 0}` for `0 < ϑ < π` and
`1 ≤ m ≤ n`. -/
theorem prop3_5_iii {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑπ : ϑ < π) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (prop35TupleIII ϑ m n β) C := by
  have h := hasNonvanishingWronskiansOn_prop35TupleSplit hϑ0 hϑπ
    (n₀₁ := m - 1) (k₀₁ := n) (l₀₁ := m - 1) (n₀₂ := m - 1) (k₀₂ := n) (l₀₂ := n)
    le_rfl (by omega) (by omega) le_rfl hβ hC
  have hcast := hasNonvanishingWronskiansOn_cast (by omega :
    (2 * (m - 1) + n + (n - (m - 1)) + 1) + (2 * (m - 1) + n + (n - n) + 1) =
      3 * m + 3 * n - 1) h
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun i ρ _ ↦ ?_
  rw [prop35TupleIII_apply hm hmn]

/-- Constant-adjoined `prop3-5(iii)` of length `(3 * m + 3 * n - 1) + 1` (`9 * m - 3` at
`n = 2 * m - 1`) on each connected component `C ∈ {Iio (-2), Ioi 0}`. -/
theorem prop3_5_iii_cons_one {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑπ : ϑ < π) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (Fin.cons (fun _ ↦ 1) (prop35TupleIII ϑ m n β)) C := by
  have h := hasNonvanishingWronskiansOn_cons_one_prop35TupleSplit hϑ0 hϑπ
    (n₀₁ := m - 1) (k₀₁ := n) (l₀₁ := m - 1) (n₀₂ := m - 1) (k₀₂ := n) (l₀₂ := n)
    le_rfl (by omega) (by omega) le_rfl hβ hC
  have hcast := hasNonvanishingWronskiansOn_cast (by omega :
    (2 * (m - 1) + n + (n - (m - 1)) + 1) + (2 * (m - 1) + n + (n - n) + 1) + 1 =
      (3 * m + 3 * n - 1) + 1) h
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun i ρ _ ↦ ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    have hsucc : Fin.cast (by omega : (3 * m + 3 * n - 1) + 1 =
        (2 * (m - 1) + n + (n - (m - 1)) + 1) + (2 * (m - 1) + n + (n - n) + 1) + 1) j.succ =
        (Fin.cast (by omega) j).succ := Fin.ext rfl
    rw [hsucc, Fin.cons_succ, Fin.cons_succ, prop35TupleIII_apply hm hmn]

end Prop35

/-! ### 4. Seven-Step Reduction for `θ₁ = π` (`prop3-7`) on Connected Components -/

section Prop37

/-- Ordered Chebyshev tuple `(1, |ρ|^β, |ρ + 2|^β, C₀^{[0,π]}, ..., C_{2m-1}^{[0,π]},
S_{2m-1}^{[0,π]}, ..., S₁^{[0,π]})` of length `4 * m + 2` from `(equa60-1)`. -/
def prop37Tuple (m : ℕ) (β : ℝ) : Fin (4 * m + 2) → ℝ → ℝ := fun i ρ ↦
  if i.1 = 0 then 1
  else if i.1 = 1 then |ρ| ^ β
  else if i.1 = 2 then |ρ + 2| ^ β
  else if h : i.1 - 3 < 2 * (2 * m - 1) + 1 then
    ∫ θ in (0 : ℝ)..π, Real.trigHL2022Tuple (2 * m - 1) ⟨i.1 - 3, h⟩ θ * |1 + ρ - cos θ| ^ β
  else 0

theorem prop37Tuple_def (m : ℕ) (β : ℝ) :
    prop37Tuple m β = fun i ρ ↦
      if i.1 = 0 then 1
      else if i.1 = 1 then |ρ| ^ β
      else if i.1 = 2 then |ρ + 2| ^ β
      else if h : i.1 - 3 < 2 * (2 * m - 1) + 1 then
        ∫ θ in (0 : ℝ)..π, Real.trigHL2022Tuple (2 * m - 1) ⟨i.1 - 3, h⟩ θ * |1 + ρ - cos θ| ^ β
      else 0 := by rfl

@[simp, grind =]
theorem prop37Tuple_apply (m : ℕ) (β : ℝ) (i : Fin (4 * m + 2)) (ρ : ℝ) :
    prop37Tuple m β i ρ =
      (if i.1 = 0 then 1
      else if i.1 = 1 then |ρ| ^ β
      else if i.1 = 2 then |ρ + 2| ^ β
      else if h : i.1 - 3 < 2 * (2 * m - 1) + 1 then
        ∫ θ in (0 : ℝ)..π, Real.trigHL2022Tuple (2 * m - 1) ⟨i.1 - 3, h⟩ θ * |1 + ρ - cos θ| ^ β
      else 0) := by rfl

theorem prop37Tuple_zero (m : ℕ) (β ρ : ℝ) : prop37Tuple m β 0 ρ = 1 := by simp

theorem prop37Tuple_one (m : ℕ) (β ρ : ℝ) : prop37Tuple m β 1 ρ = |ρ| ^ β := by simp

theorem prop37Tuple_two {m : ℕ} (hm : 1 ≤ m) (β ρ : ℝ) :
    prop37Tuple m β ⟨2, by omega⟩ ρ = |ρ + 2| ^ β := by simp

theorem prop37Tuple_add_three {m : ℕ} (hm : 1 ≤ m) (β : ℝ)
    (j : Fin (2 * (2 * m - 1) + 1)) (ρ : ℝ) :
    prop37Tuple m β ⟨j.1 + 3, by omega⟩ ρ =
      ∫ θ in (0 : ℝ)..π, Real.trigHL2022Tuple (2 * m - 1) j θ * |1 + ρ - cos θ| ^ β := by
  have hj := j.isLt
  simp [prop37Tuple_apply, hj]

theorem prop37Tuple_add_three_cos {m : ℕ} (hm : 1 ≤ m) (β : ℝ) {k : ℕ} (hk : k ≤ 2 * m - 1)
    (ρ : ℝ) :
    prop37Tuple m β ⟨k + 3, by omega⟩ ρ = integCos k 0 π ρ β := by
  rw [prop37Tuple_add_three hm β ⟨k, by omega⟩ ρ, integCos_apply]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.trigHL2022Tuple_apply]
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp [hk0, hk]

theorem prop37Tuple_add_three_sin {m : ℕ} (hm : 1 ≤ m) (β : ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 * m - 1) (ρ : ℝ) :
    prop37Tuple m β ⟨4 * m + 2 - k, by omega⟩ ρ = integSin k 0 π ρ β := by
  let j : Fin (2 * (2 * m - 1) + 1) := ⟨2 * (2 * m - 1) + 1 - k, by omega⟩
  have heq : (⟨4 * m + 2 - k, by omega⟩ : Fin (4 * m + 2)) = ⟨j.1 + 3, by omega⟩ :=
    Fin.ext (by dsimp [j]; omega)
  rw [heq, prop37Tuple_add_three hm β j ρ, integSin_apply]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.trigHL2022Tuple_apply]
  have hj1 : j.1 ≠ 0 := by dsimp [j]; omega
  have hj2 : ¬ j.1 ≤ 2 * m - 1 := by dsimp [j]; omega
  simp only [hj1, hj2, ↓reduceIte, Real.trigSin_apply, show 2 * (2 * m - 1) + 1 - j.1 = k by
    dsimp [j]; omega]

private def p37Step6 (n : ℕ) (β₃ : ℝ) : Fin (2 * n + 1) → ℝ → ℝ :=
  fun j ρ₃ ↦ ∫ θ in (0 : ℝ)..π,
    (sin θ ^ 2 * Real.trigHL2022Tuple n j θ) * |(1 - cos θ) + ρ₃ * (1 + cos θ)| ^ β₃

private def p37Step5 (n : ℕ) (β₂ : ℝ) : Fin (2 * n + 1 + 1) → ℝ → ℝ :=
  Fin.cons (fun _ ↦ 1) fun j ρ₃ ↦
    ∫ θ in (0 : ℝ)..π,
      (Real.trigHL2022Tuple n j θ * (1 - cos θ)) * |(1 - cos θ) + ρ₃ * (1 + cos θ)| ^ β₂

private def p37Step4 (n : ℕ) (β₂ : ℝ) : Fin (2 * n + 1 + 1) → ℝ → ℝ :=
  Fin.cons (fun ρ₂ ↦ |ρ₂| ^ β₂) fun j ρ₂ ↦
    ∫ θ in (0 : ℝ)..π,
      (Real.trigHL2022Tuple n j θ * (1 - cos θ)) * |(1 + cos θ) + ρ₂ * (1 - cos θ)| ^ β₂

private def p37Step3 (n : ℕ) (β₂ : ℝ) : Fin (2 * n + 1 + 1) → ℝ → ℝ :=
  Fin.cons (fun ρ₁ ↦ |1 + 2 * ρ₁| ^ β₂) fun j ρ₁ ↦
    ∫ θ in (0 : ℝ)..π,
      (Real.trigHL2022Tuple n j θ * (1 - cos θ)) * |1 + ρ₁ * (1 - cos θ)| ^ β₂

private def p37Step2 (n : ℕ) (β₁ : ℝ) : Fin (2 * n + 1 + 1 + 1) → ℝ → ℝ :=
  Fin.cons (fun _ ↦ 1)
    (Fin.cons (fun ρ₁ ↦ |1 + 2 * ρ₁| ^ β₁) fun j ρ₁ ↦
      ∫ θ in (0 : ℝ)..π, Real.trigHL2022Tuple n j θ * |1 + ρ₁ * (1 - cos θ)| ^ β₁)

private def p37Step1 (n : ℕ) (β₁ : ℝ) : Fin (2 * n + 1 + 1 + 1) → ℝ → ℝ :=
  Fin.cons (fun ρ ↦ |ρ| ^ β₁)
    (Fin.cons (fun ρ ↦ |ρ + 2| ^ β₁) fun j ρ ↦
      ∫ θ in (0 : ℝ)..π, Real.trigHL2022Tuple n j θ * |1 + ρ - cos θ| ^ β₁)

private def p37Step0 (n : ℕ) (β : ℝ) : Fin (2 * n + 1 + 1 + 1 + 1) → ℝ → ℝ :=
  Fin.cons (fun _ ↦ 1) (p37Step1 n β)

private lemma one_sub_cos_add_mul_one_add_cos_pos {θ ρ₃ : ℝ} (hρ₃ : ρ₃ ∈ Ioi 0) :
    0 < (1 - cos θ) + ρ₃ * (1 + cos θ) := by
  have h1 : 0 ≤ 1 - cos θ := sub_nonneg.mpr (cos_le_one θ)
  have h2 : 0 ≤ 1 + cos θ := by linarith [neg_one_le_cos θ]
  have hsum : (1 - cos θ) + (1 + cos θ) = 2 := by ring
  rcases eq_or_lt_of_le h2 with h20 | h2pos
  · rw [← h20, mul_zero]; linarith
  · linarith [mul_pos (mem_Ioi.mp hρ₃) h2pos]

private lemma one_add_cos_add_mul_one_sub_cos_pos {θ ρ₂ : ℝ} (hρ₂ : ρ₂ ∈ Ioi 0) :
    0 < (1 + cos θ) + ρ₂ * (1 - cos θ) := by
  have h1 : 0 ≤ 1 + cos θ := by linarith [neg_one_le_cos θ]
  have h2 : 0 ≤ 1 - cos θ := sub_nonneg.mpr (cos_le_one θ)
  rcases eq_or_lt_of_le h2 with h20 | h2pos
  · rw [← h20, mul_zero]; linarith
  · linarith [mul_pos (mem_Ioi.mp hρ₂) h2pos]

private lemma one_add_mul_one_sub_cos_pos {θ ρ₁ : ℝ} (hρ₁ : ρ₁ ∈ Ioi (-1 / 2 : ℝ)) :
    0 < 1 + ρ₁ * (1 - cos θ) := by
  have h1 : 0 ≤ 1 - cos θ := sub_nonneg.mpr (cos_le_one θ)
  have h2 : 1 - cos θ ≤ 2 := by linarith [neg_one_le_cos θ]
  rcases le_or_gt 0 ρ₁ with hnonneg | hneg
  · linarith [mul_nonneg hnonneg h1]
  · have hρ₁' : -1 / 2 < ρ₁ := hρ₁
    nlinarith

private lemma p37Step6_nw (n : ℕ) {β₃ : ℝ} (hβ₃ : ∀ j : ℕ, β₃ ≠ j) :
    Real.HasNonvanishingWronskiansOn (p37Step6 n β₃) (Ioi 0) := by
  have hndw : Real.HasNonvanishingDiscreteWronskiansOn
      (fun j θ ↦ sin θ ^ 2 * Real.trigHL2022Tuple n j θ) (Ioo 0 π) :=
    (Real.hasNonvanishingDiscreteWronskiansOn_trigHL2022_Ioo_pi n).mul_weight
      fun θ hθ ↦ pow_ne_zero 2 (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hkern := Real.hasNonvanishingWronskiansOn_powerAffineKernelIntegral
    (B_num := 1) (a := fun _ ↦ 0) (c := fun _ ↦ π) (fun _ ↦ Real.pi_pos)
    (fun b₁ b₂ h ↦ (h.ne (Subsingleton.elim b₁ b₂)).elim)
    (fun _ ↦ 2 * n + 1) (E' := Set.univ) (E₀ := Ioo 0 π) (U := Ioi 0)
    isOpen_univ isOpen_Ioi isPreconnected_Ioo (subset_univ _) (fun _ ↦ Subset.rfl)
    (fun _ ↦ subset_univ _)
    (fun _ j ↦ ((continuous_sin.pow 2).mul (continuous_trigHL2022Tuple n j)).continuousOn)
    (fun _ ↦ hndw)
    (A := fun θ ↦ 1 - cos θ) (B := fun θ ↦ 1 + cos θ)
    (contDiffOn_one_sub_cos _) (contDiffOn_one_add_cos _) (fun j _ ↦ hβ₃ j)
    (fun θ _ ρ₃ hρ₃ ↦ (one_sub_cos_add_mul_one_add_cos_pos hρ₃).ne')
    (fun θ₁ h₁ θ₂ h₂ hlt ↦ by
      have hcos : cos θ₂ < cos θ₁ :=
        Real.strictAntiOn_cos (Ioo_subset_Icc_self h₁) (Ioo_subset_Icc_self h₂) hlt
      linarith)
  have hcast := hasNonvanishingWronskiansOn_cast (Fin.sum_univ_one (fun _ : Fin 1 ↦ 2 * n + 1))
    hkern
  refine hcast.congr_of_isOpen isOpen_Ioi fun j ρ₃ _ ↦ ?_
  have hfin : Fin.cast (Fin.sum_univ_one (fun _ : Fin 1 ↦ 2 * n + 1)).symm j =
      finSigmaFinEquiv (n := fun _ : Fin 1 ↦ 2 * n + 1) ⟨0, j⟩ := by
    apply Fin.ext; rw [Fin.val_cast, finSigmaFinEquiv_apply]; simp
  rw [hfin, Real.kernelIntegralFamily_finSigmaFinEquiv]; rfl

private lemma p37Step5_nw (n : ℕ) {β₂ : ℝ} (hβ₂ : ∀ j : ℕ, β₂ ≠ j) :
    Real.HasNonvanishingWronskiansOn (p37Step5 n β₂) (Ioi 0) := by
  have hcd : ∀ j ρ₃, ρ₃ ∈ Ioi (0 : ℝ) → ContDiffAt ℝ (2 * n + 1)
      (fun y ↦ ∫ θ in (0 : ℝ)..π,
        (Real.trigHL2022Tuple n j θ * (1 - cos θ)) * |(1 - cos θ) + y * (1 + cos θ)| ^ β₂)
      ρ₃ := fun j ρ₃ hρ₃ ↦
    contDiffAt_kernelIntegral_rpow_affine Real.pi_pos.le
      ((continuous_trigHL2022Tuple n j).mul (continuous_const.sub continuous_cos)).continuousOn
      contDiffOn_one_sub_cos contDiffOn_one_add_cos isOpen_Ioi
      (fun θ _ y hy ↦ (one_sub_cos_add_mul_one_add_cos_pos hy).ne') β₂ _ hρ₃
  rw [p37Step5, lem3_3_kauffman hcd]
  have hprev := (p37Step6_nw n (forall_sub_one_ne_nat hβ₂)).const_mul
    (c := fun _ ↦ β₂) (fun _ ↦ ne_zero_of_forall_ne_nat hβ₂)
  refine hprev.congr_of_isOpen isOpen_Ioi fun j ρ₃ hρ₃ ↦ ?_
  rw [deriv_kernelIntegral_rpow_affine_of_pos Real.pi_pos.le
    (g := fun θ ↦ Real.trigHL2022Tuple n j θ * (1 - cos θ))
    ((continuous_trigHL2022Tuple n j).mul (continuous_const.sub continuous_cos)).continuousOn
    (contDiffOn_one_sub_cos 1) (contDiffOn_one_add_cos 1) isOpen_Ioi
    (fun θ _ y hy ↦ (one_sub_cos_add_mul_one_add_cos_pos hy).ne') hρ₃
    (fun θ _ ↦ one_sub_cos_add_mul_one_add_cos_pos hρ₃)]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hsin : (1 - cos θ) * (1 + cos θ) = sin θ ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq θ
  rw [show Real.trigHL2022Tuple n j θ * (1 - cos θ) * (1 + cos θ) =
      sin θ ^ 2 * Real.trigHL2022Tuple n j θ by
    calc Real.trigHL2022Tuple n j θ * (1 - cos θ) * (1 + cos θ)
        = Real.trigHL2022Tuple n j θ * ((1 - cos θ) * (1 + cos θ)) := by ring
      _ = sin θ ^ 2 * Real.trigHL2022Tuple n j θ := by rw [hsin, mul_comm]]

private lemma p37Step4_nw (n : ℕ) {β₂ : ℝ} (hβ₂ : ∀ j : ℕ, β₂ ≠ j) :
    Real.HasNonvanishingWronskiansOn (p37Step4 n β₂) (Ioi 0) := by
  have hcomp := (p37Step5_nw n hβ₂).comp (φ := fun ρ₂ : ℝ ↦ ρ₂⁻¹) (S := Ioi 0)
    (fun ρ₂ hρ₂ ↦ contDiffAt_inv ℝ (mem_Ioi.mp hρ₂).ne')
    (fun ρ₂ hρ₂ ↦ by
      rw [deriv_inv]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (mem_Ioi.mp hρ₂).ne')))
    (fun ρ₂ hρ₂ ↦ inv_pos.mpr hρ₂)
  have hmul := hcomp.mul_weight (w := fun ρ₂ ↦ |ρ₂| ^ β₂)
    (fun ρ₂ hρ₂ ↦ by
      rw [show (fun y : ℝ ↦ |y| ^ β₂) = fun y ↦ |0 + y * 1| ^ β₂ by ext y; simp]
      exact contDiffAt_abs_rpow_affine 0 1 β₂ isOpen_Ioi (fun y hy ↦ by
        have : (0 : ℝ) < y := hy; linarith) _ hρ₂)
    (fun ρ₂ hρ₂ ↦ (Real.rpow_pos_of_pos (abs_pos.mpr (mem_Ioi.mp hρ₂).ne') β₂).ne')
  refine hmul.congr_of_isOpen isOpen_Ioi fun i ρ₂ hρ₂ ↦ ?_
  have hρ₂_pos : 0 < ρ₂ := hρ₂
  cases i using Fin.cases with
  | zero => simp [p37Step5, p37Step4]
  | succ j =>
    simp only [p37Step5, p37Step4, Fin.cons_succ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hmul_rpow : |ρ₂| ^ β₂ * |(1 - cos θ) + ρ₂⁻¹ * (1 + cos θ)| ^ β₂ =
        |(1 + cos θ) + ρ₂ * (1 - cos θ)| ^ β₂ := by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul,
        show ρ₂ * ((1 - cos θ) + ρ₂⁻¹ * (1 + cos θ)) = (1 + cos θ) + ρ₂ * (1 - cos θ) by
          field_simp [hρ₂_pos.ne']; ring]
    calc |ρ₂| ^ β₂ *
          (Real.trigHL2022Tuple n j θ * (1 - cos θ) * |(1 - cos θ) + ρ₂⁻¹ * (1 + cos θ)| ^ β₂)
        = (Real.trigHL2022Tuple n j θ * (1 - cos θ)) *
            (|ρ₂| ^ β₂ * |(1 - cos θ) + ρ₂⁻¹ * (1 + cos θ)| ^ β₂) := by ring
      _ = _ := by rw [hmul_rpow]

private lemma p37Step3_nw (n : ℕ) {β₂ : ℝ} (hβ₂ : ∀ j : ℕ, β₂ ≠ j) :
    Real.HasNonvanishingWronskiansOn (p37Step3 n β₂) (Ioi (-1 / 2 : ℝ)) := by
  have hcomp := (p37Step4_nw n hβ₂).comp (φ := fun ρ₁ : ℝ ↦ 2 * ρ₁ + 1) (S := Ioi (-1 / 2 : ℝ))
    (fun _ _ ↦ ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt)
    (fun ρ₁ _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 ρ₁ := by
        simpa using ((hasDerivAt_id ρ₁).const_mul 2).add_const 1
      rw [hd.deriv]; norm_num)
    (fun ρ₁ hρ₁ ↦ by have : -1 / 2 < ρ₁ := hρ₁; change 0 < 2 * ρ₁ + 1; linarith)
  let c : Fin (2 * n + 1 + 1) → ℝ := Fin.cons 1 (fun _ ↦ (2 : ℝ) ^ (-β₂))
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by
    cases i using Fin.cases with
    | zero => simp [c]
    | succ j => simp [c, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-β₂)).ne']
  refine (hcomp.const_mul hc).congr_of_isOpen isOpen_Ioi fun i ρ₁ _ ↦ ?_
  cases i using Fin.cases with
  | zero =>
    simp only [c, p37Step4, p37Step3, Fin.cons_zero, one_mul]
    rw [show 2 * ρ₁ + 1 = 1 + 2 * ρ₁ by ring]
  | succ j =>
    simp only [c, p37Step4, p37Step3, Fin.cons_succ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have h2 : (2 : ℝ) ^ (-β₂) = |(2 : ℝ)⁻¹| ^ β₂ := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hrpow : (2 : ℝ) ^ (-β₂) * |(1 + cos θ) + (2 * ρ₁ + 1) * (1 - cos θ)| ^ β₂ =
        |1 + ρ₁ * (1 - cos θ)| ^ β₂ := by
      rw [h2, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul,
        show (2 : ℝ)⁻¹ * ((1 + cos θ) + (2 * ρ₁ + 1) * (1 - cos θ)) =
          1 + ρ₁ * (1 - cos θ) by ring]
    calc (2 : ℝ) ^ (-β₂) *
          (Real.trigHL2022Tuple n j θ * (1 - cos θ) *
            |(1 + cos θ) + (2 * ρ₁ + 1) * (1 - cos θ)| ^ β₂)
        = (Real.trigHL2022Tuple n j θ * (1 - cos θ)) *
            ((2 : ℝ) ^ (-β₂) * |(1 + cos θ) + (2 * ρ₁ + 1) * (1 - cos θ)| ^ β₂) := by ring
      _ = _ := by rw [hrpow]

private lemma p37Step2_nw (n : ℕ) {β₁ : ℝ} (hβ₁ : ∀ j : ℕ, β₁ ≠ j) :
    Real.HasNonvanishingWronskiansOn (p37Step2 n β₁) (Ioi (-1 / 2 : ℝ)) := by
  let tail : Fin (2 * n + 1 + 1) → ℝ → ℝ :=
    Fin.cons (fun ρ₁ ↦ |1 + 2 * ρ₁| ^ β₁) fun j ρ₁ ↦
      ∫ θ in (0 : ℝ)..π, Real.trigHL2022Tuple n j θ * |1 + ρ₁ * (1 - cos θ)| ^ β₁
  have hcd : ∀ i ρ₁, ρ₁ ∈ Ioi (-1 / 2 : ℝ) → ContDiffAt ℝ (2 * n + 1 + 1) (tail i) ρ₁ := by
    intro i ρ₁ hρ₁
    cases i using Fin.cases with
    | zero =>
      simp only [tail, Fin.cons_zero]
      rw [show (fun x : ℝ ↦ |1 + 2 * x| ^ β₁) = fun y ↦ |1 + y * 2| ^ β₁ by ext x; ring]
      exact contDiffAt_abs_rpow_affine 1 2 β₁ isOpen_Ioi (fun y hy ↦ by
        have : -1 / 2 < y := hy; linarith) _ hρ₁
    | succ j =>
      simp only [tail, Fin.cons_succ]
      exact contDiffAt_kernelIntegral_rpow_affine Real.pi_pos.le
        (continuous_trigHL2022Tuple n j).continuousOn (fun _ ↦ contDiffOn_const)
        contDiffOn_one_sub_cos isOpen_Ioi
        (fun θ _ y hy ↦ (one_add_mul_one_sub_cos_pos hy).ne') β₁ _ hρ₁
  rw [show p37Step2 n β₁ = Fin.cons (fun _ ↦ 1) tail from rfl, lem3_3_kauffman hcd]
  have hβ₁_ne : β₁ ≠ 0 := ne_zero_of_forall_ne_nat hβ₁
  let c : Fin (2 * n + 1 + 1) → ℝ := Fin.cons (2 * β₁) (fun _ ↦ β₁)
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact mul_ne_zero two_ne_zero hβ₁_ne
    | succ _ => exact hβ₁_ne
  have hprev := (p37Step3_nw n (forall_sub_one_ne_nat hβ₁)).const_mul hc
  refine hprev.congr_of_isOpen isOpen_Ioi fun i ρ₁ hρ₁ ↦ ?_
  have hρ₁' : -1 / 2 < ρ₁ := hρ₁
  cases i using Fin.cases with
  | zero =>
    simp only [c, tail, p37Step3, Fin.cons_zero]
    rw [show (fun x : ℝ ↦ |1 + 2 * x| ^ β₁) = fun x ↦ |1 + x * 2| ^ β₁ by ext x; ring,
      deriv_abs_rpow_affine_of_pos (by linarith), show 1 + ρ₁ * 2 = 1 + 2 * ρ₁ by ring]
    ring
  | succ j =>
    simp only [c, tail, p37Step3, Fin.cons_succ]
    rw [deriv_kernelIntegral_rpow_affine_of_pos Real.pi_pos.le
      (continuous_trigHL2022Tuple n j).continuousOn contDiffOn_const (contDiffOn_one_sub_cos 1)
      isOpen_Ioi (fun θ _ y hy ↦ (one_add_mul_one_sub_cos_pos hy).ne') hρ₁
      (fun θ _ ↦ one_add_mul_one_sub_cos_pos hρ₁)]

private lemma p37Step1_nw (n : ℕ) {β₁ : ℝ} (hβ₁ : ∀ j : ℕ, β₁ ≠ j)
    {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (p37Step1 n β₁) C := by
  have hC_ne : ∀ ρ ∈ C, ρ ≠ 0 := fun ρ hρ ↦ by
    rcases hC with rfl | rfl
    · rw [reducedNegComponent_def, mem_Iio] at hρ; linarith
    · rw [reducedPosComponent_def, mem_Ioi] at hρ; linarith
  have hmap : MapsTo (fun ρ : ℝ ↦ ρ⁻¹) C (Ioi (-1 / 2 : ℝ)) := fun ρ hρ ↦ by
    rw [mem_Ioi]
    rcases hC with rfl | rfl
    · rw [reducedNegComponent_def, mem_Iio] at hρ
      have hneg : 0 < -ρ := by linarith
      have hlt : (-ρ)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) (by linarith)
      rw [← neg_inv] at hlt; linarith
    · rw [reducedPosComponent_def, mem_Ioi] at hρ
      linarith [inv_pos.mpr hρ]
  have hcomp := (p37Step2_nw n hβ₁).comp (φ := fun ρ : ℝ ↦ ρ⁻¹) (S := C)
    (fun ρ hρ ↦ contDiffAt_inv ℝ (hC_ne ρ hρ))
    (fun ρ hρ ↦ by rw [deriv_inv]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hC_ne ρ hρ))))
    hmap
  have hmul := hcomp.mul_weight (w := fun ρ ↦ |ρ| ^ β₁)
    (fun ρ hρ ↦ by
      rw [show (fun y : ℝ ↦ |y| ^ β₁) = fun y ↦ |0 + y * 1| ^ β₁ by ext y; simp]
      exact contDiffAt_abs_rpow_affine 0 1 β₁ (isOpen_of_component hC)
        (fun y hy ↦ by simpa using hC_ne y hy) _ hρ)
    (fun ρ hρ ↦ (Real.rpow_pos_of_pos (abs_pos.mpr (hC_ne ρ hρ)) β₁).ne')
  refine hmul.congr_of_isOpen (isOpen_of_component hC) fun i ρ hρ ↦ ?_
  have hρ_ne := hC_ne ρ hρ
  cases i using Fin.cases with
  | zero => simp [p37Step2, p37Step1]
  | succ i' =>
    cases i' using Fin.cases with
    | zero =>
      simp only [p37Step2, p37Step1, Fin.cons_succ, Fin.cons_zero]
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul,
        show ρ * (1 + 2 * ρ⁻¹) = ρ + 2 by field_simp [hρ_ne]]
    | succ j =>
      simp only [p37Step2, p37Step1, Fin.cons_succ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hrpow : |ρ| ^ β₁ * |1 + ρ⁻¹ * (1 - cos θ)| ^ β₁ = |1 + ρ - cos θ| ^ β₁ := by
        rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul,
          show ρ * (1 + ρ⁻¹ * (1 - cos θ)) = 1 + ρ - cos θ by field_simp [hρ_ne]; ring]
      calc |ρ| ^ β₁ * (Real.trigHL2022Tuple n j θ * |1 + ρ⁻¹ * (1 - cos θ)| ^ β₁)
          = Real.trigHL2022Tuple n j θ * (|ρ| ^ β₁ * |1 + ρ⁻¹ * (1 - cos θ)| ^ β₁) := by ring
        _ = _ := by rw [hrpow]

private lemma p37Step0_nw (n : ℕ) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j)
    {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (p37Step0 n β) C := by
  have hcd : ∀ i ρ, ρ ∈ C → ContDiffAt ℝ (2 * n + 1 + 1 + 1) (p37Step1 n β i) ρ := by
    intro i ρ hρ
    cases i using Fin.cases with
    | zero =>
      simp only [p37Step1, Fin.cons_zero]
      rw [show (fun y : ℝ ↦ |y| ^ β) = fun y ↦ |0 + y * 1| ^ β by ext y; simp]
      exact contDiffAt_abs_rpow_affine 0 1 β (isOpen_of_component hC) (fun y hy ↦ by
        rcases hC with rfl | rfl
        · rw [reducedNegComponent_def, mem_Iio] at hy; linarith
        · rw [reducedPosComponent_def, mem_Ioi] at hy; linarith) _ hρ
    | succ i' =>
      cases i' using Fin.cases with
      | zero =>
        simp only [p37Step1, Fin.cons_succ, Fin.cons_zero]
        rw [show (fun y : ℝ ↦ |y + 2| ^ β) = fun y ↦ |2 + y * 1| ^ β by ext y; ring_nf]
        exact contDiffAt_abs_rpow_affine 2 1 β (isOpen_of_component hC) (fun y hy ↦ by
          rcases hC with rfl | rfl
          · rw [reducedNegComponent_def, mem_Iio] at hy; linarith
          · rw [reducedPosComponent_def, mem_Ioi] at hy; linarith) _ hρ
      | succ j =>
        simp only [p37Step1, Fin.cons_succ]
        exact contDiffAt_integral_one_add_sub_cos_component Real.pi_pos.le
          (continuous_trigHL2022Tuple n j).continuousOn hC β _ hρ
  rw [p37Step0, lem3_3_kauffman hcd]
  let fac : ℝ := if C = reducedPosComponent then β else -β
  have hfac : fac ≠ 0 := by
    dsimp only [fac]; split_ifs
    · exact ne_zero_of_forall_ne_nat hβ
    · exact neg_ne_zero.mpr (ne_zero_of_forall_ne_nat hβ)
  have hprev := (p37Step1_nw n (forall_sub_one_ne_nat hβ) hC).const_mul
    (c := fun _ ↦ fac) (fun _ ↦ hfac)
  refine hprev.congr_of_isOpen (isOpen_of_component hC) fun i ρ hρ ↦ ?_
  have hpos_not : ¬ (reducedNegComponent = reducedPosComponent) := by
    intro h
    have hmem : (-3 : ℝ) ∈ reducedPosComponent := h ▸ (by rw [reducedNegComponent_def]; norm_num)
    rw [reducedPosComponent_def, mem_Ioi] at hmem; norm_num at hmem
  cases i using Fin.cases with
  | zero =>
    simp only [p37Step1, Fin.cons_zero]
    rw [show (fun y : ℝ ↦ |y| ^ β) = fun y ↦ |0 + y * 1| ^ β by ext y; simp]
    rcases hC with rfl | rfl
    · rw [reducedNegComponent_def, mem_Iio] at hρ
      rw [deriv_abs_rpow_affine_of_neg (by linarith), show 0 + ρ * 1 = ρ by ring]
      dsimp only [fac]; rw [ite_eq_right hpos_not]; ring
    · rw [reducedPosComponent_def, mem_Ioi] at hρ
      rw [deriv_abs_rpow_affine_of_pos (by linarith), show 0 + ρ * 1 = ρ by ring]
      dsimp only [fac]; rw [ite_eq_left rfl]; ring
  | succ i' =>
    cases i' using Fin.cases with
    | zero =>
      simp only [p37Step1, Fin.cons_succ, Fin.cons_zero]
      rw [show (fun y : ℝ ↦ |y + 2| ^ β) = fun y ↦ |2 + y * 1| ^ β by ext y; ring_nf]
      rcases hC with rfl | rfl
      · rw [reducedNegComponent_def, mem_Iio] at hρ
        rw [deriv_abs_rpow_affine_of_neg (by linarith), show 2 + ρ * 1 = ρ + 2 by ring]
        dsimp only [fac]; rw [ite_eq_right hpos_not]; ring
      · rw [reducedPosComponent_def, mem_Ioi] at hρ
        rw [deriv_abs_rpow_affine_of_pos (by linarith), show 2 + ρ * 1 = ρ + 2 by ring]
        dsimp only [fac]; rw [ite_eq_left rfl]; ring
    | succ j =>
      simp only [p37Step1, Fin.cons_succ]
      rw [deriv_integral_one_add_sub_cos_component Real.pi_pos.le
        (continuous_trigHL2022Tuple n j).continuousOn hC hρ]

/-- Repaired `prop3-7` (`L1452-1559`): for `1 ≤ m` and `∀ j : ℕ, β ≠ j`, `prop37Tuple m β` has
nonvanishing leading principal Wronskians on BOTH `reducedNegComponent` (`Iio (-2)`) and
`reducedPosComponent` (`Ioi 0`). -/
theorem prop3_7_hasNonvanishingWronskiansOn {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (prop37Tuple m β) C := by
  have h := p37Step0_nw (2 * m - 1) hβ hC
  have hcast := hasNonvanishingWronskiansOn_cast
    (by omega : 2 * (2 * m - 1) + 1 + 1 + 1 + 1 = 4 * m + 2) h
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun i ρ _ ↦ ?_
  rcases i with ⟨v, hv⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · have hi0 : (⟨0, hv⟩ : Fin (4 * m + 2)) = 0 := Fin.ext rfl
    have hcast_eq : Fin.cast (by omega : 4 * m + 2 = 2 * (2 * m - 1) + 1 + 1 + 1 + 1)
        ⟨0, hv⟩ = 0 := Fin.ext rfl
    rw [hcast_eq, hi0]
    simp only [p37Step0, Fin.cons_zero, prop37Tuple_zero]
  · rcases eq_or_ne v 1 with rfl | hv1
    · have hi1 : (⟨1, hv⟩ : Fin (4 * m + 2)) = 1 := Fin.ext rfl
      have hcast_eq : Fin.cast (by omega : 4 * m + 2 = 2 * (2 * m - 1) + 1 + 1 + 1 + 1)
          ⟨1, hv⟩ = (0 : Fin (2 * (2 * m - 1) + 1 + 1 + 1)).succ := Fin.ext rfl
      rw [hcast_eq, hi1]
      simp only [p37Step0, p37Step1, Fin.cons_succ, Fin.cons_zero, prop37Tuple_one]
    · rcases eq_or_ne v 2 with rfl | hv2
      · have hcast_eq : Fin.cast (by omega : 4 * m + 2 = 2 * (2 * m - 1) + 1 + 1 + 1 + 1)
            ⟨2, hv⟩ = (0 : Fin (2 * (2 * m - 1) + 1 + 1)).succ.succ := Fin.ext rfl
        rw [hcast_eq]
        simp only [p37Step0, p37Step1, Fin.cons_succ, Fin.cons_zero, prop37Tuple_two hm]
      · have hv3 : 3 ≤ v := by omega
        let j : Fin (2 * (2 * m - 1) + 1) := ⟨v - 3, by omega⟩
        have hi_eq : (⟨v, hv⟩ : Fin (4 * m + 2)) = ⟨j.1 + 3, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        have hcast_eq : Fin.cast (by omega : 4 * m + 2 = 2 * (2 * m - 1) + 1 + 1 + 1 + 1)
            ⟨v, hv⟩ = j.succ.succ.succ := Fin.ext (by dsimp [j]; omega)
        rw [hcast_eq]
        simp only [p37Step0, p37Step1, Fin.cons_succ]
        rw [hi_eq, prop37Tuple_add_three hm]

/-- `prop37Tuple m β` is a Complete Chebyshev (CT-)system on BOTH `reducedNegComponent` and
`reducedPosComponent` whenever `1 ≤ m` and `∀ j : ℕ, β ≠ j`. -/
theorem prop3_7_isCTSystemOn {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.IsCTSystemOn (prop37Tuple m β) C :=
  (prop3_7_hasNonvanishingWronskiansOn hm hβ hC).isCTSystemOn_of_convex
    (isOpen_of_component hC) (convex_of_component hC)

/-- Tail `(4m + 1)`-element family `Fin.tail (prop37Tuple m β)` (dropping the leading constant `1`,
corresponding to `p₂₀ = 0` at `θ₁ = π`) has nonvanishing leading principal Wronskians on BOTH
`reducedNegComponent` (`Iio (-2)`) and `reducedPosComponent` (`Ioi 0`). -/
theorem prop3_7_tail_hasNonvanishingWronskiansOn {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : ∀ j : ℕ, β ≠ j) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    Real.HasNonvanishingWronskiansOn (Fin.tail (prop37Tuple m β)) C := by
  have h := p37Step1_nw (2 * m - 1) hβ hC
  have hcast := hasNonvanishingWronskiansOn_cast
    (by omega : 2 * (2 * m - 1) + 1 + 1 + 1 = 4 * m + 1) h
  refine hcast.congr_of_isOpen (isOpen_of_component hC) fun i ρ _ ↦ ?_
  rcases i with ⟨v, hv⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · have hcast_eq : Fin.cast (by omega : 4 * m + 1 = 2 * (2 * m - 1) + 1 + 1 + 1)
        ⟨0, hv⟩ = 0 := Fin.ext rfl
    rw [hcast_eq]
    simp only [p37Step1, Fin.cons_zero, Fin.tail]
    rw [show (⟨0, hv⟩ : Fin (4 * m + 1)).succ = 1 from Fin.ext rfl, prop37Tuple_one]
  · rcases eq_or_ne v 1 with rfl | hv1
    · have hcast_eq : Fin.cast (by omega : 4 * m + 1 = 2 * (2 * m - 1) + 1 + 1 + 1)
          ⟨1, hv⟩ = (0 : Fin (2 * (2 * m - 1) + 1 + 1)).succ := Fin.ext rfl
      rw [hcast_eq]
      simp only [p37Step1, Fin.cons_succ, Fin.cons_zero, Fin.tail]
      exact (prop37Tuple_two hm β ρ).symm
    · let j : Fin (2 * (2 * m - 1) + 1) := ⟨v - 2, by omega⟩
      have hcast_eq : Fin.cast (by omega : 4 * m + 1 = 2 * (2 * m - 1) + 1 + 1 + 1)
          ⟨v, hv⟩ = j.succ.succ := Fin.ext (by dsimp [j]; omega)
      rw [hcast_eq]
      simp only [p37Step1, Fin.cons_succ, Fin.tail]
      have hsucc : (⟨v, hv⟩ : Fin (4 * m + 1)).succ = ⟨j.1 + 3, by omega⟩ :=
        Fin.ext (by dsimp [j]; simp; omega)
      rw [hsucc, prop37Tuple_add_three hm]

end Prop37

end Papers.arxiv_2603_25149
