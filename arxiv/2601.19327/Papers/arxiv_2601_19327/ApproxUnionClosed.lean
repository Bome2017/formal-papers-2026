module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "A generalization of
   Boppana's entropy inequality", arXiv:2601.19327, https://arxiv.org/abs/2601.19327. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2601_19327.BoppanaInequality

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.Renyi.Entropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Approximate $k$-Union-Closed Set Systems

This module formalizes Corollary 1 of Boon Suan Ho's paper "A generalization of Boppana's entropy
inequality" (`arXiv:2601.19327`), deriving Yuster's frequency lower bound for
$(1 - \epsilon)$-approximate $k$-union-closed set systems from the multivariable Boppana–Yuster
entropy inequality (`Papers.arxiv_2601_19327.alphaParam_mul_binEntropy_prod_ge`).

For an integer $k \ge 2$ and $0 \le \epsilon < 1 / 2$, every nonempty $(1 - \epsilon)$-approximate
$k$-union-closed family $\mathcal{F} \subseteq 2^{[n]}$ with $\mathcal{F} \ne \{\varnothing\}$
contains an element $i \in [n]$ belonging to at least an
$$\frac{\alpha_k}{1 + \alpha_k} - \delta$$
fraction of the sets in $\mathcal{F}$, where $\delta = 0$ if $\epsilon = 0$ or
$|\mathcal{F}| \le 1$, and
$$\delta = \left(k\epsilon +
  \frac{2\epsilon \log(1/\epsilon)}{\log |\mathcal{F}|}\right)^{1/(k-1)}$$
otherwise.

## Main declarations

* `Papers.arxiv_2601_19327.IsApproxKUnionClosed`: $c$-approximate $k$-union-closedness of a
  finite set family, with `_def`, `_iff`, `isApproxKUnionClosed_of_isUnionClosed`, and
  `isApproxKUnionClosed_two_one_iff_isUnionClosed`.
* `Papers.arxiv_2601_19327.yusterDelta`: the error correction term $\delta(k, \epsilon, m)$
  with `yusterDelta_def`, `yusterDelta_zero_left`, `yusterDelta_of_card_le_one`,
  `yusterDelta_eq_of_pos_of_two_le`, and `yusterDelta_nonneg`.
* `Papers.arxiv_2601_19327.approxKUnionClosed_freq_ge`: Corollary 1 in full generality
  (including $\epsilon = 0$ and $|\mathcal{F}| = 1$).
* `Papers.arxiv_2601_19327.approxKUnionClosed_freq_ge_of_pos_of_two_le_card`: Corollary 1
  stated directly with the unbranched formula for $\epsilon > 0$ and $|\mathcal{F}| \ge 2$.
* `Papers.arxiv_2601_19327.approxKUnionClosed_freq_ge_unbranched`: Corollary 1 with the
  unbranched formula across the full range $0 \le \epsilon < 1/2$ and $|\mathcal{F}| \ge 1$.
* `Papers.arxiv_2601_19327.approxKUnionClosed_freq_ge_of_type`: Corollary 1 for finite set
  families over an arbitrary type $\alpha$ with decidable equality.
* `Papers.arxiv_2601_19327.approxKUnionClosed_witness_three_two`,
  `Papers.arxiv_2601_19327.approxKUnionClosed_witness_not_isUnionClosed`: non-degenerate
  intended-domain witnesses instantiating `approxKUnionClosed_freq_ge_of_pos_of_two_le_card`.

## Source correspondence

* `entropy.tex`:
  - Corollary 1 (Section 1): `IsApproxKUnionClosed`, `yusterDelta`,
    `approxKUnionClosed_freq_ge`, `approxKUnionClosed_freq_ge_of_pos_of_two_le_card`,
    `approxKUnionClosed_freq_ge_unbranched`, `approxKUnionClosed_freq_ge_of_type`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory InformationTheory

abbrev _root_.Finset.IsUnionClosed := @PaperLib.Finset.IsUnionClosed

namespace Papers.arxiv_2601_19327

/-! ### Approximate $k$-union-closed set families and Yuster's error term -/

/-- A finite set family `ℱ : Finset (Finset α)` is `c`-approximate `k`-union-closed (`2 ≤ k`,
`0 ≤ c ≤ 1`) if at least a `c`-fraction of all `k`-tuples `A : Fin k → ℱ` have their union
`Finset.univ.sup A` in `ℱ`. -/
def IsApproxKUnionClosed {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (k : ℕ)
    (c : ℝ) : Prop :=
  2 ≤ k ∧ 0 ≤ c ∧ c ≤ 1 ∧
    c * (ℱ.card : ℝ) ^ k ≤
      (((Fintype.piFinset fun _ : Fin k ↦ ℱ).filter
        (fun A ↦ Finset.univ.sup A ∈ ℱ)).card : ℝ)

/-- Definitional unfolding of `IsApproxKUnionClosed`. -/
lemma isApproxKUnionClosed_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (k : ℕ)
    (c : ℝ) :
    IsApproxKUnionClosed ℱ k c =
      (2 ≤ k ∧ 0 ≤ c ∧ c ≤ 1 ∧
        c * (ℱ.card : ℝ) ^ k ≤
          (((Fintype.piFinset fun _ : Fin k ↦ ℱ).filter
            (fun A ↦ Finset.univ.sup A ∈ ℱ)).card : ℝ)) :=
  rfl

/-- Characterization of `IsApproxKUnionClosed`. -/
theorem isApproxKUnionClosed_iff {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {k : ℕ}
    {c : ℝ} :
    IsApproxKUnionClosed ℱ k c ↔
      2 ≤ k ∧ 0 ≤ c ∧ c ≤ 1 ∧
        c * (ℱ.card : ℝ) ^ k ≤
          (((Fintype.piFinset fun _ : Fin k ↦ ℱ).filter
            (fun A ↦ Finset.univ.sup A ∈ ℱ)).card : ℝ) :=
  Iff.rfl

/-- Every union-closed family is `1`-approximate `k`-union-closed for all `k ≥ 2`. -/
theorem isApproxKUnionClosed_of_isUnionClosed {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 2 ≤ k) (hℱ : ℱ.IsUnionClosed) :
    IsApproxKUnionClosed ℱ k 1 := by
  refine ⟨hk, zero_le_one, le_rfl, ?_⟩
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hfilt :
      (Fintype.piFinset fun _ : Fin k ↦ ℱ).filter (fun A ↦ Finset.univ.sup A ∈ ℱ) =
        Fintype.piFinset fun _ : Fin k ↦ ℱ := by
    rw [Finset.filter_eq_self]
    intro A hA
    rw [Fintype.mem_piFinset] at hA
    exact PaperLib.Finset.IsUnionClosed.sup_mem hℱ hk_ne fun j _ ↦ hA j
  rw [hfilt, Fintype.card_piFinset_const, one_mul, Nat.cast_pow]

/-- For any finite family `ℱ`, `1`-approximate `2`-union-closedness coincides with
`ℱ.IsUnionClosed`. -/
theorem isApproxKUnionClosed_two_one_iff_isUnionClosed {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} :
    IsApproxKUnionClosed ℱ 2 1 ↔ ℱ.IsUnionClosed := by
  refine ⟨fun h ↦ PaperLib.Finset.isUnionClosed_iff.mpr fun A hA B hB ↦ ?_,
    fun h ↦ isApproxKUnionClosed_of_isUnionClosed le_rfl h⟩
  obtain ⟨_, _, _, hle⟩ := isApproxKUnionClosed_iff.mp h
  rw [one_mul, ← Nat.cast_pow] at hle
  have hcard_le :
      (Fintype.piFinset fun _ : Fin 2 ↦ ℱ).card ≤
        ((Fintype.piFinset fun _ : Fin 2 ↦ ℱ).filter (fun f ↦ Finset.univ.sup f ∈ ℱ)).card := by
    rw [Fintype.card_piFinset_const]
    exact_mod_cast hle
  have hsub :
      (Fintype.piFinset fun _ : Fin 2 ↦ ℱ).filter (fun f ↦ Finset.univ.sup f ∈ ℱ) ⊆
        Fintype.piFinset fun _ : Fin 2 ↦ ℱ :=
    Finset.filter_subset _ _
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
  have hmem : (fun j : Fin 2 ↦ if j = 0 then A else B) ∈
      (Fintype.piFinset fun _ : Fin 2 ↦ ℱ).filter (fun f ↦ Finset.univ.sup f ∈ ℱ) := by
    rw [heq, Fintype.mem_piFinset]
    intro j
    fin_cases j <;> simp [hA, hB]
  rw [Finset.mem_filter] at hmem
  have hsup : Finset.univ.sup (fun j : Fin 2 ↦ if j = 0 then A else B) = A ∪ B := by
    ext x
    simp [Fin.exists_fin_two]
  exact hsup ▸ hmem.2

/-- Yuster's error term `(k * ε + 2 * ε * Real.log (1 / ε) / Real.log m) ^ (1 / (k - 1))`,
normalized to `0` at the degenerate cases `ε = 0` or `m ≤ 1`. -/
noncomputable def yusterDelta (k : ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  if ε = 0 ∨ m ≤ 1 then 0
  else (k * ε + 2 * ε * Real.log (1 / ε) / Real.log m) ^ ((1 : ℝ) / ((k : ℝ) - 1))

/-- Definitional unfolding of `yusterDelta`. -/
lemma yusterDelta_def (k : ℕ) (ε : ℝ) (m : ℕ) :
    yusterDelta k ε m =
      if ε = 0 ∨ m ≤ 1 then 0
      else (k * ε + 2 * ε * Real.log (1 / ε) / Real.log m) ^ ((1 : ℝ) / ((k : ℝ) - 1)) :=
  rfl

/-- `yusterDelta` vanishes at `ε = 0`. -/
@[simp, grind =]
theorem yusterDelta_zero_left (k m : ℕ) : yusterDelta k 0 m = 0 := by
  simp [yusterDelta]

/-- `yusterDelta` vanishes when `m ≤ 1`. -/
theorem yusterDelta_of_card_le_one (k : ℕ) (ε : ℝ) {m : ℕ} (hm : m ≤ 1) :
    yusterDelta k ε m = 0 := by
  simp [yusterDelta, hm]

/-- On the non-degenerate regime `0 < ε` and `2 ≤ m`, `yusterDelta` agrees with the unbranched
formula. -/
theorem yusterDelta_eq_of_pos_of_two_le {k : ℕ} {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 2 ≤ m) :
    yusterDelta k ε m =
      (k * ε + 2 * ε * Real.log (1 / ε) / Real.log m) ^ ((1 : ℝ) / ((k : ℝ) - 1)) := by
  have hm1 : ¬(m ≤ 1) := by omega
  simp [yusterDelta, hε.ne', hm1]

/-- Nonnegativity of `yusterDelta` for `0 ≤ ε ≤ 1`. -/
theorem yusterDelta_nonneg (k : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ) :
    0 ≤ yusterDelta k ε m := by
  rw [yusterDelta_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm h.1)
    have hm2 : 2 ≤ m := by omega
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1
    have hlogε : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hεpos).mpr hε1)
    refine Real.rpow_nonneg ?_ _
    positivity

/-! ### Analytic, convexity, and finite-probability helper lemmas -/

private lemma binEntropy_le_two_mul_log_one_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.binEntropy t ≤ 2 * t * Real.log (1 / t) := by
  rcases ht0.eq_or_lt with rfl | htpos
  · simp
  have ht_lt1 : t < 1 := lt_of_le_of_lt ht1 (by norm_num)
  let g : ℝ → ℝ := fun x ↦ -Real.negMulLog x + Real.negMulLog (1 - x)
  have hg_eq : ∀ x : ℝ, g x = x * Real.log x - (1 - x) * Real.log (1 - x) := by
    intro x
    simp [g, Real.negMulLog]
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
    have hc : Continuous g := by dsimp only [g]; fun_prop
    exact hc.continuousOn
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt g (Real.log (x * (1 - x)) + 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hx1_pos : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt Real.negMulLog (-Real.log x - 1) x :=
      Real.hasDerivAt_negMulLog hx0
    have hd2 : HasDerivAt (fun y ↦ Real.negMulLog (1 - y))
        ((-Real.log (1 - x) - 1) * (-1)) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 1
      exact (Real.hasDerivAt_negMulLog hx1).comp x hsub
    have hsum := hd1.neg.add hd2
    refine hsum.congr_deriv ?_
    rw [Real.log_mul hx0 hx1]
    ring
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 (1 / 2))) := by
    rw [interior_Icc]
    intro x hx
    exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn (deriv g) (interior (Set.Icc 0 (1 / 2))) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hg_deriv x hx).deriv, (hg_deriv y hy).deriv]
    have hx1_pos : 0 < 1 - x := by linarith [hx.2]
    have hprod_pos : 0 < x * (1 - x) := mul_pos hx.1 hx1_pos
    have hprod_le : x * (1 - x) ≤ y * (1 - y) := by
      have hdiff : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
      have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
      have h2 : 0 ≤ 1 - x - y := by linarith [hx.2, hy.2]
      linarith [mul_nonneg h1 h2]
    linarith [Real.log_le_log hprod_pos hprod_le]
  have hconv : ConvexOn ℝ (Set.Icc 0 (1 / 2)) g :=
    hg_mono.convexOn_of_deriv (convex_Icc 0 (1 / 2)) hg_cont hg_diff
  have hg0 : g 0 = 0 := by simp [g]
  have hghalf : g (1 / 2) = 0 := by
    rw [hg_eq]
    norm_num
  have hgt_le : g t ≤ 0 := by
    have hw1 : 0 ≤ 1 - 2 * t := by linarith
    have hw2 : 0 ≤ 2 * t := by linarith
    have hwsum : (1 - 2 * t) + 2 * t = 1 := by ring
    have hmix := hconv.2 (Set.left_mem_Icc.mpr (by norm_num))
      (Set.right_mem_Icc.mpr (by norm_num)) hw1 hw2 hwsum
    have hpt : (1 - 2 * t) • (0 : ℝ) + (2 * t) • (1 / 2 : ℝ) = t := by
      simp only [smul_eq_mul]
      ring
    rw [hpt, smul_eq_mul, smul_eq_mul, hg0, hghalf, mul_zero, mul_zero, add_zero] at hmix
    exact hmix
  have hident : Real.binEntropy t - 2 * t * Real.log (1 / t) = g t := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      one_div, Real.log_inv, hg_eq]
    ring
  linarith

private lemma one_add_pow_ge_one_add {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    1 + x ^ m ≤ (1 + x) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with rfl | hk
    · simp
    · have ihk := ih hk
      have hpow : 0 ≤ x ^ k := pow_nonneg hx k
      have h1x : 0 ≤ 1 + x := by linarith
      calc
        1 + x ^ (k + 1) = 1 + x ^ k * x := by rw [pow_succ]
        _ ≤ (1 + x ^ k) * (1 + x) := by nlinarith
        _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ihk h1x
        _ = (1 + x) ^ (k + 1) := (pow_succ _ _).symm

private lemma rpow_sub_one_final_ineq {k : ℕ} (hk : 2 ≤ k) {p E : ℝ}
    (hE : 0 ≤ E) (hineq : (1 - p) ^ ((k : ℝ) - 1) ≤ alphaParam k * (1 + E)) :
    alphaParam k / (1 + alphaParam k) - E ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤ p := by
  have hk_real : 1 < (k : ℝ) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_sub_pos : 0 < (k : ℝ) - 1 := sub_pos.mpr hk_real
  have hα_pos : 0 < alphaParam k := alphaParam_pos hk_real
  have h1α_pos : 0 < 1 + alphaParam k := by linarith
  let x : ℝ := E ^ ((1 : ℝ) / ((k : ℝ) - 1))
  have hx0 : 0 ≤ x := Real.rpow_nonneg hE _
  have hx_pow : x ^ (k - 1) = E := by
    have hnat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    calc
      x ^ (k - 1) = x ^ ((k - 1 : ℕ) : ℝ) := (Real.rpow_natCast x (k - 1)).symm
      _ = (E ^ ((1 : ℝ) / ((k : ℝ) - 1))) ^ ((k : ℝ) - 1) := by rw [hnat]
      _ = E ^ (((1 : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) - 1)) :=
          (Real.rpow_mul hE _ _).symm
      _ = E ^ (1 : ℝ) := by rw [one_div_mul_cancel hk_sub_pos.ne']
      _ = E := Real.rpow_one E
  have hE_le : 1 + E ≤ (1 + x) ^ (k - 1) := by
    rw [← hx_pow]
    exact one_add_pow_ge_one_add (by omega) hx0
  have hα_pow : alphaParam k = (1 / (1 + alphaParam k)) ^ (k - 1) := by
    have hnat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← Real.rpow_natCast, hnat, one_div, Real.inv_rpow h1α_pos.le]
    exact (inv_eq_of_mul_eq_one_right (by linarith [alphaParam_spec hk_real])).symm
  have hnat_eq : (1 - p) ^ (k - 1) = (1 - p) ^ ((k : ℝ) - 1) := by
    have hnat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← Real.rpow_natCast, hnat]
  have hpow_le : (1 - p) ^ (k - 1) ≤ ((1 / (1 + alphaParam k)) * (1 + x)) ^ (k - 1) := by
    calc
      (1 - p) ^ (k - 1) = (1 - p) ^ ((k : ℝ) - 1) := hnat_eq
      _ ≤ alphaParam k * (1 + E) := hineq
      _ ≤ alphaParam k * (1 + x) ^ (k - 1) := mul_le_mul_of_nonneg_left hE_le hα_pos.le
      _ = (1 / (1 + alphaParam k)) ^ (k - 1) * (1 + x) ^ (k - 1) := by nth_rw 1 [hα_pow]
      _ = ((1 / (1 + alphaParam k)) * (1 + x)) ^ (k - 1) := (mul_pow _ _ _).symm
  have hbase_le : 1 - p ≤ (1 / (1 + alphaParam k)) * (1 + x) :=
    le_of_pow_le_pow_left₀ (by omega : k - 1 ≠ 0) (by positivity) hpow_le
  have hcrit_le : 1 / (1 + alphaParam k) ≤ 1 :=
    (div_le_one h1α_pos).mpr (by linarith)
  have hmul_le : (1 / (1 + alphaParam k)) * (1 + x) ≤ 1 / (1 + alphaParam k) + x := by
    have h1 : (1 / (1 + alphaParam k)) * x ≤ 1 * x := mul_le_mul_of_nonneg_right hcrit_le hx0
    linarith
  have h1sub : 1 - 1 / (1 + alphaParam k) = alphaParam k / (1 + alphaParam k) := by
    field_simp
    ring
  linarith

private lemma pmfShannonEntropyReal_le_log_of_support_subset {X : Type*} [Fintype X]
    (p : PMF X) (s : Finset X) (hsub : p.support ⊆ (s : Set X)) :
    pmfShannonEntropyReal p ≤ Real.log (s.card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hne : Nonempty {x : X // x ∈ s} := ⟨⟨x₀, hsub hx₀⟩⟩
  let q : PMF {x : X // x ∈ s} := PMF.ofFintype (fun z ↦ p z.1) (by
    rw [← p.tsum_coe, tsum_fintype, Finset.sum_coe_sort s p]
    exact Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦
      (p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp))
  have hent_eq : pmfShannonEntropyReal p = pmfShannonEntropyReal q := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      show (∑ z : {x : X // x ∈ s}, Real.negMulLog (q z).toReal) =
          ∑ x ∈ s, Real.negMulLog (p x).toReal from
        Finset.sum_coe_sort s fun x ↦ Real.negMulLog (p x).toReal]
    exact (Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦ by
      simp [(p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp)]).symm
  rw [hent_eq]
  simpa [Fintype.card_coe] using pmfShannonEntropyReal_le_log_card q

private lemma uniformFintype_toMeasure_real_filter {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (q : Ω → Prop) [DecidablePred q] :
    (PMF.uniformFintype Ω).toMeasure.real {ω | q ω} =
      ((Finset.univ.filter q).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [Measure.real, PMF.toMeasure_apply_fintype]
  have hsum :
      ∑ ω : Ω, ({ω | q ω} : Set Ω).indicator (PMF.uniformFintype Ω) ω =
        ((Finset.univ.filter q).card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    calc
      ∑ ω : Ω, ({ω | q ω} : Set Ω).indicator (PMF.uniformFintype Ω) ω
        = ∑ ω : Ω, if q ω then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hq : q ω <;> simp [hq]
      _ = ∑ _ ∈ Finset.univ.filter q, (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
          rw [← Finset.sum_filter]
      _ = ((Finset.univ.filter q).card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma uniformFintype_pi_map_eval {k : ℕ} {F : Type*} [Fintype F] [Nonempty F]
    (j : Fin k) :
    (PMF.uniformFintype (Fin k → F)).map (fun ω ↦ ω j) = PMF.uniformFintype F := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun ω : Fin k → F ↦ a = ω j) =
      Finset.univ.filter (fun ω : Fin k → F ↦ ω j = a) := by
    ext ω
    simp [eq_comm]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, Fintype.card_pi_const]
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos j)
  have hcard_filt :
      (Finset.univ.filter (fun ω : Fin k → F ↦ ω j = a)).card = Fintype.card F ^ (k - 1) := by
    let e : {ω : Fin k → F // ω j = a} ≃ ({l : Fin k // l ≠ j} → F) :=
      { toFun := fun ω l ↦ ω.1 l.1
        invFun := fun g ↦ ⟨fun l ↦ if h : l = j then a else g ⟨l, h⟩, by simp⟩
        left_inv := fun ⟨ω, hω⟩ ↦ by
          ext l
          dsimp
          split_ifs with h
          · rw [h, hω]
          · rfl
        right_inv := fun g ↦ by
          ext l
          dsimp
          simp [l.2] }
    have h1 : (Finset.univ.filter (fun ω : Fin k → F ↦ ω j = a)).card =
        Fintype.card {ω : Fin k → F // ω j = a} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr e, Fintype.card_fun]
    have hl : Fintype.card {l : Fin k // l ≠ j} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hl]
  rw [hcard_filt]
  have hF0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hFtop : (Fintype.card F : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hpow_split : (Fintype.card F : ℝ≥0∞) ^ k =
      (Fintype.card F : ℝ≥0∞) ^ (k - 1) * (Fintype.card F : ℝ≥0∞) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [Nat.cast_pow, Nat.cast_pow, hpow_split,
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ hF0)) (Or.inl (ENNReal.pow_ne_top hFtop))]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hF0) (ENNReal.pow_ne_top hFtop),
    one_mul]

private lemma condEntropyRVReal_bool_eq_sum {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (Z : Ω → Bool) (V : Ω → Y)
    (P : Measure Ω) [IsFiniteMeasure P] (hZ : AEMeasurable Z P) (hV : AEMeasurable V P)
    (q : Y → ℝ) (hq : ∀ y, q y ∈ Set.Icc (0 : ℝ) 1)
    (hm0 : ∀ y, P.real {ω | Z ω = false ∧ V ω = y} = P.real {ω | V ω = y} * q y) :
    condEntropyRVReal Z V P = ∑ y : Y, P.real {ω | V ω = y} * Real.binEntropy (q y) := by
  rw [condEntropyRVReal_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  set ρ := P.map fun ω ↦ (Z ω, V ω)
  have hsnd_eq : ρ.snd.real {y} = P.real {ω | V ω = y} := by
    rw [Measure.snd_map_prodMk₀ hZ hV, Measure.real,
      Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y), Measure.real]
    rfl
  have hm0_eq : ρ.real {(false, y)} = P.real {ω | V ω = y} * q y := by
    rw [Measure.real,
      Measure.map_apply_of_aemeasurable (hZ.prodMk hV) (measurableSet_singleton _),
      show (fun ω ↦ (Z ω, V ω)) ⁻¹' {(false, y)} = {ω | Z ω = false ∧ V ω = y} by
        ext ω; simp, ← Measure.real]
    exact hm0 y
  have hm1_eq : ρ.real {(true, y)} = P.real {ω | V ω = y} * (1 - q y) := by
    have hsum_snd : ρ.snd.real {y} = ρ.real {(true, y)} + ρ.real {(false, y)} := by
      have hmap := Measure.snd_apply (ρ := ρ) (measurableSet_singleton y)
      rw [Measure.real, hmap]
      have hpre : Prod.snd ⁻¹' ({y} : Set Y) = ({(true, y)} : Set (Bool × Y)) ∪ {(false, y)} := by
        ext ⟨b, y'⟩
        cases b <;> simp
      rw [hpre, measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rfl
    linarith
  rw [Fintype.sum_bool, hm1_eq, hm0_eq, hsnd_eq]
  set m : ℝ := P.real {ω | V ω = y}
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := {ω | V ω = y})) with hm_zero | hm_pos
  · simp [m, ← hm_zero]
  · have hm_ne : m ≠ 0 := hm_pos.ne'
    have hq0 : 0 ≤ q y := (hq y).1
    have hq1 : q y ≤ 1 := (hq y).2
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    rcases hq0.eq_or_lt with h0 | h0
    · simp [← h0, hm_ne]
    · rcases hq1.eq_or_lt with h1 | h1
      · simp [h1, hm_ne]
      · have hq_ne : q y ≠ 0 := h0.ne'
        have h1q_ne : 1 - q y ≠ 0 := (sub_pos.mpr h1).ne'
        have hdiv1 : m / (m * (1 - q y)) = (1 - q y)⁻¹ := by
          field_simp
        have hdiv0 : m / (m * q y) = (q y)⁻¹ := by
          field_simp
        rw [hdiv1, hdiv0, Real.log_inv, Real.log_inv]
        ring

private def setToVec (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun A i := decide (i ∈ A)
  invFun v := Finset.univ.filter (fun i ↦ v i = true)
  left_inv A := by
    ext i
    simp
  right_inv v := by
    ext i
    simp

private lemma pmfShannonEntropyReal_le_of_approx_support {n k : ℕ}
    (ℱ : Finset (Finset (Fin n))) (hcard : 2 ≤ ℱ.card) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (p_B : PMF (Finset (Fin n))) (M : Finset (Finset (Fin n)))
    (hsupp : p_B.support ⊆ (M : Set (Finset (Fin n)))) (hM : M.card ≤ ℱ.card ^ k)
    (hη : (p_B.map (fun S ↦ decide (S ∉ ℱ)) true).toReal ≤ ε) :
    pmfShannonEntropyReal p_B ≤
      (1 + k * ε) * Real.log (ℱ.card : ℝ) + 2 * ε * Real.log (1 / ε) := by
  let f : Finset (Fin n) → Bool := fun S ↦ decide (S ∉ ℱ)
  set η : ℝ := (p_B.map f true).toReal
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  have hη1 : η < 1 / 2 := lt_of_le_of_lt hη hε1
  have hsum : (p_B.map f true).toReal + (p_B.map f false).toReal = 1 := by
    simpa [Fintype.sum_bool] using (p_B.map f).sum_toReal_eq_one
  have hfalse_real : (p_B.map f false).toReal = 1 - η := by linarith
  have hbin : pmfShannonEntropyReal (p_B.map f) = Real.binEntropy η := by
    have h := congrArg ENNReal.toReal (pmfShannonEntropy_bool (p_B.map f))
    have hnn := Real.binEntropy_nonneg hη0 (by linarith)
    rwa [toReal_pmfShannonEntropy, ENNReal.toReal_ofReal hnn] at h
  have hgroup := pmfShannonEntropyReal_grouping p_B f
  rw [Fintype.sum_bool, hbin] at hgroup
  have hℱ_pos : (0 : ℝ) < (ℱ.card : ℝ) := by
    exact_mod_cast (by omega : 0 < ℱ.card)
  have hlogℱ : 0 ≤ Real.log (ℱ.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℱ.card))
  have hfalse_le :
      (if hy : p_B.map f false ≠ 0 then
          (p_B.map f false).toReal * pmfShannonEntropyReal (p_B.fiberCond f false hy)
        else 0) ≤ (1 - η) * Real.log (ℱ.card : ℝ) := by
    split_ifs with hy
    · rw [hfalse_real]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine pmfShannonEntropyReal_le_log_of_support_subset _ ℱ fun S hS ↦ ?_
      rw [PMF.support_fiberCond] at hS
      simpa [f] using hS.1
    · push Not at hy
      have h1η0 : 1 - η = 0 := by rw [← hfalse_real, hy]; simp
      simp [h1η0]
  have htrue_le :
      (if hy : p_B.map f true ≠ 0 then
          (p_B.map f true).toReal * pmfShannonEntropyReal (p_B.fiberCond f true hy)
        else 0) ≤ η * (k * Real.log (ℱ.card : ℝ)) := by
    split_ifs with hy
    · refine mul_le_mul_of_nonneg_left ?_ hη0
      have hle_M : pmfShannonEntropyReal (p_B.fiberCond f true hy) ≤ Real.log (M.card : ℝ) := by
        refine pmfShannonEntropyReal_le_log_of_support_subset _ M fun S hS ↦ ?_
        rw [PMF.support_fiberCond] at hS
        exact hsupp hS.2
      obtain ⟨S₀, hS₀⟩ := (p_B.fiberCond f true hy).support_nonempty
      rw [PMF.support_fiberCond] at hS₀
      have hS₀M : S₀ ∈ M := hsupp hS₀.2
      have hM_pos : (0 : ℝ) < (M.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨S₀, hS₀M⟩
      have hM_le : (M.card : ℝ) ≤ (ℱ.card : ℝ) ^ k := by exact_mod_cast hM
      have hlog_M : Real.log (M.card : ℝ) ≤ (k : ℝ) * Real.log (ℱ.card : ℝ) := by
        calc
          Real.log (M.card : ℝ) ≤ Real.log ((ℱ.card : ℝ) ^ k) := Real.log_le_log hM_pos hM_le
          _ = (k : ℝ) * Real.log (ℱ.card : ℝ) := Real.log_pow (ℱ.card : ℝ) k
      exact hle_M.trans hlog_M
    · push Not at hy
      have hη_zero : η = 0 := by simp [η, hy]
      simp [hη_zero]
  have hbin_mono : Real.binEntropy η ≤ Real.binEntropy ε :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hη0, by linarith⟩ ⟨hε0, by linarith⟩ hη
  have hbin_ε : Real.binEntropy ε ≤ 2 * ε * Real.log (1 / ε) :=
    binEntropy_le_two_mul_log_one_div hε0 hε1.le
  have hcomb :
      (1 - η) * Real.log (ℱ.card : ℝ) + η * (k * Real.log (ℱ.card : ℝ)) ≤
        (1 + k * ε) * Real.log (ℱ.card : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (1 - η) * Real.log (ℱ.card : ℝ) ≤ 1 * Real.log (ℱ.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hlogℱ
    have h2 : η * (k * Real.log (ℱ.card : ℝ)) ≤ ε * (k * Real.log (ℱ.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hη (mul_nonneg hk_nn hlogℱ)
    linarith
  linarith

private def coordPref {n : ℕ} {ℱ : Finset (Finset (Fin n))} (i : Fin n)
    (a : {A : Finset (Fin n) // A ∈ ℱ}) : Fin i.val → Bool :=
  fun r ↦ decide (⟨r.val, r.isLt.trans i.isLt⟩ ∈ a.1)

private def coordFiber {n : ℕ} {ℱ : Finset (Finset (Fin n))} (i : Fin n)
    (u : Fin i.val → Bool) : Finset {A : Finset (Fin n) // A ∈ ℱ} :=
  Finset.univ.filter (fun a ↦ coordPref i a = u)

private def coordFiberMiss {n : ℕ} {ℱ : Finset (Finset (Fin n))} (i : Fin n)
    (u : Fin i.val → Bool) : Finset {A : Finset (Fin n) // A ∈ ℱ} :=
  (coordFiber i u).filter (fun a ↦ i ∉ a.1)

private noncomputable def coordNu {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : Fin n)
    (u : Fin i.val → Bool) : ℝ :=
  ((coordFiber (ℱ := ℱ) i u).card : ℝ) / (ℱ.card : ℝ)

private noncomputable def coordRho {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : Fin n)
    (u : Fin i.val → Bool) : ℝ :=
  if (coordFiber (ℱ := ℱ) i u).card = 0 then 0
  else ((coordFiberMiss (ℱ := ℱ) i u).card : ℝ) / ((coordFiber (ℱ := ℱ) i u).card : ℝ)

private lemma coordRho_mem_Icc {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : Fin n)
    (u : Fin i.val → Bool) : coordRho ℱ i u ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [coordRho]
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hSpos : (0 : ℝ) < ((coordFiber (ℱ := ℱ) i u).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hle : ((coordFiberMiss (ℱ := ℱ) i u).card : ℝ) ≤
        ((coordFiber (ℱ := ℱ) i u).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le (coordFiber i u) (fun a ↦ i ∉ a.1)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hSpos.le, (div_le_one hSpos).mpr hle⟩

private lemma coordNu_mul_coordRho {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hcard_pos : 0 < ℱ.card)
    (i : Fin n) (u : Fin i.val → Bool) :
    coordNu ℱ i u * coordRho ℱ i u =
      ((coordFiberMiss (ℱ := ℱ) i u).card : ℝ) / (ℱ.card : ℝ) := by
  dsimp only [coordNu, coordRho]
  split_ifs with h0
  · have hS_empty : coordFiber (ℱ := ℱ) i u = ∅ := Finset.card_eq_zero.mp h0
    have hS₀_empty : coordFiberMiss (ℱ := ℱ) i u = ∅ :=
      Finset.subset_empty.mp (hS_empty ▸ Finset.filter_subset _ _)
    simp [h0, hS₀_empty]
  · have hS_ne : ((coordFiber (ℱ := ℱ) i u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have hℱ_ne0 : (ℱ.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℱ.card ≠ 0)
    field_simp

private lemma approxKUnionClosed_coord_by {n k : ℕ} (hk : 2 ≤ k)
    {ℱ : Finset (Finset (Fin n))} (hcard_pos : 0 < ℱ.card)
    [Nonempty {A : Finset (Fin n) // A ∈ ℱ}]
    [MeasurableSpace (Fin k → {A : Finset (Fin n) // A ∈ ℱ})]
    (hdisc : DiscreteMeasurableSpace (Fin k → {A : Finset (Fin n) // A ∈ ℱ})) (i : Fin n) :
    let F := {A : Finset (Fin n) // A ∈ ℱ}
    let Ω := Fin k → F
    let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
    let B (i' : Fin n) (ω : Ω) : Bool := decide (∃ j : Fin k, i' ∈ (ω j).1)
    ((1 : ℝ) / k) * ∑ j : Fin k, ∑ w : Fin k → (Fin i.val → Bool),
        (∏ m : Fin k, coordNu ℱ i (w m)) *
          ((∏ l ∈ Finset.univ.erase j, coordRho ℱ i (w l)) *
            Real.binEntropy (coordRho ℱ i (w j))) ≤
      alphaParam k *
        condEntropyRVReal (B i)
          (fun ω (r : Fin i.val) ↦ B ⟨r.val, r.isLt.trans i.isLt⟩ ω) P := by
  intro F Ω P B
  have _ : DiscreteMeasurableSpace Ω := hdisc
  let U := Fin i.val → Bool
  let W (ω : Ω) : Fin k → U := fun j r ↦ decide (⟨r.val, r.isLt.trans i.isLt⟩ ∈ (ω j).1)
  let B_pref (ω : Ω) : U := fun r ↦ B ⟨r.val, r.isLt.trans i.isLt⟩ ω
  let h_agg : (Fin k → U) → U := fun w r ↦ decide (∃ j : Fin k, w j r = true)
  have hmeas : ∀ {Y : Type} [MeasurableSpace Y] (f : Ω → Y), AEMeasurable f P := fun f ↦
    Measurable.of_discrete.aemeasurable
  have hB_comp : B_pref = h_agg ∘ W := by
    ext ω r
    simp [B_pref, h_agg, W, B]
  have hdp : condEntropyRVReal (B i) W P ≤ condEntropyRVReal (B i) B_pref P := by
    rw [hB_comp]
    exact condEntropyRVReal_le_comp_right (hmeas (B i)) (hmeas W) Measurable.of_discrete
  have hW_prob : ∀ w : Fin k → U, P.real {ω | W ω = w} = ∏ m : Fin k, coordNu ℱ i (w m) := by
    intro w
    have hset : {ω : Ω | W ω = w} = {ω : Ω | ∀ m : Fin k, ω m ∈ coordFiber i (w m)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, funext_iff, coordFiber, coordPref, W, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [hset, uniformFintype_toMeasure_real_filter]
    have hfilt_eq : Finset.univ.filter (fun ω : Ω ↦ ∀ m : Fin k, ω m ∈ coordFiber i (w m)) =
        Fintype.piFinset (fun m ↦ coordFiber i (w m)) := by
      ext ω
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp
    rw [hfilt_eq, Fintype.card_piFinset, Fintype.card_pi_const, Fintype.card_coe]
    push_cast
    rw [show (ℱ.card : ℝ) ^ k = ∏ _ : Fin k, (ℱ.card : ℝ) by simp, ← Finset.prod_div_distrib]
    rfl
  have hBW_prob : ∀ w : Fin k → U,
      P.real {ω | B i ω = false ∧ W ω = w} =
        P.real {ω | W ω = w} * ∏ m : Fin k, coordRho ℱ i (w m) := by
    intro w
    have hset : {ω : Ω | B i ω = false ∧ W ω = w} =
        {ω : Ω | ∀ m : Fin k, ω m ∈ coordFiberMiss i (w m)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, B, decide_eq_false_iff_not, not_exists,
        coordFiberMiss, coordFiber, W, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hB, hW⟩ m
        exact ⟨congr_fun hW m, hB m⟩
      · intro h
        exact ⟨fun m ↦ (h m).2, funext fun m ↦ (h m).1⟩
    rw [hset, uniformFintype_toMeasure_real_filter]
    have hfilt_eq : Finset.univ.filter (fun ω : Ω ↦ ∀ m : Fin k, ω m ∈ coordFiberMiss i (w m)) =
        Fintype.piFinset (fun m ↦ coordFiberMiss i (w m)) := by
      ext ω
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp
    rw [hfilt_eq, Fintype.card_piFinset, Fintype.card_pi_const, Fintype.card_coe]
    push_cast
    rw [show (ℱ.card : ℝ) ^ k = ∏ _ : Fin k, (ℱ.card : ℝ) by simp,
      ← Finset.prod_div_distrib, hW_prob w, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ ↦ (coordNu_mul_coordRho hcard_pos i (w m)).symm
  have hcond_W :
      condEntropyRVReal (B i) W P =
        ∑ w : Fin k → U,
          (∏ m : Fin k, coordNu ℱ i (w m)) * Real.binEntropy (∏ m : Fin k, coordRho ℱ i (w m)) := by
    rw [condEntropyRVReal_bool_eq_sum (B i) W P (hmeas (B i)) (hmeas W)
      (fun w ↦ ∏ m : Fin k, coordRho ℱ i (w m))
      (fun w ↦ ⟨Finset.prod_nonneg fun m _ ↦ (coordRho_mem_Icc ℱ i (w m)).1,
        Finset.prod_le_one₀ (fun m _ ↦ (coordRho_mem_Icc ℱ i (w m)).1)
          (fun m _ ↦ (coordRho_mem_Icc ℱ i (w m)).2)⟩)
      hBW_prob]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hW_prob w]
  have hν₁_nonneg : ∀ w : Fin k → U, 0 ≤ ∏ m : Fin k, coordNu ℱ i (w m) := fun w ↦
    Finset.prod_nonneg fun m _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hby :
      ((1 : ℝ) / k) * ∑ j : Fin k, ∑ w : Fin k → U,
          (∏ m : Fin k, coordNu ℱ i (w m)) *
            ((∏ l ∈ Finset.univ.erase j, coordRho ℱ i (w l)) *
              Real.binEntropy (coordRho ℱ i (w j))) ≤
        alphaParam k * condEntropyRVReal (B i) W P := by
    rw [hcond_W, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm ((1 : ℝ) / k),
      mul_left_comm (alphaParam k)]
    refine mul_le_mul_of_nonneg_left ?_ (hν₁_nonneg w)
    exact alphaParam_mul_binEntropy_prod_ge hk (fun j ↦ coordRho ℱ i (w j))
      fun j ↦ coordRho_mem_Icc ℱ i (w j)
  have hα_nonneg : 0 ≤ alphaParam k :=
    (alphaParam_pos (by exact_mod_cast (by omega : 1 < k))).le
  exact hby.trans (mul_le_mul_of_nonneg_left hdp hα_nonneg)

private lemma approxKUnionClosed_coord_factor {n k : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hcard_pos : 0 < ℱ.card)
    [Nonempty {A : Finset (Fin n) // A ∈ ℱ}]
    [MeasurableSpace (Fin k → {A : Finset (Fin n) // A ∈ ℱ})]
    (hdisc : DiscreteMeasurableSpace (Fin k → {A : Finset (Fin n) // A ∈ ℱ}))
    (i : Fin n) (j : Fin k) :
    let F := {A : Finset (Fin n) // A ∈ ℱ}
    let Ω := Fin k → F
    let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
    let X (j' : Fin k) (i' : Fin n) (ω : Ω) : Bool := decide (i' ∈ (ω j').1)
    let freq : ℝ := ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ)
    (∑ w : Fin k → (Fin i.val → Bool), (∏ m : Fin k, coordNu ℱ i (w m)) *
        ((∏ l ∈ Finset.univ.erase j, coordRho ℱ i (w l)) *
          Real.binEntropy (coordRho ℱ i (w j)))) =
      (1 - freq) ^ (k - 1) *
        condEntropyRVReal (X j i)
          (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P := by
  intro F Ω P X freq
  have _ : DiscreteMeasurableSpace Ω := hdisc
  let U := Fin i.val → Bool
  let q₀ (u : U) : ℝ := ((coordFiberMiss (ℱ := ℱ) i u).card : ℝ) / (ℱ.card : ℝ)
  have hmeas : ∀ {Y : Type} [MeasurableSpace Y] (f : Ω → Y), AEMeasurable f P := fun f ↦
    Measurable.of_discrete.aemeasurable
  have hq₀_sum : ∑ u : U, q₀ u = 1 - freq := by
    have hcard_sum : ∑ u : U, (coordFiberMiss (ℱ := ℱ) i u).card =
        (Finset.univ.filter (fun a : F ↦ i ∉ a.1)).card := by
      have hrew : ∀ u : U, (coordFiberMiss (ℱ := ℱ) i u).card =
          ((Finset.univ.filter (fun a : F ↦ i ∉ a.1)).filter
            (fun a ↦ coordPref i a = u)).card := by
        intro u
        congr 1
        ext a
        simp [coordFiberMiss, coordFiber, and_comm]
      simp_rw [hrew]
      simpa using Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ.filter fun a : F ↦ i ∉ a.1) Finset.univ (coordPref i)
    have hcomp :
        (Finset.univ.filter (fun a : F ↦ i ∉ a.1)).card +
          (Finset.univ.filter (fun a : F ↦ i ∈ a.1)).card = ℱ.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun a : F ↦ i ∈ a.1)
      rw [Finset.card_univ, Fintype.card_coe, add_comm] at h
      exact h
    have hmem_eq : (Finset.univ.filter (fun a : F ↦ i ∈ a.1)).card =
        (ℱ.filter (fun A ↦ i ∈ A)).card := by
      refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ heq ↦ Subtype.ext heq)
        (fun A hA ↦ ?_)
      · rw [Finset.mem_filter] at ha ⊢
        exact ⟨a.2, ha.2⟩
      · rw [Finset.mem_filter] at hA
        exact ⟨⟨A, hA.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.2⟩, rfl⟩
    have hℱ_ne0 : (ℱ.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℱ.card ≠ 0)
    dsimp only [q₀, freq]
    rw [← Finset.sum_div, ← Nat.cast_sum, hcard_sum]
    have hsub_cast : ((Finset.univ.filter (fun a : F ↦ i ∉ a.1)).card : ℝ) =
        (ℱ.card : ℝ) - ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) := by
      have : (Finset.univ.filter (fun a : F ↦ i ∉ a.1)).card =
          ℱ.card - (ℱ.filter (fun A ↦ i ∈ A)).card := by omega
      rw [this, Nat.cast_sub (Finset.card_filter_le ℱ _)]
    rw [hsub_cast, sub_div, div_self hℱ_ne0]
  have hX_cond :
      condEntropyRVReal (X j i)
          (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P =
        ∑ u : U, coordNu ℱ i u * Real.binEntropy (coordRho ℱ i u) := by
    let X_pref (ω : Ω) : U := fun r ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω
    let _ : MeasurableSpace F := ⊤
    have _ : DiscreteMeasurableSpace F := ⟨fun _ ↦ trivial⟩
    have hmap_ev : P.map (fun ω ↦ ω j) = (PMF.uniformFintype F).toMeasure := by
      rw [PMF.toMeasure_map (fun ω : Ω ↦ ω j) (PMF.uniformFintype Ω) Measurable.of_discrete,
        uniformFintype_pi_map_eval j]
    have hX_prob : ∀ u : U, P.real {ω | X_pref ω = u} = coordNu ℱ i u := by
      intro u
      have hset : {ω : Ω | X_pref ω = u} = (fun ω ↦ ω j) ⁻¹' {a : F | coordPref i a = u} := rfl
      rw [hset, Measure.real,
        ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      change (P.map (fun ω ↦ ω j)).real {a : F | coordPref i a = u} = coordNu ℱ i u
      rw [hmap_ev, uniformFintype_toMeasure_real_filter, Fintype.card_coe]
      rfl
    have hX_joint : ∀ u : U,
        P.real {ω | X j i ω = false ∧ X_pref ω = u} =
          P.real {ω | X_pref ω = u} * coordRho ℱ i u := by
      intro u
      have hset : {ω : Ω | X j i ω = false ∧ X_pref ω = u} =
          (fun ω ↦ ω j) ⁻¹' {a : F | a ∈ coordFiberMiss i u} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, X, X_pref, decide_eq_false_iff_not,
          coordFiberMiss, coordFiber, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
        rfl
      rw [hset, Measure.real,
        ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      change (P.map (fun ω ↦ ω j)).real {a : F | a ∈ coordFiberMiss i u} = _
      rw [hmap_ev, uniformFintype_toMeasure_real_filter, Fintype.card_coe, hX_prob u,
        coordNu_mul_coordRho hcard_pos i u]
      have hfilt_eq : Finset.univ.filter (fun a : F ↦ a ∈ coordFiberMiss i u) =
          coordFiberMiss i u := by
        ext a; simp
      rw [hfilt_eq]
    rw [condEntropyRVReal_bool_eq_sum (X j i) X_pref P (hmeas _) (hmeas _)
      (coordRho ℱ i) (coordRho_mem_Icc ℱ i) hX_joint]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hX_prob u]
  let g : Fin k → U → ℝ := fun m u ↦
    if m = j then coordNu ℱ i u * Real.binEntropy (coordRho ℱ i u) else q₀ u
  have hterm : ∀ w : Fin k → U,
      (∏ m : Fin k, coordNu ℱ i (w m)) *
          ((∏ l ∈ Finset.univ.erase j, coordRho ℱ i (w l)) *
            Real.binEntropy (coordRho ℱ i (w j))) =
        ∏ m : Fin k, g m (w m) := by
    intro w
    rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ coordNu ℱ i (w m)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun m ↦ g m (w m)) (Finset.mem_univ j)]
    have hg_j : g j (w j) = coordNu ℱ i (w j) * Real.binEntropy (coordRho ℱ i (w j)) := by
      simp [g]
    have hg_erase :
        ∏ l ∈ Finset.univ.erase j, g l (w l) =
          ∏ l ∈ Finset.univ.erase j, (coordNu ℱ i (w l) * coordRho ℱ i (w l)) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      simp [g, hlj, q₀, coordNu_mul_coordRho hcard_pos]
    rw [hg_j, hg_erase, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, ← Fintype.prod_sum,
    ← Finset.mul_prod_erase Finset.univ (fun m ↦ ∑ u : U, g m u) (Finset.mem_univ j)]
  have hsum_j : ∑ u : U, g j u =
      condEntropyRVReal (X j i)
        (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P := by
    rw [hX_cond]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [g]
  have hsum_erase :
      ∏ l ∈ Finset.univ.erase j, ∑ u : U, g l u = (1 - freq) ^ (k - 1) := by
    have hconst : ∀ l ∈ Finset.univ.erase j, (∑ u : U, g l u) = 1 - freq := fun l hl ↦ by
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      rw [← hq₀_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [g, hlj]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [hsum_j, hsum_erase, mul_comm]

private lemma approxKUnionClosed_coord_entropy_bound {n k : ℕ} (hk : 2 ≤ k)
    {ℱ : Finset (Finset (Fin n))} (hcard_pos : 0 < ℱ.card)
    [Nonempty {A : Finset (Fin n) // A ∈ ℱ}]
    [MeasurableSpace (Fin k → {A : Finset (Fin n) // A ∈ ℱ})]
    (hdisc : DiscreteMeasurableSpace (Fin k → {A : Finset (Fin n) // A ∈ ℱ}))
    {pmax : ℝ} (hpmax_le : pmax ≤ 1) (i : Fin n)
    (hfreq_le : ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ) ≤ pmax) :
    let F := {A : Finset (Fin n) // A ∈ ℱ}
    let Ω := Fin k → F
    let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
    let X (j : Fin k) (i' : Fin n) (ω : Ω) : Bool := decide (i' ∈ (ω j).1)
    let B (i' : Fin n) (ω : Ω) : Bool := decide (∃ j : Fin k, i' ∈ (ω j).1)
    (1 - pmax) ^ (k - 1) *
        (((1 : ℝ) / k) * ∑ j : Fin k,
          condEntropyRVReal (X j i)
            (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P) ≤
      alphaParam k *
        condEntropyRVReal (B i)
          (fun ω (r : Fin i.val) ↦ B ⟨r.val, r.isLt.trans i.isLt⟩ ω) P := by
  intro F Ω P X B
  have hpow_mono :
      (1 - pmax) ^ (k - 1) ≤
        (1 - ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ)) ^ (k - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (k - 1)
  have hby := approxKUnionClosed_coord_by hk hcard_pos hdisc i
  have hfactor : ∀ j : Fin k,
      (∑ w : Fin k → (Fin i.val → Bool), (∏ m : Fin k, coordNu ℱ i (w m)) *
          ((∏ l ∈ Finset.univ.erase j, coordRho ℱ i (w l)) *
            Real.binEntropy (coordRho ℱ i (w j)))) =
        (1 - ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ)) ^ (k - 1) *
          condEntropyRVReal (X j i)
            (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P :=
    fun j ↦ approxKUnionClosed_coord_factor hcard_pos hdisc i j
  calc
    (1 - pmax) ^ (k - 1) *
        (((1 : ℝ) / k) * ∑ j : Fin k,
          condEntropyRVReal (X j i)
            (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P)
      = ((1 : ℝ) / k) * ∑ j : Fin k, (1 - pmax) ^ (k - 1) *
          condEntropyRVReal (X j i)
            (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ((1 : ℝ) / k) * ∑ j : Fin k,
          (1 - ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ)) ^ (k - 1) *
            condEntropyRVReal (X j i)
              (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hpow_mono (condEntropyRVReal_nonneg _ _ P)
    _ = ((1 : ℝ) / k) * ∑ j : Fin k, ∑ w : Fin k → (Fin i.val → Bool),
          (∏ m : Fin k, coordNu ℱ i (w m)) *
            ((∏ l ∈ Finset.univ.erase j, coordRho ℱ i (w l)) *
              Real.binEntropy (coordRho ℱ i (w j))) := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ (hfactor j).symm
    _ ≤ alphaParam k *
          condEntropyRVReal (B i)
            (fun ω (r : Fin i.val) ↦ B ⟨r.val, r.isLt.trans i.isLt⟩ ω) P := hby

private lemma approxKUnionClosed_entropy_lower_bound {n k : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {ℱ : Finset (Finset (Fin n))} (hcard : 2 ≤ ℱ.card)
    [Nonempty {A : Finset (Fin n) // A ∈ ℱ}] :
    let F := {A : Finset (Fin n) // A ∈ ℱ}
    let Ω := Fin k → F
    let p_B : PMF (Finset (Fin n)) :=
      (PMF.uniformFintype Ω).map (fun ω ↦ Finset.univ.sup (fun j ↦ (ω j).1))
    ∃ i : Fin n,
      let p_i := ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ)
      p_i ≤ 1 ∧ (1 - p_i) ^ ((k : ℝ) - 1) * Real.log (ℱ.card : ℝ) ≤
        alphaParam k * pmfShannonEntropyReal p_B := by
  intro F Ω p_B
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : MeasurableSpace F := ⊤
  have _ : DiscreteMeasurableSpace F := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  let X (j : Fin k) (i : Fin n) (ω : Ω) : Bool := decide (i ∈ (ω j).1)
  let B (i : Fin n) (ω : Ω) : Bool := decide (∃ j : Fin k, i ∈ (ω j).1)
  have hmeas : ∀ {Y : Type} [MeasurableSpace Y] (f : Ω → Y), AEMeasurable f P := fun f ↦
    Measurable.of_discrete.aemeasurable
  let B_set (ω : Ω) : Finset (Fin n) := Finset.univ.sup (fun j ↦ (ω j).1)
  have hB_vec : (fun ω i ↦ B i ω) = setToVec n ∘ B_set := by
    ext ω i
    simp [B, B_set, setToVec]
  have hHB_eq : shannonEntropyRVReal (fun ω i ↦ B i ω) P = pmfShannonEntropyReal p_B := by
    rw [shannonEntropyRVReal_def, hB_vec]
    have hmap : P.map (setToVec n ∘ B_set) = (p_B.map (setToVec n)).toMeasure := by
      rw [PMF.toMeasure_map (setToVec n ∘ B_set) (PMF.uniformFintype Ω) Measurable.of_discrete,
        ← PMF.map_comp]
    rw [hmap, shannonEntropyReal_toMeasure]
    exact pmfShannonEntropyReal_map_of_injective p_B (setToVec n).injective
  have hchain_B :
      shannonEntropyRVReal (fun ω (i : Fin n) ↦ B i ω) P =
        ∑ i : Fin n, condEntropyRVReal (B i)
          (fun ω (r : Fin i.val) ↦ B ⟨r.val, r.isLt.trans i.isLt⟩ ω) P :=
    shannonEntropyRVReal_pi_fin (fun i ↦ hmeas (B i))
  let freq (i : Fin n) : ℝ := ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ)
  have hfreq_le : ∀ i : Fin n, freq i ≤ 1 := fun i ↦ by
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_filter_le ℱ (fun A ↦ i ∈ A)
  have hp_max_ex : ∃ i₀ : Fin n, ∀ i : Fin n, freq i ≤ freq i₀ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n)) freq
    refine ⟨i₀, fun i ↦ ?_⟩
    rw [← hi₀]
    exact Finset.le_sup' freq (Finset.mem_univ i)
  obtain ⟨i₀, hi₀⟩ := hp_max_ex
  have hp_max_le : freq i₀ ≤ 1 := hfreq_le i₀
  have hcard_pos : 0 < ℱ.card := by omega
  have hi_bound :
      ∀ i : Fin n,
        (1 - freq i₀) ^ (k - 1) *
            (((1 : ℝ) / k) * ∑ j : Fin k,
              condEntropyRVReal (X j i)
                (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P) ≤
          alphaParam k *
            condEntropyRVReal (B i)
              (fun ω (r : Fin i.val) ↦ B ⟨r.val, r.isLt.trans i.isLt⟩ ω) P :=
    fun i ↦
      approxKUnionClosed_coord_entropy_bound hk hcard_pos ⟨fun _ ↦ trivial⟩ hp_max_le i (hi₀ i)
  have hX_ent : ∀ j : Fin k,
      shannonEntropyRVReal (fun ω (i : Fin n) ↦ X j i ω) P = Real.log (ℱ.card : ℝ) := by
    intro j
    let g : F → (Fin n → Bool) := fun a ↦ setToVec n a.1
    have hcomp : (fun ω (i : Fin n) ↦ X j i ω) = g ∘ (fun ω ↦ ω j) := rfl
    rw [shannonEntropyRVReal_def, hcomp,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hmap_ev : P.map (fun ω ↦ ω j) = (PMF.uniformFintype F).toMeasure := by
      rw [PMF.toMeasure_map (fun ω : Ω ↦ ω j) (PMF.uniformFintype Ω) Measurable.of_discrete,
        uniformFintype_pi_map_eval j]
    rw [hmap_ev,
      PMF.toMeasure_map g (PMF.uniformFintype F) Measurable.of_discrete,
      shannonEntropyReal_toMeasure]
    have hg_inj : Function.Injective g := (setToVec n).injective.comp Subtype.val_injective
    rw [pmfShannonEntropyReal_map_of_injective _ hg_inj,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype F)).mpr rfl, Fintype.card_coe]
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hi_bound i
  have hLHS_sum :
      (∑ i : Fin n, (1 - freq i₀) ^ (k - 1) *
          (((1 : ℝ) / k) * ∑ j : Fin k,
            condEntropyRVReal (X j i)
              (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P)) =
        (1 - freq i₀) ^ (k - 1) * Real.log (ℱ.card : ℝ) := by
    simp_rw [← Finset.mul_sum, mul_left_comm ((1 - freq i₀) ^ (k - 1)) ((1 : ℝ) / k)]
    rw [Finset.sum_comm]
    have hchain_X : ∀ j : Fin k,
        (∑ i : Fin n, condEntropyRVReal (X j i)
            (fun ω (r : Fin i.val) ↦ X j ⟨r.val, r.isLt.trans i.isLt⟩ ω) P) =
          Real.log (ℱ.card : ℝ) := fun j ↦ by
      rw [← shannonEntropyRVReal_pi_fin (fun i ↦ hmeas (X j i)), hX_ent j]
    simp_rw [hchain_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
  have hRHS_sum :
      (∑ i : Fin n, alphaParam k *
          condEntropyRVReal (B i)
            (fun ω (r : Fin i.val) ↦ B ⟨r.val, r.isLt.trans i.isLt⟩ ω) P) =
        alphaParam k * pmfShannonEntropyReal p_B := by
    rw [← Finset.mul_sum, ← hchain_B, hHB_eq]
  have hnat_pow : (1 - freq i₀) ^ (k - 1) = (1 - freq i₀) ^ ((k : ℝ) - 1) := by
    have hnat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← Real.rpow_natCast, hnat]
  refine ⟨i₀, hp_max_le, ?_⟩
  rw [← hnat_pow, ← hLHS_sum, ← hRHS_sum]
  exact hsum_all

private lemma approxKUnionClosed_freq_ge_of_two_le_card {n k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {ℱ : Finset (Finset (Fin n))} (hcard : 2 ≤ ℱ.card)
    (hℱ_closed : IsApproxKUnionClosed ℱ k (1 - ε)) :
    ∃ i : Fin n,
      alphaParam k / (1 + alphaParam k) -
          (k * ε + 2 * ε * Real.log (1 / ε) / Real.log ℱ.card) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤
        ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ) := by
  have hn : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := Nat.le_zero.mp hn0
    subst hn_eq
    have hsub : ℱ ⊆ {(∅ : Finset (Fin 0))} := fun A _ ↦ by
      rw [Finset.mem_singleton]
      exact Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
    have hle1 : ℱ.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton ∅)
    omega
  let F := {A : Finset (Fin n) // A ∈ ℱ}
  have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  have _ : Nonempty F := ⟨⟨hℱ_ne.choose, hℱ_ne.choose_spec⟩⟩
  obtain ⟨i, hi_le, hlow⟩ := approxKUnionClosed_entropy_lower_bound hk hn hcard
  let Ω := Fin k → F
  let B_set : Ω → Finset (Fin n) := fun ω ↦ Finset.univ.sup (fun j ↦ (ω j).1)
  let p_B : PMF (Finset (Fin n)) := (PMF.uniformFintype Ω).map B_set
  let M : Finset (Finset (Fin n)) := Finset.univ.image B_set
  have hsupp : p_B.support ⊆ (M : Set (Finset (Fin n))) := by
    intro S hS
    dsimp only [p_B] at hS
    rw [PMF.support_map] at hS
    obtain ⟨ω, _, rfl⟩ := hS
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem B_set (Finset.mem_univ ω))
  have hM : M.card ≤ ℱ.card ^ k := by
    calc
      M.card ≤ (Finset.univ : Finset Ω).card := Finset.card_image_le
      _ = Fintype.card Ω := Finset.card_univ
      _ = ℱ.card ^ k := by rw [Fintype.card_pi_const, Fintype.card_coe]
  have hη : (p_B.map (fun S ↦ decide (S ∉ ℱ)) true).toReal ≤ ε := by
    have hgood_card :
        (Finset.univ.filter (fun ω : Ω ↦ B_set ω ∈ ℱ)).card =
          ((Fintype.piFinset fun _ : Fin k ↦ ℱ).filter (fun A ↦ Finset.univ.sup A ∈ ℱ)).card := by
      refine Finset.card_bij (fun ω _ ↦ fun j ↦ (ω j).1) (fun ω hω ↦ ?_)
        (fun ω₁ _ ω₂ _ heq ↦ funext fun j ↦ Subtype.ext (congr_fun heq j)) (fun A hA ↦ ?_)
      · rw [Finset.mem_filter] at hω ⊢
        exact ⟨Fintype.mem_piFinset.mpr fun j ↦ (ω j).2, hω.2⟩
      · rw [Finset.mem_filter, Fintype.mem_piFinset] at hA
        refine ⟨fun j ↦ ⟨A j, hA.1 j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.2⟩, rfl⟩
    have hcomp_card :
        (Finset.univ.filter (fun ω : Ω ↦ B_set ω ∉ ℱ)).card +
          (Finset.univ.filter (fun ω : Ω ↦ B_set ω ∈ ℱ)).card = ℱ.card ^ k := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun ω : Ω ↦ B_set ω ∈ ℱ)
      rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_coe, add_comm] at h
      exact h
    have hmap_true :
        (p_B.map (fun S ↦ decide (S ∉ ℱ)) true).toReal =
          ((Finset.univ.filter (fun ω : Ω ↦ B_set ω ∉ ℱ)).card : ℝ) / (ℱ.card ^ k : ℝ) := by
      dsimp only [p_B]
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
      dsimp only [Function.comp_def]
      simp_rw [PMF.uniformFintype_apply]
      have hcongr :
          (∑ b : Ω, if true = decide (B_set b ∉ ℱ) then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0) =
            ∑ _b ∈ Finset.univ.filter (fun ω : Ω ↦ B_set ω ∉ ℱ), (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : B_set b ∉ ℱ <;> simp [hb]
      have hcongr_real := congrArg ENNReal.toReal hcongr
      have hΩ_card : Fintype.card Ω = ℱ.card ^ k := by
        rw [Fintype.card_pi_const, Fintype.card_coe]
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_inv, ENNReal.toReal_natCast] at hcongr_real
      nth_rw 2 [hΩ_card] at hcongr_real
      rw [Nat.cast_pow, ← div_eq_mul_inv] at hcongr_real
      convert hcongr_real using 2
      exact Finset.sum_congr rfl fun _ _ ↦ by congr 1
    obtain ⟨_, _, _, happrox⟩ := isApproxKUnionClosed_iff.mp hℱ_closed
    have hpow_pos : (0 : ℝ) < (ℱ.card : ℝ) ^ k :=
      pow_pos (by exact_mod_cast (by omega : 0 < ℱ.card)) k
    have hgood_real :
        1 - ε ≤ ((Finset.univ.filter (fun ω : Ω ↦ B_set ω ∈ ℱ)).card : ℝ) / (ℱ.card : ℝ) ^ k := by
      rw [hgood_card]
      exact (le_div_iff₀ hpow_pos).mpr happrox
    have hsplit :
        ((Finset.univ.filter (fun ω : Ω ↦ B_set ω ∉ ℱ)).card : ℝ) / (ℱ.card : ℝ) ^ k +
          ((Finset.univ.filter (fun ω : Ω ↦ B_set ω ∈ ℱ)).card : ℝ) / (ℱ.card : ℝ) ^ k = 1 := by
      rw [← add_div, ← Nat.cast_add, hcomp_card, Nat.cast_pow, div_self hpow_pos.ne']
    rw [hmap_true]
    linarith
  have hup := pmfShannonEntropyReal_le_of_approx_support ℱ hcard hε0 hε1 p_B M hsupp hM hη
  have hlog_pos : 0 < Real.log (ℱ.card : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ℱ.card))
  have hk_real : 1 < (k : ℝ) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hα_pos : 0 < alphaParam k := alphaParam_pos hk_real
  let E : ℝ := k * ε + 2 * ε * Real.log (1 / ε) / Real.log (ℱ.card : ℝ)
  have hE0 : 0 ≤ E := by
    dsimp only [E]
    rcases hε0.eq_or_lt with rfl | hεpos
    · simp
    · have hlogε : 0 ≤ Real.log (1 / ε) :=
        Real.log_nonneg ((one_le_div hεpos).mpr (by linarith))
      positivity
  have hup_mul : pmfShannonEntropyReal p_B ≤ (1 + E) * Real.log (ℱ.card : ℝ) := by
    have hdiv : 2 * ε * Real.log (1 / ε) / Real.log (ℱ.card : ℝ) * Real.log (ℱ.card : ℝ) =
        2 * ε * Real.log (1 / ε) := div_mul_cancel₀ _ hlog_pos.ne'
    dsimp only [E]
    linarith
  have hcomb :
      (1 - ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ)) ^ ((k : ℝ) - 1) *
          Real.log (ℱ.card : ℝ) ≤
        alphaParam k * (1 + E) * Real.log (ℱ.card : ℝ) := by
    calc
      (1 - ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ)) ^ ((k : ℝ) - 1) *
          Real.log (ℱ.card : ℝ)
        ≤ alphaParam k * pmfShannonEntropyReal p_B := hlow
      _ ≤ alphaParam k * ((1 + E) * Real.log (ℱ.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hup_mul hα_pos.le
      _ = alphaParam k * (1 + E) * Real.log (ℱ.card : ℝ) := by ring
  have hineq :
      (1 - ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ)) ^ ((k : ℝ) - 1) ≤
        alphaParam k * (1 + E) :=
    (mul_le_mul_iff_left₀ hlog_pos).mp hcomb
  exact ⟨i, rpow_sub_one_final_ineq hk hE0 hineq⟩

/-! ### Element frequency lower bound for approximate $k$-union-closed families -/

/-- Element frequency lower bound for approximate `k`-union-closed set systems: if
`ℱ : Finset (Finset (Fin n))` is a nonempty `(1 - ε)`-approximate `k`-union-closed family with
`k ≥ 2`, `0 ≤ ε < 1 / 2`, and `ℱ ≠ {∅}`, then some element `i : Fin n` lies in at least an
`alphaParam k / (1 + alphaParam k) - yusterDelta k ε ℱ.card` fraction of the sets in `ℱ`. -/
theorem approxKUnionClosed_freq_ge {n k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {ℱ : Finset (Finset (Fin n))}
    (hℱ_ne : ℱ.Nonempty) (hℱ_not : ℱ ≠ {(∅ : Finset (Fin n))})
    (hℱ_closed : IsApproxKUnionClosed ℱ k (1 - ε)) :
    ∃ i : Fin n,
      alphaParam k / (1 + alphaParam k) - yusterDelta k ε ℱ.card ≤
        ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ) := by
  have hcard_pos : 1 ≤ ℱ.card := hℱ_ne.card_pos
  rcases Nat.eq_or_lt_of_le hcard_pos with hcard1 | hcard2
  · obtain ⟨A, hA⟩ := Finset.card_eq_one.mp hcard1.symm
    have hAne : A.Nonempty := by
      by_contra hA_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
      exact hℱ_not (hA_empty ▸ hA)
    obtain ⟨i, hiA⟩ := hAne
    refine ⟨i, ?_⟩
    have hfilt : ℱ.filter (fun B ↦ i ∈ B) = {A} := by
      rw [hA]
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hiA⟩⟩
    rw [yusterDelta_of_card_le_one k ε hcard1.symm.le, hfilt, Finset.card_singleton, ← hcard1,
      Nat.cast_one, div_one, sub_zero]
    have hk_real : 1 < (k : ℝ) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hα_pos : 0 < alphaParam k := alphaParam_pos hk_real
    exact ((div_le_one (by linarith)).mpr (by linarith))
  · obtain ⟨i, hi⟩ := approxKUnionClosed_freq_ge_of_two_le_card hk hε0 hε1 hcard2 hℱ_closed
    refine ⟨i, ?_⟩
    rcases hε0.eq_or_lt with rfl | hε_pos
    · have hk_sub_pos : 0 < (1 : ℝ) / ((k : ℝ) - 1) := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact one_div_pos.mpr (by linarith)
      simp only [mul_zero, zero_mul, zero_div, add_zero, Real.zero_rpow hk_sub_pos.ne'] at hi
      simpa [yusterDelta_zero_left] using hi
    · rwa [yusterDelta_eq_of_pos_of_two_le hε_pos hcard2]

/-- Unbranched element frequency lower bound for approximate `k`-union-closed set systems: in the
non-degenerate regime `0 < ε < 1 / 2` and `2 ≤ ℱ.card`, there exists `i : Fin n` with frequency at
least
`alphaParam k / (1 + alphaParam k) - (k * ε + 2 * ε * log (1 / ε) / log ℱ.card) ^ (1 / (k - 1))`.
-/
theorem approxKUnionClosed_freq_ge_of_pos_of_two_le_card {n k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {ℱ : Finset (Finset (Fin n))}
    (hcard : 2 ≤ ℱ.card) (hℱ_closed : IsApproxKUnionClosed ℱ k (1 - ε)) :
    ∃ i : Fin n,
      alphaParam k / (1 + alphaParam k) -
          (k * ε + 2 * ε * Real.log (1 / ε) / Real.log ℱ.card) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤
        ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ) :=
  approxKUnionClosed_freq_ge_of_two_le_card hk hε0.le hε1 hcard hℱ_closed

/-- Unbranched element frequency lower bound for approximate `k`-union-closed set systems on
`Fin n`, valid across the full parameter range `0 ≤ ε < 1 / 2` and `1 ≤ ℱ.card`. -/
theorem approxKUnionClosed_freq_ge_unbranched {n k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {ℱ : Finset (Finset (Fin n))}
    (hℱ_ne : ℱ.Nonempty) (hℱ_not : ℱ ≠ {(∅ : Finset (Fin n))})
    (hℱ_closed : IsApproxKUnionClosed ℱ k (1 - ε)) :
    ∃ i : Fin n,
      alphaParam k / (1 + alphaParam k) -
          ((k : ℝ) * ε + 2 * ε * Real.log (1 / ε) / Real.log (ℱ.card : ℝ)) ^
            ((1 : ℝ) / ((k : ℝ) - 1)) ≤
        ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ) := by
  obtain ⟨i, hi⟩ := approxKUnionClosed_freq_ge hk hε0 hε1 hℱ_ne hℱ_not hℱ_closed
  have hδ_le :
      yusterDelta k ε ℱ.card ≤
        ((k : ℝ) * ε + 2 * ε * Real.log (1 / ε) / Real.log (ℱ.card : ℝ)) ^
          ((1 : ℝ) / ((k : ℝ) - 1)) := by
    by_cases hdeg : ε = 0 ∨ ℱ.card ≤ 1
    · simp only [yusterDelta_def, hdeg, ↓reduceIte]
      refine Real.rpow_nonneg ?_ _
      rcases hdeg with rfl | hcard1
      · simp
      · rw [le_antisymm hcard1 hℱ_ne.card_pos, Nat.cast_one, Real.log_one, div_zero, add_zero]
        positivity
    · push Not at hdeg
      rw [yusterDelta_eq_of_pos_of_two_le (lt_of_le_of_ne hε0 (Ne.symm hdeg.1)) (by omega)]
  exact ⟨i, by linarith⟩

/-- Element frequency lower bound for approximate `k`-union-closed set systems over an
arbitrary finite-set ground type `α` with decidable equality. -/
theorem approxKUnionClosed_freq_ge_of_type {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    {ℱ : Finset (Finset α)} (hℱ_ne : ℱ.Nonempty) (hℱ_not : ℱ ≠ {(∅ : Finset α)})
    (hℱ_closed : IsApproxKUnionClosed ℱ k (1 - ε)) :
    ∃ i : α,
      alphaParam k / (1 + alphaParam k) -
          ((k : ℝ) * ε + 2 * ε * Real.log (1 / ε) / Real.log (ℱ.card : ℝ)) ^
            ((1 : ℝ) / ((k : ℝ) - 1)) ≤
        ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ) := by
  let S : Finset α := ℱ.biUnion id
  let e : S ≃ Fin S.card := S.equivFin
  let mapSet : Finset α → Finset (Fin S.card) :=
    fun A ↦ Finset.univ.filter (fun j : Fin S.card ↦ (e.symm j).1 ∈ A)
  have hmap_inj : ∀ {A B : Finset α}, A ⊆ S → B ⊆ S → mapSet A = mapSet B → A = B := by
    intro A B hAS hBS heq
    ext x
    constructor <;> intro hx
    · have hj : e ⟨x, hAS hx⟩ ∈ mapSet B := heq ▸ by simp [mapSet, hx]
      simpa [mapSet] using hj
    · have hj : e ⟨x, hBS hx⟩ ∈ mapSet A := heq.symm ▸ by simp [mapSet, hx]
      simpa [mapSet] using hj
  have hinj_on : Set.InjOn mapSet (ℱ : Set (Finset α)) := fun A hA B hB heq ↦
    hmap_inj (Finset.subset_biUnion_of_mem id hA) (Finset.subset_biUnion_of_mem id hB) heq
  let ℱ' : Finset (Finset (Fin S.card)) := ℱ.image mapSet
  have hℱ'_card : ℱ'.card = ℱ.card := Finset.card_image_of_injOn hinj_on
  have hℱ'_ne : ℱ'.Nonempty := hℱ_ne.image mapSet
  have hmap_empty : mapSet ∅ = ∅ := by ext j; simp [mapSet]
  have hℱ'_not : ℱ' ≠ {(∅ : Finset (Fin S.card))} := by
    intro hsingle
    apply hℱ_not
    refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hℱ_ne, fun A hA ↦ ?_⟩
    have hmem' : mapSet A ∈ ℱ' := Finset.mem_image_of_mem mapSet hA
    rw [hsingle, Finset.mem_singleton] at hmem'
    exact hmap_inj (Finset.subset_biUnion_of_mem id hA) (Finset.empty_subset S)
      (hmem'.trans hmap_empty.symm)
  have hmap_sup : ∀ f : Fin k → Finset α,
      Finset.univ.sup (fun r ↦ mapSet (f r)) = mapSet (Finset.univ.sup f) :=
    fun f ↦ by ext j; simp [mapSet, Finset.mem_sup]
  have hℱ'_closed : IsApproxKUnionClosed ℱ' k (1 - ε) := by
    obtain ⟨hk2, hc0, hc1, hle⟩ := isApproxKUnionClosed_iff.mp hℱ_closed
    refine isApproxKUnionClosed_iff.mpr ⟨hk2, hc0, hc1, ?_⟩
    rw [hℱ'_card]
    refine hle.trans (Nat.cast_le.mpr ?_)
    refine Finset.card_le_card_of_injOn
      (f := fun (g : Fin k → Finset α) (r : Fin k) ↦ mapSet (g r))
      (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hg ⊢
      refine ⟨fun r ↦ Finset.mem_image_of_mem mapSet (hg.1 r), ?_⟩
      rw [hmap_sup]
      exact Finset.mem_image_of_mem mapSet hg.2
    · rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hg₁ hg₂
      funext r
      exact hinj_on (hg₁.1 r) (hg₂.1 r) (congr_fun heq r)
  obtain ⟨j₀, hj₀⟩ :=
    approxKUnionClosed_freq_ge_unbranched hk hε0 hε1 hℱ'_ne hℱ'_not hℱ'_closed
  let x : α := (e.symm j₀).1
  have hfilt_eq : ℱ'.filter (fun B ↦ j₀ ∈ B) = (ℱ.filter (fun A ↦ x ∈ A)).image mapSet := by
    ext B
    simp only [ℱ', Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨A, hA, hB⟩, hjB⟩ ↦ ⟨A, ⟨hA, by simpa [mapSet, ← hB] using hjB⟩, hB⟩,
      fun ⟨A, ⟨hA, hxA⟩, hB⟩ ↦ ⟨⟨A, hA, hB⟩, by simpa [mapSet, ← hB] using hxA⟩⟩
  have hfilt_card : (ℱ'.filter (fun B ↦ j₀ ∈ B)).card = (ℱ.filter (fun A ↦ x ∈ A)).card :=
    hfilt_eq ▸ Finset.card_image_of_injOn (hinj_on.mono (Finset.filter_subset _ _))
  exact ⟨x, by rwa [hℱ'_card, hfilt_card] at hj₀⟩

/-! ### Non-degenerate intended-domain witnesses -/

/-- Non-degenerate intended-domain witness for `approxKUnionClosed_freq_ge_of_pos_of_two_le_card`
with `k = 3`, `n = 2`, `ℱ = {{0}, {1}, {0, 1}}`, and any `ε ∈ (0, 1 / 2)`. -/
theorem approxKUnionClosed_witness_three_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
    2 ≤ ℱ.card ∧
      IsApproxKUnionClosed ℱ 3 (1 - ε) ∧
      ∃ i : Fin 2,
        alphaParam 3 / (1 + alphaParam 3) -
            (3 * ε + 2 * ε * Real.log (1 / ε) / Real.log ℱ.card) ^ ((1 : ℝ) / ((3 : ℝ) - 1)) ≤
          ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ) := by
  let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
  have hcard : 2 ≤ ℱ.card := by decide
  have huc : ℱ.IsUnionClosed := by
    refine PaperLib.Finset.isUnionClosed_iff.mpr fun A hA B hB ↦ ?_
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> decide
  have h1 : IsApproxKUnionClosed ℱ 3 1 :=
    isApproxKUnionClosed_of_isUnionClosed (by decide : 2 ≤ 3) huc
  have hclosed : IsApproxKUnionClosed ℱ 3 (1 - ε) := by
    obtain ⟨hk3, _, _, hle⟩ := isApproxKUnionClosed_iff.mp h1
    refine isApproxKUnionClosed_iff.mpr ⟨hk3, by linarith, by linarith, ?_⟩
    calc
      (1 - ε) * (ℱ.card : ℝ) ^ 3 ≤ 1 * (ℱ.card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := hle
  exact ⟨hcard, hclosed,
    approxKUnionClosed_freq_ge_of_pos_of_two_le_card (by decide) hε0 hε1 hcard hclosed⟩

private lemma approx_three_of_subset_compl {α : Type*} [DecidableEq α]
    {ℱ 𝒢 : Finset (Finset α)} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hsub : ∀ A : Fin 3 → Finset α,
      (∀ j, A j ∈ ℱ) → Finset.univ.sup A ∉ ℱ → ∀ j, A j ∈ 𝒢)
    (hle : c * (ℱ.card : ℝ) ^ 3 ≤ ((ℱ.card ^ 3 - 𝒢.card ^ 3 : ℕ) : ℝ)) :
    IsApproxKUnionClosed ℱ 3 c := by
  refine isApproxKUnionClosed_iff.mpr ⟨by decide, hc0, hc1, ?_⟩
  have hbad_sub :
      (Fintype.piFinset fun _ : Fin 3 ↦ ℱ).filter (fun A ↦ Finset.univ.sup A ∉ ℱ) ⊆
        Fintype.piFinset fun _ : Fin 3 ↦ 𝒢 := by
    intro A hA
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hA
    rw [Fintype.mem_piFinset]
    exact hsub A hA.1 hA.2
  have hbad_card :
      ((Fintype.piFinset fun _ : Fin 3 ↦ ℱ).filter (fun A ↦ Finset.univ.sup A ∉ ℱ)).card ≤
        𝒢.card ^ 3 := by
    calc
      ((Fintype.piFinset fun _ : Fin 3 ↦ ℱ).filter (fun A ↦ Finset.univ.sup A ∉ ℱ)).card
        ≤ (Fintype.piFinset fun _ : Fin 3 ↦ 𝒢).card := Finset.card_le_card hbad_sub
      _ = 𝒢.card ^ 3 := Fintype.card_piFinset_const 𝒢 3
  have hsum_card :
      ((Fintype.piFinset fun _ : Fin 3 ↦ ℱ).filter (fun A ↦ Finset.univ.sup A ∈ ℱ)).card +
        ((Fintype.piFinset fun _ : Fin 3 ↦ ℱ).filter (fun A ↦ Finset.univ.sup A ∉ ℱ)).card =
          ℱ.card ^ 3 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Fintype.piFinset fun _ : Fin 3 ↦ ℱ)
      (fun A : Fin 3 → Finset α ↦ Finset.univ.sup A ∈ ℱ)
    rwa [Fintype.card_piFinset_const] at h
  have hgood_card :
      ℱ.card ^ 3 - 𝒢.card ^ 3 ≤
        ((Fintype.piFinset fun _ : Fin 3 ↦ ℱ).filter (fun A ↦ Finset.univ.sup A ∈ ℱ)).card := by
    omega
  have hgood_real :
      ((ℱ.card ^ 3 - 𝒢.card ^ 3 : ℕ) : ℝ) ≤
        (((Fintype.piFinset fun _ : Fin 3 ↦ ℱ).filter
          (fun A ↦ Finset.univ.sup A ∈ ℱ)).card : ℝ) := by
    exact_mod_cast hgood_card
  exact hle.trans hgood_real

private lemma witness_five_approx :
    let ℱ : Finset (Finset (Fin 3)) := {{0}, {1}, {0, 2}, {1, 2}, {0, 1, 2}}
    2 ≤ ℱ.card ∧ ¬ ℱ.IsUnionClosed ∧ IsApproxKUnionClosed ℱ 3 (1 - (1 / 10 : ℝ)) := by
  let ℱ : Finset (Finset (Fin 3)) := {{0}, {1}, {0, 2}, {1, 2}, {0, 1, 2}}
  have hcard5 : ℱ.card = 5 := by decide
  have hcard : 2 ≤ ℱ.card := by omega
  have hnot_uc : ¬ ℱ.IsUnionClosed := by
    intro huc
    have h01 : ({0} ∪ {1} : Finset (Fin 3)) ∈ ℱ := huc (by decide) (by decide)
    have hnot : ({0} ∪ {1} : Finset (Fin 3)) ∉ ℱ := by decide
    exact hnot h01
  let 𝒢 : Finset (Finset (Fin 3)) := {{0}, {1}}
  have h𝒢2 : 𝒢.card = 2 := by decide
  have hsub : ∀ A : Fin 3 → Finset (Fin 3),
      (∀ j, A j ∈ ℱ) → Finset.univ.sup A ∉ ℱ → ∀ j, A j ∈ 𝒢 := by
    intro A hA1 hA2 j
    by_contra hnot𝒢
    have h2 : (2 : Fin 3) ∈ A j := by
      have hj := hA1 j
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at hnot𝒢 ⊢
      · exact absurd (by decide : ({0} : Finset (Fin 3)) ∈ 𝒢) hnot𝒢
      · exact absurd (by decide : ({1} : Finset (Fin 3)) ∈ 𝒢) hnot𝒢
      · decide
      · decide
      · decide
    have h2_sup : (2 : Fin 3) ∈ Finset.univ.sup A :=
      Finset.mem_sup.mpr ⟨j, Finset.mem_univ j, h2⟩
    have hsup_mem : Finset.univ.sup A ∈ ℱ := by
      by_cases h0 : (0 : Fin 3) ∈ Finset.univ.sup A <;>
          by_cases h1 : (1 : Fin 3) ∈ Finset.univ.sup A
      · have heq : Finset.univ.sup A = ({0, 1, 2} : Finset (Fin 3)) := by
          ext x
          fin_cases x <;> simp [h0, h1, h2_sup]
        rw [heq]
        decide
      · have heq : Finset.univ.sup A = ({0, 2} : Finset (Fin 3)) := by
          ext x
          fin_cases x <;> simp [h0, h1, h2_sup]
        rw [heq]
        decide
      · have heq : Finset.univ.sup A = ({1, 2} : Finset (Fin 3)) := by
          ext x
          fin_cases x <;> simp [h0, h1, h2_sup]
        rw [heq]
        decide
      · exfalso
        have h0_mem : A 0 ∈ ℱ := hA1 0
        have h0_sub : A 0 ⊆ Finset.univ.sup A := Finset.le_sup (Finset.mem_univ 0)
        simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at h0_mem
        rcases h0_mem with hA0 | hA0 | hA0 | hA0 | hA0 <;> rw [hA0] at h0_sub
        · exact h0 (h0_sub (by decide))
        · exact h1 (h0_sub (by decide))
        · exact h0 (h0_sub (by decide))
        · exact h1 (h0_sub (by decide))
        · exact h0 (h0_sub (by decide))
    exact hA2 hsup_mem
  have hclosed : IsApproxKUnionClosed ℱ 3 (1 - (1 / 10 : ℝ)) := by
    refine approx_three_of_subset_compl (by norm_num) (by norm_num) hsub ?_
    rw [hcard5, h𝒢2]
    norm_num
  exact ⟨hcard, hnot_uc, hclosed⟩

/-- Genuine strictly approximate witness (`¬ ℱ.IsUnionClosed`) with `k = 3`, `n = 3`,
`ℱ = {{0}, {1}, {0, 2}, {1, 2}, {0, 1, 2}}`, and `ε = 1 / 10`. -/
theorem approxKUnionClosed_witness_not_isUnionClosed :
    let ℱ : Finset (Finset (Fin 3)) := {{0}, {1}, {0, 2}, {1, 2}, {0, 1, 2}}
    2 ≤ ℱ.card ∧ ¬ ℱ.IsUnionClosed ∧ IsApproxKUnionClosed ℱ 3 (1 - (1 / 10 : ℝ)) ∧
      ∃ i : Fin 3,
        alphaParam 3 / (1 + alphaParam 3) -
            ((3 : ℕ) * (1 / 10 : ℝ) +
              2 * (1 / 10 : ℝ) * Real.log (1 / (1 / 10 : ℝ)) / Real.log ℱ.card) ^
                ((1 : ℝ) / (((3 : ℕ) : ℝ) - 1)) ≤
          ((ℱ.filter (fun A ↦ i ∈ A)).card : ℝ) / (ℱ.card : ℝ) := by
  obtain ⟨hcard, hnot_uc, hclosed⟩ := witness_five_approx
  exact ⟨hcard, hnot_uc, hclosed,
    approxKUnionClosed_freq_ge_of_pos_of_two_le_card (by decide) (by norm_num) (by norm_num)
      hcard hclosed⟩

end Papers.arxiv_2601_19327
