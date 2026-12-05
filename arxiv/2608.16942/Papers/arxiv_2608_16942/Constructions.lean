module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "On the Cauchy-Hamel
   Continuity of Real Functions", arXiv:2608.16942v2, https://arxiv.org/abs/2608.16942v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2608_16942.Characterizing
public import Papers.arxiv_2608_16942.Defs
public import Papers.arxiv_2608_16942.LineWellOrder

import PaperLib.Analysis.Real.CauchyFunctional
import PaperLib.Analysis.Real.OpenInterval
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Denumerable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Constructions: Non-Extendable Maps, Nowhere $\mathbb{Q}$-Cont. Maps, and Hamel Max-Coordinate

This module formalizes Sections 1–3 of the separation constructions from Gabriel Istrate's paper
*"On the Cauchy-Hamel Continuity of Real Functions"* (`arXiv:2608.16942`, `s04_constructions.tex`):

1. **Non-extendable continuous functions on `ℚ`** (`s04_constructions.tex`):
   rational-limit obstruction lemma (`tendsto_rat_of_continuousAt_ext`), Lagrange interpolation +
   Weierstrass oscillatory series construction (`exists_continuous_rat_ext_not_continuousOn_Ioo`).
2. **Strong separation of $\tau_{\mathbb{Q}}$ and $\tau_{\mathcal{H}}$ from $\mathbb{Q}$-cont.**:
   transfinite recursion along the well-ordering of rational affine lines yielding a
   $\tau_{\mathbb{Q}}$-continuous function that is nowhere $\mathbb{Q}$-continuous
   (`exists_isTauQContinuous_not_isQContinuousAt`), and a Hamel-coordinate indicator witnessing a
   $\tau_{\mathcal{H}}$-continuous function that is nowhere $\mathbb{Q}$-continuous
   (`exists_isTauHContinuous_not_isQContinuousAt`).
3. **Incomparability of bilateral $\mathbb{Q}$-continuity with $\tau_{\mathcal{H}}$-continuity**:
   the Hamel max-coordinate function (`hamelMaxCoord`), its bilateral $\mathbb{Q}$-continuity
   (`hamelMaxCoord_isBilaterallyQContinuous`), and its failure to be $\tau_{\mathcal{H}}$-continuous
   at `0` (`not_continuousAt_tauH_zero_hamelMaxCoord`,
   `exists_isBilaterallyQContinuous_not_continuousAt_tauH_zero`).

## Main declarations

* `tendsto_rat_of_continuousAt_ext`, `tendsto_nhdsWithin_rat_of_continuousAt_ext`,
  `exists_continuous_rat_ext_not_continuousOn_Ioo`.
* `exists_isTauQContinuous_not_isQContinuousAt`, `exists_isTauHContinuous_not_isQContinuousAt`.
* `hamelMaxCoord`, `hamelMaxCoord_zero`, `hamelMaxCoord_eq_sup'`, `hamelMaxCoord_basis_mul`,
  `hamelMaxCoord_isBilaterallyQContinuous`, `not_continuousAt_tauH_zero_hamelMaxCoord`,
  `exists_isBilaterallyQContinuous_not_continuousAt_tauH_zero`.

## Source correspondence

* `s04_constructions.tex`:
  - `\label{lemma:extension}`: `tendsto_rat_of_continuousAt_ext`,
    `tendsto_nhdsWithin_rat_of_continuousAt_ext`.
  - `\label{thm:cons2}` & `\label{thm:5.5}`: `exists_continuous_rat_ext_not_continuousOn_Ioo`.
  - `\label{thm:tauQ-nowhere-Q}`: `exists_isTauQContinuous_not_isQContinuousAt`.
  - `\label{thm:5.10}`: `exists_isTauHContinuous_not_isQContinuousAt`.
  - `\label{thm:5.7}` & `\label{lem:5.8}`: `hamelMaxCoord`,
    `hamelMaxCoord_isBilaterallyQContinuous`, `not_continuousAt_tauH_zero_hamelMaxCoord`,
    `exists_isBilaterallyQContinuous_not_continuousAt_tauH_zero`.

-/

@[expose] public section

namespace Papers.arxiv_2608_16942

open Filter Function Metric Set TopologicalSpace
open scoped Cardinal Topology

/-! ### 1. Continuous Functions on `ℚ` Not Continuously Extendable to Any Interval -/

section RatExtensionConstruction

/-- If `F : ℝ → ℝ` extends `g : ℚ → ℝ` and is continuous at `x : ℝ`, then `g (q n) → F x`
for every rational sequence `(q n)` with `(q n : ℝ) → x`. -/
theorem tendsto_rat_of_continuousAt_ext {g : ℚ → ℝ} {F : ℝ → ℝ}
    (hFext : ∀ q : ℚ, F (q : ℝ) = g q) {x : ℝ} (hFc : ContinuousAt F x)
    {q : ℕ → ℚ} (hq : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n ↦ g (q n)) atTop (𝓝 (F x)) := by
  have hlim : Tendsto (fun n ↦ F (q n : ℝ)) atTop (𝓝 (F x)) := hFc.tendsto.comp hq
  simpa only [hFext] using hlim

/-- Filter formulation of the rational-limit obstruction: if `F : ℝ → ℝ` extends `g : ℚ → ℝ` and
is continuous at `x : ℝ`, then `q ↦ g q` converges to `F x` as `(q : ℝ)` approaches `x`. -/
theorem tendsto_nhdsWithin_rat_of_continuousAt_ext {g : ℚ → ℝ} {F : ℝ → ℝ}
    (hFext : ∀ q : ℚ, F (q : ℝ) = g q) {x : ℝ} (hFc : ContinuousAt F x) :
    Tendsto g (comap ((↑) : ℚ → ℝ) (𝓝 x)) (𝓝 (F x)) := by
  have hcomp : Tendsto (fun q : ℚ ↦ F (q : ℝ)) (comap ((↑) : ℚ → ℝ) (𝓝 x)) (𝓝 (F x)) :=
    hFc.tendsto.comp tendsto_comap
  simpa only [hFext] using hcomp

private noncomputable def ratEnum : ℕ → ℚ := fun k ↦ (Denumerable.eqv ℚ).symm k

private lemma ratEnum_surjective : Function.Surjective ratEnum :=
  (Denumerable.eqv ℚ).symm.surjective

private noncomputable def denseIrratSeq (j : ℕ) : ℝ :=
  (ratEnum (Nat.unpair j).1 : ℝ) + √2 / ((Nat.unpair j).2 + 1 : ℝ)

private lemma denseIrratSeq_irrational (j : ℕ) : Irrational (denseIrratSeq j) := by
  dsimp [denseIrratSeq]
  have hr : Irrational (√2 / ((Nat.unpair j).2 + 1 : ℝ)) := by
    have hq : (Nat.unpair j).2 + 1 ≠ 0 := Nat.succ_ne_zero _
    simpa [Nat.cast_add, Nat.cast_one] using irrational_sqrt_two.div_natCast hq
  exact hr.ratCast_add (ratEnum (Nat.unpair j).1)

private lemma denseIrratSeq_notMem_rat (j : ℕ) (q : ℚ) : (q : ℝ) ≠ denseIrratSeq j := by
  intro h
  exact (denseIrratSeq_irrational j).ne_rat q h.symm

private lemma denseIrratSeq_injective : Function.Injective denseIrratSeq := by
  intro i j hij
  dsimp [denseIrratSeq] at hij
  set p := Nat.unpair i
  set q := Nat.unpair j
  have hdiff : ((ratEnum p.1 - ratEnum q.1 : ℚ) : ℝ) =
      ((1 / ((q.2 : ℚ) + 1) - 1 / ((p.2 : ℚ) + 1) : ℚ) : ℝ) * √2 := by
    have hrew : (1 / ((q.2 : ℝ) + 1) - 1 / ((p.2 : ℝ) + 1)) * √2 =
        √2 / ((q.2 : ℝ) + 1) - √2 / ((p.2 : ℝ) + 1) := by ring
    push_cast
    rw [hrew]
    linarith [hij]
  have hm : (1 / ((q.2 : ℚ) + 1) - 1 / ((p.2 : ℚ) + 1) : ℚ) = 0 := by
    by_contra hne
    apply irrational_sqrt_two
    refine ⟨(ratEnum p.1 - ratEnum q.1) / (1 / ((q.2 : ℚ) + 1) - 1 / ((p.2 : ℚ) + 1)), ?_⟩
    have hneR : ((1 / ((q.2 : ℚ) + 1) - 1 / ((p.2 : ℚ) + 1) : ℚ) : ℝ) ≠ 0 :=
      Rat.cast_ne_zero.mpr hne
    have hnumR : (1 / ((q.2 : ℝ) + 1) - 1 / ((p.2 : ℝ) + 1)) ≠ 0 := by
      simpa using hneR
    push_cast
    rw [div_eq_iff hnumR]
    simpa [mul_comm] using hdiff
  have hm2 : q.2 = p.2 := by
    have hqeq : (1 / ((q.2 : ℚ) + 1) : ℚ) = 1 / ((p.2 : ℚ) + 1) := sub_eq_zero.mp hm
    simp only [one_div] at hqeq
    have hinv : ((q.2 : ℚ) + 1) = ((p.2 : ℚ) + 1) := by
      calc
        ((q.2 : ℚ) + 1) = (((q.2 : ℚ) + 1)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (((p.2 : ℚ) + 1)⁻¹)⁻¹ := congrArg Inv.inv hqeq
        _ = ((p.2 : ℚ) + 1) := inv_inv _
    exact Nat.cast_injective (add_right_cancel hinv)
  have hr1 : ratEnum p.1 = ratEnum q.1 := by
    have h0 : ((ratEnum p.1 - ratEnum q.1 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by
      rw [hdiff, hm, Rat.cast_zero, zero_mul]
    exact sub_eq_zero.mp (Rat.cast_injective h0)
  have hp1 : p.1 = q.1 := (Denumerable.eqv ℚ).symm.injective hr1
  have hpq : p = q := Prod.ext hp1 hm2.symm
  rw [← Nat.pair_unpair i, ← Nat.pair_unpair j]
  exact congrArg (fun x : ℕ × ℕ ↦ Nat.pair x.1 x.2) hpq

private lemma denseIrratSeq_denseRange : DenseRange denseIrratSeq := by
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨q, hqx, hq2⟩ := exists_rat_btwn (show x < x + r / 2 by linarith)
  obtain ⟨k, hk⟩ := ratEnum_surjective q
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < r / (2 * √2) by positivity)
  let j : ℕ := Nat.pair k m
  refine ⟨j, ?_⟩
  have hsqrt_pos : 0 < √2 := by positivity
  have hm' : √2 / ((m : ℝ) + 1) < r / 2 := by
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) < r / (2 * √2) := by simpa [one_div] using hm
    calc
      √2 / ((m : ℝ) + 1) = √2 * (1 / ((m : ℝ) + 1)) := by ring
      _ < √2 * (r / (2 * √2)) := mul_lt_mul_of_pos_left h1 hsqrt_pos
      _ = r / 2 := by field_simp [hsqrt_pos.ne']
  have hj_eq : denseIrratSeq j = (q : ℝ) + √2 / ((m : ℝ) + 1) := by
    dsimp [denseIrratSeq, j]
    rw [Nat.unpair_pair, hk]
  rw [Real.dist_eq, hj_eq, abs_sub_lt_iff]
  have hnonneg : 0 ≤ √2 / ((m : ℝ) + 1) := by positivity
  exact ⟨by linarith, by linarith⟩

private noncomputable def oscSeries (x : ℝ) : ℝ :=
  ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * Real.sin (1 / (x - denseIrratSeq m))

private lemma oscSeries_term_bound (m : ℕ) (x : ℝ) :
    ‖(1 / 2 : ℝ) ^ (m + 1) * Real.sin (1 / (x - denseIrratSeq m))‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma summable_half_pow : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) :=
  summable_geometric_two.comp_injective Nat.succ_injective

private lemma oscSeries_summable (x : ℝ) :
    Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) * Real.sin (1 / (x - denseIrratSeq m))) :=
  Summable.of_norm_bounded summable_half_pow (fun m ↦ oscSeries_term_bound m x)

private lemma oscSeries_continuous_on_rat :
    Continuous (fun q : ℚ ↦ oscSeries (q : ℝ)) := by
  refine continuous_tsum (fun m ↦ ?_) summable_half_pow (fun m q ↦ oscSeries_term_bound m (q : ℝ))
  refine continuous_const.mul (Real.continuous_sin.comp (continuous_const.div ?_ fun q ↦ ?_))
  · exact Rat.continuous_coe_real.sub continuous_const
  · exact sub_ne_zero.mpr (denseIrratSeq_notMem_rat m q)

private lemma continuousAt_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have hf_s : ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hf_a : ContinuousAt (f a) x := hf a (Finset.mem_insert_self a s)
    exact (hf_a.add hf_s).congr (Filter.Eventually.of_forall fun y ↦ by
      change f a y + ∑ i ∈ s, f i y = ∑ i ∈ insert a s, f i y
      rw [Finset.sum_insert ha])

private lemma oscSeries_tail_continuousAt (j : ℕ) :
    ContinuousAt
      (fun x : ℝ ↦ ∑' m : ℕ,
        if m = j then 0 else (1 / 2 : ℝ) ^ (m + 1) * Real.sin (1 / (x - denseIrratSeq m)))
      (denseIrratSeq j) := by
  let f : ℕ → ℝ → ℝ := fun m x ↦
    if m = j then 0 else (1 / 2 : ℝ) ^ (m + 1) * Real.sin (1 / (x - denseIrratSeq m))
  have hbound : ∀ m x, ‖f m x‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := fun m x ↦ by
    dsimp [f]
    split_ifs
    · norm_num
    · exact oscSeries_term_bound m x
  have htend_unif : TendstoUniformly (fun t : Finset ℕ ↦ fun x ↦ ∑ m ∈ t, f m x)
      (fun x ↦ ∑' m, f m x) atTop :=
    tendstoUniformly_tsum summable_half_pow hbound
  have hterm_cont : ∀ m : ℕ, ContinuousAt (f m) (denseIrratSeq j) := by
    intro m
    by_cases hmj : m = j
    · subst hmj
      have heq : f m = fun _ ↦ 0 := funext fun _ ↦ by simp [f]
      rw [heq]
      exact continuousAt_const
    · have hsub_ne : denseIrratSeq j - denseIrratSeq m ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hmj (denseIrratSeq_injective h).symm)
      have hcont : ContinuousAt
          (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m + 1) * Real.sin (1 / (x - denseIrratSeq m)))
          (denseIrratSeq j) :=
        continuousAt_const.mul
          (Real.continuous_sin.continuousAt.comp
            (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hsub_ne))
      have heq : f m = fun x : ℝ ↦ (1 / 2 : ℝ) ^ (m + 1) * Real.sin (1 / (x - denseIrratSeq m)) :=
        funext fun _ ↦ by simp [f, hmj]
      rw [heq]
      exact hcont
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu ↦ ?_
  obtain ⟨t, ht⟩ := (htend_unif u hu).exists
  refine ⟨Set.univ, univ_mem, fun x ↦ ∑ m ∈ t, f m x,
    continuousAt_finset_sum_fun t fun m _ ↦ hterm_cont m, fun y _ ↦ ?_⟩
  change (∑' m : ℕ, f m y, ∑ m ∈ t, f m y) ∈ u
  exact ht y

private lemma oscSeries_split (j : ℕ) (x : ℝ) :
    oscSeries x =
      (1 / 2 : ℝ) ^ (j + 1) * Real.sin (1 / (x - denseIrratSeq j)) +
        ∑' m : ℕ,
          if m = j then 0 else (1 / 2 : ℝ) ^ (m + 1) * Real.sin (1 / (x - denseIrratSeq m)) := by
  simpa [oscSeries] using (oscSeries_summable x).tsum_eq_add_tsum_ite j

private lemma exists_rat_seq_sin_inv_eq (c s : ℝ) :
    ∃ q : ℕ → ℚ, Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 c) ∧
      Tendsto (fun n ↦ Real.sin (1 / ((q n : ℝ) - c))) atTop (𝓝 (Real.sin s)) := by
  obtain ⟨N₀, _⟩ := exists_nat_gt (|s| / (2 * Real.pi) + 2)
  let A (n : ℕ) : ℝ := s + ((n + N₀ : ℕ) : ℝ) * (2 * Real.pi)
  have hden_pos : ∀ n : ℕ, 0 < A n := by
    intro n
    dsimp [A]
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlt : |s| / (2 * Real.pi) < ((n + N₀ : ℕ) : ℝ) := by
      have : (N₀ : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ n
      linarith
    have hmul : |s| < ((n + N₀ : ℕ) : ℝ) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp hlt
    linarith [neg_abs_le s]
  have hpair : ∀ n : ℕ, ∃ q : ℚ,
      |(q : ℝ) - c| < 1 / A n ∧ |1 / ((q : ℝ) - c) - A n| < 1 / ((n : ℝ) + 1) := by
    intro n
    have hA_pos : 0 < A n := hden_pos n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let lo : ℝ := c + 1 / (A n + ε)
    let hi : ℝ := c + 1 / A n
    have hlo_hi : lo < hi := by
      dsimp [lo, hi]
      have hdiv : 1 / (A n + ε) < 1 / A n := one_div_lt_one_div_of_lt hA_pos (by linarith)
      linarith
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_hi
    have hq_diff_pos : 0 < (q : ℝ) - c := by
      have h1 : (0 : ℝ) < 1 / (A n + ε) := by positivity
      dsimp [lo] at hq_lo
      linarith
    have hq_diff_lt : (q : ℝ) - c < 1 / A n := by dsimp [hi] at hq_hi; linarith
    have hinv_lo : A n < 1 / ((q : ℝ) - c) := by
      simpa using one_div_lt_one_div_of_lt hq_diff_pos hq_diff_lt
    have hinv_hi : 1 / ((q : ℝ) - c) < A n + ε := by
      have h1 : 1 / (A n + ε) < (q : ℝ) - c := by dsimp [lo] at hq_lo; linarith
      simpa using one_div_lt_one_div_of_lt (by positivity) h1
    refine ⟨q, ?_, ?_⟩
    · rw [abs_of_pos hq_diff_pos]
      exact hq_diff_lt
    · rw [abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
  choose q hq_dist hq_inv using hpair
  have hA_atTop : Tendsto A atTop atTop := by
    dsimp [A]
    have hnat : Tendsto (fun n : ℕ ↦ ((n + N₀ : ℕ) : ℝ)) atTop atTop := by
      have hcast : (fun n : ℕ ↦ ((n + N₀ : ℕ) : ℝ)) = fun n : ℕ ↦ (n : ℝ) + (N₀ : ℝ) := by
        ext n; push_cast; rfl
      rw [hcast]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.add_atTop (hnat.atTop_mul_const (by positivity : 0 < 2 * Real.pi))
  have hinvA_tend : Tendsto (fun n ↦ 1 / A n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hA_atTop
  have hq_tend : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hinvA_tend) δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hAn : 1 / A n < δ := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr (hden_pos n))] at h1
      exact h1
    rw [Real.dist_eq]
    exact (hq_dist n).trans hAn
  have hsin_tend : Tendsto (fun n ↦ Real.sin (1 / ((q n : ℝ) - c))) atTop (𝓝 (Real.sin s)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsin_per : Real.sin (A n) = Real.sin s := by
      dsimp [A]
      rw [show (((n + N₀ : ℕ) : ℝ)) * (2 * Real.pi) = (((n + N₀ : ℤ) : ℝ)) * (2 * Real.pi) by
        push_cast; rfl]
      exact Real.sin_add_int_mul_two_pi s (n + N₀ : ℤ)
    have hle_lip : |Real.sin (1 / ((q n : ℝ) - c)) - Real.sin s| ≤
        |1 / ((q n : ℝ) - c) - A n| := by
      rw [← hsin_per]
      exact Real.abs_sin_sub_sin_le _ _
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    rw [Real.dist_eq]
    exact hle_lip.trans_lt ((hq_inv n).trans (h1.trans_lt (by simpa [one_div] using hN)))
  exact ⟨q, hq_tend, hsin_tend⟩

/-- Given any finite subset `A ⊆ ℚ` and arbitrary values `f : A → ℝ`, there exists a continuous
function `g : ℚ → ℝ` extending `f` such that no extension `F : ℝ → ℝ` of `g` is continuous on any
nondegenerate open interval. -/
theorem exists_continuous_rat_ext_not_continuousOn_Ioo (A : Set ℚ) (hA : A.Finite) (f : A → ℝ) :
    ∃ g : ℚ → ℝ, Continuous g ∧ (∀ a (ha : a ∈ A), g a = f ⟨a, ha⟩) ∧
      ∀ F : ℝ → ℝ, (∀ q : ℚ, F (q : ℝ) = g q) → ∀ a b : ℝ, a < b →
        ¬ ContinuousOn F (Set.Ioo a b) := by
  classical
  let P : Polynomial ℝ := ∏ a ∈ hA.toFinset, (Polynomial.X - Polynomial.C (a : ℝ))
  let g₀ : Polynomial ℝ :=
    Lagrange.interpolate hA.toFinset ((↑) : ℚ → ℝ) (fun a ↦ if ha : a ∈ A then f ⟨a, ha⟩ else 0)
  let g : ℚ → ℝ := fun q ↦ g₀.eval (q : ℝ) + P.eval (q : ℝ) * oscSeries (q : ℝ)
  refine ⟨g, ?_, ?_, ?_⟩
  · have hqcont : Continuous ((↑) : ℚ → ℝ) := Rat.continuous_coe_real
    exact (g₀.continuous.comp hqcont).add
      ((P.continuous.comp hqcont).mul oscSeries_continuous_on_rat)
  · intro a ha
    have ha_fin : a ∈ hA.toFinset := hA.mem_toFinset.mpr ha
    have hg₀ : g₀.eval (a : ℝ) = f ⟨a, ha⟩ := by
      have hinj : Set.InjOn ((↑) : ℚ → ℝ) ↑hA.toFinset := fun _ _ _ _ h ↦ Rat.cast_injective h
      have h1 := Lagrange.eval_interpolate_at_node
        (fun x ↦ if hx : x ∈ A then f ⟨x, hx⟩ else 0) hinj ha_fin
      simpa [g₀, ha] using h1
    have hP : P.eval (a : ℝ) = 0 := by
      dsimp [P]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero ha_fin (by simp)
    simp [g, hg₀, hP]
  · intro F hFext a b hab hFc
    obtain ⟨j, hjIoo⟩ := denseIrratSeq_denseRange.exists_mem_open isOpen_Ioo
      (Set.nonempty_Ioo.mpr hab)
    have hFc_at : ContinuousAt F (denseIrratSeq j) := hFc.continuousAt (isOpen_Ioo.mem_nhds hjIoo)
    have hP_ne : P.eval (denseIrratSeq j) ≠ 0 := by
      have hne : (∏ a ∈ hA.toFinset,
          (Polynomial.X - Polynomial.C (a : ℝ)).eval (denseIrratSeq j)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro q _
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr (fun h ↦ denseIrratSeq_notMem_rat j q h.symm)
      simpa [P, Polynomial.eval_prod] using hne
    obtain ⟨q₁, hq₁_tend, hq₁_sin⟩ := exists_rat_seq_sin_inv_eq (denseIrratSeq j) (Real.pi / 2)
    obtain ⟨q₂, hq₂_tend, hq₂_sin⟩ := exists_rat_seq_sin_inv_eq (denseIrratSeq j) (-(Real.pi / 2))
    let tail : ℝ → ℝ := fun x ↦
      ∑' m : ℕ, if m = j then 0 else (1 / 2 : ℝ) ^ (m + 1) * Real.sin (1 / (x - denseIrratSeq m))
    have htail_cont : ContinuousAt tail (denseIrratSeq j) := oscSeries_tail_continuousAt j
    let L : ℝ := tail (denseIrratSeq j)
    have hg_eq : ∀ q : ℚ, g q = g₀.eval (q : ℝ) +
        P.eval (q : ℝ) * ((1 / 2 : ℝ) ^ (j + 1) * Real.sin (1 / ((q : ℝ) - denseIrratSeq j)) +
          tail (q : ℝ)) := by
      intro q
      dsimp [g, tail]
      rw [oscSeries_split j (q : ℝ)]
    have hg₁ : Tendsto (fun n ↦ g (q₁ n)) atTop
        (𝓝 (g₀.eval (denseIrratSeq j) +
          P.eval (denseIrratSeq j) * ((1 / 2 : ℝ) ^ (j + 1) * 1 + L))) := by
      have hg₀_l : Tendsto (fun n ↦ g₀.eval (q₁ n : ℝ)) atTop (𝓝 (g₀.eval (denseIrratSeq j))) :=
        g₀.continuous.continuousAt.tendsto.comp hq₁_tend
      have hP_l : Tendsto (fun n ↦ P.eval (q₁ n : ℝ)) atTop (𝓝 (P.eval (denseIrratSeq j))) :=
        P.continuous.continuousAt.tendsto.comp hq₁_tend
      have htail_l : Tendsto (fun n ↦ tail (q₁ n : ℝ)) atTop (𝓝 L) :=
        htail_cont.tendsto.comp hq₁_tend
      have hsin_l :
          Tendsto (fun n ↦ Real.sin (1 / ((q₁ n : ℝ) - denseIrratSeq j))) atTop (𝓝 1) := by
        simpa [Real.sin_pi_div_two] using hq₁_sin
      have hhc : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 ((1 / 2 : ℝ) ^ (j + 1))) :=
        tendsto_const_nhds
      have hsum : Tendsto (fun n ↦ g₀.eval (q₁ n : ℝ) +
          P.eval (q₁ n : ℝ) * ((1 / 2 : ℝ) ^ (j + 1) *
            Real.sin (1 / ((q₁ n : ℝ) - denseIrratSeq j)) + tail (q₁ n : ℝ))) atTop
          (𝓝 (g₀.eval (denseIrratSeq j) +
            P.eval (denseIrratSeq j) * ((1 / 2 : ℝ) ^ (j + 1) * 1 + L))) :=
        hg₀_l.add (hP_l.mul ((hhc.mul hsin_l).add htail_l))
      exact hsum.congr fun n ↦ (hg_eq (q₁ n)).symm
    have hg₂ : Tendsto (fun n ↦ g (q₂ n)) atTop
        (𝓝 (g₀.eval (denseIrratSeq j) +
          P.eval (denseIrratSeq j) * ((1 / 2 : ℝ) ^ (j + 1) * (-1) + L))) := by
      have hg₀_l : Tendsto (fun n ↦ g₀.eval (q₂ n : ℝ)) atTop (𝓝 (g₀.eval (denseIrratSeq j))) :=
        g₀.continuous.continuousAt.tendsto.comp hq₂_tend
      have hP_l : Tendsto (fun n ↦ P.eval (q₂ n : ℝ)) atTop (𝓝 (P.eval (denseIrratSeq j))) :=
        P.continuous.continuousAt.tendsto.comp hq₂_tend
      have htail_l : Tendsto (fun n ↦ tail (q₂ n : ℝ)) atTop (𝓝 L) :=
        htail_cont.tendsto.comp hq₂_tend
      have hsin_l :
          Tendsto (fun n ↦ Real.sin (1 / ((q₂ n : ℝ) - denseIrratSeq j))) atTop (𝓝 (-1)) := by
        simpa [Real.sin_neg, Real.sin_pi_div_two] using hq₂_sin
      have hhc : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 ((1 / 2 : ℝ) ^ (j + 1))) :=
        tendsto_const_nhds
      have hsum : Tendsto (fun n ↦ g₀.eval (q₂ n : ℝ) +
          P.eval (q₂ n : ℝ) * ((1 / 2 : ℝ) ^ (j + 1) *
            Real.sin (1 / ((q₂ n : ℝ) - denseIrratSeq j)) + tail (q₂ n : ℝ))) atTop
          (𝓝 (g₀.eval (denseIrratSeq j) +
            P.eval (denseIrratSeq j) * ((1 / 2 : ℝ) ^ (j + 1) * (-1) + L))) :=
        hg₀_l.add (hP_l.mul ((hhc.mul hsin_l).add htail_l))
      exact hsum.congr fun n ↦ (hg_eq (q₂ n)).symm
    have hF₁ := tendsto_rat_of_continuousAt_ext hFext hFc_at hq₁_tend
    have hF₂ := tendsto_rat_of_continuousAt_ext hFext hFc_at hq₂_tend
    have heq₁ := tendsto_nhds_unique hF₁ hg₁
    have heq₂ := tendsto_nhds_unique hF₂ hg₂
    have hpow_ne : (1 / 2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    have hdiff : P.eval (denseIrratSeq j) * (2 * (1 / 2 : ℝ) ^ (j + 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hP0 | h2pow
    · exact hP_ne hP0
    · exact mul_ne_zero two_ne_zero hpow_ne h2pow

end RatExtensionConstruction

/-! ### 2. Nowhere $\mathbb{Q}$-Continuous $\tau_{\mathbb{Q}}$ and $\tau_{\mathcal{H}}$ Maps -/

section NowhereQContinuous

/-- **Strong separation between $\tau_{\mathbb{Q}}$-continuity and $\mathbb{Q}$-continuity**
(`\label{thm:tauQ-nowhere-Q}`): there exists a $\tau_{\mathbb{Q}}$-continuous function
`f : ℝ → ℝ` that is $\mathbb{Q}$-continuous at no point of `ℝ` (indeed not right-$\mathbb{Q}$-
continuous at any point). -/
theorem exists_isTauQContinuous_not_isQContinuousAt :
    ∃ f : ℝ → ℝ, IsTauQContinuous f ∧ ∀ x : ℝ, ¬ IsQContinuousAt f x := by
  classical
  let I : Type := (𝔠 : Cardinal.{0}).ord.ToType
  obtain ⟨L, hL_bij, hL_fin⟩ := exists_wellOrdering_ratLines_real
  have hL_param : ∀ γ : I,
      ∃ a d : ℝ, d ≠ 0 ∧ (L γ).1 = Set.range (fun q : ℚ ↦ a + (q : ℝ) * d) ∧
        Function.Injective (fun q : ℚ ↦ a + (q : ℝ) * d) :=
    fun γ ↦ (L γ).2.exists_rat_parametrization
  let a : I → ℝ := fun γ ↦ Classical.choose (hL_param γ)
  let d : I → ℝ := fun γ ↦ Classical.choose (Classical.choose_spec (hL_param γ))
  have hd_ne : ∀ γ : I, d γ ≠ 0 :=
    fun γ ↦ (Classical.choose_spec (Classical.choose_spec (hL_param γ))).1
  let φ : I → ℚ → ℝ := fun γ q ↦ a γ + (q : ℝ) * d γ
  have hL_eq : ∀ γ : I, (L γ).1 = Set.range (φ γ) :=
    fun γ ↦ (Classical.choose_spec (Classical.choose_spec (hL_param γ))).2.1
  have hφ_inj : ∀ γ : I, Function.Injective (φ γ) :=
    fun γ ↦ (Classical.choose_spec (Classical.choose_spec (hL_param γ))).2.2
  let predUnion : I → Set ℝ := fun γ ↦ ⋃ (β : I) (_ : β < γ), (L β).1
  let Fset : I → Set ℝ := fun γ ↦ (L γ).1 ∩ predUnion γ
  let A : I → Set ℚ := fun γ ↦ φ γ ⁻¹' Fset γ
  have hA_fin : ∀ γ : I, (A γ).Finite := fun γ ↦
    (hL_fin γ).preimage ((hφ_inj γ).injOn)
  let stageFn : I → { g : ℚ → ℝ // Continuous g } :=
    WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)) fun γ rec ↦
      let u : A γ → ℝ := fun q ↦
        have hmem_F : φ γ q.1 ∈ Fset γ := q.2
        have hmem_pred : φ γ q.1 ∈ predUnion γ := hmem_F.2
        let β : I := Classical.choose (Set.mem_iUnion₂.mp hmem_pred)
        have hβ_spec := Classical.choose_spec (Set.mem_iUnion₂.mp hmem_pred)
        have hqβ : ∃ r : ℚ, φ β r = φ γ q.1 := by
          have : φ γ q.1 ∈ (L β).1 := hβ_spec.2
          rwa [hL_eq β, Set.mem_range] at this
        (rec β hβ_spec.1).1 (Classical.choose hqβ)
      let hspec := exists_continuous_rat_ext_not_continuousOn_Ioo (A γ) (hA_fin γ) u
      ⟨Classical.choose hspec, (Classical.choose_spec hspec).1⟩
  let g : I → ℚ → ℝ := fun γ ↦ (stageFn γ).1
  have hg_cont : ∀ γ : I, Continuous (g γ) := fun γ ↦ (stageFn γ).2
  have hg_spec : ∀ γ : I,
      (∀ q (hq : q ∈ A γ),
        g γ q =
          have hmem_pred : φ γ q ∈ predUnion γ := hq.2
          let β : I := Classical.choose (Set.mem_iUnion₂.mp hmem_pred)
          have hβ_spec := Classical.choose_spec (Set.mem_iUnion₂.mp hmem_pred)
          g β (Classical.choose (show ∃ r : ℚ, φ β r = φ γ q from by
            have : φ γ q ∈ (L β).1 := hβ_spec.2
            rwa [hL_eq β, Set.mem_range] at this))) ∧
      ∀ F : ℝ → ℝ, (∀ q : ℚ, F (q : ℝ) = g γ q) → ∀ u v : ℝ, u < v →
        ¬ ContinuousOn F (Set.Ioo u v) := by
    intro γ
    let u : A γ → ℝ := fun q ↦
      have hmem_pred : φ γ q.1 ∈ predUnion γ := q.2.2
      let β : I := Classical.choose (Set.mem_iUnion₂.mp hmem_pred)
      have hβ_spec := Classical.choose_spec (Set.mem_iUnion₂.mp hmem_pred)
      g β (Classical.choose (show ∃ r : ℚ, φ β r = φ γ q.1 from by
        have : φ γ q.1 ∈ (L β).1 := hβ_spec.2
        rwa [hL_eq β, Set.mem_range] at this))
    have hfix : stageFn γ =
        ⟨Classical.choose (exists_continuous_rat_ext_not_continuousOn_Ioo (A γ) (hA_fin γ) u),
          (Classical.choose_spec
            (exists_continuous_rat_ext_not_continuousOn_Ioo (A γ) (hA_fin γ) u)).1⟩ :=
      WellFounded.fix_eq (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)) _ γ
    have hspec := Classical.choose_spec
      (exists_continuous_rat_ext_not_continuousOn_Ioo (A γ) (hA_fin γ) u)
    refine ⟨fun q hq ↦ ?_, fun F hFext u0 v0 huv ↦ ?_⟩
    · have h1 := hspec.2.1 q hq
      have hg_eq : g γ q =
          (Classical.choose (exists_continuous_rat_ext_not_continuousOn_Ioo
            (A γ) (hA_fin γ) u)) q :=
        congrArg (fun p : { g0 : ℚ → ℝ // Continuous g0 } ↦ p.1 q) hfix
      exact hg_eq.trans h1
    · refine hspec.2.2 F (fun q ↦ ?_) u0 v0 huv
      have hg_eq : g γ q =
          (Classical.choose (exists_continuous_rat_ext_not_continuousOn_Ioo
            (A γ) (hA_fin γ) u)) q :=
        congrArg (fun p : { g0 : ℚ → ℝ // Continuous g0 } ↦ p.1 q) hfix
      exact (hFext q).trans hg_eq
  have hx_ex : ∀ x : ℝ, {γ : I | x ∈ (L γ).1}.Nonempty := fun x ↦ by
    obtain ⟨M, hxM⟩ := exists_isAffineRatLine_mem x
    obtain ⟨γ, rfl⟩ := hL_bij.2 M
    exact ⟨γ, hxM⟩
  let minIdx : ℝ → I := fun x ↦
    WellFounded.min (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))
      {γ : I | x ∈ (L γ).1} (hx_ex x)
  have hx_min : ∀ x : ℝ, x ∈ (L (minIdx x)).1 := fun x ↦
    WellFounded.min_mem (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))
      {γ : I | x ∈ (L γ).1} (hx_ex x)
  have hx_not_lt : ∀ x : ℝ, ∀ β : I, β < minIdx x → x ∉ (L β).1 := fun x β hβ hxβ ↦
    WellFounded.not_lt_min (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))
      {γ : I | x ∈ (L γ).1} hxβ hβ
  let f : ℝ → ℝ := fun x ↦
    let γ := minIdx x
    g γ (Classical.choose (show ∃ q : ℚ, φ γ q = x from by
      have : x ∈ (L γ).1 := hx_min x
      rwa [hL_eq γ, Set.mem_range] at this))
  have hf_line : ∀ γ : I, ∀ q : ℚ, f (φ γ q) = g γ q := by
    intro γ
    induction γ using (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).induction with
    | h γ ih =>
      intro q
      let γ₀ := minIdx (φ γ q)
      have hmin_le : γ₀ ≤ γ := by
        by_contra hnot
        exact hx_not_lt (φ γ q) γ (lt_of_not_ge hnot) (hL_eq γ ▸ ⟨q, rfl⟩)
      rcases eq_or_lt_of_le hmin_le with heq | hlt
      · change g γ₀ (Classical.choose _) = g γ q
        have hq₀ : φ γ₀ (Classical.choose (show ∃ r : ℚ, φ γ₀ r = φ γ q from by
            have : φ γ q ∈ (L γ₀).1 := hx_min (φ γ q)
            rwa [hL_eq γ₀, Set.mem_range] at this)) = φ γ q :=
          Classical.choose_spec (show ∃ r : ℚ, φ γ₀ r = φ γ q from by
            have : φ γ q ∈ (L γ₀).1 := hx_min (φ γ q)
            rwa [hL_eq γ₀, Set.mem_range] at this)
        have hmin_eq : minIdx (φ γ q) = γ := heq
        clear heq
        dsimp only [γ₀] at hq₀ ⊢
        have hq₀_eq : φ γ (Classical.choose (show ∃ r : ℚ, φ (minIdx (φ γ q)) r = φ γ q from by
            have : φ γ q ∈ (L (minIdx (φ γ q))).1 := hx_min (φ γ q)
            rwa [hL_eq (minIdx (φ γ q)), Set.mem_range] at this)) = φ γ q := by
          conv_lhs => arg 1; rw [← hmin_eq]
          exact hq₀
        have hchoice : Classical.choose (show ∃ r : ℚ, φ (minIdx (φ γ q)) r = φ γ q from by
            have : φ γ q ∈ (L (minIdx (φ γ q))).1 := hx_min (φ γ q)
            rwa [hL_eq (minIdx (φ γ q)), Set.mem_range] at this) = q :=
          hφ_inj γ hq₀_eq
        rw [hchoice]
        conv_lhs => arg 1; rw [hmin_eq]
      · have hqA : q ∈ A γ := ⟨hL_eq γ ▸ ⟨q, rfl⟩, Set.mem_iUnion₂.mpr ⟨γ₀, hlt, hx_min (φ γ q)⟩⟩
        have hspec_q := (hg_spec γ).1 q hqA
        let β : I := Classical.choose (Set.mem_iUnion₂.mp hqA.2)
        have hβ_spec := Classical.choose_spec (Set.mem_iUnion₂.mp hqA.2)
        let r : ℚ := Classical.choose (show ∃ r : ℚ, φ β r = φ γ q from by
          have : φ γ q ∈ (L β).1 := hβ_spec.2
          rwa [hL_eq β, Set.mem_range] at this)
        have hr : φ β r = φ γ q :=
          Classical.choose_spec (show ∃ r : ℚ, φ β r = φ γ q from by
            have : φ γ q ∈ (L β).1 := hβ_spec.2
            rwa [hL_eq β, Set.mem_range] at this)
        have hf_eq_β : f (φ γ q) = g β r := by
          rw [← hr]
          exact ih β hβ_spec.1 r
        exact hf_eq_β.trans hspec_q.symm
  have hf_tauQ : IsTauQContinuous f := by
    rw [isTauQContinuous_iff_forall_continuous_ratLine]
    intro x y hxy
    have hLline : IsAffineRatLine (ratLine x y) := ratLine_isAffineRatLine hxy.ne
    obtain ⟨γ, hγ⟩ := hL_bij.2 ⟨ratLine x y, hLline⟩
    have hLγ : (L γ).1 = ratLine x y := congrArg Subtype.val hγ
    let ψ : ratLine x y → ℚ := fun t ↦
      Classical.choose (show ∃ q : ℚ, φ γ q = t.1 from by
        have ht : t.1 ∈ (L γ).1 := by rw [hLγ]; exact t.2
        rwa [hL_eq γ, Set.mem_range] at ht)
    have hψ_spec : ∀ t : ratLine x y, φ γ (ψ t) = t.1 := fun t ↦
      Classical.choose_spec (show ∃ q : ℚ, φ γ q = t.1 from by
        have ht : t.1 ∈ (L γ).1 := by rw [hLγ]; exact t.2
        rwa [hL_eq γ, Set.mem_range] at ht)
    let emb : ℚ → ℝ := fun q ↦ φ γ q
    have hemb_cont : Continuous emb :=
      continuous_const.add (Rat.continuous_coe_real.mul continuous_const)
    let homeo : ℚ ≃ₜ ratLine x y :=
      { toFun := fun q ↦ ⟨φ γ q, hLγ ▸ hL_eq γ ▸ ⟨q, rfl⟩⟩
        invFun := ψ
        left_inv := fun q ↦ hφ_inj γ (hψ_spec _)
        right_inv := fun t ↦ Subtype.ext (hψ_spec t)
        continuous_toFun := hemb_cont.subtype_mk _
        continuous_invFun := by
          let invR : ℝ → ℝ := fun t ↦ (t - a γ) / d γ
          have hinvR_cont : Continuous invR := (continuous_id.sub continuous_const).div_const (d γ)
          have hcomp_cont : Continuous (fun t : ratLine x y ↦ ((ψ t : ℚ) : ℝ)) := by
            have hfun :
                (fun t : ratLine x y ↦ ((ψ t : ℚ) : ℝ)) = fun t : ratLine x y ↦ invR t.1 := by
              ext t
              have h1 := hψ_spec t
              dsimp [φ] at h1
              dsimp [invR]
              rw [← h1, add_sub_cancel_left, mul_div_cancel_right₀ _ (hd_ne γ)]
            rw [hfun]
            exact hinvR_cont.comp continuous_subtype_val
          exact Rat.isEmbedding_coe_real.continuous_iff.mpr hcomp_cont }
    have hcomp_eq : (fun t : ratLine x y ↦ f t.1) = (fun q ↦ g γ q) ∘ homeo.symm := by
      ext t
      change f t.1 = g γ (ψ t)
      rw [← hψ_spec t, hf_line γ (ψ t)]
    rw [hcomp_eq]
    exact (hg_cont γ).comp homeo.symm.continuous
  refine ⟨f, hf_tauQ, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hright⟩ := hx.2
  let y : ℝ := x + ε / 3
  let z : ℝ := x + 2 * ε / 3
  have hxy : x ≤ y := by dsimp [y]; linarith
  have hyz : y < z := by dsimp [y, z]; linarith
  have hz : z < x + ε := by dsimp [z]; linarith
  obtain ⟨h, hhc, hheq⟩ := hright y z hxy hyz hz
  have hLline : IsAffineRatLine (ratLine y z) := ratLine_isAffineRatLine hyz.ne
  obtain ⟨γ, hγ⟩ := hL_bij.2 ⟨ratLine y z, hLline⟩
  have hLγ : (L γ).1 = ratLine y z := congrArg Subtype.val hγ
  have hy_mem : y ∈ Set.range (φ γ) := by
    rw [← hL_eq γ, hLγ]; exact left_mem_ratLine y z
  have hz_mem : z ∈ Set.range (φ γ) := by
    rw [← hL_eq γ, hLγ]; exact right_mem_ratLine y z
  obtain ⟨r₀, hr₀⟩ := hy_mem
  obtain ⟨s₀, hs₀⟩ := hz_mem
  have hrs_ne : r₀ ≠ s₀ := fun heq ↦ hyz.ne (by rw [← hr₀, ← hs₀, heq])
  have horder_neg : d γ < 0 → s₀ ≤ r₀ := fun hd_neg ↦ by
    have hlt : a γ + (r₀ : ℝ) * d γ < a γ + (s₀ : ℝ) * d γ := by
      change φ γ r₀ < φ γ s₀; rw [hr₀, hs₀]; exact hyz
    have hmul : (r₀ : ℝ) * d γ < (s₀ : ℝ) * d γ := by linarith
    have hpos : 0 < ((r₀ : ℝ) - (s₀ : ℝ)) * (-d γ) := by linarith
    have hs_lt_r : (s₀ : ℝ) < (r₀ : ℝ) := by nlinarith
    exact Rat.cast_le.mp hs_lt_r.le
  have horder_pos : 0 < d γ → r₀ ≤ s₀ := fun hd_pos ↦ by
    have hlt : a γ + (r₀ : ℝ) * d γ < a γ + (s₀ : ℝ) * d γ := by
      change φ γ r₀ < φ γ s₀; rw [hr₀, hs₀]; exact hyz
    have hmul : (r₀ : ℝ) * d γ < (s₀ : ℝ) * d γ := by linarith
    have hr_lt_s : (r₀ : ℝ) < (s₀ : ℝ) := by nlinarith
    exact Rat.cast_le.mp hr_lt_s.le
  have hφ_sub : ∀ q : ℚ, min r₀ s₀ ≤ q → q ≤ max r₀ s₀ → φ γ q ∈ ratSeg y z := by
    intro q hq1 hq2
    rw [ratSeg_eq_ratLine_inter_Icc hyz.le, ← hLγ, hL_eq γ]
    refine ⟨⟨q, rfl⟩, ?_⟩
    rcases lt_or_gt_of_ne (hd_ne γ) with hd_neg | hd_pos
    · have hsle := horder_neg hd_neg
      rw [min_eq_right hsle] at hq1
      rw [max_eq_left hsle] at hq2
      have hq1R : (s₀ : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hq1
      have hq2R : (q : ℝ) ≤ (r₀ : ℝ) := Rat.cast_le.mpr hq2
      rw [← hr₀, ← hs₀]
      dsimp [φ]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hrle := horder_pos hd_pos
      rw [min_eq_left hrle] at hq1
      rw [max_eq_right hrle] at hq2
      have hq1R : (r₀ : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hq1
      have hq2R : (q : ℝ) ≤ (s₀ : ℝ) := Rat.cast_le.mpr hq2
      rw [← hr₀, ← hs₀]
      dsimp [φ]
      exact ⟨by nlinarith, by nlinarith⟩
  let u₀ : ℚ := min r₀ s₀
  let v₀ : ℚ := max r₀ s₀
  have huv_lt : u₀ < v₀ := min_lt_max.mpr hrs_ne
  let F : ℝ → ℝ := fun t ↦
    if (u₀ : ℝ) ≤ t ∧ t ≤ (v₀ : ℝ) then
      h (a γ + t * d γ)
    else
      if ht : ∃ q : ℚ, (q : ℝ) = t then g γ (Classical.choose ht) else 0
  have hF_ext : ∀ q : ℚ, F (q : ℝ) = g γ q := by
    intro q
    dsimp [F]
    split_ifs with hqIcc hqQ
    · have hq_mem : φ γ q ∈ ratSeg y z := hφ_sub q (Rat.cast_le.mp hqIcc.1) (Rat.cast_le.mp hqIcc.2)
      exact (hheq (φ γ q) hq_mem).trans (hf_line γ q)
    · have hq_eq : Classical.choose hqQ = q := Rat.cast_injective (Classical.choose_spec hqQ)
      rw [hq_eq]
    · exact False.elim (hqQ ⟨q, rfl⟩)
  have hF_cont : ContinuousOn F (Set.Ioo (u₀ : ℝ) (v₀ : ℝ)) := by
    have hcomp : ContinuousOn (fun t : ℝ ↦ h (a γ + t * d γ)) (Set.Ioo (u₀ : ℝ) (v₀ : ℝ)) := by
      refine hhc.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn ?_
      intro t ht
      have htIcc : (u₀ : ℝ) ≤ t ∧ t ≤ (v₀ : ℝ) := ⟨ht.1.le, ht.2.le⟩
      rcases lt_or_gt_of_ne (hd_ne γ) with hd_neg | hd_pos
      · have hsle := horder_neg hd_neg
        have hmin : u₀ = s₀ := min_eq_right hsle
        have hmax : v₀ = r₀ := max_eq_left hsle
        rw [hmin, hmax] at htIcc
        rw [← hr₀, ← hs₀]
        dsimp [φ]
        exact ⟨by nlinarith, by nlinarith⟩
      · have hrle := horder_pos hd_pos
        have hmin : u₀ = r₀ := min_eq_left hrle
        have hmax : v₀ = s₀ := max_eq_right hrle
        rw [hmin, hmax] at htIcc
        rw [← hr₀, ← hs₀]
        dsimp [φ]
        exact ⟨by nlinarith, by nlinarith⟩
    refine hcomp.congr fun t ht ↦ ?_
    dsimp [F]
    rw [ite_eq_left ⟨ht.1.le, ht.2.le⟩]
  exact (hg_spec γ).2 F hF_ext (u₀ : ℝ) (v₀ : ℝ) (Rat.cast_lt.mpr huv_lt) hF_cont

/-- **Strong separation between $\tau_{\mathcal{H}}$-continuity and $\mathbb{Q}$-continuity**
(`\label{thm:5.10}`): there exists a $\tau_{\mathcal{H}}$-continuous function `f : ℝ → ℝ` that is
$\mathbb{Q}$-continuous at no point of `ℝ`. -/
theorem exists_isTauHContinuous_not_isQContinuousAt :
    ∃ f : ℝ → ℝ, IsTauHContinuous f ∧ ∀ x : ℝ, ¬ IsQContinuousAt f x := by
  obtain ⟨HB, h1HB, b, hb_eq⟩ := Real.exists_hamelBasis_one_mem
  let b₀ : HB := ⟨1, h1HB⟩
  let H : ℝ →+ ℝ := hamelCoordAddMonoidHom b b₀
  have hH_rat : ∀ x : ℝ, ∃ q : ℚ, H x = (q : ℝ) := fun x ↦ ⟨hamelCoord b b₀ x, rfl⟩
  have hH_sqrt2 : √2 ∉ Set.range H := by
    rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := hH_rat x
    exact irrational_sqrt_two ⟨q, hq.symm.trans hx⟩
  have hH_not_lin : ¬ ∀ x : ℝ, H x = H 1 * x := by
    intro hlin
    have hHB_inf : HB.Infinite := Cardinal.aleph0_le_mk_set.mp (by
      rw [Real.cardinalMk_basis_rat_eq_continuum b]
      exact Cardinal.aleph0_le_continuum)
    obtain ⟨b₁, hb₁HB, hb₁_ne⟩ := (hHB_inf.sdiff (Set.finite_singleton (1 : ℝ))).nonempty
    let u₁ : HB := ⟨b₁, hb₁HB⟩
    have hu₁_ne : u₁ ≠ b₀ := fun h ↦ hb₁_ne (Set.mem_singleton_iff.mpr (congrArg Subtype.val h))
    have hHu₁ : H b₁ = 0 := by
      have hcoord : hamelCoord b b₀ b₁ = 0 := by
        simpa [hb_eq u₁] using hamelCoord_basis_ne b hu₁_ne.symm
      change (hamelCoord b b₀ b₁ : ℝ) = 0
      simp [hcoord]
    have hH1 : H 1 = 1 := by
      have hcoord : hamelCoord b b₀ 1 = 1 := by
        simpa [hb_eq b₀] using hamelCoord_basis_self b b₀
      change (hamelCoord b b₀ 1 : ℝ) = 1
      simp [hcoord]
    have hb₁_ne_zero : b₁ ≠ 0 := by
      have hbne : b u₁ ≠ 0 := b.ne_zero u₁
      rwa [hb_eq u₁] at hbne
    have hEq := hlin b₁
    rw [hHu₁, hH1, one_mul] at hEq
    exact hb₁_ne_zero hEq.symm
  have hH_dense : Dense {p : ℝ × ℝ | p.2 = H p.1} :=
    (Real.dense_graph_iff_not_forall_eq_mul_one H).mpr hH_not_lin
  let A : Set ℝ := H ⁻¹' Set.Iio (√2)
  let f : ℝ → ℝ := Set.indicator A 1
  have hA_open : IsOpen[tauH] A :=
    @Continuous.isOpen_preimage ℝ ℝ tauH inferInstance H
      (continuous_tauH_of_addMonoidHom H) (Set.Iio (√2)) isOpen_Iio
  have hAc_eq : Aᶜ = H ⁻¹' Set.Ioi (√2) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, not_lt, A]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hH_sqrt2 ⟨x, heq.symm⟩, le_of_lt⟩
  have hAc_open : IsOpen[tauH] Aᶜ := by
    rw [hAc_eq]
    exact @Continuous.isOpen_preimage ℝ ℝ tauH inferInstance H
      (continuous_tauH_of_addMonoidHom H) (Set.Ioi (√2)) isOpen_Ioi
  have hf_tauH : IsTauHContinuous f := by
    rw [isTauHContinuous_iff_isOpen]
    intro V _
    by_cases h1 : (1 : ℝ) ∈ V <;> by_cases h0 : (0 : ℝ) ∈ V
    · have hpre : f ⁻¹' V = Set.univ := by
        ext x; by_cases hx : x ∈ A <;> simp [f, hx, h1, h0]
      rw [hpre]; exact @isOpen_univ ℝ tauH
    · have hpre : f ⁻¹' V = A := by
        ext x; by_cases hx : x ∈ A <;> simp [f, hx, h1, h0]
      rw [hpre]; exact hA_open
    · have hpre : f ⁻¹' V = Aᶜ := by
        ext x; by_cases hx : x ∈ A <;> simp [f, hx, h1, h0]
      rw [hpre]; exact hAc_open
    · have hpre : f ⁻¹' V = ∅ := by
        ext x; by_cases hx : x ∈ A <;> simp [f, hx, h1, h0]
      rw [hpre]; exact @isOpen_empty ℝ tauH
  refine ⟨f, hf_tauH, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hright⟩ := hx.2
  have hU1_open : IsOpen (Set.Ioo x (x + ε / 3) ×ˢ Set.Iio (√2)) := isOpen_Ioo.prod isOpen_Iio
  have hU1_ne : (Set.Ioo x (x + ε / 3) ×ˢ Set.Iio (√2)).Nonempty :=
    ⟨(x + ε / 6, 0), ⟨by linarith, by linarith⟩, Real.sqrt_pos.mpr (by norm_num)⟩
  obtain ⟨p₁, hp₁G, hp₁U⟩ := hH_dense.exists_mem_open hU1_open hU1_ne
  let y : ℝ := p₁.1
  have hp₁U' : p₁ ∈ Set.Ioo x (x + ε / 3) ×ˢ Set.Iio (√2) := hp₁U
  have hp₁G' : p₁ ∈ {p : ℝ × ℝ | p.2 = H p.1} := hp₁G
  have hyIoo : y ∈ Set.Ioo x (x + ε / 3) := hp₁U'.1
  have hHy_lt : H y < √2 := by
    have hp₁_lt : p₁.2 < √2 := hp₁U'.2
    have hp₁_eq : p₁.2 = H y := hp₁G'
    linarith
  have hU2_open : IsOpen (Set.Ioo (x + 2 * ε / 3) (x + ε) ×ˢ Set.Ioi (√2)) :=
    isOpen_Ioo.prod isOpen_Ioi
  have hU2_ne : (Set.Ioo (x + 2 * ε / 3) (x + ε) ×ˢ Set.Ioi (√2)).Nonempty :=
    ⟨(x + 5 * ε / 6, √2 + 1), ⟨by linarith, by linarith⟩, by norm_num⟩
  obtain ⟨p₂, hp₂G, hp₂U⟩ := hH_dense.exists_mem_open hU2_open hU2_ne
  let z : ℝ := p₂.1
  have hp₂U' : p₂ ∈ Set.Ioo (x + 2 * ε / 3) (x + ε) ×ˢ Set.Ioi (√2) := hp₂U
  have hp₂G' : p₂ ∈ {p : ℝ × ℝ | p.2 = H p.1} := hp₂G
  have hzIoo : z ∈ Set.Ioo (x + 2 * ε / 3) (x + ε) := hp₂U'.1
  have hHz_gt : √2 < H z := by
    have hp₂_gt : √2 < p₂.2 := hp₂U'.2
    have hp₂_eq : p₂.2 = H z := hp₂G'
    linarith
  have hy_ge : x ≤ y := hyIoo.1.le
  have hyz : y < z := by linarith [hyIoo.2, hzIoo.1]
  have hz_lt : z < x + ε := hzIoo.2
  obtain ⟨g, hgc, hgeq⟩ := hright y z hy_ge hyz hz_lt
  let t₀ : ℝ := (√2 - H y) / (H z - H y)
  have hHzHy : 0 < H z - H y := by linarith
  have ht₀_pos : 0 < t₀ := div_pos (by linarith) hHzHy
  have ht₀_lt : t₀ < 1 := (div_lt_one hHzHy).mpr (by linarith)
  have hr_pair : ∀ n : ℕ, ∃ r : ℚ,
      max 0 (t₀ - 1 / ((n : ℝ) + 1)) < (r : ℝ) ∧ (r : ℝ) < t₀ := by
    intro n
    have hlt : max 0 (t₀ - 1 / ((n : ℝ) + 1)) < t₀ :=
      max_lt ht₀_pos (sub_lt_self t₀ (by positivity))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    exact ⟨r, hr1, hr2⟩
  have hs_pair : ∀ n : ℕ, ∃ s : ℚ,
      t₀ < (s : ℝ) ∧ (s : ℝ) < min 1 (t₀ + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hlt : t₀ < min 1 (t₀ + 1 / ((n : ℝ) + 1)) :=
      lt_min ht₀_lt (lt_add_of_pos_right t₀ (by positivity))
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hlt
    exact ⟨s, hs1, hs2⟩
  choose r hr_lo hr_hi using hr_pair
  choose s hs_lo hs_hi using hs_pair
  let u₀ : ℝ := (1 - t₀) * y + t₀ * z
  let u : ℕ → ℝ := fun n ↦ (1 - (r n : ℝ)) * y + (r n : ℝ) * z
  let v : ℕ → ℝ := fun n ↦ (1 - (s n : ℝ)) * y + (s n : ℝ) * z
  have hu_seg : ∀ n : ℕ, u n ∈ ratSeg y z := fun n ↦ by
    refine ⟨1 - r n, sub_nonneg.mpr ?_, sub_le_self _ ?_, ?_⟩
    · exact Rat.cast_le.mp (show ((r n : ℝ) ≤ ((1 : ℚ) : ℝ)) by
        push_cast; exact (hr_hi n).le.trans ht₀_lt.le)
    · exact Rat.cast_le.mp (show (((0 : ℚ) : ℝ) ≤ (r n : ℝ)) by
        push_cast; exact (le_max_left 0 _).trans (hr_lo n).le)
    · push_cast; ring
  have hv_seg : ∀ n : ℕ, v n ∈ ratSeg y z := fun n ↦ by
    refine ⟨1 - s n, sub_nonneg.mpr ?_, sub_le_self _ ?_, ?_⟩
    · exact Rat.cast_le.mp (show ((s n : ℝ) ≤ ((1 : ℚ) : ℝ)) by
        push_cast; exact (hs_hi n).le.trans (min_le_left _ _))
    · exact Rat.cast_le.mp (show (((0 : ℚ) : ℝ) ≤ (s n : ℝ)) by
        push_cast; exact ht₀_pos.le.trans (hs_lo n).le)
    · push_cast; ring
  have hu₀_mem : u₀ ∈ Set.Icc y z := by
    have ht0 : 0 ≤ t₀ := ht₀_pos.le
    have ht1 : t₀ ≤ 1 := ht₀_lt.le
    exact ⟨by nlinarith, by nlinarith⟩
  have hfu : ∀ n : ℕ, f (u n) = 1 := fun n ↦ by
    have hHu : H (u n) < √2 := by
      have h1 : H ((1 - (r n : ℝ)) * y) = (1 - (r n : ℝ)) * H y := by
        simpa using Real.addMonoidHom_ratCast_mul H (1 - r n) y
      have h2 : H ((r n : ℝ) * z) = (r n : ℝ) * H z := Real.addMonoidHom_ratCast_mul H (r n) z
      have hlin : (1 - (r n : ℝ)) * H y + (r n : ℝ) * H z < (1 - t₀) * H y + t₀ * H z := by
        have : ((r n : ℝ) - t₀) * (H z - H y) < 0 :=
          mul_neg_of_neg_of_pos (by linarith [hr_hi n]) hHzHy
        linarith
      have heq_sqrt : (1 - t₀) * H y + t₀ * H z = √2 := by
        dsimp [t₀]; field_simp [hHzHy.ne']; ring
      dsimp [u]
      rw [map_add, h1, h2]
      linarith
    have huA : u n ∈ A := hHu
    simp [f, huA]
  have hfv : ∀ n : ℕ, f (v n) = 0 := fun n ↦ by
    have hHv : √2 < H (v n) := by
      have h1 : H ((1 - (s n : ℝ)) * y) = (1 - (s n : ℝ)) * H y := by
        simpa using Real.addMonoidHom_ratCast_mul H (1 - s n) y
      have h2 : H ((s n : ℝ) * z) = (s n : ℝ) * H z := Real.addMonoidHom_ratCast_mul H (s n) z
      have hlin : (1 - t₀) * H y + t₀ * H z < (1 - (s n : ℝ)) * H y + (s n : ℝ) * H z := by
        have : 0 < ((s n : ℝ) - t₀) * (H z - H y) := mul_pos (by linarith [hs_lo n]) hHzHy
        linarith
      have heq_sqrt : (1 - t₀) * H y + t₀ * H z = √2 := by
        dsimp [t₀]; field_simp [hHzHy.ne']; ring
      dsimp [v]
      rw [map_add, h1, h2]
      linarith
    have hvA : v n ∉ A := by
      change ¬ H (v n) < √2
      exact not_lt.mpr hHv.le
    simp [f, hvA]
  have hr_tend : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have h2 : t₀ - 1 / ((n : ℝ) + 1) < (r n : ℝ) := lt_of_le_of_lt (le_max_right _ _) (hr_lo n)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hr_hi n)), neg_sub]
    have h3 : t₀ - (r n : ℝ) < 1 / ((n : ℝ) + 1) := by linarith
    exact h3.trans (h1.trans_lt (by simpa [one_div] using hN))
  have hs_tend : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have h2 : (s n : ℝ) < t₀ + 1 / ((n : ℝ) + 1) := lt_of_lt_of_le (hs_hi n) (min_le_right _ _)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hs_lo n))]
    have h3 : (s n : ℝ) - t₀ < 1 / ((n : ℝ) + 1) := by linarith
    exact h3.trans (h1.trans_lt (by simpa [one_div] using hN))
  have hu_tend : Tendsto u atTop (𝓝 u₀) := by
    dsimp [u, u₀]
    exact ((tendsto_const_nhds.sub hr_tend).mul tendsto_const_nhds).add
      (hr_tend.mul tendsto_const_nhds)
  have hv_tend : Tendsto v atTop (𝓝 u₀) := by
    dsimp [v, u₀]
    exact ((tendsto_const_nhds.sub hs_tend).mul tendsto_const_nhds).add
      (hs_tend.mul tendsto_const_nhds)
  have hgc_u₀ : ContinuousWithinAt g (Set.Icc y z) u₀ := hgc u₀ hu₀_mem
  have hgu_within : Tendsto u atTop (𝓝[Set.Icc y z] u₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
      (Filter.Eventually.of_forall fun n ↦ ratSeg_subset_Icc hyz.le (hu_seg n))
  have hgv_within : Tendsto v atTop (𝓝[Set.Icc y z] u₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_tend
      (Filter.Eventually.of_forall fun n ↦ ratSeg_subset_Icc hyz.le (hv_seg n))
  have hgu_lim : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g u₀)) := hgc_u₀.tendsto.comp hgu_within
  have hgv_lim : Tendsto (fun n ↦ g (v n)) atTop (𝓝 (g u₀)) := hgc_u₀.tendsto.comp hgv_within
  have hgu_one : (fun n ↦ g (u n)) = fun _ ↦ (1 : ℝ) :=
    funext fun n ↦ (hgeq (u n) (hu_seg n)).trans (hfu n)
  have hgv_zero : (fun n ↦ g (v n)) = fun _ ↦ (0 : ℝ) :=
    funext fun n ↦ (hgeq (v n) (hv_seg n)).trans (hfv n)
  rw [hgu_one] at hgu_lim
  rw [hgv_zero] at hgv_lim
  have hg1 : g u₀ = 1 := (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hgu_lim).symm
  have hg0 : g u₀ = 0 := (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) hgv_lim).symm
  exact one_ne_zero (hg1.symm.trans hg0)

end NowhereQContinuous

/-! ### 3. Bilateral $\mathbb{Q}$-Continuity Without $\tau_{\mathcal{H}}$-Continuity -/

section HamelMaxCoordSection

/-- The Hamel max-coordinate function relative to a Hamel basis `B`: returns `0` at `0`, and
`max {|(hamelCoord B b x : ℝ)| | b ∈ hamelSupp B x}` for `x ≠ 0`. -/
noncomputable def hamelMaxCoord {ι : Type*} (B : Module.Basis ι ℚ ℝ) (x : ℝ) : ℝ :=
  if hx : (hamelSupp B x).Nonempty then
    (hamelSupp B x).sup' hx fun b ↦ |(hamelCoord B b x : ℝ)|
  else 0

@[simp]
theorem hamelMaxCoord_zero {ι : Type*} (B : Module.Basis ι ℚ ℝ) : hamelMaxCoord B 0 = 0 := by
  simp [hamelMaxCoord]

theorem hamelMaxCoord_eq_sup' {ι : Type*} (B : Module.Basis ι ℚ ℝ) {x : ℝ}
    {S : Finset ι} (hS : S.Nonempty) (hsupp : hamelSupp B x ⊆ S) :
    hamelMaxCoord B x = S.sup' hS fun b ↦ |(hamelCoord B b x : ℝ)| := by
  by_cases hx : x = 0
  · subst hx
    rw [hamelMaxCoord_zero]
    symm
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro b _
      simp
    · obtain ⟨b, hb⟩ := hS
      have hle : (0 : ℝ) ≤ |(hamelCoord B b 0 : ℝ)| := abs_nonneg _
      exact hle.trans (Finset.le_sup' (fun b' ↦ |(hamelCoord B b' 0 : ℝ)|) hb)
  · have hxne : (hamelSupp B x).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, hamelSupp_eq_empty_iff]
      exact hx
    dsimp [hamelMaxCoord]
    rw [dite_eq_left hxne]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro b hb
      exact Finset.le_sup' (fun b' ↦ |(hamelCoord B b' x : ℝ)|) (hsupp hb)
    · rw [Finset.sup'_le_iff]
      intro b hb
      by_cases hbx : b ∈ hamelSupp B x
      · exact Finset.le_sup' (fun b' ↦ |(hamelCoord B b' x : ℝ)|) hbx
      · have h0 : hamelCoord B b x = 0 := by
          by_contra hne
          exact hbx ((mem_hamelSupp B).mpr hne)
        have hxne' : (hamelSupp B x).Nonempty := hxne
        obtain ⟨b', hb'⟩ := hxne'
        have hle1 : (0 : ℝ) ≤ |(hamelCoord B b' x : ℝ)| := abs_nonneg _
        have hle2 : |(hamelCoord B b' x : ℝ)| ≤
            (hamelSupp B x).sup' hxne fun b'' ↦ |(hamelCoord B b'' x : ℝ)| :=
          Finset.le_sup' (fun b'' ↦ |(hamelCoord B b'' x : ℝ)|) hb'
        have hb0 : |(hamelCoord B b x : ℝ)| = 0 := by simp [h0]
        linarith

theorem hamelMaxCoord_basis_mul {ι : Type*} (B : Module.Basis ι ℚ ℝ)
    {s : Finset ι} (hs : s.Nonempty) (q : ι → ℚ) :
    hamelMaxCoord B (∑ b ∈ s, (q b : ℝ) * B b) = s.sup' hs fun b ↦ |(q b : ℝ)| := by
  classical
  let x : ℝ := ∑ b ∈ s, (q b : ℝ) * B b
  have hcoord : ∀ b : ι, hamelCoord B b x = if b ∈ s then q b else 0 := by
    intro b
    dsimp [x]
    have hlin : ∀ t : Finset ι,
        hamelCoord B b (∑ i ∈ t, (q i : ℝ) * B i) = ∑ i ∈ t, q i * hamelCoord B b (B i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hamelCoord_add, ih,
          hamelCoord_rat_smul]
    rw [hlin s]
    by_cases hb : b ∈ s
    · rw [ite_eq_left hb, Finset.sum_eq_single b]
      · simp
      · intro i _ hi
        rw [hamelCoord_basis_ne B hi.symm, mul_zero]
      · intro hnot
        exact False.elim (hnot hb)
    · rw [ite_eq_right hb, Finset.sum_eq_zero]
      intro i hi
      have hi_ne : b ≠ i := fun heq ↦ hb (heq ▸ hi)
      rw [hamelCoord_basis_ne B hi_ne, mul_zero]
  have hsupp : hamelSupp B x ⊆ s := by
    intro b hb
    rw [mem_hamelSupp, hcoord b] at hb
    by_contra hnot
    rw [ite_eq_right hnot] at hb
    exact hb rfl
  rw [hamelMaxCoord_eq_sup' B hs hsupp]
  refine Finset.sup'_congr hs rfl fun b hb ↦ ?_
  rw [hcoord b, ite_eq_left hb]

/-- `hamelMaxCoord B` is bilaterally $\mathbb{Q}$-continuous (`\label{lem:5.8}`). -/
theorem hamelMaxCoord_isBilaterallyQContinuous {ι : Type*} (B : Module.Basis ι ℚ ℝ) :
    IsBilaterallyQContinuous (hamelMaxCoord B) := by
  classical
  rw [isBilaterallyQContinuous_iff_forall_exists_continuous_ratLine]
  intro y z hyz
  let d : ℝ := z - y
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hyz.ne'
  let S : Finset ι := hamelSupp B y ∪ hamelSupp B d
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hempty
    exact hd_ne ((hamelSupp_eq_empty_iff B).mp hempty.2)
  let h : ℝ → ℝ := fun t ↦ S.sup' hS_ne fun b ↦
    |(hamelCoord B b y : ℝ) + t * (hamelCoord B b d : ℝ)|
  have hh_cont : Continuous h := by
    refine Continuous.finset_sup'_apply hS_ne fun b _ ↦ ?_
    exact continuous_abs.comp (continuous_const.add (continuous_id.mul continuous_const))
  let G : ℝ → ℝ := fun x ↦ h ((x - y) / d)
  have hG_cont : Continuous G := hh_cont.comp ((continuous_id.sub continuous_const).div_const d)
  refine ⟨G, hG_cont, fun x hxL ↦ ?_⟩
  obtain ⟨q, hq⟩ := mem_ratLine_iff_exists_add_mul.mp hxL
  have hx_eq : x = y + (q : ℝ) * d := hq
  have hsupp_x : hamelSupp B x ⊆ S := by
    rw [hx_eq]
    refine (hamelSupp_add_subset B y ((q : ℝ) * d)).trans ?_
    exact Finset.union_subset_union_right (hamelSupp_rat_smul_subset B q d)
  have hG_val :
      G x = S.sup' hS_ne fun b ↦ |(hamelCoord B b y : ℝ) + (q : ℝ) * (hamelCoord B b d : ℝ)| := by
    dsimp [G, h]
    rw [hx_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ hd_ne]
  have hf_val : hamelMaxCoord B x = S.sup' hS_ne fun b ↦ |(hamelCoord B b x : ℝ)| :=
    hamelMaxCoord_eq_sup' B hS_ne hsupp_x
  rw [hG_val, hf_val]
  refine Finset.sup'_congr hS_ne rfl fun b _ ↦ ?_
  rw [hx_eq, hamelCoord_add, hamelCoord_rat_smul]
  push_cast
  rfl

/-- `hamelMaxCoord B` is not continuous at `0` with respect to $\tau_{\mathcal{H}}$
(`\label{thm:5.7}`). -/
theorem not_continuousAt_tauH_zero_hamelMaxCoord {ι : Type*} (B : Module.Basis ι ℚ ℝ) :
    ¬ @ContinuousAt ℝ ℝ tauH inferInstance (hamelMaxCoord B) 0 := by
  classical
  intro hcont
  have hpre : hamelMaxCoord B ⁻¹' Set.Iio 1 ∈ @nhds ℝ tauH 0 := by
    have hnhds : Set.Iio (1 : ℝ) ∈ 𝓝 (hamelMaxCoord B 0) := by
      rw [hamelMaxCoord_zero]
      exact isOpen_Iio.mem_nhds zero_lt_one
    exact @ContinuousAt.preimage_mem_nhds ℝ ℝ tauH _ (hamelMaxCoord B) 0 (Set.Iio 1) hcont hnhds
  obtain ⟨n, H, δ, hδ, hsub⟩ := mem_nhds_tauH_zero_iff.mp hpre
  have hι_inf : Infinite ι := by
    let B₀ := Module.Basis.ofVectorSpace ℚ ℝ
    have hrank_real : Module.rank ℚ ℝ = Cardinal.continuum.{0} :=
      B₀.mk_eq_rank''.symm.trans (Real.cardinalMk_basis_rat_eq_continuum B₀)
    have hrank_nlt : ¬ Module.rank ℚ ℝ < Cardinal.aleph0 := by
      rw [hrank_real]
      exact Cardinal.aleph0_lt_continuum.not_gt
    have hnotfin : ¬ Finite ι := by
      intro hfin
      have : Module.Finite ℚ ℝ := @Module.Finite.of_basis ℚ ℝ ι _ _ _ hfin B
      exact hrank_nlt (Module.rank_lt_aleph0 ℚ ℝ)
    exact not_finite_iff_infinite.mp hnotfin
  let b_vec : Fin (n + 1) → ι := fun j ↦ Infinite.natEmbedding ι j.1
  have hb_inj : Function.Injective b_vec := by
    intro j₁ j₂ heq
    exact Fin.ext ((Infinite.natEmbedding ι).injective heq)
  let v : Fin (n + 1) → (Fin n → ℝ) := fun j i ↦ H i (B (b_vec j))
  have hfin_lt : ∃ t : Fin (n + 1) → ℝ, (∑ j : Fin (n + 1), t j • v j = 0) ∧ ∃ j₀, t j₀ ≠ 0 := by
    have hnot_li : ¬ LinearIndependent ℝ v := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    obtain ⟨t, hsum, j₀, hj₀⟩ := hnot_li
    exact ⟨t, hsum, j₀, hj₀⟩
  obtain ⟨t, hlin, j₀, hj₀_ne⟩ := hfin_lt
  let M : ℝ := 3 / |t j₀|
  have hM_pos : 0 < M := div_pos (by norm_num) (abs_pos.mpr hj₀_ne)
  let A : Fin n → ℝ := fun i ↦ ∑ j : Fin (n + 1), |H i (B (b_vec j))|
  let η : ℝ := if h : ∃ i : Fin n, 0 < A i then
      min 1 (Finset.univ.inf' ⟨h.choose, Finset.mem_univ h.choose⟩
        fun i ↦ if 0 < A i then δ i / (2 * A i) else 1)
    else 1
  have hη_pos : 0 < η := by
    dsimp [η]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      refine (Finset.lt_inf'_iff _).mpr fun i _ ↦ ?_
      split_ifs with hi
      · exact div_pos (hδ i) (by linarith)
      · exact zero_lt_one
    · exact zero_lt_one
  have hη_le_one : η ≤ 1 := by
    dsimp [η]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hη_bound : ∀ i : Fin n, 0 < A i → η ≤ δ i / (2 * A i) := by
    intro i hi
    dsimp [η]
    split_ifs with h
    · refine (min_le_right _ _).trans ?_
      have h1 := Finset.inf'_le (f := fun k ↦ if 0 < A k then δ k / (2 * A k) else 1)
        (Finset.mem_univ i)
      simpa [hi] using h1
    · exact False.elim (h ⟨i, hi⟩)
  have hq_exists : ∀ j : Fin (n + 1), ∃ q : ℚ, |(q : ℝ) - M * t j| < η := fun j ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (lt_trans (sub_lt_self (M * t j) hη_pos) (lt_add_of_pos_right (M * t j) hη_pos))
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq_approx using hq_exists
  let x : ℝ := ∑ j : Fin (n + 1), (q j : ℝ) * B (b_vec j)
  have hx_nhds : x ∈ ⋂ i, H i ⁻¹' Set.Ioo (-δ i) (δ i) := by
    rw [Set.mem_iInter]
    intro i
    rw [Set.mem_preimage, Set.mem_Ioo]
    have hH_x : H i x = ∑ j : Fin (n + 1), (q j : ℝ) * H i (B (b_vec j)) := by
      dsimp [x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact Real.addMonoidHom_ratCast_mul (H i) (q j) (B (b_vec j))
    have hsum_zero : ∑ j : Fin (n + 1), (M * t j) * H i (B (b_vec j)) = 0 := by
      have hi_lin : (∑ j : Fin (n + 1), t j • v j) i = 0 := by
        rw [hlin]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at hi_lin
      calc
        ∑ j : Fin (n + 1), (M * t j) * H i (B (b_vec j))
            = M * ∑ j : Fin (n + 1), t j * H i (B (b_vec j)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = M * 0 := by rw [hi_lin]
        _ = 0 := mul_zero M
    have hH_diff : H i x = ∑ j : Fin (n + 1), ((q j : ℝ) - M * t j) * H i (B (b_vec j)) := by
      rw [hH_x, ← sub_zero (∑ j : Fin (n + 1), (q j : ℝ) * H i (B (b_vec j))), ← hsum_zero,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hH_abs : |H i x| ≤ ∑ j : Fin (n + 1), |(q j : ℝ) - M * t j| * |H i (B (b_vec j))| := by
      rw [hH_diff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ abs_nonneg (H i (B (b_vec j))) :
        0 ≤ A i) with hAi0 | hAi_pos
    · have hall0 : ∀ j : Fin (n + 1), |H i (B (b_vec j))| = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (H i (B (b_vec k)))).mp
          hAi0.symm j (Finset.mem_univ j)
      have hH0 : |H i x| ≤ 0 := by
        refine hH_abs.trans ?_
        refine Finset.sum_nonpos fun j _ ↦ ?_
        rw [hall0 j, mul_zero]
      have hHx0 : H i x = 0 := abs_eq_zero.mp (le_antisymm hH0 (abs_nonneg _))
      rw [hHx0]
      exact ⟨neg_lt_zero.mpr (hδ i), hδ i⟩
    · have hlt_A : |H i x| < η * A i := by
        have hlt_sum : ∑ j : Fin (n + 1), |(q j : ℝ) - M * t j| * |H i (B (b_vec j))| <
            ∑ j : Fin (n + 1), η * |H i (B (b_vec j))| := by
          obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin (n + 1), 0 < |H i (B (b_vec j₁))| := by
            by_contra hnone
            push Not at hnone
            have hA0 : A i ≤ 0 := Finset.sum_nonpos fun j _ ↦ hnone j
            linarith
          refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₁, Finset.mem_univ _, ?_⟩
          · exact mul_le_mul_of_nonneg_right (hq_approx j).le (abs_nonneg _)
          · exact mul_lt_mul_of_pos_right (hq_approx j₁) hj₁
        have hmulA : (∑ j : Fin (n + 1), η * |H i (B (b_vec j))|) = η * A i := by
          dsimp [A]; rw [Finset.mul_sum]
        exact hH_abs.trans_lt (hlt_sum.trans_eq hmulA)
      have hδ_lt : η * A i < δ i := by
        calc
          η * A i ≤ (δ i / (2 * A i)) * A i :=
            mul_le_mul_of_nonneg_right (hη_bound i hAi_pos) hAi_pos.le
          _ = δ i / 2 := by
            have hne : A i ≠ 0 := hAi_pos.ne'
            field_simp [hne]
          _ < δ i := half_lt_self (hδ i)
      exact abs_lt.mp (hlt_A.trans hδ_lt)
  have hx_lt1 : hamelMaxCoord B x < 1 := hsub hx_nhds
  let S : Finset ι := Finset.univ.image b_vec
  have hS_ne : S.Nonempty := ⟨b_vec j₀, Finset.mem_image_of_mem b_vec (Finset.mem_univ j₀)⟩
  let q_ext : ι → ℚ := fun b ↦ if h : ∃ j : Fin (n + 1), b_vec j = b then q h.choose else 0
  have hx_eq_sum : x = ∑ b ∈ S, (q_ext b : ℝ) * B b := by
    dsimp [x]
    rw [Finset.sum_image (f := fun b ↦ (q_ext b : ℝ) * B b)
      (fun j₁ _ j₂ _ heq ↦ hb_inj heq)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hex : ∃ j' : Fin (n + 1), b_vec j' = b_vec j := ⟨j, rfl⟩
    have hq_eq : q_ext (b_vec j) = q j := by
      dsimp [q_ext]
      rw [dite_eq_left hex, hb_inj hex.choose_spec]
    rw [hq_eq]
  have hmax_eq : hamelMaxCoord B x = S.sup' hS_ne fun b ↦ |(q_ext b : ℝ)| := by
    rw [hx_eq_sum]
    exact hamelMaxCoord_basis_mul B hS_ne q_ext
  have hqj₀_gt1 : 1 < |(q j₀ : ℝ)| := by
    have hMt_eq : |M * t j₀| = 3 := by
      rw [abs_mul, abs_of_pos hM_pos]
      dsimp [M]
      field_simp [abs_pos.mpr hj₀_ne]
    have h1 : |M * t j₀| - |(q j₀ : ℝ) - M * t j₀| ≤ |(q j₀ : ℝ)| := by
      have htri := abs_add_le (q j₀ : ℝ) (M * t j₀ - (q j₀ : ℝ))
      have heq : (q j₀ : ℝ) + (M * t j₀ - (q j₀ : ℝ)) = M * t j₀ := by ring
      rw [heq, abs_sub_comm] at htri
      linarith
    linarith [hq_approx j₀]
  have hge_qj₀ : |(q j₀ : ℝ)| ≤ hamelMaxCoord B x := by
    rw [hmax_eq]
    have hmem : b_vec j₀ ∈ S := Finset.mem_image_of_mem b_vec (Finset.mem_univ j₀)
    have hle := Finset.le_sup' (fun b ↦ |(q_ext b : ℝ)|) hmem
    have hex : ∃ j' : Fin (n + 1), b_vec j' = b_vec j₀ := ⟨j₀, rfl⟩
    have hq_eq : q_ext (b_vec j₀) = q j₀ := by
      dsimp [q_ext]
      rw [dite_eq_left hex, hb_inj hex.choose_spec]
    rwa [hq_eq] at hle
  linarith

/-- There exists a bilaterally $\mathbb{Q}$-continuous function `f : ℝ → ℝ` that is not
$\tau_{\mathcal{H}}$-continuous at `0` (`\label{thm:5.7}`). -/
theorem exists_isBilaterallyQContinuous_not_continuousAt_tauH_zero :
    ∃ f : ℝ → ℝ, IsBilaterallyQContinuous f ∧
      ¬ @ContinuousAt ℝ ℝ tauH inferInstance f 0 ∧ ¬ IsTauHContinuous f := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  refine ⟨hamelMaxCoord B, hamelMaxCoord_isBilaterallyQContinuous B,
    not_continuousAt_tauH_zero_hamelMaxCoord B, ?_⟩
  intro htauH
  exact not_continuousAt_tauH_zero_hamelMaxCoord B (@Continuous.continuousAt _ _ tauH _ _ 0 htauH)

end HamelMaxCoordSection

end Papers.arxiv_2608_16942

end



