module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Xu Yang, "Exact
   three-component covers in 2-coloured random bipartite graphs", arXiv:2609.17567,
   https://arxiv.org/abs/2609.17567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_17567/README.md.
-/

public import PaperLib.Probability.Combinatorics.BipartiteRandomGraph
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Uniform log n-Expansion for Unions of Common Neighbourhoods in G(n, n, p)

This module formalizes the uniform $\log n$-expansion lemma for unions of common neighbourhoods
in $G(n, n, p)$ from Xiao-Chuan Liu and Xu Yang's paper *"Exact three-component covers in
2-coloured random bipartite graphs"* (`arXiv:2609.17567`):

- `Papers.arxiv_2609_17567.lognExpandRate`,
  `Papers.arxiv_2609_17567.lognExpandRate_nonneg`,
  `Papers.arxiv_2609_17567.tendsto_lognExpandRate_atTop`: explicit diverging rate function
  $\omega(n) \to \infty$ when $p(n) \gg \sqrt{\log n / n}$.
- `Papers.arxiv_2609_17567.logn_expanding_rate` and
  `Papers.arxiv_2609_17567.logn_expanding`: with high probability, simultaneously for every
  nonempty subset $S$ of at most $\sqrt{n / \log n}$ vertices in one bipartition class and every
  vertex $x' \notin S$ in the same class,
  $|\bigcup_{x \in S} (N(x') \cap N(x))| \ge |S| \log n \cdot \omega(n)$.
- `Papers.arxiv_2609_17567.union_codegree_lower_bound_of_lognExpanding_inl` and
  `Papers.arxiv_2609_17567.union_codegree_lower_bound_of_lognExpanding_inr`: deterministic
  subset expansion helpers handling arbitrary nonempty subsets by truncating at
  $\lfloor \sqrt{n / \log n} \rfloor$.

## Main declarations

- `Papers.arxiv_2609_17567.lognExpandRate`
- `Papers.arxiv_2609_17567.lognExpandRate_nonneg`
- `Papers.arxiv_2609_17567.tendsto_lognExpandRate_atTop`
- `Papers.arxiv_2609_17567.logn_expanding_rate`
- `Papers.arxiv_2609_17567.logn_expanding`
- `Papers.arxiv_2609_17567.union_codegree_lower_bound_of_lognExpanding_inl`
- `Papers.arxiv_2609_17567.union_codegree_lower_bound_of_lognExpanding_inr`

## Source correspondence

Corresponds to `3cps725.tex`, Section 2:
- `\label{logn_expanding}`:
  `Papers.arxiv_2609_17567.lognExpandRate`,
  `Papers.arxiv_2609_17567.tendsto_lognExpandRate_atTop`,
  `Papers.arxiv_2609_17567.logn_expanding_rate`,
  `Papers.arxiv_2609_17567.logn_expanding`,
  `Papers.arxiv_2609_17567.union_codegree_lower_bound_of_lognExpanding_inl`,
  `Papers.arxiv_2609_17567.union_codegree_lower_bound_of_lognExpanding_inr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17567

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

section UniformLognExpansion

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have hexp : Real.exp 1 < n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_lt_nat_of_three_le {n : ℕ} (hn : 3 ≤ n) : Real.log n < n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  linarith [Real.log_le_sub_one_of_pos hn_pos]

private lemma log_div_nat_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < Real.log n / n :=
  div_pos (by linarith [one_lt_log_of_three_le hn]) (by positivity)

private lemma tendsto_exp_sub_mul_log_atTop {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.exp ((c - f n) * Real.log n)) atTop (nhds 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ c - f n) atTop atBot :=
    tendsto_atTop_atBot.mpr fun b ↦
      eventually_atTop.mp ((hf.eventually_ge_atTop (c - b)).mono fun n hn ↦ by linarith)
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (c - f n)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 3, hf.eventually_ge_atTop c] with n hn hfn
  have hlog : 1 ≤ Real.log n := (one_lt_log_of_three_le hn).le
  have hnonneg : 0 ≤ f n - c := sub_nonneg.mpr hfn
  have hmul : f n - c ≤ (f n - c) * Real.log n := le_mul_of_one_le_right hnonneg hlog
  refine Real.exp_le_exp.mpr ?_
  linarith

private lemma finite_simpleGraph_fin_sum (n : ℕ) : Finite (SimpleGraph (Fin n ⊕ Fin n)) := by
  classical
  exact Finite.of_injective SimpleGraph.Adj SimpleGraph.adj_injective

private lemma prob_real_eq_one_sub_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) :
    μ.real S = 1 - μ.real Sᶜ := by
  have hadd := measureReal_add_measureReal_compl (μ := μ) hS
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd ⊢
  linarith

private lemma one_sub_one_sub_pow_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ)
    (hrm : r * m ≤ 1) :
    (1 / 2 : ℝ) * (r * m) ≤ 1 - (1 - r) ^ m := by
  have hgeom : 1 - (1 - r) ^ m = r * ∑ k ∈ Finset.range m, (1 - r) ^ k := by
    have h := geom_sum_mul (1 - r) m
    have h1 : (1 - r) - 1 = -r := by ring
    rw [h1] at h
    linarith
  have hbern : ∀ k : ℕ, 1 - (k : ℝ) * r ≤ (1 - r) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have h1 : (1 - (k : ℝ) * r) * (1 - r) ≤ (1 - r) ^ k * (1 - r) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hr1)
      have h2 : 0 ≤ (k : ℝ) * r ^ 2 := by positivity
      push_cast
      linarith
  have hsum_le : ∑ k ∈ Finset.range m, (1 - (k : ℝ) * r) ≤
      ∑ k ∈ Finset.range m, (1 - r) ^ k :=
    Finset.sum_le_sum fun k _ ↦ hbern k
  have hsum_id : ∑ k ∈ Finset.range m, (1 - (k : ℝ) * r) =
      (m : ℝ) - r * ∑ k ∈ Finset.range m, (k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul]
    ring
  have htri : ∑ k ∈ Finset.range m, (k : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
    have hnat : 2 * ∑ k ∈ Finset.range m, k ≤ m ^ 2 := by
      rw [mul_comm 2, Finset.sum_range_id_mul_two]
      nlinarith [Nat.sub_le m 1]
    have hreal : ((2 * ∑ k ∈ Finset.range m, k : ℕ) : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hreal
    linarith
  have hpoly : (1 / 2 : ℝ) * (r * m) ≤ r * ((m : ℝ) - r * ((m : ℝ) ^ 2 / 2)) := by
    have hrm0 : 0 ≤ r * (m : ℝ) := mul_nonneg hr0 (Nat.cast_nonneg m)
    have hquad : (r * m) ^ 2 ≤ r * m := by nlinarith
    linarith
  calc (1 / 2 : ℝ) * (r * m)
      ≤ r * ((m : ℝ) - r * ((m : ℝ) ^ 2 / 2)) := hpoly
    _ ≤ r * ((m : ℝ) - r * ∑ k ∈ Finset.range m, (k : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hr0
        linarith [mul_le_mul_of_nonneg_left htri hr0]
    _ = r * ∑ k ∈ Finset.range m, (1 - (k : ℝ) * r) := by rw [hsum_id]
    _ ≤ r * ∑ k ∈ Finset.range m, (1 - r) ^ k := mul_le_mul_of_nonneg_left hsum_le hr0
    _ = 1 - (1 - r) ^ m := hgeom.symm

private lemma one_sub_one_sub_pow_ge_of_one_lt {r : ℝ} (hr1 : r ≤ 1) (m : ℕ)
    (hrm : 1 < r * m) :
    1 - Real.exp (-1) ≤ 1 - (1 - r) ^ m := by
  have hexp : (1 - r) ^ m ≤ Real.exp (-1) := by
    calc (1 - r) ^ m
        ≤ (Real.exp (-r)) ^ m :=
          pow_le_pow_left₀ (sub_nonneg.mpr hr1) (by linarith [Real.add_one_le_exp (-r)]) m
      _ = Real.exp (-(r * m)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Explicit expansion rate function for unions of common neighbourhoods in $G(n, n, p)$ when
$p(n) \gg \sqrt{\log n / n}$. -/
@[expose] noncomputable def lognExpandRate (p : ℕ → unitInterval) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    min ((1 / 2 : ℝ) * ((p n : ℝ) / Real.sqrt (Real.log n / n)) ^ 2)
      ((1 - Real.exp (-1)) * ((p n : ℝ) / Real.sqrt (Real.log n / n)))

/-- Definitional expansion of `lognExpandRate`. -/
lemma lognExpandRate_def (p : ℕ → unitInterval) (n : ℕ) :
    lognExpandRate p n =
      (1 / 2 : ℝ) *
        min ((1 / 2 : ℝ) * ((p n : ℝ) / Real.sqrt (Real.log n / n)) ^ 2)
          ((1 - Real.exp (-1)) * ((p n : ℝ) / Real.sqrt (Real.log n / n))) :=
  rfl

/-- Nonnegativity of `lognExpandRate p n` for all `n : ℕ`. -/
lemma lognExpandRate_nonneg (p : ℕ → unitInterval) (n : ℕ) : 0 ≤ lognExpandRate p n := by
  dsimp [lognExpandRate]
  refine mul_nonneg (by norm_num) (le_min (by positivity) ?_)
  have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  exact mul_nonneg (sub_nonneg.mpr hexp) (div_nonneg (p n).2.1 (Real.sqrt_nonneg _))

/-- When $p(n) \gg \sqrt{\log n / n}$, the explicit expansion rate `lognExpandRate p n` diverges
to `Filter.atTop`. -/
theorem tendsto_lognExpandRate_atTop {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) / Real.sqrt (Real.log n / n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (lognExpandRate p) Filter.atTop Filter.atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  set c : ℝ := 1 - Real.exp (-1)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hp (Real.sqrt (4 * max b 0))
  obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp hp (2 * max b 0 / c)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let α : ℝ := (p n : ℝ) / Real.sqrt (Real.log n / n)
  have h1 : Real.sqrt (4 * max b 0) ≤ α := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : 2 * max b 0 / c ≤ α := hN₂ n (le_trans (le_max_right _ _) hn)
  have hsq : 4 * max b 0 ≤ α ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hlin : 2 * max b 0 ≤ c * α := (div_le_iff₀' hc).mp h2
  have hb1 : 2 * b ≤ (1 / 2 : ℝ) * α ^ 2 := by linarith [le_max_left b 0]
  have hb2 : 2 * b ≤ c * α := by linarith [le_max_left b 0]
  have hmin : 2 * b ≤ min ((1 / 2 : ℝ) * α ^ 2) (c * α) := le_min hb1 hb2
  dsimp [lognExpandRate, c, α] at hmin ⊢
  linarith

private lemma logn_expected_lower_bound {p : ℕ → unitInterval} {n : ℕ} (hn : 3 ≤ n)
    {m : ℕ} (hm : (m : ℝ) ≤ Real.sqrt (n / Real.log n)) :
    2 * lognExpandRate p n * ((m : ℝ) * Real.log n) ≤
      (n : ℝ) * ((p n : ℝ) * (1 - (1 - (p n : ℝ)) ^ m)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := by linarith [one_lt_log_of_three_le hn]
  have hlog_div : 0 < Real.log n / n := log_div_nat_pos_of_three_le hn
  let α : ℝ := (p n : ℝ) / Real.sqrt (Real.log n / n)
  have hα_nonneg : 0 ≤ α := div_nonneg (p n).2.1 (Real.sqrt_nonneg _)
  have hω_le1 : 2 * lognExpandRate p n ≤ (1 / 2 : ℝ) * α ^ 2 := by
    dsimp [lognExpandRate, α]
    linarith [min_le_left ((1 / 2 : ℝ) * α ^ 2) ((1 - Real.exp (-1)) * α)]
  have hω_le2 : 2 * lognExpandRate p n ≤ (1 - Real.exp (-1)) * α := by
    dsimp [lognExpandRate, α]
    linarith [min_le_right ((1 / 2 : ℝ) * α ^ 2) ((1 - Real.exp (-1)) * α)]
  by_cases hpm : (p n : ℝ) * m ≤ 1
  · have hq : (1 / 2 : ℝ) * ((p n : ℝ) * m) ≤ 1 - (1 - (p n : ℝ)) ^ m :=
      one_sub_one_sub_pow_ge (p n).2.1 (p n).2.2 m hpm
    have hnp : (n : ℝ) * (p n : ℝ) ^ 2 = α ^ 2 * Real.log n := by
      dsimp [α]
      rw [div_pow, Real.sq_sqrt hlog_div.le]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hlog_ne : Real.log n ≠ 0 := hlog_pos.ne'
      field_simp
    have hEq : ((1 / 2 : ℝ) * α ^ 2) * ((m : ℝ) * Real.log n) =
        (n : ℝ) * (p n : ℝ) * ((1 / 2 : ℝ) * ((p n : ℝ) * m)) := by
      calc ((1 / 2 : ℝ) * α ^ 2) * ((m : ℝ) * Real.log n)
          = (1 / 2 : ℝ) * (α ^ 2 * Real.log n) * m := by ring
        _ = (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ) ^ 2) * m := by rw [← hnp]
        _ = (n : ℝ) * (p n : ℝ) * ((1 / 2 : ℝ) * ((p n : ℝ) * m)) := by ring
    calc 2 * lognExpandRate p n * ((m : ℝ) * Real.log n)
        ≤ ((1 / 2 : ℝ) * α ^ 2) * ((m : ℝ) * Real.log n) :=
          mul_le_mul_of_nonneg_right hω_le1 (by positivity)
      _ = (n : ℝ) * (p n : ℝ) * ((1 / 2 : ℝ) * ((p n : ℝ) * m)) := hEq
      _ ≤ (n : ℝ) * (p n : ℝ) * (1 - (1 - (p n : ℝ)) ^ m) :=
          mul_le_mul_of_nonneg_left hq (mul_nonneg hn_pos.le (p n).2.1)
      _ = (n : ℝ) * ((p n : ℝ) * (1 - (1 - (p n : ℝ)) ^ m)) := by ring
  · push Not at hpm
    have hq : 1 - Real.exp (-1) ≤ 1 - (1 - (p n : ℝ)) ^ m :=
      one_sub_one_sub_pow_ge_of_one_lt (p n).2.2 m hpm
    have hsqrt_eq : Real.sqrt (n / Real.log n) * Real.log n = Real.sqrt (n * Real.log n) := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
      have hne : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      field_simp
      rw [Real.sq_sqrt hlog_pos.le]
    have hmlog_le : (m : ℝ) * Real.log n ≤ Real.sqrt (n * Real.log n) := by
      calc (m : ℝ) * Real.log n
          ≤ Real.sqrt (n / Real.log n) * Real.log n :=
            mul_le_mul_of_nonneg_right hm hlog_pos.le
        _ = Real.sqrt (n * Real.log n) := hsqrt_eq
    have hnp_eq : (n : ℝ) * (p n : ℝ) = α * Real.sqrt (n * Real.log n) := by
      dsimp [α]
      rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hn_pos.le]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hsqrt_ne : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
      ring
    have hexp_nonneg : 0 ≤ (1 - Real.exp (-1)) * α :=
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))) hα_nonneg
    calc 2 * lognExpandRate p n * ((m : ℝ) * Real.log n)
        ≤ ((1 - Real.exp (-1)) * α) * ((m : ℝ) * Real.log n) :=
          mul_le_mul_of_nonneg_right hω_le2 (by positivity)
      _ ≤ ((1 - Real.exp (-1)) * α) * Real.sqrt (n * Real.log n) :=
          mul_le_mul_of_nonneg_left hmlog_le hexp_nonneg
      _ = (n : ℝ) * (p n : ℝ) * (1 - Real.exp (-1)) := by
          rw [hnp_eq]
          ring
      _ ≤ (n : ℝ) * (p n : ℝ) * (1 - (1 - (p n : ℝ)) ^ m) :=
          mul_le_mul_of_nonneg_left hq (mul_nonneg hn_pos.le (p n).2.1)
      _ = (n : ℝ) * ((p n : ℝ) * (1 - (1 - (p n : ℝ)) ^ m)) := by ring

/-- When $p(n) \gg \sqrt{\log n / n}$, with high probability every nonempty subset $S$ of at most
$\sqrt{n / \log n}$ vertices in one part and vertex $x' \notin S$ in the same part satisfy
$|\bigcup_{x \in S} (N(x') \cap N(x))| \ge |S| \log n \cdot \mathrm{lognExpandRate}(p, n)$. -/
theorem logn_expanding_rate {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) / Real.sqrt (Real.log n / n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real
        {G : SimpleGraph (Fin n ⊕ Fin n) |
          (∀ x' : Fin n, ∀ S : Finset (Fin n),
            x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
            (S.card : ℝ) * Real.log n * lognExpandRate p n ≤
              ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ)) ∧
          (∀ y' : Fin n, ∀ T : Finset (Fin n),
            y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
            (T.card : ℝ) * Real.log n * lognExpandRate p n ≤
              ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))})
      Filter.atTop (nhds 1) := by
  classical
  let Good : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n ⊕ Fin n) |
      (∀ x' : Fin n, ∀ S : Finset (Fin n),
        x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (S.card : ℝ) * Real.log n * lognExpandRate p n ≤
          ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ)) ∧
      (∀ y' : Fin n, ∀ T : Finset (Fin n),
        y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (T.card : ℝ) * Real.log n * lognExpandRate p n ≤
          ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))}
  have hω_top : Tendsto (lognExpandRate p) atTop atTop := tendsto_lognExpandRate_atTop hp
  have hexp_lim : Tendsto
      (fun n : ℕ ↦ 4 * Real.exp ((2 - lognExpandRate p n / 4) * Real.log n)) atTop (nhds 0) := by
    simpa using (tendsto_exp_sub_mul_log_atTop (hω_top.atTop_div_const (by norm_num)) 2).const_mul 4
  have hcompl_lim : Tendsto
      (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (Good n)ᶜ)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 3, hω_top.eventually_ge_atTop 12] with n hn hω12
    let μ := SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)
    let pairs : Finset (Fin n × Finset (Fin n)) :=
      (Finset.univ ×ˢ Finset.univ).filter fun xS ↦
        xS.1 ∉ xS.2 ∧ 1 ≤ xS.2.card ∧ (xS.2.card : ℝ) ≤ Real.sqrt (n / Real.log n)
    let B_inl : Fin n × Finset (Fin n) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun xS ↦
      {G | ((⋃ x ∈ xS.2, G.neighborSet (Sum.inl xS.1) ∩ G.neighborSet (Sum.inl x)).ncard : ℝ) ≤
        (xS.2.card : ℝ) * Real.log n * lognExpandRate p n}
    let B_inr : Fin n × Finset (Fin n) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun xS ↦
      {G | ((⋃ y ∈ xS.2, G.neighborSet (Sum.inr xS.1) ∩ G.neighborSet (Sum.inr y)).ncard : ℝ) ≤
        (xS.2.card : ℝ) * Real.log n * lognExpandRate p n}
    have hsub : (Good n)ᶜ ⊆ (⋃ xS ∈ pairs, B_inl xS) ∪ (⋃ xS ∈ pairs, B_inr xS) := by
      intro G hG
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hG
      by_cases h1 : ∀ x' : Fin n, ∀ S : Finset (Fin n),
          x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
          (S.card : ℝ) * Real.log n * lognExpandRate p n ≤
            ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ)
      · obtain ⟨y', T, hy', hT1, hTle, hlt⟩ := hG h1
        have hyT : (y', T) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hy', hT1, hTle⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨(y', T), hyT, hlt.le⟩)
      · push Not at h1
        obtain ⟨x', S, hx', hS1, hSle, hlt⟩ := h1
        have hxS : (x', S) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hx', hS1, hSle⟩
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨(x', S), hxS, hlt.le⟩)
    have hterm_inl : ∀ xS ∈ pairs, μ.real (B_inl xS) ≤
        Real.exp (-(lognExpandRate p n / 4) * (xS.2.card : ℝ) * Real.log n) := by
      intro xS hxS
      obtain ⟨_, hx', _, hSle⟩ := Finset.mem_filter.mp hxS
      have hexp_le := logn_expected_lower_bound (p := p) hn hSle
      have hthr : (xS.2.card : ℝ) * Real.log n * lognExpandRate p n ≤
          (1 - (1 / 2 : ℝ)) *
            ((n : ℝ) * ((p n : ℝ) * (1 - (1 - (p n : ℝ)) ^ xS.2.card))) := by
        linarith
      have hsub_ev : B_inl xS ⊆
          {G : SimpleGraph (Fin n ⊕ Fin n) |
            ((⋃ x ∈ xS.2, G.neighborSet (Sum.inl xS.1) ∩
              G.neighborSet (Sum.inl x)).ncard : ℝ) ≤
              (1 - (1 / 2 : ℝ)) *
                ((n : ℝ) * ((p n : ℝ) * (1 - (1 - (p n : ℝ)) ^ xS.2.card)))} :=
        fun G hG ↦ hG.trans hthr
      have hchern := SimpleGraph.bipartiteRandom_real_union_codegree_inl_le_mul
        (A := Fin n) (B := Fin n) (p n) xS.1 xS.2 hx' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Fintype.card_fin] at hchern
      change μ.real _ ≤ _ at hchern
      refine (measureReal_mono hsub_ev).trans (hchern.trans (Real.exp_le_exp.mpr ?_))
      linarith
    have hterm_inr : ∀ xS ∈ pairs, μ.real (B_inr xS) ≤
        Real.exp (-(lognExpandRate p n / 4) * (xS.2.card : ℝ) * Real.log n) := by
      intro xS hxS
      obtain ⟨_, hx', _, hSle⟩ := Finset.mem_filter.mp hxS
      have hexp_le := logn_expected_lower_bound (p := p) hn hSle
      have hthr : (xS.2.card : ℝ) * Real.log n * lognExpandRate p n ≤
          (1 - (1 / 2 : ℝ)) *
            ((n : ℝ) * ((p n : ℝ) * (1 - (1 - (p n : ℝ)) ^ xS.2.card))) := by
        linarith
      have hsub_ev : B_inr xS ⊆
          {G : SimpleGraph (Fin n ⊕ Fin n) |
            ((⋃ y ∈ xS.2, G.neighborSet (Sum.inr xS.1) ∩
              G.neighborSet (Sum.inr y)).ncard : ℝ) ≤
              (1 - (1 / 2 : ℝ)) *
                ((n : ℝ) * ((p n : ℝ) * (1 - (1 - (p n : ℝ)) ^ xS.2.card)))} :=
        fun G hG ↦ hG.trans hthr
      have hchern := SimpleGraph.bipartiteRandom_real_union_codegree_inr_le_mul
        (A := Fin n) (B := Fin n) (p n) xS.1 xS.2 hx' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Fintype.card_fin] at hchern
      change μ.real _ ≤ _ at hchern
      refine (measureReal_mono hsub_ev).trans (hchern.trans (Real.exp_le_exp.mpr ?_))
      linarith
    have hsum_bound :
        ∑ xS ∈ pairs, Real.exp (-(lognExpandRate p n / 4) * (xS.2.card : ℝ) * Real.log n) ≤
          2 * Real.exp ((2 - lognExpandRate p n / 4) * Real.log n) := by
      have hmaps : ∀ xS ∈ pairs, xS.2.card ∈ Finset.Icc 1 n := by
        intro xS hxS
        obtain ⟨_, _, hS1, _⟩ := Finset.mem_filter.mp hxS
        refine Finset.mem_Icc.mpr ⟨hS1, ?_⟩
        simpa using Finset.card_le_univ xS.2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      let r : ℝ := Real.exp ((2 - lognExpandRate p n / 4) * Real.log n)
      have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
      have hlog1 : 1 < Real.log n := one_lt_log_of_three_le hn
      have hr_le : r ≤ 1 / 2 := by
        have hle1 : (2 - lognExpandRate p n / 4) * Real.log n ≤ -1 := by nlinarith
        have hexp1 : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr hle1
        have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          exact inv_anti₀ (by norm_num) h2
        exact hexp1.trans hexp_half
      have hfib : ∀ m ∈ Finset.Icc 1 n,
          (∑ xS ∈ pairs.filter (fun xS ↦ xS.2.card = m),
            Real.exp (-(lognExpandRate p n / 4) * (xS.2.card : ℝ) * Real.log n)) ≤ r ^ m := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hconst : (∑ xS ∈ pairs.filter (fun xS ↦ xS.2.card = m),
            Real.exp (-(lognExpandRate p n / 4) * (xS.2.card : ℝ) * Real.log n)) =
            ((pairs.filter (fun xS ↦ xS.2.card = m)).card : ℝ) *
              Real.exp (-(lognExpandRate p n / 4) * (m : ℝ) * Real.log n) := by
          rw [Finset.sum_congr rfl (fun xS hxS ↦ by rw [(Finset.mem_filter.mp hxS).2]),
            Finset.sum_const, nsmul_eq_mul]
        have hcard_nat : (pairs.filter (fun xS ↦ xS.2.card = m)).card ≤ n ^ (2 * m) := by
          have hsub_prod : pairs.filter (fun xS ↦ xS.2.card = m) ⊆
              (Finset.univ : Finset (Fin n)) ×ˢ
                ((Finset.univ : Finset (Fin n)).powersetCard m) := by
            intro xS hxS
            rw [Finset.mem_filter] at hxS
            exact Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hxS.2⟩⟩
          calc (pairs.filter (fun xS ↦ xS.2.card = m)).card
              ≤ ((Finset.univ : Finset (Fin n)) ×ˢ
                  ((Finset.univ : Finset (Fin n)).powersetCard m)).card :=
                Finset.card_le_card hsub_prod
            _ = n * Nat.choose n m := by simp
            _ ≤ n * n ^ m := Nat.mul_le_mul_left n (Nat.choose_le_pow n m)
            _ = n ^ (m + 1) := by ring
            _ ≤ n ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
        have hn_pos : (0 : ℝ) < n := by positivity
        have hcard_real : ((pairs.filter (fun xS ↦ xS.2.card = m)).card : ℝ) ≤
            Real.exp (2 * (m : ℝ) * Real.log n) := by
          have h1 : ((pairs.filter (fun xS ↦ xS.2.card = m)).card : ℝ) ≤ (n : ℝ) ^ (2 * m) := by
            exact_mod_cast hcard_nat
          have h2 : (n : ℝ) ^ (2 * m) = Real.exp (2 * (m : ℝ) * Real.log n) := by
            have hpow_exp : Real.exp (((2 * m : ℕ) : ℝ) * Real.log n) =
                Real.exp (Real.log n) ^ (2 * m) :=
              Real.exp_nat_mul (Real.log n) (2 * m)
            rw [Real.exp_log hn_pos] at hpow_exp
            rw [← hpow_exp]
            congr 1
            push_cast
            ring
          linarith
        rw [hconst]
        calc ((pairs.filter (fun xS ↦ xS.2.card = m)).card : ℝ) *
              Real.exp (-(lognExpandRate p n / 4) * (m : ℝ) * Real.log n)
            ≤ Real.exp (2 * (m : ℝ) * Real.log n) *
                Real.exp (-(lognExpandRate p n / 4) * (m : ℝ) * Real.log n) :=
              mul_le_mul_of_nonneg_right hcard_real (Real.exp_pos _).le
          _ = Real.exp ((m : ℝ) * ((2 - lognExpandRate p n / 4) * Real.log n)) := by
              rw [← Real.exp_add]
              congr 1
              ring
          _ = r ^ m := by
              dsimp [r]
              rw [← Real.exp_nat_mul]
      have hgeom : ∑ m ∈ Finset.Icc 1 n, r ^ m ≤ 2 * r := by
        have hIcc : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, r ^ m = r * ∑ k ∈ Finset.range N, r ^ k := by
          intro N
          induction N with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, mul_add, pow_succ']
        have hsum_range : ∑ k ∈ Finset.range n, r ^ k ≤ 2 := by
          have hne : r ≠ 1 := by linarith
          rw [geom_sum_eq hne]
          have hnum : r ^ n - 1 ≤ 0 := sub_nonpos.mpr (pow_le_one₀ hr_nonneg (by linarith))
          have hden : r - 1 ≤ -(1 / 2 : ℝ) := by linarith
          rw [div_le_iff_of_neg (by linarith)]
          linarith [pow_nonneg hr_nonneg n]
        calc ∑ m ∈ Finset.Icc 1 n, r ^ m
            = r * ∑ k ∈ Finset.range n, r ^ k := hIcc n
          _ ≤ r * 2 := mul_le_mul_of_nonneg_left hsum_range hr_nonneg
          _ = 2 * r := mul_comm r 2
      exact (Finset.sum_le_sum hfib).trans hgeom
    calc μ.real (Good n)ᶜ
        ≤ μ.real ((⋃ xS ∈ pairs, B_inl xS) ∪ (⋃ xS ∈ pairs, B_inr xS)) :=
          measureReal_mono hsub
      _ ≤ μ.real (⋃ xS ∈ pairs, B_inl xS) + μ.real (⋃ xS ∈ pairs, B_inr xS) :=
          measureReal_union_le _ _
      _ ≤ (∑ xS ∈ pairs, μ.real (B_inl xS)) + (∑ xS ∈ pairs, μ.real (B_inr xS)) :=
          add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
      _ ≤ (∑ xS ∈ pairs, Real.exp (-(lognExpandRate p n / 4) * (xS.2.card : ℝ) * Real.log n)) +
          (∑ xS ∈ pairs, Real.exp (-(lognExpandRate p n / 4) * (xS.2.card : ℝ) * Real.log n)) :=
          add_le_add (Finset.sum_le_sum hterm_inl) (Finset.sum_le_sum hterm_inr)
      _ ≤ 4 * Real.exp ((2 - lognExpandRate p n / 4) * Real.log n) := by linarith
  have hgood_eq : (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (Good n)) =
      (fun n : ℕ ↦ 1 - (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (Good n)ᶜ) := by
    funext n
    have : Finite (SimpleGraph (Fin n ⊕ Fin n)) := finite_simpleGraph_fin_sum n
    exact prob_real_eq_one_sub_compl _ (Set.toFinite (Good n)).measurableSet
  rw [hgood_eq]
  simpa using tendsto_const_nhds.sub hcompl_lim

/-- When $p(n) \gg \sqrt{\log n / n}$, there exists a function $\omega(n) \to \infty$ such that
with high probability every nonempty subset $S$ of at most $\sqrt{n / \log n}$ vertices in one
part and vertex $x' \notin S$ in the same part satisfy
$|\bigcup_{x \in S} (N(x') \cap N(x))| \ge |S| \log n \cdot \omega(n)$. -/
theorem logn_expanding {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) / Real.sqrt (Real.log n / n))
      Filter.atTop Filter.atTop) :
    ∃ ω : ℕ → ℝ, Filter.Tendsto ω Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real
          {G : SimpleGraph (Fin n ⊕ Fin n) |
            (∀ x' : Fin n, ∀ S : Finset (Fin n),
              x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
              (S.card : ℝ) * Real.log n * ω n ≤
                ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ)) ∧
            (∀ y' : Fin n, ∀ T : Finset (Fin n),
              y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
              (T.card : ℝ) * Real.log n * ω n ≤
                ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))})
        Filter.atTop (nhds 1) :=
  ⟨lognExpandRate p, tendsto_lognExpandRate_atTop hp, logn_expanding_rate hp⟩

private lemma union_inter_lower_bound_aux {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → Set (Fin n ⊕ Fin n)) {ω : ℝ} (hω : 0 ≤ ω)
    (hf : ∀ x' : Fin n, ∀ S : Finset (Fin n),
      x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (S.card : ℝ) * Real.log n * ω ≤ ((⋃ x ∈ S, f x' ∩ f x).ncard : ℝ))
    {x' : Fin n} {T : Finset (Fin n)} (hx' : x' ∉ T) (hT : T.Nonempty) :
    min ((T.card : ℝ) * Real.log n) ((1 / 2 : ℝ) * Real.sqrt (n * Real.log n)) * ω ≤
      ((⋃ x ∈ T, f x' ∩ f x).ncard : ℝ) := by
  by_cases hTle : (T.card : ℝ) ≤ Real.sqrt (n / Real.log n)
  · have hS := hf x' T hx' hT.card_pos hTle
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hω).trans hS
  · push Not at hTle
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := by linarith [one_lt_log_of_three_le hn]
    have hlog_lt : Real.log n < n := log_lt_nat_of_three_le hn
    have hy1 : ((1 : ℕ) : ℝ) ≤ Real.sqrt (n / Real.log n) := by
      rw [Nat.cast_one]
      exact Real.one_le_sqrt.mpr ((one_le_div hlog_pos).mpr hlog_lt.le)
    let k : ℕ := Nat.floor (Real.sqrt (n / Real.log n))
    have hk1 : 1 ≤ k := Nat.le_floor hy1
    have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (n / Real.log n) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hkT : k ≤ T.card := by
      have hlt : (k : ℝ) < (T.card : ℝ) := hk_le_sqrt.trans_lt hTle
      exact (Nat.cast_lt.mp hlt).le
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hkT
    have hx'S : x' ∉ S := fun h ↦ hx' (hST h)
    have hS1 : 1 ≤ S.card := hScard ▸ hk1
    have hSle : (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) := by
      rw [hScard]
      exact hk_le_sqrt
    have hS_bound := hf x' S hx'S hS1 hSle
    have hsub_union : (⋃ x ∈ S, f x' ∩ f x) ⊆ (⋃ x ∈ T, f x' ∩ f x) :=
      Set.biUnion_subset_biUnion_left hST
    have hncard_le : ((⋃ x ∈ S, f x' ∩ f x).ncard : ℝ) ≤
        ((⋃ x ∈ T, f x' ∩ f x).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub_union (Set.toFinite _)
    have hk_half : (1 / 2 : ℝ) * Real.sqrt (n / Real.log n) ≤ (k : ℝ) := by
      have hlt_floor : Real.sqrt (n / Real.log n) < (k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      by_cases hy2 : Real.sqrt (n / Real.log n) < 2 <;> linarith
    have hsqrt_eq : Real.sqrt (n / Real.log n) * Real.log n = Real.sqrt (n * Real.log n) := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
      have hne : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      field_simp
      rw [Real.sq_sqrt hlog_pos.le]
    have hSlog_ge : (1 / 2 : ℝ) * Real.sqrt (n * Real.log n) ≤ (S.card : ℝ) * Real.log n := by
      rw [hScard, ← hsqrt_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk_half hlog_pos.le
    calc min ((T.card : ℝ) * Real.log n) ((1 / 2 : ℝ) * Real.sqrt (n * Real.log n)) * ω
        ≤ ((1 / 2 : ℝ) * Real.sqrt (n * Real.log n)) * ω :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hω
      _ ≤ ((S.card : ℝ) * Real.log n) * ω :=
          mul_le_mul_of_nonneg_right hSlog_ge hω
      _ ≤ ((⋃ x ∈ S, f x' ∩ f x).ncard : ℝ) := hS_bound
      _ ≤ ((⋃ x ∈ T, f x' ∩ f x).ncard : ℝ) := hncard_le

/-- Deterministic left-part subset expansion helper: if `G` satisfies uniform $\log n$-expansion
up to $\sqrt{n / \log n}$ with rate `ω ≥ 0` and `n ≥ 3`, then any nonempty subset `T` of left
vertices with `x' ∉ T` satisfies
`min (|T| * log n) ((1 / 2) * √(n * log n)) * ω ≤ |⋃ x ∈ T, N(inl x') ∩ N(inl x)|`. -/
theorem union_codegree_lower_bound_of_lognExpanding_inl
    {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n ⊕ Fin n)} {ω : ℝ} (hω : 0 ≤ ω)
    (hG : ∀ x' : Fin n, ∀ S : Finset (Fin n),
      x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (S.card : ℝ) * Real.log n * ω ≤
        ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ))
    {x' : Fin n} {T : Finset (Fin n)} (hx' : x' ∉ T) (hT : T.Nonempty) :
    min ((T.card : ℝ) * Real.log n) ((1 / 2 : ℝ) * Real.sqrt (n * Real.log n)) * ω ≤
      ((⋃ x ∈ T, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ) :=
  union_inter_lower_bound_aux hn (fun x ↦ G.neighborSet (Sum.inl x)) hω hG hx' hT

/-- Deterministic right-part subset expansion helper: if `G` satisfies uniform $\log n$-expansion
up to $\sqrt{n / \log n}$ with rate `ω ≥ 0` and `n ≥ 3`, then any nonempty subset `T` of right
vertices with `y' ∉ T` satisfies
`min (|T| * log n) ((1 / 2) * √(n * log n)) * ω ≤ |⋃ y ∈ T, N(inr y') ∩ N(inr y)|`. -/
theorem union_codegree_lower_bound_of_lognExpanding_inr
    {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n ⊕ Fin n)} {ω : ℝ} (hω : 0 ≤ ω)
    (hG : ∀ y' : Fin n, ∀ S : Finset (Fin n),
      y' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (S.card : ℝ) * Real.log n * ω ≤
        ((⋃ y ∈ S, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))
    {y' : Fin n} {T : Finset (Fin n)} (hy' : y' ∉ T) (hT : T.Nonempty) :
    min ((T.card : ℝ) * Real.log n) ((1 / 2 : ℝ) * Real.sqrt (n * Real.log n)) * ω ≤
      ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ) :=
  union_inter_lower_bound_aux hn (fun y ↦ G.neighborSet (Sum.inr y)) hω hG hy' hT

end UniformLognExpansion

end Papers.arxiv_2609_17567
