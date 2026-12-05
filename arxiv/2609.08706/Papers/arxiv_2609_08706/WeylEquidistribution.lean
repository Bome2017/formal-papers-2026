module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2609_08706.Defs

import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Weyl's Equidistribution Theorem for Irrational Rotations

This module proves Weyl's equidistribution theorem (`\label{lem2}` in
`Chenyang20260908.tex`) unconditionally under standard Lean axioms,
and derives its two applications in the construction of minimal asymptotic bases of prescribed
density:

1. **Uniform distribution modulo $1$ (`tendsto_fract_count_Ico`)**: for every irrational $\theta$
   and every interval $[a, b) \subseteq [0, 1]$, the proportion of $1 \le n \le N$ with
   $\{n\theta\} \in [a, b)$ converges to $b - a$ as $N \to \infty$. The proof lifts continuous
   trapezoid functions on $[0, 1]$ vanishing at the endpoints to `AddCircle (1 : ℝ)` via
   `AddCircle.liftIco`, applies Kronecker–Weyl uniform Cesàro equidistribution
   (`AddCircle.tendstoUniformly_cesaro_add_left`), and closes the upper bound by partitioning
   $[0, 1) = [0, a) \sqcup [a, b) \sqcup [b, 1)$.
2. **Infinite visitation of open subintervals (`infinite_fract_mem_Ioo`)**: for every irrational
   $\theta$ and $0 \le a < b \le 1$, infinitely many positive integers $n \ge 1$ satisfy
   $\{n\theta\} \in (a, b)$.
3. **Asymptotic density of $C_0$ (`hasAsymptoticDensity_mul_fract_lt`)**: for $h \ge 1$,
   irrational $\theta$, and $\rho \in (0, 1)$, the set
   $\{h m : m \in \mathbb{N},\ \{m\theta\} < \rho\}$ has asymptotic density $\rho / h$.

## Main declarations

* `Papers.arxiv_2609_08706.tendsto_fract_count_Ico`
* `Papers.arxiv_2609_08706.infinite_fract_mem_Ioo`
* `Papers.arxiv_2609_08706.hasAsymptoticDensity_mul_fract_lt`

## Source correspondence

Corresponds to Section 2 of `Chenyang20260908.tex`
(`arXiv:2609.08706`):

* Lemma 2: `tendsto_fract_count_Ico`, `infinite_fract_mem_Ioo`.
* Density $d(C_0) = \rho / h = \alpha$ in the proof of Theorem 1:
  `hasAsymptoticDensity_mul_fract_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2609_08706

/-! ### 1. Continuous trapezoid functions and Weyl Cesàro averages -/

section WeylCesaro

/-- Piecewise linear trapezoid function on `ℝ` supported in `[u, v]` with ramp width `ε`. -/
private noncomputable def trap (u v ε x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - u) / ε) ((v - x) / ε)))

private lemma continuous_trap (u v ε : ℝ) : Continuous (trap u v ε) := by
  unfold trap
  fun_prop

private lemma trap_nonneg (u v ε x : ℝ) : 0 ≤ trap u v ε x :=
  le_max_left 0 _

private lemma trap_le_one (u v ε x : ℝ) : trap u v ε x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma trap_eq_zero_of_le_left {u v ε x : ℝ} (hε : 0 < ε) (hx : x ≤ u) :
    trap u v ε x = 0 := by
  unfold trap
  apply max_eq_left
  refine (min_le_right 1 _).trans ((min_le_left _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le

private lemma trap_eq_zero_of_ge_right {u v ε x : ℝ} (hε : 0 < ε) (hx : v ≤ x) :
    trap u v ε x = 0 := by
  unfold trap
  apply max_eq_left
  refine (min_le_right 1 _).trans ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le

private lemma trap_zero_eq_zero {u v ε : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    trap u v ε 0 = 0 :=
  trap_eq_zero_of_le_left hε hu

private lemma trap_one_eq_zero {u v ε : ℝ} (hε : 0 < ε) (hv : v ≤ 1) :
    trap u v ε 1 = 0 :=
  trap_eq_zero_of_ge_right hε hv

private lemma trap_le_indicator {u v ε x : ℝ} (hε : 0 < ε) :
    trap u v ε x ≤ if u ≤ x ∧ x < v then (1 : ℝ) else 0 := by
  split_ifs with hx
  · exact trap_le_one u v ε x
  · rw [not_and_or, not_le, not_lt] at hx
    rcases hx with hlt | hge
    · exact le_of_eq (trap_eq_zero_of_le_left hε hlt.le)
    · exact le_of_eq (trap_eq_zero_of_ge_right hε hge)

private lemma trap_eq_left_ramp {u v ε x : ℝ} (hε : 0 < ε) (huv : u + 2 * ε ≤ v)
    (hx1 : u ≤ x) (hx2 : x ≤ u + ε) :
    trap u v ε x = (x - u) / ε := by
  have h1 : 0 ≤ (x - u) / ε := div_nonneg (sub_nonneg.mpr hx1) hε.le
  have h2 : (x - u) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
  have h3 : (x - u) / ε ≤ (v - x) / ε :=
    div_le_div_of_nonneg_right (by linarith) hε.le
  unfold trap
  rw [min_eq_left h3, min_eq_right h2, max_eq_right h1]

private lemma trap_eq_one_mid {u v ε x : ℝ} (hε : 0 < ε)
    (hx1 : u + ε ≤ x) (hx2 : x ≤ v - ε) :
    trap u v ε x = 1 := by
  have h1 : 1 ≤ (x - u) / ε := (one_le_div hε).mpr (by linarith)
  have h2 : 1 ≤ (v - x) / ε := (one_le_div hε).mpr (by linarith)
  unfold trap
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private lemma trap_eq_right_ramp {u v ε x : ℝ} (hε : 0 < ε) (huv : u + 2 * ε ≤ v)
    (hx1 : v - ε ≤ x) (hx2 : x ≤ v) :
    trap u v ε x = (v - x) / ε := by
  have h1 : 0 ≤ (v - x) / ε := div_nonneg (sub_nonneg.mpr hx2) hε.le
  have h2 : (v - x) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
  have h3 : (v - x) / ε ≤ (x - u) / ε :=
    div_le_div_of_nonneg_right (by linarith) hε.le
  unfold trap
  rw [min_eq_right h3, min_eq_right h2, max_eq_right h1]

private lemma integral_sub_const_div (a b c ε : ℝ) :
    ∫ x in a..b, (x - c) / ε = ((b ^ 2 - a ^ 2) / 2 - (b - a) * c) / ε := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      (continuous_const.intervalIntegrable a b),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]

private lemma integral_const_sub_div (a b c ε : ℝ) :
    ∫ x in a..b, (c - x) / ε = ((b - a) * c - (b ^ 2 - a ^ 2) / 2) / ε := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
      intervalIntegral.intervalIntegrable_id,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegral_trap {u v ε : ℝ} (hε : 0 < ε) (hu : 0 ≤ u)
    (huv : u + 2 * ε ≤ v) (hv : v ≤ 1) :
    ∫ x in (0 : ℝ)..1, trap u v ε x = v - u - ε := by
  have hcont : Continuous (trap u v ε) := continuous_trap u v ε
  have h0u : ∫ x in (0 : ℝ)..u, trap u v ε x = 0 := by
    rw [intervalIntegral.integral_congr (fun x hx ↦ ?_), intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hu] at hx
    exact trap_eq_zero_of_le_left hε hx.2
  have hu1 : ∫ x in u..(u + ε), trap u v ε x = ε / 2 := by
    rw [intervalIntegral.integral_congr (fun x hx ↦ ?_), integral_sub_const_div u (u + ε) u ε]
    · field_simp [hε.ne']
      ring
    · rw [Set.uIcc_of_le (by linarith)] at hx
      exact trap_eq_left_ramp hε huv hx.1 hx.2
  have hmid : ∫ x in (u + ε)..(v - ε), trap u v ε x = v - u - 2 * ε := by
    rw [intervalIntegral.integral_congr (fun x hx ↦ ?_), intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    · ring
    · rw [Set.uIcc_of_le (by linarith)] at hx
      exact trap_eq_one_mid hε hx.1 hx.2
  have hv1 : ∫ x in (v - ε)..v, trap u v ε x = ε / 2 := by
    rw [intervalIntegral.integral_congr (fun x hx ↦ ?_), integral_const_sub_div (v - ε) v v ε]
    · field_simp [hε.ne']
      ring
    · rw [Set.uIcc_of_le (by linarith)] at hx
      exact trap_eq_right_ramp hε huv hx.1 hx.2
  have hv2 : ∫ x in v..1, trap u v ε x = 0 := by
    rw [intervalIntegral.integral_congr (fun x hx ↦ ?_), intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hv] at hx
    exact trap_eq_zero_of_ge_right hε hx.1
  have hs1 : (∫ x in (0 : ℝ)..u, trap u v ε x) + (∫ x in u..(u + ε), trap u v ε x) =
      ∫ x in (0 : ℝ)..(u + ε), trap u v ε x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hs2 : (∫ x in (0 : ℝ)..(u + ε), trap u v ε x) +
      (∫ x in (u + ε)..(v - ε), trap u v ε x) =
      ∫ x in (0 : ℝ)..(v - ε), trap u v ε x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hs3 : (∫ x in (0 : ℝ)..(v - ε), trap u v ε x) + (∫ x in (v - ε)..v, trap u v ε x) =
      ∫ x in (0 : ℝ)..v, trap u v ε x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hs4 : (∫ x in (0 : ℝ)..v, trap u v ε x) + (∫ x in v..1, trap u v ε x) =
      ∫ x in (0 : ℝ)..1, trap u v ε x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  linarith

private lemma addCircle_coe_fract (x : ℝ) :
    ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  have hsub : (x : AddCircle (1 : ℝ)) - ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← QuotientAddGroup.mk_sub, Int.fract, sub_sub_cancel]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊x⌋, by simp [zsmul_eq_mul]⟩
  exact (sub_eq_zero.mp hsub).symm

private lemma tendsto_cesaro_fract_of_continuous {θ : ℝ} (hθ : Irrational θ) {g : ℝ → ℝ}
    (hgc : Continuous g) (hg01 : g 0 = g 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (Int.fract ((k : ℝ) * θ)))
      Filter.atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have ha0 : addOrderOf (↑θ : AddCircle (1 : ℝ)) = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hθ
  let F : C(AddCircle (1 : ℝ), ℝ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 g, AddCircle.liftIco_zero_continuous hg01 hgc.continuousOn⟩
  have ht := (AddCircle.tendstoUniformly_cesaro_add_left ha0 F).tendsto_at (0 : AddCircle (1 : ℝ))
  have hterm : ∀ k : ℕ,
      F ((0 : AddCircle (1 : ℝ)) + k • (↑θ : AddCircle (1 : ℝ))) =
        g (Int.fract ((k : ℝ) * θ)) := by
    intro k
    rw [zero_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← addCircle_coe_fract]
    have hmem : Int.fract ((k : ℝ) * θ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    exact AddCircle.liftIco_zero_coe_apply hmem
  have hint : ∫ x, F x ∂(@AddCircle.haarAddCircle 1 _) = ∫ x in (0 : ℝ)..1, g x := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
    have hlift : (F : AddCircle (1 : ℝ) → ℝ) = AddCircle.liftIoc (1 : ℝ) 0 g :=
      (AddCircle.liftIoc_eq_liftIco (by simpa using hg01)).symm
    rw [hlift, AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add]
  simp_rw [hterm] at ht
  rwa [hint] at ht

private lemma tendsto_Icc_div_of_tendsto_range_div {f : ℕ → ℝ} {L : ℝ}
    (hf0 : ∀ n : ℕ, 0 ≤ f n) (hf1 : ∀ n : ℕ, f n ≤ 1)
    (ht : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f k)
      Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ))
      Filter.atTop (𝓝 L) := by
  have hdiff : Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ) -
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f k)
      Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨max M 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_right M 1).trans hN
    have hNM : M ≤ N := (le_max_left M 1).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrange : ∑ k ∈ Finset.range N, f k = f 0 + ∑ n ∈ Finset.Icc 1 (N - 1), f n := by
      have hsucc : N = (N - 1) + 1 := by omega
      rw [hsucc, Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        refine ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have hicc : ∑ n ∈ Finset.Icc 1 N, f n = (∑ n ∈ Finset.Icc 1 (N - 1), f n) + f N := by
      have hset : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext k; simp; omega
      rw [hset, Finset.sum_insert (by simp; omega), add_comm]
    have hsub : (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ) -
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f k = (f N - f 0) / (N : ℝ) := by
      rw [hrange, hicc]
      field_simp [hNpos.ne']
      ring
    rw [Real.dist_eq, sub_zero, hsub, abs_div, abs_of_pos hNpos]
    have habs : |f N - f 0| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hf0 N, hf1 N, hf0 0, hf1 0]
    have hNgt : 1 / ε < (N : ℝ) := hM.trans_le (Nat.cast_le.mpr hNM)
    calc
      |f N - f 0| / (N : ℝ) ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right habs hNpos.le
      _ < ε := (div_lt_comm₀ hε hNpos).mp hNgt
  simpa using hdiff.add ht

end WeylCesaro

/-! ### 2. Weyl equidistribution on intervals and applications -/

section MainTheorems

private noncomputable def fractCountIco (θ u v : ℝ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter (fun n : ℕ ↦
    u ≤ Int.fract ((n : ℝ) * θ) ∧ Int.fract ((n : ℝ) * θ) < v)).card : ℝ)

private lemma fractCountIco_nonneg (θ u v : ℝ) (N : ℕ) : 0 ≤ fractCountIco θ u v N :=
  Nat.cast_nonneg _

private lemma fractCountIco_eq_sum (θ u v : ℝ) (N : ℕ) :
    fractCountIco θ u v N =
      ∑ n ∈ Finset.Icc 1 N, if u ≤ Int.fract ((n : ℝ) * θ) ∧ Int.fract ((n : ℝ) * θ) < v
        then (1 : ℝ) else 0 := by
  simp [fractCountIco, Finset.sum_boole]

private lemma fractCountIco_partition (θ : ℝ) {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    fractCountIco θ 0 a N + fractCountIco θ a b N + fractCountIco θ b 1 N = (N : ℝ) := by
  let S := Finset.Icc 1 N
  let P1 : ℕ → Prop := fun n ↦ 0 ≤ Int.fract ((n : ℝ) * θ) ∧ Int.fract ((n : ℝ) * θ) < a
  let P2 : ℕ → Prop := fun n ↦ a ≤ Int.fract ((n : ℝ) * θ) ∧ Int.fract ((n : ℝ) * θ) < b
  let P3 : ℕ → Prop := fun n ↦ b ≤ Int.fract ((n : ℝ) * θ) ∧ Int.fract ((n : ℝ) * θ) < 1
  classical
  have hd12 : Disjoint (S.filter P1) (S.filter P2) := by
    rw [Finset.disjoint_filter]
    intro n _ h1 h2; linarith [h1.2, h2.1]
  have hd123 : Disjoint (S.filter P1 ∪ S.filter P2) (S.filter P3) := by
    rw [Finset.disjoint_left]
    intro n hn12 hn3
    simp only [Finset.mem_union, Finset.mem_filter] at hn12 hn3
    rcases hn12 with ⟨_, h1⟩ | ⟨_, h2⟩
    · linarith [h1.2, hn3.2.1]
    · linarith [h2.2, hn3.2.1]
  have hunion : (S.filter P1 ∪ S.filter P2) ∪ S.filter P3 = S := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, P1, P2, P3]
    refine ⟨fun h ↦ by rcases h with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ <;> exact hn, fun hn ↦ ?_⟩
    have hy0 : 0 ≤ Int.fract ((n : ℝ) * θ) := Int.fract_nonneg _
    have hy1 : Int.fract ((n : ℝ) * θ) < 1 := Int.fract_lt_one _
    by_cases hlt1 : Int.fract ((n : ℝ) * θ) < a
    · exact Or.inl (Or.inl ⟨hn, hy0, hlt1⟩)
    · by_cases hlt2 : Int.fract ((n : ℝ) * θ) < b
      · exact Or.inl (Or.inr ⟨hn, le_of_not_gt hlt1, hlt2⟩)
      · exact Or.inr ⟨hn, le_of_not_gt hlt2, hy1⟩
  have hcard : (S.filter P1).card + (S.filter P2).card + (S.filter P3).card = N := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hunion]
    simp [S, Nat.card_Icc]
  have hcast : (((S.filter P1).card + (S.filter P2).card + (S.filter P3).card : ℕ) : ℝ) =
      (N : ℝ) := congrArg Nat.cast hcard
  push_cast at hcast
  simpa [fractCountIco, S, P1, P2, P3] using hcast

private lemma eventually_sub_lt_fractCountIco_div {θ : ℝ} (hθ : Irrational θ) {u v δ : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, (v - u) - δ < fractCountIco θ u v N / (N : ℝ) := by
  by_cases hsmall : v - u < δ
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnonneg : 0 ≤ fractCountIco θ u v N / (N : ℝ) :=
      div_nonneg (fractCountIco_nonneg θ u v N) hNpos.le
    linarith
  · push Not at hsmall
    let ε := δ / 3
    have hε : 0 < ε := by positivity
    have hεδ : ε < δ := by dsimp [ε]; linarith
    have huv2 : u + 2 * ε ≤ v := by dsimp [ε]; linarith
    have ht_range := tendsto_cesaro_fract_of_continuous hθ (continuous_trap u v ε)
      ((trap_zero_eq_zero hε hu).trans (trap_one_eq_zero hε hv).symm)
    have ht_icc := tendsto_Icc_div_of_tendsto_range_div
      (fun n ↦ trap_nonneg u v ε _) (fun n ↦ trap_le_one u v ε _) ht_range
    rw [intervalIntegral_trap hε hu huv2 hv] at ht_icc
    have hlt : v - u - δ < v - u - ε := by linarith
    filter_upwards [ht_icc.eventually (eventually_gt_nhds hlt), eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, trap u v ε (Int.fract ((n : ℝ) * θ)) ≤
        fractCountIco θ u v N := by
      rw [fractCountIco_eq_sum]
      exact Finset.sum_le_sum fun n _ ↦ trap_le_indicator hε
    calc
      (v - u) - δ < (∑ n ∈ Finset.Icc 1 N, trap u v ε (Int.fract ((n : ℝ) * θ))) / (N : ℝ) := hN
      _ ≤ fractCountIco θ u v N / (N : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hNpos.le

/-- **Weyl's equidistribution theorem** (`\label{lem2}` in `Chenyang20260908.tex`):
for any irrational $\theta \in \mathbb{R}$ and any interval $[a, b) \subseteq [0, 1]$,
$$
  \lim_{N \to \infty} \frac{\bigl|\{1 \le n \le N : a \le \{n\theta\} < b\}\bigr|}{N} = b - a.
$$ -/
theorem tendsto_fract_count_Ico {θ : ℝ} (hθ : Irrational θ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter (fun n : ℕ ↦
          a ≤ Int.fract ((n : ℝ) * θ) ∧ Int.fract ((n : ℝ) * θ) < b)).card : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 (b - a)) := by
  change Filter.Tendsto (fun N : ℕ ↦ fractCountIco θ a b N / (N : ℝ)) Filter.atTop (𝓝 (b - a))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hev0 := eventually_sub_lt_fractCountIco_div hθ le_rfl (hab.trans hb) (half_pos hδ)
  have hev1 := eventually_sub_lt_fractCountIco_div hθ ha hb hδ
  have hev2 := eventually_sub_lt_fractCountIco_div hθ (ha.trans hab) le_rfl (half_pos hδ)
  rw [Filter.eventually_atTop] at hev0 hev1 hev2
  obtain ⟨N0, hN0⟩ := hev0
  obtain ⟨N1, hN1⟩ := hev1
  obtain ⟨N2, hN2⟩ := hev2
  refine ⟨max (max N0 N1) (max N2 1), fun N hN ↦ ?_⟩
  have hle0 : N0 ≤ N := (le_max_left N0 N1).trans ((le_max_left _ _).trans hN)
  have hle1 : N1 ≤ N := (le_max_right N0 N1).trans ((le_max_left _ _).trans hN)
  have hle2 : N2 ≤ N := (le_max_left N2 1).trans ((le_max_right _ _).trans hN)
  have hle3 : 1 ≤ N := (le_max_right N2 1).trans ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpart : fractCountIco θ 0 a N / (N : ℝ) + fractCountIco θ a b N / (N : ℝ) +
      fractCountIco θ b 1 N / (N : ℝ) = 1 := by
    rw [← add_div, ← add_div, fractCountIco_partition θ hab N, div_self hNpos.ne']
  have hb0 := hN0 N hle0
  have hb1 := hN1 N hle1
  have hb2 := hN2 N hle2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Density of irrational rotations in $(0, 1)$** (`\label{lem2}` in `Chenyang20260908.tex`):
for any irrational $\theta \in \mathbb{R}$ and $0 \le a < b \le 1$, the fractional parts
$\{n\theta\}$ ($n \ge 1$) visit $(a, b)$ infinitely often. -/
theorem infinite_fract_mem_Ioo {θ : ℝ} (hθ : Irrational θ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ Int.fract ((n : ℝ) * θ) ∈ Set.Ioo a b} := by
  intro hfin
  let a' := a + (b - a) / 4
  let b' := b - (b - a) / 4
  have ha' : 0 ≤ a' := by dsimp [a']; linarith
  have hab' : a' ≤ b' := by dsimp [a', b']; linarith
  have hb' : b' ≤ 1 := by dsimp [b']; linarith
  have hlim := tendsto_fract_count_Ico hθ ha' hab' hb'
  have hle : ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun n : ℕ ↦
        a' ≤ Int.fract ((n : ℝ) * θ) ∧ Int.fract ((n : ℝ) * θ) < b')).card : ℝ) / (N : ℝ) ≤
        (hfin.toFinset.card : ℝ) / (N : ℝ) := by
    intro N
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_))
      (Nat.cast_nonneg N)
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_Ioo] at hn ⊢
    refine ⟨hn.1.1, ?_, ?_⟩
    · dsimp [a'] at hn; linarith [hn.2.1]
    · dsimp [b'] at hn; linarith [hn.2.2]
  have hzero : Filter.Tendsto (fun N : ℕ ↦ (hfin.toFinset.card : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle_lim : b' - a' ≤ 0 :=
    le_of_tendsto_of_tendsto hlim hzero (Eventually.of_forall hle)
  dsimp [a', b'] at hle_lim
  linarith

private lemma prefixCount_mul_fract_lt_eq {h : ℕ} (hh : 1 ≤ h) (θ ρ x : ℝ) :
    (prefixCount {n : ℕ | ∃ m : ℕ, n = h * m ∧ Int.fract ((m : ℝ) * θ) < ρ} x : ℝ) =
      fractCountIco θ 0 ρ (⌊x⌋₊ / h) := by
  rw [prefixCount_def, Dynamics.prefixCardIcc_def]
  let S : Finset ℕ := (Finset.Icc 1 (⌊x⌋₊ / h)).filter
    (fun m : ℕ ↦ 0 ≤ Int.fract ((m : ℝ) * θ) ∧ Int.fract ((m : ℝ) * θ) < ρ)
  have himg : ({n : ℕ | ∃ m : ℕ, n = h * m ∧ Int.fract ((m : ℝ) * θ) < ρ} ∩ Set.Icc 1 ⌊x⌋₊) =
      (fun m ↦ h * m) '' (S : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc, S]
    constructor
    · rintro ⟨⟨m, rfl, hmρ⟩, h1, h2⟩
      refine ⟨m, ⟨⟨?_, ?_⟩, Int.fract_nonneg _, hmρ⟩, rfl⟩
      · by_contra hm0
        simp only [not_le, Nat.lt_one_iff] at hm0
        subst hm0
        simp at h1
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using h2)
    · rintro ⟨m, ⟨⟨hm1, hm2⟩, _, hmρ⟩, rfl⟩
      refine ⟨⟨m, rfl, hmρ⟩, ?_, ?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · calc
          h * m ≤ h * (⌊x⌋₊ / h) := Nat.mul_le_mul_left h hm2
          _ ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ h
  have hinj : Function.Injective (fun m : ℕ ↦ h * m) := mul_right_injective₀ (by omega)
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rfl

private lemma tendsto_floor_div_div {h : ℕ} (hh : 1 ≤ h) :
    Filter.Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ / h : ℕ) : ℝ) / x) Filter.atTop (𝓝 (1 / (h : ℝ))) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlower : Filter.Tendsto (fun x : ℝ ↦ 1 / (h : ℝ) - ((h : ℝ) + 1) / ((h : ℝ) * x))
      Filter.atTop (𝓝 (1 / (h : ℝ))) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ ((h : ℝ) + 1) / ((h : ℝ) * x)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hhpos)
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmul : (⌊x⌋₊ : ℝ) < (h : ℝ) * (((⌊x⌋₊ / h : ℕ) : ℝ) + 1) := by
      have hnat : ⌊x⌋₊ < h * (⌊x⌋₊ / h + 1) := Nat.lt_mul_div_succ ⌊x⌋₊ (by omega)
      exact_mod_cast hnat
    have hxlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hdiv : ((h : ℝ) * x) ≠ 0 := mul_ne_zero hhpos.ne' hx.ne'
    rw [sub_le_iff_le_add]
    have hcross : 1 / (h : ℝ) ≤ (((⌊x⌋₊ / h : ℕ) : ℝ) * (h : ℝ) + ((h : ℝ) + 1)) /
        ((h : ℝ) * x) := by
      rw [div_le_div_iff₀ hhpos (mul_pos hhpos hx)]
      nlinarith
    calc
      1 / (h : ℝ) ≤ (((⌊x⌋₊ / h : ℕ) : ℝ) * (h : ℝ) + ((h : ℝ) + 1)) / ((h : ℝ) * x) := hcross
      _ = ((⌊x⌋₊ / h : ℕ) : ℝ) / x + ((h : ℝ) + 1) / ((h : ℝ) * x) := by
        field_simp [hhpos.ne', hx.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmul : (h : ℝ) * ((⌊x⌋₊ / h : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.mul_div_le ⌊x⌋₊ h
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx.le
    rw [div_le_div_iff₀ hx hhpos]
    linarith

/-- **Asymptotic density of the initial reservoir $C_0$** (Section 2 of `Chenyang20260908.tex`):
for any integer $h \ge 1$, irrational $\theta \in \mathbb{R}$, and $\rho \in (0, 1)$, the set
$C_0 = \{h m : m \in \mathbb{N},\ \{m\theta\} < \rho\}$ has asymptotic density $\rho / h$. -/
theorem hasAsymptoticDensity_mul_fract_lt {h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | ∃ m : ℕ, n = h * m ∧ Int.fract ((m : ℝ) * θ) < ρ} (ρ / (h : ℝ)) := by
  rw [hasAsymptoticDensity_iff_tendsto_prefixCount_div]
  have hM_tendsto : Filter.Tendsto (fun x : ℝ ↦ ⌊x⌋₊ / h) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨((b * h : ℕ) : ℝ), fun x hx ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_floor hx)
  have hweyl := (tendsto_fract_count_Ico hθ le_rfl hρ0.le hρ1.le).comp hM_tendsto
  have hratio := tendsto_floor_div_div hh
  have hprod : Filter.Tendsto
      (fun x : ℝ ↦ (fractCountIco θ 0 ρ (⌊x⌋₊ / h) / ((⌊x⌋₊ / h : ℕ) : ℝ)) *
        (((⌊x⌋₊ / h : ℕ) : ℝ) / x))
      Filter.atTop (𝓝 ((ρ - 0) * (1 / (h : ℝ)))) :=
    hweyl.mul hratio
  have hlim_eq : (ρ - 0) * (1 / (h : ℝ)) = ρ / (h : ℝ) := by ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (h : ℝ)] with x hx
  have hfl : h ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hMpos : 0 < ⌊x⌋₊ / h := Nat.div_pos hfl (by omega)
  have hMne : ((⌊x⌋₊ / h : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [prefixCount_mul_fract_lt_eq hh θ ρ x]
  change (fractCountIco θ 0 ρ (⌊x⌋₊ / h) / ((⌊x⌋₊ / h : ℕ) : ℝ)) *
      (((⌊x⌋₊ / h : ℕ) : ℝ) / x) =
    fractCountIco θ 0 ρ (⌊x⌋₊ / h) / x
  field_simp [hMne]

end MainTheorems

end Papers.arxiv_2609_08706

end
