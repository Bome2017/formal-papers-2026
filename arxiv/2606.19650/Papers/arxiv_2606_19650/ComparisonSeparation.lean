module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A Capacitary
   Approach to Semilinear Elliptic Inequalities with Potentials on Weighted Graphs",
   arXiv:2606.19650 (v1), https://arxiv.org/abs/2606.19650. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19650.ComparisonCombGraph

/-!
# Capacitary Nonexistence vs. Metric Criteria on the Comparison Comb Graph

This module completes the analysis of the comparison comb graph on $\mathbb{N} \oplus \mathbb{N}$
with parameter $D > 2$ from Mohamed Jleli and Bessem Samet, *A Capacitary Approach to Semilinear
Elliptic Inequalities with Potentials on Weighted Graphs* (`arXiv:2606.19650v1`), proving that:
1. the capacitary backbone sets $E_R$ satisfy $\mu(E_R) = O(R^D)$, so the capacitary nonexistence
   theorem forces every nonnegative solution $u \ge 0$ of $\Delta u + u^\sigma \le 0$ to vanish
   identically whenever $1 < \sigma \le D / (D - 2)$;
2. the Gu–Huang–Sun uniform lower transition-probability condition fails on the pendant leaves;
3. the Monticelli–Punzo–Somaglia finite-jump and annular-volume hypotheses cannot hold
   simultaneously for *any* pseudo-metric on $\mathbb{N} \oplus \mathbb{N}$.

All results are proved under standard Lean axioms.

## Main declarations

- **Capacitary $O(R^D)$ growth and nonexistence on the comparison comb graph**:
  `Papers.arxiv_2606_19650.exists_capacity_bigO_comparison`,
  `Papers.arxiv_2606_19650.eq_zero_of_semilinear_ineq_comparison`.
- **Failure of Gu–Huang–Sun and pseudo-metric annular-volume conditions**:
  `Papers.arxiv_2606_19650.not_hasGuHuangSunCondition_comparison`,
  `Papers.arxiv_2606_19650.eventually_vertexSetMeasure_ball_le_of_annulus`,
  `Papers.arxiv_2606_19650.not_pseudometric_annular_growth_comparison`,
  `Papers.arxiv_2606_19650.not_pseudometric_hypotheses_comparison`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2606.19650v1`):
- Section 5: capacitary growth $O(R^D)$, nonexistence for
  `\eqref{P-ex1}` when $1 < \sigma \le D / (D - 2)$, failure of `\eqref{p0-cd}`, dyadic
  annular-to-ball volume estimate (`\eqref{cd-Punzo}`, `\eqref{ball-growth-Punzo}`), and mutual
  incompatibility of `(H2)` and `(H4)` for every pseudo-metric on $V$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2606_19650

open WeightedGraph

/-! ### $O(R^D)$ Capacitary Bound and Nonexistence on the Comparison Comb Graph -/

section CapacitaryNonexistenceComparison

/-- **$O(R^D)$ capacitary measure bound on `comparisonCapSet`**: for $D > 2$, there exists
$C_1 > 0$ such that $\mu(E_R) \le C_1 R^D$ for all $R \ge 2$. -/
theorem exists_capacity_bigO_comparison {D : ℝ} (hD : 2 < D) :
    ∃ C₁ > 0, ∀ R ≥ 2,
      vertexSetMeasure (comparisonMeasure D) (comparisonCapSet R) ≤
        ENNReal.ofReal (C₁ * R ^ D) := by
  have hD1_pos : 0 < D - 1 := by linarith
  let C₁ : ℝ := 2 * (3 : ℝ) ^ D
  have hC₁_pos : 0 < C₁ := mul_pos two_pos (Real.rpow_pos_of_pos (by norm_num) D)
  refine ⟨C₁, hC₁_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let M : ℕ := ⌊2 * R + 1⌋₊
  let S : Finset (ℕ ⊕ ℕ) := (Finset.Icc 1 M).map Function.Embedding.inl
  have hsub : comparisonCapSet R ⊆ (S : Set (ℕ ⊕ ℕ)) := by
    intro x hx
    rw [comparisonCapSet_def] at hx
    rcases hx with ⟨n, rfl, hn_low, hn_high⟩
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hnM : n ≤ M := Nat.le_floor hn_high
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn1, hnM⟩, rfl⟩)
  have hmeas_S : vertexSetMeasure (comparisonMeasure D) (comparisonCapSet R) ≤
      ENNReal.ofReal (∑ x ∈ S, comparisonMeasure D x) :=
    (vertexSetMeasure_mono hsub).trans_eq
      (vertexSetMeasure_coe_finset (fun x ↦ (comparisonMeasure_pos D x).le) S)
  refine hmeas_S.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_map]
  have hterm_le : ∀ n ∈ Finset.Icc 1 M,
      comparisonMeasure D (Function.Embedding.inl n) ≤
        (2 * (3 : ℝ) ^ (D - 1)) * R ^ (D - 1) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
    have hn_le : (n : ℝ) ≤ 2 * R + 1 :=
      (Nat.cast_le.mpr hnM).trans (Nat.floor_le (by positivity))
    have hn1_le : (n : ℝ) + 1 ≤ 3 * R := by linarith
    have hn_le_3R : (n : ℝ) ≤ 3 * R := by linarith
    change comparisonMeasure D (Sum.inl n) ≤ _
    rw [comparisonMeasure_inl_of_one_le D hn1, comparisonEdgeSeq_def, comparisonEdgeSeq_def,
      Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel]
    have hpow1 : ((n : ℝ) + 1) ^ (D - 1) ≤ (3 * R) ^ (D - 1) :=
      Real.rpow_le_rpow (by positivity) hn1_le hD1_pos.le
    have hpow2 : (n : ℝ) ^ (D - 1) ≤ (3 * R) ^ (D - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_3R hD1_pos.le
    calc ((n : ℝ) + 1) ^ (D - 1) + (n : ℝ) ^ (D - 1)
        ≤ (3 * R) ^ (D - 1) + (3 * R) ^ (D - 1) := add_le_add hpow1 hpow2
      _ = 2 * (3 * R) ^ (D - 1) := by ring
      _ = (2 * (3 : ℝ) ^ (D - 1)) * R ^ (D - 1) := by
          rw [Real.mul_rpow (by norm_num) hR_pos.le]; ring
  have hcard_le : ((Finset.Icc 1 M).card : ℝ) ≤ 3 * R := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * R + 1)).trans (by linarith)
  calc ∑ n ∈ Finset.Icc 1 M, comparisonMeasure D (Function.Embedding.inl n)
      ≤ ∑ _ ∈ Finset.Icc 1 M, (2 * (3 : ℝ) ^ (D - 1)) * R ^ (D - 1) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc 1 M).card : ℝ) * ((2 * (3 : ℝ) ^ (D - 1)) * R ^ (D - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * R) * ((2 * (3 : ℝ) ^ (D - 1)) * R ^ (D - 1)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 2 * ((3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (D - 1)) * (R ^ (1 : ℝ) * R ^ (D - 1)) := by
        rw [Real.rpow_one, Real.rpow_one]; ring
    _ = C₁ * R ^ D := by
        dsimp [C₁]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add hR_pos,
          add_sub_cancel]

/-- **Nonexistence theorem on the comparison comb graph**: for $D > 2$ and
$1 < \sigma \le D / (D - 2)$, every nonnegative function $u : \mathbb{N} \oplus \mathbb{N} \to
[0, \infty)$ satisfying $\Delta u + u^\sigma \le 0$ is identically zero. -/
theorem eq_zero_of_semilinear_ineq_comparison {D σ : ℝ} (hD : 2 < D) (hσ : 1 < σ)
    (hσD : σ ≤ D / (D - 2)) {u : (ℕ ⊕ ℕ) → ℝ}
    (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_sol : ∀ x, muLaplacian (comparisonWeight D) (comparisonMeasure D) u x + (u x) ^ σ ≤ 0) :
    ∀ x, u x = 0 := by
  obtain ⟨C, hC_pos, hA2⟩ :=
    exists_posPart_neg_muHLaplacian_comparisonCutoff_quinticCutoff_le hD
  obtain ⟨C₁, hC₁_pos, hCapD⟩ := exists_capacity_bigO_comparison hD
  have hD_le : D ≤ (2 : ℝ) * σ / (σ - 1) := by
    have hD2_pos : 0 < D - 2 := by linarith
    have hσ1_pos : 0 < σ - 1 := sub_pos.mpr hσ
    have hmul : σ * (D - 2) ≤ D := (le_div_iff₀ hD2_pos).mp hσD
    rw [le_div_iff₀ hσ1_pos]
    linarith
  refine eq_zero_of_semilinear_ineq_of_capacitary
    (isGraphWeight_comparisonWeight D)
    (isLocallyFiniteWeight_comparisonWeight D)
    (connected_supportGraph_comparisonWeight D)
    (comparisonMeasure_pos D)
    (w := 0) (v := fun _ ↦ 1) (fun _ ↦ one_pos) hσ
    (H := fun _ ↦ 1) (fun _ ↦ one_pos) (fun x ↦ by simp)
    (γ := 2) (R₀ := 2) (C := C)
    (φ := comparisonCutoff quinticCutoff) (E := comparisonCapSet)
    two_pos two_pos hC_pos
    (fun R hR ↦ finite_support_comparisonCutoff_quinticCutoff hR)
    (fun R hR x ↦ comparisonCutoff_quinticCutoff_mem_Icc hR x)
    tendsto_comparisonCutoff_quinticCutoff_atTop
    (fun R hR x ↦ (hA2 R hR x).trans_eq (by rw [Real.rpow_two]))
    escapesToInfinity_comparisonCapSet
    ⟨C₁, hC₁_pos, ?_⟩ hu_nonneg (fun x ↦ by simpa using hu_sol x)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
  have hR1 : (1 : ℝ) ≤ R := by linarith
  rw [show (fun x ↦ comparisonMeasure D x * (1 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ) / (σ - 1))) =
      comparisonMeasure D from funext fun x ↦ by simp]
  refine (hCapD R hR).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 hD_le) hC₁_pos.le

end CapacitaryNonexistenceComparison

/-! ### Failure of Gu–Huang–Sun and Pseudo-Metric Annular-Volume Conditions -/

section MetricComparisonFailure

/-- **Failure of the Gu–Huang–Sun transition-bound condition**: for every $D \in \mathbb{R}$, the
comparison comb graph $(\mathbb{N} \oplus \mathbb{N}, \omega, \mu)$ fails to satisfy
`HasGuHuangSunCondition`, since $\omega_{b_n a_n} / \mu(b_n) = e^{-n^2} \to 0$ as
$n \to \infty$. -/
theorem not_hasGuHuangSunCondition_comparison (D : ℝ) :
    ¬ HasGuHuangSunCondition (comparisonWeight D) (isGraphWeight_comparisonWeight D)
        (comparisonMeasure D) := by
  rw [hasGuHuangSunCondition_iff]
  rintro ⟨p₀, hp₀, hcond⟩
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  let n : ℕ := ⌈p₀⌉₊ + 1
  have hadj : (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Adj
      (Sum.inr n) (Sum.inl n) := by
    rw [supportGraph_adj, comparisonWeight_inr_inl_self]
    exact one_pos
  have hle := hcond (Sum.inr n) (Sum.inl n) hadj
  rw [comparisonWeight_inr_inl_self, comparisonMeasure_inr] at hle
  have hexp_pos : 0 < Real.exp ((n : ℝ) ^ 2) := Real.exp_pos _
  have hexp_le : Real.exp ((n : ℝ) ^ 2) ≤ p₀ := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hp₀_pos.le) hexp_pos.le
    field_simp [hp₀_pos.ne', hexp_pos.ne'] at hmul
    exact hmul
  have hn_ge : p₀ + 1 ≤ (n : ℝ) := by
    dsimp [n]; push_cast; linarith [Nat.le_ceil p₀]
  have hn_sq : p₀ ≤ (n : ℝ) ^ 2 := by nlinarith
  linarith [Real.add_one_le_exp ((n : ℝ) ^ 2)]

private lemma exists_two_pow_interval {R : ℝ} (hR : 1 ≤ R) :
    ∃ N : ℕ, (2 : ℝ) ^ N ≤ R ∧ R < (2 : ℝ) ^ (N + 1) := by
  classical
  have hex : ∃ m : ℕ, R < (2 : ℝ) ^ m := by
    refine ⟨⌊R⌋₊ + 1, ?_⟩
    have h1 : R < ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one R
    have h2 : ((⌊R⌋₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (⌊R⌋₊ + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := ⌊R⌋₊ + 1)).le
    exact h1.trans_le h2
  let m : ℕ := Nat.find hex
  have hm_spec : R < (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hm_spec
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot : ¬ R < (2 : ℝ) ^ (m - 1) := Nat.find_min hex (by omega)
    exact not_lt.mp hnot
  · rwa [show m - 1 + 1 = m by omega]

private lemma ball_two_pow_subset_union_annuli {V : Type*} [PseudoMetricSpace V]
    (x₀ : V) {k₀ N : ℕ} (hN : k₀ ≤ N) :
    Metric.ball x₀ ((2 : ℝ) ^ (N + 1)) ⊆
      Metric.ball x₀ ((2 : ℝ) ^ k₀) ∪
        ⋃ k ∈ Finset.Icc k₀ N,
          (Metric.ball x₀ ((2 : ℝ) ^ (k + 1)) \ Metric.ball x₀ ((2 : ℝ) ^ k)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    intro x hx
    by_cases hx0 : x ∈ Metric.ball x₀ ((2 : ℝ) ^ k₀)
    · exact Or.inl hx0
    · refine Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) ⟨hx, hx0⟩)
  | succ m hm ih =>
    intro x hx
    by_cases hxm : x ∈ Metric.ball x₀ ((2 : ℝ) ^ (m + 1))
    · rcases ih hxm with hx0 | hmem
      · exact Or.inl hx0
      · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hmem
        exact Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (by omega)⟩) hxk)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ⟨hx, hxm⟩)

/-- **Dyadic annular-to-ball volume growth lemma**: in any pseudo-metric space $V$ with a
nonnegative vertex weight $\mu \ge 0$, if every metric ball $B_r(x_0)$ ($r > 0$) is finite and
$\mu(B_{2R}(x_0) \setminus B_R(x_0)) = O(R^q)$ as $R \to \infty$ for some $q > 0$, then
$\mu(B_R(x_0)) = O(R^q)$ as $R \to \infty$. -/
theorem eventually_vertexSetMeasure_ball_le_of_annulus {V : Type*} [PseudoMetricSpace V]
    {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (x₀ : V) {q : ℝ} (hq : 0 < q)
    (hballs : ∀ r > 0, (Metric.ball x₀ r).Finite)
    (hann : ∃ C > 0, ∀ᶠ R in Filter.atTop,
      vertexSetMeasure μ (Metric.ball x₀ (2 * R) \ Metric.ball x₀ R) ≤
        ENNReal.ofReal (C * R ^ q)) :
    ∃ C' > 0, ∀ᶠ R in Filter.atTop,
      vertexSetMeasure μ (Metric.ball x₀ R) ≤ ENNReal.ofReal (C' * R ^ q) := by
  obtain ⟨C, hC_pos, hev⟩ := hann
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  let k₀ : ℕ := ⌈max R₀ 1⌉₊
  have hk₀_ge_R₀ : R₀ ≤ (2 : ℝ) ^ k₀ := by
    have h1 : R₀ ≤ (k₀ : ℝ) := (le_max_left R₀ 1).trans (Nat.le_ceil _)
    have h2 : (k₀ : ℝ) ≤ (2 : ℝ) ^ k₀ := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k₀)).le
    exact h1.trans h2
  have hk₀_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
  have hball_k₀ : (Metric.ball x₀ ((2 : ℝ) ^ k₀)).Finite :=
    hballs ((2 : ℝ) ^ k₀) (by positivity)
  let M₀ : ℝ := ∑ x ∈ hball_k₀.toFinset, μ x
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun x _ ↦ hμ x
  have hmeas_k₀ : vertexSetMeasure μ (Metric.ball x₀ ((2 : ℝ) ^ k₀)) = ENNReal.ofReal M₀ :=
    vertexSetMeasure_eq_ofReal_sum_of_finite hμ hball_k₀
  let r : ℝ := (2 : ℝ) ^ q
  have hr_gt_one : 1 < r := Real.one_lt_rpow (by norm_num) hq
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr_gt_one
  let C' : ℝ := M₀ + 1 + C * (r / (r - 1))
  have hC'_pos : 0 < C' := by positivity
  refine ⟨C', hC'_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((2 : ℝ) ^ k₀)] with R hR
  have hR1 : (1 : ℝ) ≤ R := hk₀_ge_one.trans hR
  obtain ⟨N, hN_low, hN_high⟩ := exists_two_pow_interval hR1
  have hk₀_le_N : k₀ ≤ N := by
    have hlt : (2 : ℝ) ^ k₀ < (2 : ℝ) ^ (N + 1) := hR.trans_lt hN_high
    have hlt_nat : k₀ < N + 1 :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
    omega
  have hsub : Metric.ball x₀ R ⊆
      Metric.ball x₀ ((2 : ℝ) ^ k₀) ∪
        ⋃ k ∈ Finset.Icc k₀ N,
          (Metric.ball x₀ ((2 : ℝ) ^ (k + 1)) \ Metric.ball x₀ ((2 : ℝ) ^ k)) :=
    (Metric.ball_subset_ball hN_high.le).trans (ball_two_pow_subset_union_annuli x₀ hk₀_le_N)
  have hmeas_ann : ∀ k ∈ Finset.Icc k₀ N,
      vertexSetMeasure μ (Metric.ball x₀ ((2 : ℝ) ^ (k + 1)) \ Metric.ball x₀ ((2 : ℝ) ^ k)) ≤
        ENNReal.ofReal (C * r ^ k) := by
    intro k hk
    have hk_ge : k₀ ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow_ge : R₀ ≤ (2 : ℝ) ^ k :=
      hk₀_ge_R₀.trans (pow_le_pow_right₀ (by norm_num) hk_ge)
    have hstep := hR₀ ((2 : ℝ) ^ k) hpow_ge
    rw [show 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by ring] at hstep
    have hrpow_eq : ((2 : ℝ) ^ k) ^ q = r ^ k := by
      dsimp [r]
      rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rwa [hrpow_eq] at hstep
  have hgeom : ∑ k ∈ Finset.Icc k₀ N, C * r ^ k ≤
      C * (r / (r - 1)) * ((2 : ℝ) ^ N) ^ q := by
    have hsub_range : Finset.Icc k₀ N ⊆ Finset.range (N + 1) := fun k hk ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    have hle_range : ∑ k ∈ Finset.Icc k₀ N, r ^ k ≤ ∑ k ∈ Finset.range (N + 1), r ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
    have hgeom_id : ∀ m : ℕ, (∑ k ∈ Finset.range m, r ^ k) * (r - 1) = r ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    have hr_bound : ∑ k ∈ Finset.range (N + 1), r ^ k ≤ (r / (r - 1)) * r ^ N := by
      rw [show (r / (r - 1)) * r ^ N = r ^ (N + 1) / (r - 1) by rw [pow_succ']; ring,
        le_div_iff₀ hr_sub_pos, hgeom_id (N + 1)]
      linarith
    have hrpow_N : r ^ N = ((2 : ℝ) ^ N) ^ q := by
      dsimp [r]
      rw [← Real.rpow_natCast _ N, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc ∑ k ∈ Finset.Icc k₀ N, C * r ^ k
        = C * ∑ k ∈ Finset.Icc k₀ N, r ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ C * ((r / (r - 1)) * r ^ N) :=
          mul_le_mul_of_nonneg_left (hle_range.trans hr_bound) hC_pos.le
      _ = C * (r / (r - 1)) * ((2 : ℝ) ^ N) ^ q := by rw [hrpow_N]; ring
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have hterm_nn : ∀ k : ℕ, 0 ≤ C * r ^ k := fun k ↦ mul_nonneg hC_pos.le (pow_nonneg hr_pos.le k)
  have hsum_enn : vertexSetMeasure μ (Metric.ball x₀ R) ≤
      ENNReal.ofReal (M₀ + ∑ k ∈ Finset.Icc k₀ N, C * r ^ k) := by
    calc vertexSetMeasure μ (Metric.ball x₀ R)
        ≤ vertexSetMeasure μ (Metric.ball x₀ ((2 : ℝ) ^ k₀)) +
            vertexSetMeasure μ (⋃ k ∈ Finset.Icc k₀ N,
              (Metric.ball x₀ ((2 : ℝ) ^ (k + 1)) \ Metric.ball x₀ ((2 : ℝ) ^ k))) :=
          (vertexSetMeasure_mono hsub).trans (vertexSetMeasure_union_le _ _ _)
      _ ≤ ENNReal.ofReal M₀ + ∑ k ∈ Finset.Icc k₀ N, ENNReal.ofReal (C * r ^ k) := by
          rw [hmeas_k₀]
          exact add_le_add le_rfl
            ((vertexSetMeasure_biUnion_finset_le _ _ _).trans (Finset.sum_le_sum hmeas_ann))
      _ = ENNReal.ofReal M₀ + ENNReal.ofReal (∑ k ∈ Finset.Icc k₀ N, C * r ^ k) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hterm_nn k]
      _ = ENNReal.ofReal (M₀ + ∑ k ∈ Finset.Icc k₀ N, C * r ^ k) :=
          (ENNReal.ofReal_add hM₀_nn (Finset.sum_nonneg fun k _ ↦ hterm_nn k)).symm
  refine hsum_enn.trans (ENNReal.ofReal_le_ofReal ?_)
  have hRq_ge_one : 1 ≤ R ^ q := Real.one_le_rpow hR1 hq.le
  have h2Nq_le : ((2 : ℝ) ^ N) ^ q ≤ R ^ q :=
    Real.rpow_le_rpow (by positivity) hN_low hq.le
  have hM₀_le : M₀ ≤ (M₀ + 1) * R ^ q := by nlinarith
  have hgeom_R : ∑ k ∈ Finset.Icc k₀ N, C * r ^ k ≤ C * (r / (r - 1)) * R ^ q :=
    hgeom.trans (mul_le_mul_of_nonneg_left h2Nq_le (by positivity))
  dsimp [C']
  linarith

private lemma dist_inl_add_le_of_jump {sp : PseudoMetricSpace (ℕ ⊕ ℕ)} (D : ℝ) {J : ℝ}
    (hjump : ∀ x y,
      (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Adj x y →
        dist x y ≤ J)
    (m : ℕ) :
    ∀ k : ℕ, dist (Sum.inl (m + k) : ℕ ⊕ ℕ) (Sum.inl m) ≤ (k : ℝ) * J
  | 0 => by simp
  | k + 1 => by
    have hadj : (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Adj
        (Sum.inl (m + k + 1)) (Sum.inl (m + k)) := by
      rw [supportGraph_adj, comparisonWeight_succ_inl]
      exact comparisonEdgeSeq_pos D (m + k)
    calc dist (Sum.inl (m + (k + 1)) : ℕ ⊕ ℕ) (Sum.inl m)
        = dist (Sum.inl (m + k + 1) : ℕ ⊕ ℕ) (Sum.inl m) := by rw [Nat.add_assoc]
      _ ≤ dist (Sum.inl (m + k + 1) : ℕ ⊕ ℕ) (Sum.inl (m + k)) +
            dist (Sum.inl (m + k) : ℕ ⊕ ℕ) (Sum.inl m) := dist_triangle _ _ _
      _ ≤ J + (k : ℝ) * J :=
          add_le_add (hjump _ _ hadj) (dist_inl_add_le_of_jump (sp := sp) D hjump m k)
      _ = ((k + 1 : ℕ) : ℝ) * J := by push_cast; ring

private lemma exists_nat_ge_mul_rpow_lt_exp_sq {B : ℝ} (hB : 0 < B) (q : ℝ) (M : ℕ) :
    ∃ n ≥ M, B * ((n : ℝ) + 1) ^ q < Real.exp ((n : ℝ) ^ 2) := by
  let k : ℕ := ⌈q⌉₊ + 1
  have hk_ne : k ≠ 0 := by omega
  have hq_le_k : q ≤ (k : ℝ) := by dsimp [k]; push_cast; linarith [Nat.le_ceil q]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  let A : ℝ := B * (2 : ℝ) ^ k * (k.factorial : ℝ) + 1
  let n : ℕ := max M (⌈A⌉₊ + 1)
  refine ⟨n, le_max_left _ _, ?_⟩
  have hn_ge_ceil : ⌈A⌉₊ + 1 ≤ n := le_max_right _ _
  have hn_gt_A : A < (n : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : (⌈A⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge_ceil
    linarith
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge_one
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ k := le_self_pow₀ hn_ge_one hk_ne
  have hrpow_le : ((n : ℝ) + 1) ^ q ≤ (2 : ℝ) ^ k * (n : ℝ) ^ k := by
    calc ((n : ℝ) + 1) ^ q
        ≤ ((n : ℝ) + 1) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hq_le_k
      _ = ((n : ℝ) + 1) ^ k := Real.rpow_natCast _ k
      _ ≤ (2 * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
  have hdiv_gt : B * (2 : ℝ) ^ k < (n : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [lt_div_iff₀ hfac_pos]
    have : B * (2 : ℝ) ^ k * (k.factorial : ℝ) < A := by dsimp [A]; linarith
    exact this.trans (hn_gt_A.trans_le hn_le_pow)
  have hexp_ge : ((n : ℝ) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ k ≤ Real.exp ((n : ℝ) ^ 2) := by
    have h := Real.pow_div_factorial_le_exp ((n : ℝ) ^ 2) (sq_nonneg (n : ℝ)) k
    have hpow_eq : ((n : ℝ) ^ 2) ^ k / (k.factorial : ℝ) =
        ((n : ℝ) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ k := by
      rw [sq, mul_pow, div_mul_eq_mul_div]
    rwa [← hpow_eq]
  calc B * ((n : ℝ) + 1) ^ q
      ≤ B * ((2 : ℝ) ^ k * (n : ℝ) ^ k) := mul_le_mul_of_nonneg_left hrpow_le hB.le
    _ = (B * (2 : ℝ) ^ k) * (n : ℝ) ^ k := (mul_assoc _ _ _).symm
    _ < ((n : ℝ) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ k :=
        mul_lt_mul_of_pos_right hdiv_gt hn_pow_pos
    _ ≤ Real.exp ((n : ℝ) ^ 2) := hexp_ge

/-- **Impossibility of polynomial annular volume growth for every finite-jump pseudo-metric**: for
every $D \in \mathbb{R}$, every exponent $q > 0$, every basepoint $x_0 \in \mathbb{N} \oplus
\mathbb{N}$, and every pseudo-metric on $\mathbb{N} \oplus \mathbb{N}$ with bounded edge jump size
and finite metric balls, the annular measure $\mu(B_{2R}(x_0) \setminus B_R(x_0))$ cannot be
$O(R^q)$ as $R \to \infty$. -/
theorem not_pseudometric_annular_growth_comparison {sp : PseudoMetricSpace (ℕ ⊕ ℕ)} (D : ℝ)
    (x₀ : ℕ ⊕ ℕ) {q : ℝ} (hq : 0 < q)
    (hH2_jump : BddAbove {r : ℝ | ∃ x y,
      (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Adj x y ∧
        r = dist x y})
    (hH2_balls : ∀ x : ℕ ⊕ ℕ, ∀ r > 0, (Metric.ball x r).Finite) :
    ¬ ∃ C > 0, ∀ᶠ R in Filter.atTop,
      vertexSetMeasure (comparisonMeasure D) (Metric.ball x₀ (2 * R) \ Metric.ball x₀ R) ≤
        ENNReal.ofReal (C * R ^ q) := by
  intro hann
  obtain ⟨C', hC'_pos, hball_ev⟩ := eventually_vertexSetMeasure_ball_le_of_annulus
    (fun x ↦ (comparisonMeasure_pos D x).le) x₀ hq (hH2_balls x₀) hann
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hball_ev
  obtain ⟨j₀, hj₀⟩ := hH2_jump
  let J : ℝ := max j₀ 1
  have hJ_pos : 0 < J := zero_lt_one.trans_le (le_max_right j₀ 1)
  have hjump : ∀ x y,
      (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Adj x y →
        dist x y ≤ J :=
    fun x y hadj ↦ (hj₀ ⟨x, y, hadj, rfl⟩).trans (le_max_left j₀ 1)
  let m : ℕ := Sum.elim id id x₀
  have hdist_m : dist (Sum.inl m : ℕ ⊕ ℕ) x₀ ≤ J := by
    cases x₀ with
    | inl m₀ =>
      change dist (Sum.inl m₀ : ℕ ⊕ ℕ) (Sum.inl m₀) ≤ J
      rw [dist_self]; exact hJ_pos.le
    | inr m₀ =>
      change dist (Sum.inl m₀ : ℕ ⊕ ℕ) (Sum.inr m₀) ≤ J
      refine hjump _ _ ?_
      rw [supportGraph_adj, comparisonWeight_inl_inr_self]
      exact one_pos
  let L : ℝ := 2 * J
  have hL_pos : 0 < L := mul_pos two_pos hJ_pos
  have hmem_ball : ∀ n ≥ max m 1,
      (Sum.inr n : ℕ ⊕ ℕ) ∈ Metric.ball x₀ (L * ((n : ℝ) + 1)) := by
    intro n hn
    have hnm : m ≤ n := (le_max_left m 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right m 1).trans hn
    have hadj_inr : (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Adj
        (Sum.inr n) (Sum.inl n) := by
      rw [supportGraph_adj, comparisonWeight_inr_inl_self]
      exact one_pos
    have hbackbone : dist (Sum.inl n : ℕ ⊕ ℕ) (Sum.inl m) ≤ ((n - m : ℕ) : ℝ) * J := by
      simpa [Nat.add_sub_of_le hnm] using
        dist_inl_add_le_of_jump (sp := sp) D hjump m (n - m)
    have hsub_le : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
    have hn1_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [Metric.mem_ball]
    calc dist (Sum.inr n : ℕ ⊕ ℕ) x₀
        ≤ dist (Sum.inr n : ℕ ⊕ ℕ) (Sum.inl n) + dist (Sum.inl n : ℕ ⊕ ℕ) x₀ :=
          dist_triangle _ _ _
      _ ≤ dist (Sum.inr n : ℕ ⊕ ℕ) (Sum.inl n) +
            (dist (Sum.inl n : ℕ ⊕ ℕ) (Sum.inl m) + dist (Sum.inl m : ℕ ⊕ ℕ) x₀) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ ≤ J + (((n - m : ℕ) : ℝ) * J + J) :=
          add_le_add (hjump _ _ hadj_inr) (add_le_add hbackbone hdist_m)
      _ ≤ J + ((n : ℝ) * J + J) := by gcongr
      _ = ((n : ℝ) + 2) * J := by ring
      _ < L * ((n : ℝ) + 1) := by dsimp [L]; nlinarith [hn1_cast, hJ_pos]
  let M_R : ℕ := ⌈max (R₁ / L) 1⌉₊
  let B : ℝ := C' * L ^ q
  have hB_pos : 0 < B := mul_pos hC'_pos (Real.rpow_pos_of_pos hL_pos q)
  obtain ⟨n, hn_ge, hlt_exp⟩ := exists_nat_ge_mul_rpow_lt_exp_sq hB_pos q (max (max m 1) M_R)
  have hn_m : max m 1 ≤ n := (le_max_left _ _).trans hn_ge
  have hn_MR : M_R ≤ n := (le_max_right _ _).trans hn_ge
  have hR_ge : R₁ ≤ L * ((n : ℝ) + 1) := by
    have h1 : R₁ / L ≤ (M_R : ℝ) := (le_max_left (R₁ / L) 1).trans (Nat.le_ceil _)
    have h2 : (M_R : ℝ) ≤ (n : ℝ) + 1 := by
      have : (M_R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_MR
      linarith
    linarith [(div_le_iff₀ hL_pos).mp (h1.trans h2)]
  have hmeas_le : ENNReal.ofReal (Real.exp ((n : ℝ) ^ 2)) ≤
      ENNReal.ofReal (B * ((n : ℝ) + 1) ^ q) := by
    calc ENNReal.ofReal (Real.exp ((n : ℝ) ^ 2))
        = ENNReal.ofReal (comparisonMeasure D (Sum.inr n)) := rfl
      _ ≤ vertexSetMeasure (comparisonMeasure D) (Metric.ball x₀ (L * ((n : ℝ) + 1))) :=
          ofReal_le_vertexSetMeasure_of_mem _ (hmem_ball n hn_m)
      _ ≤ ENNReal.ofReal (C' * (L * ((n : ℝ) + 1)) ^ q) := hR₁ _ hR_ge
      _ = ENNReal.ofReal (B * ((n : ℝ) + 1) ^ q) := by
          dsimp [B]
          rw [Real.mul_rpow hL_pos.le (by positivity), mul_assoc]
  have hrhs_nn : 0 ≤ B * ((n : ℝ) + 1) ^ q :=
    mul_nonneg hB_pos.le (Real.rpow_nonneg (by positivity) q)
  have hexp_le := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hmeas_le
  linarith

/-- **Mutual incompatibility of the finite-jump and annular-volume hypotheses on the comparison
comb graph**: for every $D \in \mathbb{R}$, every basepoint $x_0 \in \mathbb{N} \oplus \mathbb{N}$,
every $\alpha \in [0, 1]$, every $\sigma > 1$, and every pseudo-metric on
$\mathbb{N} \oplus \mathbb{N}$, the finite-jump and finite-ball hypothesis and the weighted
annular-volume hypothesis with $v \equiv 1$ cannot hold simultaneously. -/
theorem not_pseudometric_hypotheses_comparison {sp : PseudoMetricSpace (ℕ ⊕ ℕ)} (D : ℝ)
    (x₀ : ℕ ⊕ ℕ) {α σ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hσ : 1 < σ) :
    ¬ (BddAbove {r : ℝ | ∃ x y,
          (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Adj x y ∧
            r = dist x y} ∧
        (∀ x : ℕ ⊕ ℕ, ∀ r > 0, (Metric.ball x r).Finite) ∧
        ∃ C > 0, ∀ᶠ R in Filter.atTop,
          vertexSetMeasure (fun x ↦ (1 : ℝ) ^ (-(1 : ℝ) / (σ - 1)) * comparisonMeasure D x)
            (Metric.ball x₀ (2 * R) \ Metric.ball x₀ R) ≤
              ENNReal.ofReal (C * R ^ ((1 + α) * σ / (σ - 1)))) := by
  rintro ⟨hH2_jump, hH2_balls, hH4⟩
  have hq : 0 < (1 + α) * σ / (σ - 1) :=
    div_pos (mul_pos (by linarith [hα.1]) (zero_lt_one.trans hσ)) (sub_pos.mpr hσ)
  rw [show (fun x ↦ (1 : ℝ) ^ (-(1 : ℝ) / (σ - 1)) * comparisonMeasure D x) =
      comparisonMeasure D from funext fun _ ↦ by simp] at hH4
  exact not_pseudometric_annular_growth_comparison (sp := sp) D x₀ hq hH2_jump hH2_balls hH4

end MetricComparisonFailure

end Papers.arxiv_2606_19650
