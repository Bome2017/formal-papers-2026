module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2608_16740.ArrayInequalities
public import Papers.arxiv_2608_16740.Defs
public import Papers.arxiv_2608_16740.EqualParts
public import Papers.arxiv_2608_16740.Existence
public import Papers.arxiv_2608_16740.LowerBounds

/-!
# Equal-Part Threshold Asymptotics, Partition Choice Number, and Degree Consequences

This module completes the formalization under standard Lean axioms of the main consequences in
Section 1 of Fang and Xu (2026), together with the $q = 1$ / average-degree recovery of the
Saxton--Thomason bound and concrete domain non-vacuity checks:

- **Insufficiency of smaller $p$-codegree**: for $p < q$, $T_q(n)$ is $\lambda$-choosable for every
  partition $\lambda$ with $q$ parts while $\delta_p(T_q(n)) = (q - p) n$
  (`p_codegree_insufficient_for_lambda_choosability`).
- **General-partition two-sided sandwich and equal-part threshold asymptotics**:
  $2^{(\log_2(1 + 1/q) - o(1)) |\lambda|} \le f(\lambda) \le 2^{(2q + o(1)) |\lambda|}$
  (`two_rpow_logb_sub_le_and_le_two_rpow`), the finite-threshold `codegreeThresholdNat` form of
  Theorem 1.3 (`thm_equal_upper`), and Corollary 1.4 (`cor_equal_threshold`,
  `tendsto_log_codegreeThresholdNat_equalParts_div`).
- **$q$-Partition choice number (Corollary 1.5)**:
  $\mathrm{ch}^{(q)}(G) \ge (1 / \ln(1 / \rho_q) - o(1)) \ln \delta_q(G)$
  (`partitionChoiceNumber_ge_log_minCodegree`), asymptotic optimality on $T_{q+1}(N_k)$ with
  $N_k = \lceil \rho_q^{-k} / (q + 1) \rceil - 1$ (`partitionChoiceNumber_asymptotically_sharp`),
  and the combined statement `cor_partition_choice`.
- **$q = 1$ and average-degree consequences**: $\mathrm{ch}(G) \ge (1 - o(1)) \log_2 \delta(G)$
  (`listChromaticNumber_ge_logb_two_minDegree`) on canonical `SimpleGraph.listChromaticNumber`,
  induced-subgraph monotonicity (`isLambdaChoosable_induce`, `isChoosable_induce`,
  `listChromaticNumber_induce_le`), the standard minimum-degree subgraph lemma
  $\delta(H) \ge d(G) / 2$ (`exists_induce_minDegree_ge_half_average_degree`), and the
  average-degree bound $\mathrm{ch}(G) \ge (1 - o(1)) \log_2 d(G)$
  (`listChromaticNumber_ge_logb_two_average_degree`) on canonical `SimpleGraph.averageDegree`.
- **Concrete non-vacuity**: exact evaluation $f(\{1 \star q\}) = 1$
  (`codegreeThreshold_equalParts_one`) and explicit non-degenerate multipartite graph witnesses.

## Main declarations

- `Papers.arxiv_2608_16740.p_codegree_insufficient_for_lambda_choosability`
- `Papers.arxiv_2608_16740.two_rpow_logb_sub_le_and_le_two_rpow`
- `Papers.arxiv_2608_16740.thm_equal_upper`
- `Papers.arxiv_2608_16740.cor_equal_threshold`
- `Papers.arxiv_2608_16740.tendsto_log_codegreeThresholdNat_equalParts_div`
- `Papers.arxiv_2608_16740.partitionChoiceNumber_ge_log_minCodegree`
- `Papers.arxiv_2608_16740.partitionChoiceNumber_asymptotically_sharp`
- `Papers.arxiv_2608_16740.cor_partition_choice`
- `Papers.arxiv_2608_16740.listChromaticNumber_ge_logb_two_minDegree`
- `Papers.arxiv_2608_16740.isLambdaChoosable_induce`,
  `Papers.arxiv_2608_16740.isChoosable_induce`,
  `Papers.arxiv_2608_16740.listChromaticNumber_induce_le`
- `Papers.arxiv_2608_16740.exists_induce_minDegree_ge_half_average_degree`
- `Papers.arxiv_2608_16740.listChromaticNumber_ge_logb_two_average_degree`
- `Papers.arxiv_2608_16740.codegreeThreshold_equalParts_one`,
  `Papers.arxiv_2608_16740.codegreeThresholdNat_equalParts_one`

## Source correspondence

- `20260818.tex`:
  - Section 1, lines 198–204 ($p$-codegree insufficiency):
    `p_codegree_insufficient_for_lambda_choosability`.
  - Section 1, lines 224–232 (general-partition two-sided asymptotic bounds):
    `two_rpow_logb_sub_le_and_le_two_rpow`.
  - Theorem `\label{thm:equal-upper}` (lines 236–239) and Corollary `\label{cor:equal-threshold}`
    (lines 244–246): `thm_equal_upper`, `cor_equal_threshold`,
    `tendsto_log_codegreeThresholdNat_equalParts_div`.
  - Corollary `\label{cor:partition-choice}` and proof (lines 257–302):
    `partitionChoiceNumber_ge_log_minCodegree`, `partitionChoiceNumber_asymptotically_sharp`,
    `cor_partition_choice`.
  - Section 1, lines 304–313 ($q = 1$ and average-degree subgraph argument):
    `listChromaticNumber_ge_logb_two_minDegree`, `exists_induce_minDegree_ge_half_average_degree`,
    `listChromaticNumber_ge_logb_two_average_degree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

universe u

open Filter Finset Real
open scoped Topology

/-! ### Insufficiency of $p$-codegree for $p < q$ and general two-sided bounds -/

/-- For every partition $\lambda$ with $q$ parts and any $p < q$ and $n \ge 1$, the complete
$q$-partite graph $T_q(n)$ is $\lambda$-choosable (being $q$-colorable) while having minimum
$p$-codegree $\delta_p(T_q(n)) = (q - p) n$. Hence $q$-codegree cannot be replaced by $p$-codegree
in Theorem 1.1. -/
theorem p_codegree_insufficient_for_lambda_choosability (lam : LambdaPartition) {p n : ℕ}
    (hp : p < lam.numParts) (hn : 1 ≤ n) :
    IsLambdaChoosable (SimpleGraph.completeEquipartiteGraph lam.numParts n) lam ∧
      minCodegree (SimpleGraph.completeEquipartiteGraph lam.numParts n) p =
        (lam.numParts - p) * n :=
  ⟨isLambdaChoosable_completeEquipartiteGraph_self lam n,
   minCodegree_completeEquipartiteGraph hp.le hn⟩

/-- General-partition two-sided asymptotic threshold bounds (Introduction, lines 224–232):
for every fixed $q \ge 1$ and $\varepsilon > 0$, all partitions $\lambda$ with $q$ parts and
sufficiently large $|\lambda|$ satisfy $2^{(\log_2(1 + 1 / q) - \varepsilon) |\lambda|} \le
f(\lambda) \le 2^{(2q + \varepsilon) |\lambda|}$. -/
theorem two_rpow_logb_sub_le_and_le_two_rpow {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ lam : LambdaPartition, lam.numParts = q → M ≤ lam.size →
      (2 : ℝ) ^ ((Real.logb 2 (1 + 1 / (q : ℝ)) - ε) * (lam.size : ℝ)) ≤
          (codegreeThresholdNat lam : ℝ) ∧
        (codegreeThresholdNat lam : ℝ) ≤ (2 : ℝ) ^ ((2 * (q : ℝ) + ε) * (lam.size : ℝ)) := by
  obtain ⟨M₁, hM₁⟩ := exists_two_rpow_logb_sub_le_codegreeThreshold hq hε
  obtain ⟨M₂, hM₂⟩ := codegreeThreshold_asymptotic_upper hq hε
  refine ⟨max M₁ M₂, fun lam hnum hM ↦ ⟨?_, hM₂ lam hnum ((le_max_right M₁ M₂).trans hM)⟩⟩
  exact hM₁ lam hnum ((le_max_left M₁ M₂).trans hM) (codegreeThresholdNat lam)
    (coe_codegreeThresholdNat lam).symm

/-! ### Theorem 1.3 and Corollary 1.4 (`codegreeThresholdNat` forms) -/

/-- Theorem 1.3 (`\label{thm:equal-upper}`, `codegreeThresholdNat` form):
for every fixed $q \ge 1$ and $\varepsilon > 0$, there exists $K_0 \ge 1$ such that for all
$k \ge K_0$, $f(\{k \star q\}) \le \rho_q^{-(1 + \varepsilon) k}$. -/
theorem thm_equal_upper {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ (k : ℕ) (hk : 1 ≤ k), K₀ ≤ k →
      (codegreeThresholdNat (equalParts k q hk hq) : ℝ) ≤ (rho q) ^ (-(1 + ε) * (k : ℝ)) := by
  obtain ⟨K₀, hK₀, hbound⟩ := thm_equal_upper_enat hq hε
  refine ⟨K₀, hK₀, fun k hk hk_ge ↦ ?_⟩
  obtain ⟨d, hd_eq, hd_le⟩ := hbound k hk hk_ge
  have hd_nat : codegreeThresholdNat (equalParts k q hk hq) = d := by
    rw [codegreeThresholdNat_def, hd_eq, ENat.toNat_natCast]
  rwa [hd_nat]

/-- Corollary 1.4:
for every fixed $q \ge 1$ and $\varepsilon > 0$, there exists $K_0 \ge 1$ such that for all
$k \ge K_0$, $\rho_q^{-(1 - \varepsilon) k} \le f(\{k \star q\}) \le
\rho_q^{-(1 + \varepsilon) k}$. -/
theorem cor_equal_threshold {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ (k : ℕ) (hk : 1 ≤ k), K₀ ≤ k →
      (rho q) ^ (-(1 - ε) * (k : ℝ)) ≤ (codegreeThresholdNat (equalParts k q hk hq) : ℝ) ∧
        (codegreeThresholdNat (equalParts k q hk hq) : ℝ) ≤ (rho q) ^ (-(1 + ε) * (k : ℝ)) := by
  obtain ⟨K₁, hK₁, hlow⟩ := exists_rho_rpow_neg_one_sub_le_codegreeThreshold_equalParts hq hε
  obtain ⟨K₂, hK₂, hupp⟩ := thm_equal_upper hq hε
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun k hk hk_ge ↦ ⟨?_, ?_⟩⟩
  · exact hlow k ((le_max_left K₁ K₂).trans hk_ge)
      (codegreeThresholdNat (equalParts k q hk hq)) (coe_codegreeThresholdNat _).symm
  · exact hupp k hk ((le_max_right K₁ K₂).trans hk_ge)

/-- Limit formulation of Corollary 1.4: for every fixed $q \ge 1$,
$\frac{\ln f(\{k \star q\})}{k \ln(1 / \rho_q)} \to 1$ as $k \to \infty$. -/
theorem tendsto_log_codegreeThresholdNat_equalParts_div {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun k : ℕ ↦
      if hk : 1 ≤ k then
        Real.log (codegreeThresholdNat (equalParts k q hk hq) : ℝ) /
          ((k : ℝ) * Real.log (1 / rho q))
      else 1) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀, hsnd⟩ := cor_equal_threshold hq (half_pos hε)
  refine ⟨max K₀ 1, fun k hk ↦ ?_⟩
  have hk₁ : 1 ≤ k := (le_max_right K₀ 1).trans hk
  have hk_ge : K₀ ≤ k := (le_max_left K₀ 1).trans hk
  simp only [hk₁, ↓reduceDIte]
  obtain ⟨hlow, hupp⟩ := hsnd k hk₁ hk_ge
  have hrho_pos : 0 < rho q := rho_pos hq
  have hlog_inv : Real.log (1 / rho q) = -Real.log (rho q) := by rw [one_div, Real.log_inv]
  have hlog_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk₁
  have hden_pos : 0 < (k : ℝ) * Real.log (1 / rho q) := mul_pos hk_pos hlog_pos
  have hf_pos : (0 : ℝ) < (codegreeThresholdNat (equalParts k q hk₁ hq) : ℝ) := by
    exact_mod_cast one_le_codegreeThresholdNat (equalParts k q hk₁ hq)
  have hlog_low : (1 - ε / 2) * ((k : ℝ) * Real.log (1 / rho q)) ≤
      Real.log (codegreeThresholdNat (equalParts k q hk₁ hq) : ℝ) := by
    have h0 := Real.log_le_log (Real.rpow_pos_of_pos hrho_pos _) hlow
    rw [Real.log_rpow hrho_pos] at h0
    have heq : (1 - ε / 2) * ((k : ℝ) * Real.log (1 / rho q)) =
        -(1 - ε / 2) * (k : ℝ) * Real.log (rho q) := by
      rw [hlog_inv]; ring
    linarith
  have hlog_upp : Real.log (codegreeThresholdNat (equalParts k q hk₁ hq) : ℝ) ≤
      (1 + ε / 2) * ((k : ℝ) * Real.log (1 / rho q)) := by
    have h0 := Real.log_le_log hf_pos hupp
    rw [Real.log_rpow hrho_pos] at h0
    have heq : (1 + ε / 2) * ((k : ℝ) * Real.log (1 / rho q)) =
        -(1 + ε / 2) * (k : ℝ) * Real.log (rho q) := by
      rw [hlog_inv]; ring
    linarith
  have hdiv_low : 1 - ε / 2 ≤
      Real.log (codegreeThresholdNat (equalParts k q hk₁ hq) : ℝ) /
        ((k : ℝ) * Real.log (1 / rho q)) :=
    (le_div_iff₀ hden_pos).mpr hlog_low
  have hdiv_upp :
      Real.log (codegreeThresholdNat (equalParts k q hk₁ hq) : ℝ) /
          ((k : ℝ) * Real.log (1 / rho q)) ≤ 1 + ε / 2 :=
    (div_le_iff₀ hden_pos).mpr hlog_upp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Corollary 1.5: $q$-partition choice number lower bound and sharpness -/

/-- Lower bound of Corollary 1.5:
for every fixed $q \ge 1$ and $\varepsilon > 0$, there exists $D_0 \ge 1$ such that every finite
simple graph $G$ with $\delta_q(G) \ge D_0$ satisfies
$\mathrm{ch}^{(q)}(G) \ge (1 / \ln(1 / \rho_q) - \varepsilon) \ln \delta_q(G)$. -/
theorem partitionChoiceNumber_ge_log_minCodegree {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      D₀ ≤ minCodegree G q →
        (1 / Real.log (1 / rho q) - ε) * Real.log (minCodegree G q : ℝ) ≤
          (partitionChoiceNumber G q : ℝ) := by
  have hlog_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have hrho_pos : 0 < rho q := rho_pos hq
  have hlog_inv : Real.log (1 / rho q) = -Real.log (rho q) := by rw [one_div, Real.log_inv]
  let ε₁ : ℝ := min (ε * Real.log (1 / rho q)) (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (mul_pos hε hlog_pos) (by norm_num)
  have hε₁_le1 : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hε₁_le2 : ε₁ ≤ ε * Real.log (1 / rho q) := min_le_left _ _
  obtain ⟨K₀, hK₀, hupp⟩ := thm_equal_upper hq (half_pos hε₁_pos)
  let D₀ : ℕ := max 2 (Nat.ceil (Real.exp ((K₀ : ℝ) * Real.log (1 / rho q) / (1 - ε₁))))
  refine ⟨D₀, le_trans (by norm_num) (le_max_left _ _), fun {V} _ G hd_ge ↦ ?_⟩
  set d : ℕ := minCodegree G q
  have hd_ge2 : 2 ≤ d := (le_max_left _ _).trans hd_ge
  have hd_pos : 1 ≤ d := by omega
  have hd_real_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_real_gt1
  have h1sub_pos : 0 < 1 - ε₁ := by linarith
  have hk_real_ge : (K₀ : ℝ) ≤ (1 - ε₁) * Real.log (d : ℝ) / Real.log (1 / rho q) := by
    have hceil_le : Nat.ceil (Real.exp ((K₀ : ℝ) * Real.log (1 / rho q) / (1 - ε₁))) ≤ d :=
      (le_max_right _ _).trans hd_ge
    have hexp_le : Real.exp ((K₀ : ℝ) * Real.log (1 / rho q) / (1 - ε₁)) ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
    have hlog_le := (Real.le_log_iff_exp_le (by positivity)).mpr hexp_le
    rw [div_le_iff₀ h1sub_pos] at hlog_le
    exact (le_div_iff₀ hlog_pos).mpr (by linarith)
  set k : ℕ := Nat.floor ((1 - ε₁) * Real.log (d : ℝ) / Real.log (1 / rho q))
  have hk_ge_K₀ : K₀ ≤ k := Nat.le_floor hk_real_ge
  have hk_ge1 : 1 ≤ k := hK₀.trans hk_ge_K₀
  have hk_le_real : (k : ℝ) ≤ (1 - ε₁) * Real.log (d : ℝ) / Real.log (1 / rho q) :=
    Nat.floor_le (by positivity)
  have hk_mul_le : (k : ℝ) * Real.log (1 / rho q) ≤ (1 - ε₁) * Real.log (d : ℝ) :=
    (le_div_iff₀ hlog_pos).mp hk_le_real
  have hthr_le : (codegreeThresholdNat (equalParts k q hk_ge1 hq) : ℝ) ≤
      (rho q) ^ (-(1 + ε₁ / 2) * (k : ℝ)) :=
    hupp k hk_ge1 hk_ge_K₀
  have hprod_lt1 : (1 + ε₁ / 2) * (1 - ε₁) < 1 := by nlinarith
  have hrpow_lt_d : (rho q) ^ (-(1 + ε₁ / 2) * (k : ℝ)) < (d : ℝ) := by
    rw [Real.rpow_def_of_pos hrho_pos, ← Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ))]
    apply Real.exp_lt_exp.mpr
    have hneg : Real.log (rho q) * (-(1 + ε₁ / 2) * (k : ℝ)) =
        (1 + ε₁ / 2) * ((k : ℝ) * Real.log (1 / rho q)) := by
      rw [hlog_inv]; ring
    rw [hneg]
    calc (1 + ε₁ / 2) * ((k : ℝ) * Real.log (1 / rho q))
        ≤ (1 + ε₁ / 2) * ((1 - ε₁) * Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_mul_le (by positivity)
      _ = ((1 + ε₁ / 2) * (1 - ε₁)) * Real.log (d : ℝ) := by ring
      _ < 1 * Real.log (d : ℝ) := mul_lt_mul_of_pos_right hprod_lt1 hlog_d_pos
      _ = Real.log (d : ℝ) := one_mul _
  have hthr_lt_d : codegreeThresholdNat (equalParts k q hk_ge1 hq) < d := by
    exact_mod_cast (hthr_le.trans_lt hrpow_lt_d)
  have hcard : (equalParts k q hk_ge1 hq).numParts ≤ Fintype.card V := by
    rw [numParts_equalParts]
    exact (lt_card_of_one_le_minCodegree hd_pos).le
  have hnot_ch : ¬ IsLambdaChoosable G (equalParts k q hk_ge1 hq) :=
    not_isLambdaChoosable_of_codegreeThresholdNat_le hcard
      (by rw [numParts_equalParts]; exact hthr_lt_d.le)
  have hk_lt_ch : k < partitionChoiceNumber G q :=
    (lt_partitionChoiceNumber_iff_not_isLambdaChoosable hk_ge1 hq).mpr hnot_ch
  have hreal_lt_ch : (1 - ε₁) * Real.log (d : ℝ) / Real.log (1 / rho q) <
      (partitionChoiceNumber G q : ℝ) := by
    have hk_add : (1 - ε₁) * Real.log (d : ℝ) / Real.log (1 / rho q) < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hch_ge : (k : ℝ) + 1 ≤ (partitionChoiceNumber G q : ℝ) := by exact_mod_cast hk_lt_ch
    exact hk_add.trans_le hch_ge
  have hcoeff : 1 / Real.log (1 / rho q) - ε ≤ (1 - ε₁) / Real.log (1 / rho q) := by
    have hdiv : ε₁ / Real.log (1 / rho q) ≤ ε := (div_le_iff₀ hlog_pos).mpr hε₁_le2
    linarith [show (1 - ε₁) / Real.log (1 / rho q) =
      1 / Real.log (1 / rho q) - ε₁ / Real.log (1 / rho q) by ring]
  calc (1 / Real.log (1 / rho q) - ε) * Real.log (d : ℝ)
      ≤ ((1 - ε₁) / Real.log (1 / rho q)) * Real.log (d : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff hlog_d_pos.le
    _ = (1 - ε₁) * Real.log (d : ℝ) / Real.log (1 / rho q) := by ring
    _ ≤ (partitionChoiceNumber G q : ℝ) := hreal_lt_ch.le

/-- Asymptotic sharpness family for Corollary 1.5 (lines 288–301):
for $N_k = \lceil \rho_q^{-k} / (q + 1) \rceil - 1$ and $G_k = T_{q + 1}(N_k)$, for every $q \ge 1$
and $\varepsilon > 0$ and all sufficiently large $k$, $\delta_q(G_k) = N_k \ge 1$ and
$\mathrm{ch}^{(q)}(G_k) \le (1 / \ln(1 / \rho_q) + \varepsilon) \ln \delta_q(G_k)$. -/
theorem partitionChoiceNumber_asymptotically_sharp {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      let N := Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) - 1
      let G := SimpleGraph.completeEquipartiteGraph (q + 1) N
      1 ≤ N ∧ minCodegree G q = N ∧
        (partitionChoiceNumber G q : ℝ) ≤ (1 / Real.log (1 / rho q) + ε) * Real.log (N : ℝ) := by
  have hrho_pos : 0 < rho q := rho_pos hq
  have hlog_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have hlog_inv : Real.log (1 / rho q) = -Real.log (rho q) := by rw [one_div, Real.log_inv]
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  let δ : ℝ := (ε * Real.log (1 / rho q) ^ 2) / (1 + ε * Real.log (1 / rho q))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < Real.log (1 / rho q) := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.log (1 / rho q))]
  let C : ℝ := 2 * ((q : ℝ) + 1)
  let K₁ : ℕ := max 1 (Nat.ceil (Real.log C / δ) + 1)
  refine ⟨K₁, le_max_left _ _, fun k hk_ge ↦ ?_⟩
  have hk₁ : 1 ≤ k := (le_max_left _ _).trans hk_ge
  have hk_ceil : Nat.ceil (Real.log C / δ) + 1 ≤ k := (le_max_right _ _).trans hk_ge
  have hC_ge4 : 4 ≤ C := by dsimp only [C]; linarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]
  have hlogC_pos : 0 < Real.log C := Real.log_pos (by linarith)
  have hk_real_gt : Real.log C / δ < (k : ℝ) := by
    have h0 : Real.log C / δ ≤ (Nat.ceil (Real.log C / δ) : ℝ) := Nat.le_ceil _
    have h1 : (Nat.ceil (Real.log C / δ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ceil
    linarith
  have hC_lt_exp : C < (rho q) ^ (-(k : ℤ)) := by
    have hlog_lt : Real.log C < δ * (k : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hδ_pos).mp hk_real_gt
    have hk_log : δ * (k : ℝ) ≤ (k : ℝ) * Real.log (1 / rho q) := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hδ_lt1.le (Nat.cast_nonneg k)
    have hrpow : (rho q) ^ (-(k : ℤ)) = Real.exp ((k : ℝ) * Real.log (1 / rho q)) := by
      rw [← Real.rpow_intCast (rho q) (-(k : ℤ)), Real.rpow_def_of_pos hrho_pos, hlog_inv]
      push_cast; ring_nf
    rw [hrpow, ← Real.exp_log (by linarith : 0 < C)]
    exact Real.exp_lt_exp.mpr (hlog_lt.trans_le hk_log)
  set N : ℕ := Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) - 1
  have hdiv_gt2 : 2 < (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1) := by
    rw [lt_div_iff₀ hq1_pos]
    dsimp only [C] at hC_lt_exp
    linarith
  have hceil_ge3 : 3 ≤ Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) := by
    by_contra! hlt
    have hle : (Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.le_of_lt_succ hlt
    linarith [Nat.le_ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1))]
  have hN_ge2 : 2 ≤ N := by dsimp only [N]; omega
  have hN_ge1 : 1 ≤ N := by omega
  have hN_lt_B : (N : ℝ) < (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1) := by
    by_contra! hge
    have hle := Nat.ceil_le.mpr hge
    dsimp only [N] at hle
    omega
  have hlt_one : ((q : ℝ) + 1) * (N : ℝ) * rho q ^ k < 1 := by
    have hpow_pos : 0 < rho q ^ k := pow_pos hrho_pos k
    have hzpow : (rho q) ^ (-(k : ℤ)) = (rho q ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
    calc ((q : ℝ) + 1) * (N : ℝ) * rho q ^ k
        = (N : ℝ) * (((q : ℝ) + 1) * rho q ^ k) := by ring
      _ < ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) * (((q : ℝ) + 1) * rho q ^ k) :=
          mul_lt_mul_of_pos_right hN_lt_B (mul_pos hq1_pos hpow_pos)
      _ = 1 := by rw [hzpow]; field_simp [hq1_pos.ne', hpow_pos.ne']
  have hchoos : IsLambdaChoosable (SimpleGraph.completeEquipartiteGraph (q + 1) N)
      (equalParts k q hk₁ hq) :=
    isLambdaChoosable_equalParts_completeEquipartiteGraph_of_lt_one hk₁ hq hN_ge1 hlt_one
  have hch_le : partitionChoiceNumber (SimpleGraph.completeEquipartiteGraph (q + 1) N) q ≤ k :=
    (partitionChoiceNumber_le_iff hk₁ hq).mpr hchoos
  have hN_low : (rho q) ^ (-(k : ℤ)) / C ≤ (N : ℝ) := by
    have h1 : (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1) - 1 ≤ (N : ℝ) := by
      have hceil_le := Nat.le_ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1))
      have hN_cast : (N : ℝ) = (Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) : ℝ) - 1 := by
        dsimp only [N]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have h2 : (rho q) ^ (-(k : ℤ)) / C ≤ (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1) - 1 := by
      have hhalf : (rho q) ^ (-(k : ℤ)) / C = (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1) / 2 := by
        dsimp only [C]; field_simp [hq1_pos.ne']
      linarith
    exact h2.trans h1
  have hlogN_low : (k : ℝ) * (Real.log (1 / rho q) - δ) ≤ Real.log (N : ℝ) := by
    have hlog_eq : Real.log ((rho q) ^ (-(k : ℤ)) / C) =
        (k : ℝ) * Real.log (1 / rho q) - Real.log C := by
      rw [Real.log_div (zpow_pos hrho_pos _).ne' (by linarith), Real.log_zpow, hlog_inv]
      push_cast; ring
    have hle := Real.log_le_log (div_pos (zpow_pos hrho_pos _) (by linarith)) hN_low
    rw [hlog_eq] at hle
    have hlogC_le : Real.log C ≤ δ * (k : ℝ) := by
      simpa [mul_comm] using ((div_lt_iff₀ hδ_pos).mp hk_real_gt).le
    linarith
  have hk_le_real : (k : ℝ) ≤ (1 / Real.log (1 / rho q) + ε) * Real.log (N : ℝ) := by
    have hpos_coeff : 0 < Real.log (1 / rho q) - δ := sub_pos.mpr hδ_lt1
    have hprod_eq : (1 / Real.log (1 / rho q) + ε) * (Real.log (1 / rho q) - δ) = 1 := by
      dsimp only [δ]; field_simp [hlog_pos.ne']; ring
    have hk_div : (k : ℝ) ≤ Real.log (N : ℝ) / (Real.log (1 / rho q) - δ) :=
      (le_div_iff₀ hpos_coeff).mpr hlogN_low
    have hinv_eq : (Real.log (1 / rho q) - δ)⁻¹ = 1 / Real.log (1 / rho q) + ε := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hpos_coeff.ne']
      exact hprod_eq
    rwa [div_eq_mul_inv, hinv_eq, mul_comm] at hk_div
  refine ⟨hN_ge1, minCodegree_completeEquipartiteGraph_succ q hN_ge1, ?_⟩
  exact (Nat.cast_le.mpr hch_le).trans hk_le_real

/-- Combined Corollary 1.5:
1. Universal lower bound: for fixed $q \ge 1$ and $\varepsilon > 0$, every finite simple graph $G$
   with sufficiently large $\delta_q(G)$ satisfies
   $\mathrm{ch}^{(q)}(G) \ge (1 / \ln(1 / \rho_q) - \varepsilon) \ln \delta_q(G)$.
2. Asymptotic sharpness: for every $q \ge 1$, $\varepsilon > 0$, and $D_0 \in \mathbb{N}$, there
   exists a finite simple graph $G$ with $\delta_q(G) \ge D_0$ and
   $\mathrm{ch}^{(q)}(G) \le (1 / \ln(1 / \rho_q) + \varepsilon) \ln \delta_q(G)$. -/
theorem cor_partition_choice {q : ℕ} (hq : 1 ≤ q) :
    (∀ {ε : ℝ}, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      D₀ ≤ minCodegree G q →
        (1 / Real.log (1 / rho q) - ε) * Real.log (minCodegree G q : ℝ) ≤
          (partitionChoiceNumber G q : ℝ)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ D₀ : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      D₀ ≤ minCodegree G q ∧
        (partitionChoiceNumber G q : ℝ) ≤
          (1 / Real.log (1 / rho q) + ε) * Real.log (minCodegree G q : ℝ)) := by
  refine ⟨fun {_} hε ↦ partitionChoiceNumber_ge_log_minCodegree hq hε, fun {_} hε D₀ ↦ ?_⟩
  obtain ⟨K₀, hK₀, hfam⟩ := partitionChoiceNumber_asymptotically_sharp hq hε
  have hrho_pos : 0 < rho q := rho_pos hq
  have hlog_pos : 0 < Real.log (1 / rho q) := log_one_div_rho_pos hq
  have hlog_inv : Real.log (1 / rho q) = -Real.log (rho q) := by rw [one_div, Real.log_inv]
  let B : ℝ := (D₀ + 1 : ℝ) * ((q : ℝ) + 1)
  have hB_pos : 0 < B := by positivity
  let k := max K₀ (Nat.ceil (Real.log B / Real.log (1 / rho q)))
  have hk_ge : K₀ ≤ k := le_max_left _ _
  have hspec := hfam k hk_ge
  dsimp only at hspec
  set N := Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) - 1
  have hk_log : Real.log B ≤ (k : ℝ) * Real.log (1 / rho q) := by
    have h0 : Real.log B / Real.log (1 / rho q) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right K₀
        (Nat.ceil (Real.log B / Real.log (1 / rho q)))))
    exact (div_le_iff₀ hlog_pos).mp h0
  have hB_le : B ≤ (rho q) ^ (-(k : ℤ)) := by
    rw [← Real.exp_log hB_pos, ← Real.rpow_intCast (rho q) (-(k : ℤ)),
      Real.rpow_def_of_pos hrho_pos]
    apply Real.exp_le_exp.mpr
    have heq : Real.log (rho q) * (( -(k : ℤ) : ℤ) : ℝ) = (k : ℝ) * Real.log (1 / rho q) := by
      rw [hlog_inv, Int.cast_neg, Int.cast_natCast]; ring
    linarith
  have hD₀_le_N : D₀ ≤ N := by
    have h1 : ((D₀ + 1 : ℕ) : ℝ) ≤ (rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1) := by
      push_cast
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)).mpr hB_le
    have h2 : D₀ + 1 ≤ Nat.ceil ((rho q) ^ (-(k : ℤ)) / ((q : ℝ) + 1)) := by
      exact_mod_cast h1.trans (Nat.le_ceil _)
    dsimp only [N]; omega
  refine ⟨Fin (q + 1) × Fin N, inferInstance, SimpleGraph.completeEquipartiteGraph (q + 1) N,
    hspec.2.1.symm ▸ hD₀_le_N, ?_⟩
  simpa only [hspec.2.1] using hspec.2.2

/-! ### Specializations at $q = 1$: minimum degree and average degree -/

/-- When $q = 1$, Corollary 1.5 specializes to $\mathrm{ch}(G) \ge (1 - \varepsilon) \log_2
\delta(G)$ for every finite nonempty simple graph $G$ with sufficiently large $\delta(G)$
(Section 1, lines 304–307). -/
theorem listChromaticNumber_ge_logb_two_minDegree {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ {V : Type u} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      D₀ ≤ G.minDegree →
        (1 - ε) * Real.logb 2 (G.minDegree : ℝ) ≤ (G.listChromaticNumber : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨D₀, hD₀, hbound⟩ := partitionChoiceNumber_ge_log_minCodegree.{u} (q := 1) le_rfl
    (ε := ε / Real.log 2) (div_pos hε hlog2_pos)
  refine ⟨D₀, hD₀, fun {V} _ _ G _ hd_ge ↦ ?_⟩
  have h1 : D₀ ≤ minCodegree G 1 := by rwa [minCodegree_one_eq_minDegree]
  have h := hbound G h1
  rw [rho_one, one_div_one_div, minCodegree_one_eq_minDegree,
    partitionChoiceNumber_one_eq_listChromaticNumber] at h
  have hlogb : (1 - ε) * Real.logb 2 (G.minDegree : ℝ) =
      (1 / Real.log 2 - ε / Real.log 2) * Real.log (G.minDegree : ℝ) := by
    rw [Real.logb]; ring
  rwa [hlogb]

/-- Induced-subgraph monotonicity of $\lambda$-choosability on finite graphs: if $G$ is
$\lambda$-choosable, then $G[S]$ is $\lambda$-choosable for every subset $S \subseteq V$. -/
theorem isLambdaChoosable_induce {V : Type u} [Finite V] {G : SimpleGraph V}
    {lam : LambdaPartition} (S : Set V) (hG : IsLambdaChoosable G lam) :
    IsLambdaChoosable (G.induce S) lam := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype S := Fintype.ofFinite S
  rw [isLambdaChoosable_iff_forall_type.{u, u}] at hG
  rw [isLambdaChoosable_iff_forall_type.{0, u}]
  intro α L hL
  rw [isLambdaAssignment_def] at hL
  obtain ⟨_, k, X, hk, hdisj, hunion, hinter⟩ := hL
  by_cases hS_univ : ∀ v : V, v ∈ S
  · let e : α ↪ ULift.{u} α := ⟨ULift.up, ULift.up_injective⟩
    let L' : V → Finset (ULift.{u} α) := fun v ↦ (L ⟨v, hS_univ v⟩).map e
    let X' : Fin lam.numParts → Set (ULift.{u} α) := fun i ↦ ULift.up '' X i
    have hL' : IsLambdaAssignment L' lam := by
      refine IsLambdaAssignment.of_disjoint_pools (X := X') hk ?_ ?_ ?_
      · intro i j hij
        rw [Set.disjoint_left]
        rintro c ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        exact Set.disjoint_left.mp (hdisj hij) ha (ULift.up.inj hba ▸ hb)
      · intro v c hc
        simp only [L', Finset.mem_coe, Finset.mem_map] at hc
        rcases hc with ⟨a, ha, rfl⟩
        have haU : a ∈ ⋃ u : S, (L u : Set α) := Set.mem_iUnion.mpr ⟨⟨v, hS_univ v⟩, ha⟩
        rw [← hunion] at haU
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp haU
        exact Set.mem_iUnion.mpr ⟨i, ⟨a, hi, rfl⟩⟩
      · intro v i
        have hinter_eq : (L' v : Set (ULift.{u} α)) ∩ X' i =
            ULift.up '' ((L ⟨v, hS_univ v⟩ : Set α) ∩ X i) := by
          ext c
          simp only [L', X', Finset.coe_map, Set.mem_inter_iff, Set.mem_image]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
            exact ⟨a, ⟨Finset.mem_coe.mp ha, ULift.up.inj hba ▸ hb⟩, rfl⟩
          · rintro ⟨a, ⟨ha, hXa⟩, rfl⟩
            exact ⟨⟨a, ha, rfl⟩, ⟨a, hXa, rfl⟩⟩
        rw [hinter_eq, Set.ncard_image_of_injective _ ULift.up_injective, hinter ⟨v, hS_univ v⟩ i]
    obtain ⟨C, hC⟩ := hG (ULift.{u} α) L' hL'
    have hex : ∀ v : S, ∃ a ∈ L v, ULift.up a = C v.1 := fun v ↦ by
      have hcv := hC v.1
      simp only [L', Finset.mem_map, e] at hcv
      exact hcv
    choose f hf_mem hf_eq using hex
    refine ⟨SimpleGraph.Coloring.mk f fun {a b} hadj hfuv ↦ ?_, hf_mem⟩
    refine C.valid hadj ?_
    change C a.1 = C b.1
    rw [← hf_eq a, ← hf_eq b, hfuv]
  · push Not at hS_univ
    let β := ULift.{u} (α ⊕ Fin lam.numParts × ℕ)
    let inl : α ↪ β := ⟨fun a ↦ ULift.up (Sum.inl a), fun _ _ h ↦ Sum.inl.inj (ULift.up.inj h)⟩
    let inrMap : Fin lam.numParts → ℕ ↪ β := fun i ↦
      ⟨fun j ↦ ULift.up (Sum.inr (i, j)), fun _ _ h ↦
        (Prod.mk.inj (Sum.inr.inj (ULift.up.inj h))).2⟩
    let L' : V → Finset β := fun v ↦
      if hv : v ∈ S then (L ⟨v, hv⟩).map inl
      else Finset.univ.biUnion fun i : Fin lam.numParts ↦ (Finset.range (k i)).map (inrMap i)
    let X' : Fin lam.numParts → Set β := fun i ↦
      (inl '' X i) ∪ (inrMap i '' Set.Iio (k i))
    have hL' : IsLambdaAssignment L' lam := by
      refine IsLambdaAssignment.of_disjoint_pools (X := X') hk ?_ ?_ ?_
      · intro i j hij
        rw [Set.disjoint_left]
        rintro c (⟨a, ha, rfl⟩ | ⟨m, -, rfl⟩) (⟨b, hb, h1⟩ | ⟨n, -, h2⟩)
        · exact Set.disjoint_left.mp (hdisj hij) ha (inl.injective h1 ▸ hb)
        · cases show Sum.inr (j, n) = Sum.inl a from congrArg (fun x : β ↦ x.down) h2
        · cases show Sum.inl b = Sum.inr (i, m) from congrArg (fun x : β ↦ x.down) h1
        · exact hij (Prod.mk.inj (Sum.inr.inj (ULift.up.inj h2))).1.symm
      · intro v c hc
        by_cases hv : v ∈ S
        · simp only [L', hv, ↓reduceDIte, Finset.mem_coe, Finset.mem_map] at hc
          rcases hc with ⟨a, ha, rfl⟩
          have haU : a ∈ ⋃ u : S, (L u : Set α) := Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ha⟩
          rw [← hunion] at haU
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp haU
          exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨a, hi, rfl⟩⟩
        · simp only [L', hv, ↓reduceDIte, Finset.coe_biUnion, Set.mem_iUnion,
            Finset.mem_coe, Finset.mem_map, Finset.mem_range] at hc
          rcases hc with ⟨i, _, m, hm, rfl⟩
          exact Set.mem_iUnion.mpr ⟨i, Or.inr ⟨m, hm, rfl⟩⟩
      · intro v i
        by_cases hv : v ∈ S
        · have hinter_eq : (L' v : Set β) ∩ X' i = inl '' ((L ⟨v, hv⟩ : Set α) ∩ X i) := by
            ext c
            simp only [L', hv, ↓reduceDIte, X', Finset.coe_map, Set.mem_inter_iff,
              Set.mem_image, Set.mem_union]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩ | ⟨n, -, hbad⟩⟩
              · exact ⟨a, ⟨Finset.mem_coe.mp ha, inl.injective hba ▸ hb⟩, rfl⟩
              · cases show Sum.inr (i, n) = Sum.inl a from congrArg (fun x : β ↦ x.down) hbad
            · rintro ⟨a, ⟨ha, hXa⟩, rfl⟩
              exact ⟨⟨a, ha, rfl⟩, Or.inl ⟨a, hXa, rfl⟩⟩
          rw [hinter_eq, Set.ncard_image_of_injective _ inl.injective, hinter ⟨v, hv⟩ i]
        · have hinter_eq : (L' v : Set β) ∩ X' i = inrMap i '' Set.Iio (k i) := by
            ext c
            simp only [L', hv, ↓reduceDIte, X', Finset.coe_biUnion, Finset.coe_map,
              Finset.coe_range, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, Set.mem_union,
              Set.mem_Iio]
            constructor
            · rintro ⟨⟨i', -, m, hm, hmi⟩, ⟨b, _, hbad⟩ | ⟨n, _, heq⟩⟩
              · rw [← hmi] at hbad
                cases show Sum.inl b = Sum.inr (i', m) from congrArg (fun x : β ↦ x.down) hbad
              · rw [← hmi] at heq
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (ULift.up.inj heq))
                exact ⟨n, hm, hmi⟩
            · rintro ⟨m, hm, rfl⟩
              exact ⟨⟨i, Finset.mem_univ i, m, hm, rfl⟩, Or.inr ⟨m, hm, rfl⟩⟩
          rw [hinter_eq, Set.ncard_image_of_injective _ (inrMap i).injective,
            ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    obtain ⟨C, hC⟩ := hG β L' hL'
    have hex : ∀ v : S, ∃ a ∈ L v, inl a = C v.1 := fun v ↦ by
      have hcv := hC v.1
      simp only [L', v.2, ↓reduceDIte, Finset.mem_map] at hcv
      exact hcv
    choose f hf_mem hf_eq using hex
    refine ⟨SimpleGraph.Coloring.mk f fun {a b} hadj hfuv ↦ ?_, hf_mem⟩
    refine C.valid hadj ?_
    change C a.1 = C b.1
    rw [← hf_eq a, ← hf_eq b, hfuv]

/-- Induced-subgraph monotonicity of canonical $k$-choosability. -/
theorem isChoosable_induce {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (S : Set V) (hG : G.IsChoosable k) : (G.induce S).IsChoosable k := by
  classical
  intro L hL
  let L' : V → Finset ℕ := fun v ↦ if hv : v ∈ S then L ⟨v, hv⟩ else Finset.range k
  have hL' : ∀ v, k ≤ (L' v).card := fun v ↦ by
    dsimp only [L']; split_ifs with hv
    · exact hL ⟨v, hv⟩
    · rw [Finset.card_range]
  obtain ⟨c, hc⟩ := SimpleGraph.isListColorable_iff.mp (hG L' hL')
  rw [SimpleGraph.isListColoring_iff] at hc
  refine SimpleGraph.isListColorable_iff.mpr ⟨fun v ↦ c v.1, SimpleGraph.isListColoring_iff.mpr
    ⟨fun v ↦ by simpa [L', v.2] using hc.1 v.1, fun {a b} hab ↦ hc.2 hab⟩⟩

/-- List chromatic number monotonicity under induced subgraphs
($\mathrm{ch}(G[S]) \le \mathrm{ch}(G)$) on canonical `SimpleGraph.listChromaticNumber`. -/
theorem listChromaticNumber_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).listChromaticNumber ≤ G.listChromaticNumber := by
  rw [(G.induce S).listChromaticNumber_le_iff]
  exact isChoosable_induce S G.isChoosable_listChromaticNumber

/-- Standard minimum-degree subgraph lemma (Introduction, lines 307–309):
every finite nonempty simple graph $G$ with at least one edge contains a nonempty induced
subgraph $H = G[S]$ with $\delta(H) \ge d(G) / 2$, where $d(G) = G.\mathrm{averageDegree}$. -/
theorem exists_induce_minDegree_ge_half_average_degree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧
      ∀ [Nonempty S] [DecidableRel (G.induce (S : Set V)).Adj],
        G.averageDegree / 2 ≤ ((G.induce (S : Set V)).minDegree : ℝ) := by
  have havg_pos : 0 < G.averageDegree := by
    rw [G.averageDegree_def]
    exact div_pos (mul_pos two_pos (Nat.cast_pos.mpr hE)) (Nat.cast_pos.mpr Fintype.card_pos)
  have havg_le_two_deg : G.averageDegree ≤ 2 * (G.degeneracy : ℝ) :=
    G.averageDegree_le_maxAverageDegree.trans G.maxAverageDegree_le_two_mul_degeneracy
  have hdeg_pos : 0 < G.degeneracy := by
    by_contra! h0
    have hz : G.degeneracy = 0 := Nat.le_zero.mp h0
    rw [hz, Nat.cast_zero, mul_zero] at havg_le_two_deg
    linarith
  have hnot_deg : ¬ G.IsSubgraphDegenerate (G.degeneracy - 1) := by
    rw [← SimpleGraph.degeneracy_le_iff_of_finite]
    omega
  rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce_minDegree] at hnot_deg
  push Not at hnot_deg
  obtain ⟨S, hS_ne, hmin⟩ := hnot_deg
  have hm : G.degeneracy ≤ (G.induce (S : Set V)).minDegree := by omega
  refine ⟨S, hS_ne, ?_⟩
  intro _ _
  have hmin' : G.degeneracy ≤ (G.induce (S : Set V)).minDegree := by convert hm
  have hreal : (G.degeneracy : ℝ) ≤ ((G.induce (S : Set V)).minDegree : ℝ) := by
    exact_mod_cast hmin'
  linarith

/-- Saxton--Thomason average-degree lower bound (Introduction, lines 307–313):
for every $\varepsilon > 0$, there exists $D_0 > 0$ such that every finite nonempty simple graph
$G$ with average degree $d(G) = G.\mathrm{averageDegree} \ge D_0$ satisfies
$\mathrm{ch}(G) \ge (1 - \varepsilon) \log_2 d(G)$ on canonical `SimpleGraph.listChromaticNumber`
and `SimpleGraph.averageDegree`. -/
theorem listChromaticNumber_ge_logb_two_average_degree {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ {V : Type u} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      D₀ ≤ G.averageDegree →
        (1 - ε) * Real.logb 2 G.averageDegree ≤ (G.listChromaticNumber : ℝ) := by
  obtain ⟨D₁, hD₁, hmin_bound⟩ :=
    listChromaticNumber_ge_logb_two_minDegree.{u} (ε := ε / 2) (half_pos hε)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := max (2 * (D₁ : ℝ)) ((2 : ℝ) ^ (2 / ε))
  refine ⟨M, lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < 2 * D₁)) (le_max_left _ _),
    fun {V} _ _ G _ hd_ge ↦ ?_⟩
  have hd_ge_2D1 : 2 * (D₁ : ℝ) ≤ G.averageDegree := (le_max_left _ _).trans hd_ge
  have hd_ge_2pow : (2 : ℝ) ^ (2 / ε) ≤ G.averageDegree := (le_max_right _ _).trans hd_ge
  have hd_pos : 0 < G.averageDegree :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < 2 * D₁)) hd_ge_2D1
  have hE_pos : 0 < G.edgeFinset.card := by
    by_contra! h0
    have h0' : G.edgeFinset.card = 0 := Nat.le_zero.mp h0
    have hd0 : G.averageDegree = 0 := by simp [G.averageDegree_def, h0']
    linarith
  obtain ⟨S, hS_ne, hminS⟩ := exists_induce_minDegree_ge_half_average_degree G hE_pos
  let _ : Nonempty S := hS_ne.coe_sort
  classical
  let H := G.induce (S : Set V)
  have hminS' : G.averageDegree / 2 ≤ (H.minDegree : ℝ) := hminS
  have hD₁_le_min : D₁ ≤ H.minDegree := by
    have hreal : (D₁ : ℝ) ≤ (H.minDegree : ℝ) :=
      (by linarith : (D₁ : ℝ) ≤ G.averageDegree / 2).trans hminS'
    exact_mod_cast hreal
  have hH_ch := hmin_bound H hD₁_le_min
  have hch_le : (H.listChromaticNumber : ℝ) ≤ (G.listChromaticNumber : ℝ) :=
    Nat.cast_le.mpr (listChromaticNumber_induce_le G (S : Set V))
  have hlogb_le : Real.logb 2 (G.averageDegree / 2) ≤ Real.logb 2 (H.minDegree : ℝ) := by
    have hlog_le := Real.log_le_log (half_pos hd_pos) hminS'
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right hlog_le hlog2_pos.le
  have hlogb_d2 : Real.logb 2 (G.averageDegree / 2) = Real.logb 2 G.averageDegree - 1 := by
    rw [Real.logb_div hd_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have hlogb_ge : 2 / ε ≤ Real.logb 2 G.averageDegree := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hd_ge_2pow
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hcomb : (1 - ε) * Real.logb 2 G.averageDegree ≤
      (1 - ε / 2) * (Real.logb 2 G.averageDegree - 1) := by
    have h1 : 1 ≤ (ε / 2) * Real.logb 2 G.averageDegree := by
      have := mul_le_mul_of_nonneg_left hlogb_ge (half_pos hε).le
      linarith [show (ε / 2) * (2 / ε) = 1 by field_simp [hε.ne']]
    linarith
  rcases le_or_gt ε 2 with hε2 | hε2
  · calc (1 - ε) * Real.logb 2 G.averageDegree
        ≤ (1 - ε / 2) * (Real.logb 2 G.averageDegree - 1) := hcomb
      _ = (1 - ε / 2) * Real.logb 2 (G.averageDegree / 2) := by rw [hlogb_d2]
      _ ≤ (1 - ε / 2) * Real.logb 2 (H.minDegree : ℝ) :=
          mul_le_mul_of_nonneg_left hlogb_le (by linarith)
      _ ≤ (H.listChromaticNumber : ℝ) := hH_ch
      _ ≤ (G.listChromaticNumber : ℝ) := hch_le
  · have hlog_nn : 0 ≤ Real.logb 2 G.averageDegree := le_trans (by positivity) hlogb_ge
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog_nn).trans (Nat.cast_nonneg _)

/-! ### Exact evaluation of $f(\{1 \star q\})$ and concrete non-vacuity witnesses -/

section NonVacuity

/-- Exact codegree threshold for $\{1 \star q\}$ ($q \ge 1$): $f(\{1 \star q\}) = 1$, since
$\{1 \star q\}$-choosability equals $q$-colorability while any finite graph on $\ge q$ vertices
with $\delta_q(G) \ge 1$ cannot be $q$-colored. -/
theorem codegreeThreshold_equalParts_one {q : ℕ} (hq : 1 ≤ q) :
    codegreeThreshold (equalParts 1 q le_rfl hq) = (1 : ℕ∞) := by
  classical
  apply le_antisymm
  · refine codegreeThreshold_le_coe_iff.{0}.mpr fun {V} _ G _ hd_min hchoos ↦ ?_
    rw [numParts_equalParts] at hd_min
    have hcard : q < Fintype.card V := lt_card_of_one_le_minCodegree hd_min
    obtain ⟨C⟩ := (isLambdaChoosable_equalParts_one_iff hq).mp hchoos
    let R : Finset (Fin q) := Finset.univ.image C
    have hrep_ex : ∀ c ∈ R, ∃ v : V, C v = c := fun c hc ↦ by
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hc
      exact ⟨v, hv⟩
    let S₀ : Finset V := R.attach.image fun c ↦ (hrep_ex c.1 c.2).choose
    have hS₀_card : S₀.card ≤ q := by
      calc S₀.card ≤ R.attach.card := Finset.card_image_le
        _ = R.card := Finset.card_attach
        _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ R
        _ = q := Finset.card_fin q
    obtain ⟨S, hS₀_sub, _, hS_card⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ S₀) hS₀_card
        (by simpa using hcard.le)
    have hne_comm : (G.commonNeighborsFinset S).Nonempty := by
      rw [← Finset.card_pos]
      exact hd_min.trans (minCodegree_le_card_commonNeighborsFinset hS_card)
    obtain ⟨w, hw⟩ := hne_comm
    rw [G.mem_commonNeighborsFinset] at hw
    have hwR : C w ∈ R := Finset.mem_image_of_mem C (Finset.mem_univ w)
    let x : V := (hrep_ex (C w) hwR).choose
    have hx_mem : x ∈ S :=
      hS₀_sub (Finset.mem_image.mpr ⟨⟨C w, hwR⟩, Finset.mem_attach _ _, rfl⟩)
    have hx_col : C x = C w := (hrep_ex (C w) hwR).choose_spec
    exact C.valid (hw x hx_mem) hx_col
  · exact one_le_codegreeThreshold _

/-- Exact natural codegree threshold for $\{1 \star q\}$ ($q \ge 1$):
`codegreeThresholdNat (equalParts 1 q le_rfl hq) = 1`. -/
theorem codegreeThresholdNat_equalParts_one {q : ℕ} (hq : 1 ≤ q) :
    codegreeThresholdNat (equalParts 1 q le_rfl hq) = 1 := by
  rw [codegreeThresholdNat_def, codegreeThreshold_equalParts_one hq, ENat.toNat_one]

/-- Non-vacuity witness: on the complete bipartite graph $T_2(3)$ (`completeEquipartiteGraph 2 3`)
and the partition $\lambda = \{1, 1\}$, $\lambda$-choosability, $2$-colorability,
$\mathrm{ch}^{(2)}(T_2(3)) = 1$, $\delta_1(T_2(3)) = 3$, and $f(\{1, 1\}) = 1$ hold jointly. -/
theorem nonvacuity_completeEquipartite_two_three :
    let G := SimpleGraph.completeEquipartiteGraph 2 3
    let lam := equalParts 1 2 le_rfl (by norm_num)
    IsLambdaChoosable G lam ∧
      partitionChoiceNumber G 2 = 1 ∧
      minCodegree G 1 = 3 ∧
      minCodegree G 2 = 0 ∧
      codegreeThresholdNat lam = 1 := by
  refine ⟨?_, ?_, ?_, ?_, codegreeThresholdNat_equalParts_one (by norm_num)⟩
  · have h := isLambdaChoosable_completeEquipartiteGraph_self
      (equalParts 1 2 le_rfl (by norm_num)) 3
    rwa [numParts_equalParts] at h
  · rw [partitionChoiceNumber_eq_one_iff_colorable (by norm_num)]
    exact SimpleGraph.completeEquipartiteGraph_colorable
  · simpa using minCodegree_completeEquipartiteGraph (r := 2) (n := 3) (p := 1)
      (by norm_num) (by norm_num)
  · simpa using minCodegree_completeEquipartiteGraph (r := 2) (n := 3) (p := 2)
      le_rfl (by norm_num)

end NonVacuity

end Papers.arxiv_2608_16740
