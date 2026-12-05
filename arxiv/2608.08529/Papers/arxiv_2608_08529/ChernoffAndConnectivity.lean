module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Combinatorics.LabeledTree.Cayley
import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Chernoff Concentration Bounds and Erdős–Rényi Connectivity Estimates

This module formalizes the concentration inequalities and random-graph connectivity bounds used in
Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge
Weights* (`arXiv:2608.08529v1`):

1. **Alon–Spencer two-sided Bernoulli sum concentration**: two-sided quadratic-exponent deviation
   bounds for sums of mutually independent `[0, 1]`-valued random variables and their binomial
   specialization, proved via the upper- and lower-tail multiplicative Chernoff bounds in
   `PaperLib.Probability.Concentration.MultiplicativeChernoff`.
2. **Upper-tail Chernoff bounds with expectation cap**: exponential tilting upper-tail bounds for
   finite independent `[0, 1]` sums under a uniform coordinate expectation cap `∫ I i ≤ q`,
   together with specializations at `t = Real.log (3 / 2)` (giving rate `1 / 12` relative to any
   cap `μ_hi ≥ s.card * q`) and `t = 1`.
3. **Erdős–Rényi `G(n, p)` connectivity estimates**: the graph `Papers.arxiv_2608_08529.edgeGraph`
   associated with edge-state indicators on non-diagonal vertex pairs `{e : Sym2 V // ¬ e.IsDiag}`,
   Cayley's labeled tree count `SimpleGraph.fintypeCard_isTree` via
   `PaperLib.Combinatorics.LabeledTree.Cayley`, the component-tree union bound from `l = 1` to
   `n / 2`, the geometric series relaxation, and the exponential connectivity bound.

## Main declarations

- `Papers.arxiv_2608_08529.measureReal_abs_sum_sub_ge_le`,
  `Papers.arxiv_2608_08529.hasLaw_binomial_abs_sub_ge_le`: two-sided Alon–Spencer concentration
  for
  independent `[0, 1]` sums and binomial random variables.
- `Papers.arxiv_2608_08529.iIndepFun.measureReal_sum_ge_le_exp_upper`,
  `Papers.arxiv_2608_08529.iIndepFun.measureReal_sum_ge_three_halves_le_exp`,
  `Papers.arxiv_2608_08529.iIndepFun.measureReal_sum_ge_le_exp_one`: capped upper-tail Chernoff
  inequalities.
- `Papers.arxiv_2608_08529.edgeGraph`, `Papers.arxiv_2608_08529.edgeGraph_def`,
  `Papers.arxiv_2608_08529.edgeGraph_adj`, `Papers.arxiv_2608_08529.edgeGraph_adj_of_ne`,
  `Papers.arxiv_2608_08529.edgeGraph_mono`,
  `Papers.arxiv_2608_08529.measureReal_not_connected_le_sum`,
  `Papers.arxiv_2608_08529.measureReal_not_connected_le_geometric`,
  `Papers.arxiv_2608_08529.measureReal_not_connected_le_exp`: edge-indicator graph and Erdős–Rényi
  disconnection probability bounds.

## Source correspondence

- `arXiv:2608.08529v1`, Section 2:
  - Eq. (2.9): `Papers.arxiv_2608_08529.measureReal_abs_sum_sub_ge_le`,
    `Papers.arxiv_2608_08529.hasLaw_binomial_abs_sub_ge_le`.
  - Section 2 proof of Theorem 1(b) (`N_bad(j)` and `N_heavy` deviation estimates):
    `Papers.arxiv_2608_08529.iIndepFun.measureReal_sum_ge_le_exp_upper`,
    `Papers.arxiv_2608_08529.iIndepFun.measureReal_sum_ge_three_halves_le_exp`,
    `Papers.arxiv_2608_08529.iIndepFun.measureReal_sum_ge_le_exp_one`.
  - Eqs. (2.13)–(2.15):
    `Papers.arxiv_2608_08529.edgeGraph`,
    `Papers.arxiv_2608_08529.measureReal_not_connected_le_sum`,
    `Papers.arxiv_2608_08529.measureReal_not_connected_le_geometric`,
    `Papers.arxiv_2608_08529.measureReal_not_connected_le_exp`.

## Formalization Notes

- **Statement discrepancy in eqs. (2.13)–(2.14)**: the source
  paper starts the component-size sum at `l = 3` (`∑_{l=3}^{n_i/2}`), omitting disconnected
  graphs whose smallest connected component has size `1` (isolated vertices) or `2` (isolated
  edges). For `2 ≤ n_i ≤ 5` and `0 ≤ p < 1`, the sum starting at `l = 3` is empty (`0`) while
  the disconnection probability is strictly positive (e.g., `1 - p > 0` for `n_i = 2`); even when
  `n_i = 6` and `p = 1 / 100`, the `l = 3` sum evaluates to `60 * p^2 * (1 - p)^9 < 0.006`,
  whereas the actual disconnection probability is at least `(1 - p)^5 > 0.95` (the probability
  that vertex `1` is isolated). Formalized here with the repaired lower limit `l = 1`, which also
  recovers `2 * Real.exp 1 * n * Real.exp (-(n * p) / 2)` directly from the geometric sum without
  auxiliary `1 / p ≤ n` estimates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory

namespace Papers.arxiv_2608_08529

/-! ### 1. Alon–Spencer two-sided Bernoulli sum concentration -/

section AlonSpencer

private lemma measureReal_abs_sub_ge_le_of_tails {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {θ γ : ℝ}
    (hθ : 0 ≤ θ)
    (hup : P.real {ω | (1 + γ) * θ ≤ Y ω} ≤ Real.exp (-θ * γ ^ 2 / 3))
    (hlo : P.real {ω | Y ω ≤ (1 - γ) * θ} ≤ Real.exp (-θ * γ ^ 2 / 2)) :
    P.real {ω | θ * γ ≤ |Y ω - θ|} ≤ 2 * Real.exp (-(γ ^ 2 / 4) * θ) := by
  have hsub : {ω | θ * γ ≤ |Y ω - θ|} ⊆
      {ω | (1 + γ) * θ ≤ Y ω} ∪ {ω | Y ω ≤ (1 - γ) * θ} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith [show (1 + γ) * θ = θ + θ * γ by ring])
    · exact Or.inr (by linarith [show (1 - γ) * θ = θ - θ * γ by ring])
  have hle3 : -θ * γ ^ 2 / 3 ≤ -(γ ^ 2 / 4) * θ := by
    have hnn : 0 ≤ θ * γ ^ 2 := mul_nonneg hθ (sq_nonneg γ)
    linarith
  have hle2 : -θ * γ ^ 2 / 2 ≤ -(γ ^ 2 / 4) * θ := by
    have hnn : 0 ≤ θ * γ ^ 2 := mul_nonneg hθ (sq_nonneg γ)
    linarith
  calc
    P.real {ω | θ * γ ≤ |Y ω - θ|}
      ≤ P.real ({ω | (1 + γ) * θ ≤ Y ω} ∪ {ω | Y ω ≤ (1 - γ) * θ}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | (1 + γ) * θ ≤ Y ω} + P.real {ω | Y ω ≤ (1 - γ) * θ} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-θ * γ ^ 2 / 3) + Real.exp (-θ * γ ^ 2 / 2) := add_le_add hup hlo
    _ ≤ Real.exp (-(γ ^ 2 / 4) * θ) + Real.exp (-(γ ^ 2 / 4) * θ) :=
        add_le_add (Real.exp_le_exp.mpr hle3) (Real.exp_le_exp.mpr hle2)
    _ = 2 * Real.exp (-(γ ^ 2 / 4) * θ) := by ring

/-- **Alon–Spencer two-sided Bernoulli sum concentration**: for mutually independent
`[0, 1]`-valued measurable random variables `(S j)` indexed by a finite type `ι` with total mean
`θ = ∑ j : ι, ∫ ω, S j ω ∂P`, and any `0 < γ ≤ 1 / 2`,
`P.real {ω | θ * γ ≤ |∑ j : ι, S j ω - θ|} ≤ 2 * Real.exp (-(γ ^ 2 / 4) * θ)`. -/
theorem measureReal_abs_sum_sub_ge_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]
    {S : ι → Ω → ℝ} (h_indep : iIndepFun S P) (hS : ∀ j, Measurable (S j))
    (h01 : ∀ j, ∀ᵐ ω ∂P, S j ω ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    P.real {ω | (∑ j : ι, ∫ ω', S j ω' ∂P) * γ ≤
        |∑ j : ι, S j ω - ∑ j : ι, ∫ ω', S j ω' ∂P|} ≤
      2 * Real.exp (-(γ ^ 2 / 4) * ∑ j : ι, ∫ ω', S j ω' ∂P) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hθ : 0 ≤ ∑ j : ι, ∫ ω', S j ω' ∂P :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg_of_ae ((h01 j).mono fun _ h ↦ h.1)
  have hup := h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three (s := Finset.univ)
    (fun j _ ↦ (hS j).aemeasurable) (fun j _ ↦ h01 j) hγ0.le (hγ1.trans (by norm_num))
  have hlo := h_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (fun j _ ↦ (hS j).aemeasurable) (fun j _ ↦ h01 j) hγ0.le
  exact measureReal_abs_sub_ge_le_of_tails hθ hup hlo

/-- **Alon–Spencer two-sided binomial concentration**: if `X : Ω → ℕ` has law `Bin(n, p)` under
`P`, then for every `0 < γ ≤ 1 / 2`,
`P.real {ω | ((p : ℝ) * n) * γ ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤ 2 * exp (-(γ ^ 2 / 4) * (p * n))`.
-/
theorem hasLaw_binomial_abs_sub_ge_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    P.real {ω | ((p : ℝ) * n) * γ ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-(γ ^ 2 / 4) * ((p : ℝ) * n)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hθ : 0 ≤ (p : ℝ) * n := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have hup := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hX
    hγ0.le (hγ1.trans (by norm_num))
  have hlo := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hγ0.le
  exact measureReal_abs_sub_ge_le_of_tails hθ hup hlo

end AlonSpencer

/-! ### 2. Upper-tail Chernoff bounds with expectation cap -/

section UpperTailCapped

/-- **Capped upper-tail Chernoff bound**: for mutually independent `[0, 1]`-valued measurable
variables `(I i)_{i ∈ s}` with each expectation bounded above by `q`, and any tilt `t ≥ 0` and
threshold `B : ℝ`,
`P.real {ω | B ≤ ∑ i ∈ s, I i ω} ≤ Real.exp (-t * B + s.card * q * (Real.exp t - 1))`. -/
theorem iIndepFun.measureReal_sum_ge_le_exp_upper
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {I : ι → Ω → ℝ}
    (h_indep : iIndepFun I P) {s : Finset ι}
    (hI : ∀ i ∈ s, Measurable (I i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, I i ω ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hmean : ∀ i ∈ s, ∫ ω, I i ω ∂P ≤ q)
    {t : ℝ} (ht : 0 ≤ t) (B : ℝ) :
    P.real {ω | B ≤ ∑ i ∈ s, I i ω} ≤
      Real.exp (-t * B + (s.card : ℝ) * q * (Real.exp t - 1)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hAEM : ∀ i ∈ s, AEMeasurable (I i) P := fun i hi ↦ (hI i hi).aemeasurable
  have hint := h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hAEM h01 t
  have hmgf := h_indep.mgf_sum_le_exp_mul_exp_sub_one hAEM h01 t
  have hmarkov := measure_ge_le_exp_mul_mgf B ht hint
  have hsum_le : ∑ i ∈ s, ∫ ω, I i ω ∂P ≤ (s.card : ℝ) * q := by
    calc
      ∑ i ∈ s, ∫ ω, I i ω ∂P ≤ ∑ _i ∈ s, q := Finset.sum_le_sum hmean
      _ = (s.card : ℝ) * q := by simp
  have hexp_sub_nn : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  have hmgf_cap : mgf (fun ω ↦ ∑ i ∈ s, I i ω) P t ≤
      Real.exp ((s.card : ℝ) * q * (Real.exp t - 1)) :=
    hmgf.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_le hexp_sub_nn))
  calc
    P.real {ω | B ≤ ∑ i ∈ s, I i ω}
      ≤ Real.exp (-t * B) * mgf (fun ω ↦ ∑ i ∈ s, I i ω) P t := hmarkov
    _ ≤ Real.exp (-t * B) * Real.exp ((s.card : ℝ) * q * (Real.exp t - 1)) := by gcongr
    _ = Real.exp (-t * B + (s.card : ℝ) * q * (Real.exp t - 1)) := (Real.exp_add _ _).symm

/-- **Capped `3 / 2` upper-tail Chernoff bound**: under the hypotheses of
`iIndepFun.measureReal_sum_ge_le_exp_upper`, for any upper cap `μ_hi ≥ s.card * q`,
`P.real {ω | (3 / 2 : ℝ) * μ_hi ≤ ∑ i ∈ s, I i ω} ≤ Real.exp (-μ_hi / 12)`. -/
theorem iIndepFun.measureReal_sum_ge_three_halves_le_exp
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {I : ι → Ω → ℝ}
    (h_indep : iIndepFun I P) {s : Finset ι}
    (hI : ∀ i ∈ s, Measurable (I i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, I i ω ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hmean : ∀ i ∈ s, ∫ ω, I i ω ∂P ≤ q)
    {μ_hi : ℝ} (hμ : (s.card : ℝ) * q ≤ μ_hi) :
    P.real {ω | (3 / 2 : ℝ) * μ_hi ≤ ∑ i ∈ s, I i ω} ≤ Real.exp (-μ_hi / 12) := by
  have ht : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hbase := iIndepFun.measureReal_sum_ge_le_exp_upper h_indep hI h01 hmean ht
    ((3 / 2 : ℝ) * μ_hi)
  have hcard_q_nn : 0 ≤ (s.card : ℝ) * q := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    · have hq0 : 0 ≤ q :=
        (integral_nonneg_of_ae ((h01 i₀ hi₀).mono fun _ h ↦ h.1)).trans (hmean i₀ hi₀)
      exact mul_nonneg (Nat.cast_nonneg _) hq0
  have hμ_nn : 0 ≤ μ_hi := hcard_q_nn.trans hμ
  have hrate_bern : (1 / 12 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 / (2 * (1 + (1 / 2 : ℝ) / 3)) := by norm_num
  have hrate := hrate_bern.trans (bernstein_rate_le_bennettRate (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hben : bennettRate (1 / 2 : ℝ) = (3 / 2 : ℝ) * Real.log (3 / 2) - 1 / 2 := by
    rw [bennettRate_def]
    norm_num
  rw [hben] at hrate
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
  have hstep1 : -Real.log (3 / 2) * ((3 / 2 : ℝ) * μ_hi) + (s.card : ℝ) * q * (3 / 2 - 1) ≤
      -((3 / 2 : ℝ) * Real.log (3 / 2) - 1 / 2) * μ_hi := by
    linarith
  have hstep2 : -((3 / 2 : ℝ) * Real.log (3 / 2) - 1 / 2) * μ_hi ≤ -μ_hi / 12 := by
    have hmul := mul_le_mul_of_nonneg_right hrate hμ_nn
    linarith
  exact hstep1.trans hstep2

/-- **Unit-tilt capped upper-tail Chernoff bound** (`t = 1`, for `N_heavy`): under the hypotheses
of `iIndepFun.measureReal_sum_ge_le_exp_upper`, for every threshold `B : ℝ`,
`P.real {ω | B ≤ ∑ i ∈ s, I i ω} ≤ Real.exp (-B + s.card * q * (Real.exp 1 - 1))`. -/
theorem iIndepFun.measureReal_sum_ge_le_exp_one
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {I : ι → Ω → ℝ}
    (h_indep : iIndepFun I P) {s : Finset ι}
    (hI : ∀ i ∈ s, Measurable (I i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, I i ω ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hmean : ∀ i ∈ s, ∫ ω, I i ω ∂P ≤ q)
    (B : ℝ) :
    P.real {ω | B ≤ ∑ i ∈ s, I i ω} ≤
      Real.exp (-B + (s.card : ℝ) * q * (Real.exp 1 - 1)) := by
  simpa using iIndepFun.measureReal_sum_ge_le_exp_upper h_indep hI h01 hmean zero_le_one B

end UpperTailCapped

/-! ### 3. Erdős–Rényi `G(n, p)` connectivity bounds -/

section ErdosRenyiConnectivity

/-- Simple graph on `V` determined by Boolean edge indicators `Z` indexed by non-diagonal
unordered vertex pairs `{e : Sym2 V // ¬ e.IsDiag}`. -/
def edgeGraph {V : Type*} (Z : {e : Sym2 V // ¬ e.IsDiag} → Bool) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
  symm := ⟨fun u v ⟨h, hZ⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hZ⟩⟩
  loopless := ⟨fun v ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional unfolding of `Papers.arxiv_2608_08529.edgeGraph`. -/
theorem edgeGraph_def {V : Type*} (Z : {e : Sym2 V // ¬ e.IsDiag} → Bool) :
    edgeGraph Z =
      { Adj := fun u v ↦ ∃ h : u ≠ v, Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
        symm := ⟨fun u v ⟨h, hZ⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hZ⟩⟩
        loopless := ⟨fun v ⟨h, _⟩ ↦ h rfl⟩ } := rfl

/-- Adjacency characterization for `Papers.arxiv_2608_08529.edgeGraph`. -/
@[simp, grind =]
theorem edgeGraph_adj {V : Type*} (Z : {e : Sym2 V // ¬ e.IsDiag} → Bool) (u v : V) :
    (edgeGraph Z).Adj u v ↔
      ∃ h : u ≠ v, Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := Iff.rfl

/-- Adjacency characterization for `Papers.arxiv_2608_08529.edgeGraph` on distinct vertices. -/
theorem edgeGraph_adj_of_ne {V : Type*} (Z : {e : Sym2 V // ¬ e.IsDiag} → Bool) {u v : V}
    (h : u ≠ v) :
    (edgeGraph Z).Adj u v ↔ Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true :=
  ⟨fun ⟨_, hZ⟩ ↦ hZ, fun hZ ↦ ⟨h, hZ⟩⟩

/-- Pointwise dominance of edge indicators induces subgraph inclusion of `edgeGraph`. -/
theorem edgeGraph_mono {V : Type*} {Z₁ Z₂ : {e : Sym2 V // ¬ e.IsDiag} → Bool}
    (hle : ∀ e, Z₁ e = true → Z₂ e = true) : edgeGraph Z₁ ≤ edgeGraph Z₂ :=
  fun _ _ ⟨h, hZ⟩ ↦ ⟨h, hle _ hZ⟩

private lemma exists_small_connected_isolated_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V) (hdisc : ¬ G.Connected) :
    ∃ S : Finset V, 1 ≤ S.card ∧ S.card ≤ Fintype.card V / 2 ∧
      (G.induce (S : Set V)).Connected ∧ ∀ x ∈ S, ∀ y ∉ S, ¬ G.Adj x y := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnot_pre : ¬ G.Preconnected := fun hp ↦ hdisc ⟨hp⟩
  have hex : ∃ u v : V, ¬ G.Reachable u v := by
    simpa [SimpleGraph.Preconnected] using hnot_pre
  obtain ⟨u, v, huv⟩ := hex
  let S₁ : Finset V := Finset.univ.filter (G.Reachable u)
  let S₂ : Finset V := Finset.univ.filter (G.Reachable v)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    exact huv (h1.trans h2.symm)
  have hsum : S₁.card + S₂.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hcomp : ∀ r : V,
      let S := Finset.univ.filter (G.Reachable r)
      1 ≤ S.card ∧ (G.induce (S : Set V)).Connected ∧ ∀ x ∈ S, ∀ y ∉ S, ¬ G.Adj x y := by
    intro r S
    have hr : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, SimpleGraph.Reachable.refl r⟩
    refine ⟨Finset.card_pos.mpr ⟨r, hr⟩, ?_, ?_⟩
    · have : Nonempty (S : Set V) := ⟨⟨r, hr⟩⟩
      refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
      have hrx := (Finset.mem_filter.mp hx).2
      have hry := (Finset.mem_filter.mp hy).2
      obtain ⟨p⟩ := hrx.symm.trans hry
      refine ⟨p.induce (S : Set V) fun z hz ↦ ?_⟩
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hrx.trans ⟨p.takeUntil z hz⟩
    · intro x hx y hy hadj
      have hrx := (Finset.mem_filter.mp hx).2
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hrx.trans hadj.reachable⟩)
  rcases le_total S₁.card S₂.card with h12 | h21
  · obtain ⟨hpos, hconn, hiso⟩ := hcomp u
    exact ⟨S₁, hpos, by omega, hconn, hiso⟩
  · obtain ⟨hpos, hconn, hiso⟩ := hcomp v
    exact ⟨S₂, hpos, by omega, hconn, hiso⟩

private noncomputable def treeEdgeFinset {V : Type*} [DecidableEq V] (S : Finset V)
    (T : SimpleGraph S) [Fintype T.edgeSet] : Finset {e : Sym2 V // ¬ e.IsDiag} :=
  T.edgeFinset.attach.image fun ⟨e, he⟩ ↦
    ⟨e.map Subtype.val, by
      have hnd : ¬ e.IsDiag := T.not_isDiag_of_mem_edgeSet (T.mem_edgeFinset.mp he)
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hnd ⊢
      exact fun h ↦ hnd (Subtype.ext h)⟩

private lemma card_treeEdgeFinset {V : Type*} [DecidableEq V] (S : Finset V)
    (T : SimpleGraph S) [Fintype T.edgeSet] (hT : T.IsTree) :
    (treeEdgeFinset S T).card = S.card - 1 := by
  have hinj : Function.Injective (fun p : T.edgeFinset ↦
      (⟨p.1.map Subtype.val, by
        rcases p with ⟨e, he⟩
        have hnd : ¬ e.IsDiag := T.not_isDiag_of_mem_edgeSet (T.mem_edgeFinset.mp he)
        induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hnd ⊢
        exact fun h ↦ hnd (Subtype.ext h)⟩ : {e : Sym2 V // ¬ e.IsDiag})) := by
    rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    exact Sym2.map.injective Subtype.coe_injective hval
  rw [treeEdgeFinset, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have htree := hT.card_edgeFinset
  rw [Fintype.card_coe] at htree
  omega

private noncomputable def cutEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} :=
  (S ×ˢ Sᶜ).attach.image fun ⟨p, hp⟩ ↦
    ⟨s(p.1, p.2), by
      rw [Sym2.mk_isDiag_iff]
      intro heq
      have hmem := Finset.mem_product.mp hp
      exact (Finset.mem_compl.mp hmem.2) (heq ▸ hmem.1)⟩

private lemma card_cutEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (cutEdgeFinset S).card = S.card * (Fintype.card V - S.card) := by
  have hinj : Function.Injective (fun q : (S ×ˢ Sᶜ) ↦
      (⟨s(q.1.1, q.1.2), by
        rw [Sym2.mk_isDiag_iff]
        intro heq
        have hmem := Finset.mem_product.mp q.2
        exact (Finset.mem_compl.mp hmem.2) (heq ▸ hmem.1)⟩ : {e : Sym2 V // ¬ e.IsDiag})) := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ h
    have hval := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have hx₁ : x₁ ∈ S := (Finset.mem_product.mp h₁).1
      have hy₂ : x₁ ∉ S := Finset.mem_compl.mp (Finset.mem_product.mp h₂).2
      exact (hy₂ hx₁).elim
  rw [cutEdgeFinset, Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_product,
    Finset.card_compl]

private lemma disjoint_treeEdgeFinset_cutEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (T : SimpleGraph S) [Fintype T.edgeSet] :
    Disjoint (treeEdgeFinset S T) (cutEdgeFinset S) := by
  rw [Finset.disjoint_left]
  intro e heT heC
  rw [treeEdgeFinset, Finset.mem_image] at heT
  rw [cutEdgeFinset, Finset.mem_image] at heC
  obtain ⟨⟨e₀, _⟩, _, he₀_eq⟩ := heT
  obtain ⟨⟨⟨x, y⟩, hxy⟩, _, hxy_eq⟩ := heC
  have hmem := Finset.mem_product.mp hxy
  have hx : x ∈ S := hmem.1
  have hy : y ∉ S := Finset.mem_compl.mp hmem.2
  induction e₀ using Sym2.ind with | _ a b =>
  have hval : s(a.1, b.1) = s(x, y) := by
    have h1 := congrArg Subtype.val he₀_eq
    have h2 := congrArg Subtype.val hxy_eq
    simpa only [Sym2.map_mk] using h1.trans h2.symm
  rcases Sym2.eq_iff.mp hval with ⟨_, hby⟩ | ⟨hay, _⟩
  · exact hy (hby ▸ b.2)
  · exact hy (hay ▸ a.2)

private lemma mem_treeEdgeFinset_eq_true {V : Type*} [DecidableEq V]
    {Z : {e : Sym2 V // ¬ e.IsDiag} → Bool} {S : Finset V} {T : SimpleGraph S}
    [Fintype T.edgeSet] (hTG : T ≤ (edgeGraph Z).induce (S : Set V))
    {e : {e : Sym2 V // ¬ e.IsDiag}} (he : e ∈ treeEdgeFinset S T) :
    Z e = true := by
  rw [treeEdgeFinset, Finset.mem_image] at he
  obtain ⟨⟨e₀, he₀⟩, _, he₀_eq⟩ := he
  induction e₀ using Sym2.ind with | _ a b =>
  have hadjT : T.Adj a b := T.mem_edgeFinset.mp he₀
  have hadjG : (edgeGraph Z).Adj a.1 b.1 := hTG hadjT
  rw [edgeGraph_adj] at hadjG
  obtain ⟨hneq, hZ⟩ := hadjG
  have hee : e = ⟨s(a.1, b.1), Sym2.mk_isDiag_iff.not.mpr hneq⟩ := by
    apply Subtype.ext
    have h1 := congrArg Subtype.val he₀_eq
    simpa only [Sym2.map_mk] using h1.symm
  rwa [hee]

private lemma mem_cutEdgeFinset_eq_false {V : Type*} [Fintype V] [DecidableEq V]
    {Z : {e : Sym2 V // ¬ e.IsDiag} → Bool} {S : Finset V}
    (hiso : ∀ x ∈ S, ∀ y ∉ S, ¬ (edgeGraph Z).Adj x y) {e : {e : Sym2 V // ¬ e.IsDiag}}
    (he : e ∈ cutEdgeFinset S) :
    Z e = false := by
  rw [cutEdgeFinset, Finset.mem_image] at he
  obtain ⟨⟨⟨x, y⟩, hxy⟩, _, hxy_eq⟩ := he
  have hmem := Finset.mem_product.mp hxy
  have hx : x ∈ S := hmem.1
  have hy : y ∉ S := Finset.mem_compl.mp hmem.2
  have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
  have hnadj : ¬ (edgeGraph Z).Adj x y := hiso x hx y hy
  have hee : e = ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
    apply Subtype.ext
    exact (congrArg Subtype.val hxy_eq).symm
  rw [hee]
  by_contra hnt
  have htrue : Z ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true :=
    Bool.eq_true_of_not_eq_false hnt
  exact hnadj ((edgeGraph_adj Z x y).mpr ⟨hne, htrue⟩)

private lemma measureReal_tree_cut_event {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype V] [DecidableEq V]
    {Z : {e : Sym2 V // ¬ e.IsDiag} → Ω → Bool}
    (h_indep : iIndepFun Z P) (hZ : ∀ e, Measurable (Z e))
    {p : ℝ} (hZp : ∀ e, P.real {ω | Z e ω = true} = p)
    (S : Finset V) (T : SimpleGraph S) [Fintype T.edgeSet] (hT : T.IsTree) :
    P.real {ω | (∀ e ∈ treeEdgeFinset S T, Z e ω = true) ∧
        (∀ e ∈ cutEdgeFinset S, Z e ω = false)} =
      p ^ (S.card - 1) * (1 - p) ^ (S.card * (Fintype.card V - S.card)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let B := treeEdgeFinset S T ∪ cutEdgeFinset S
  let target : {e : Sym2 V // ¬ e.IsDiag} → Set Bool :=
    fun e ↦ if e ∈ treeEdgeFinset S T then {true} else {false}
  have hdisj := disjoint_treeEdgeFinset_cutEdgeFinset S T
  have heq : {ω | (∀ e ∈ treeEdgeFinset S T, Z e ω = true) ∧
      (∀ e ∈ cutEdgeFinset S, Z e ω = false)} = ⋂ e ∈ B, Z e ⁻¹' target e := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, B, Finset.mem_union, target]
    constructor
    · rintro ⟨hT', hC'⟩ e (heT | heC)
      · simp [heT, hT' e heT]
      · have heNT : e ∉ treeEdgeFinset S T := Finset.disjoint_right.mp hdisj heC
        simp [heNT, hC' e heC]
    · intro h
      refine ⟨fun e heT ↦ ?_, fun e heC ↦ ?_⟩
      · simpa [heT] using h e (Or.inl heT)
      · have heNT : e ∉ treeEdgeFinset S T := Finset.disjoint_right.mp hdisj heC
        simpa [heNT] using h e (Or.inr heC)
  have hmeas_comap : ∀ e ∈ B,
      MeasurableSet[(inferInstance : MeasurableSpace Bool).comap (Z e)] (Z e ⁻¹' target e) :=
    fun e _ ↦ ⟨target e, MeasurableSet.of_discrete, rfl⟩
  have hmeas_prod : P (⋂ e ∈ B, Z e ⁻¹' target e) = ∏ e ∈ B, P (Z e ⁻¹' target e) :=
    h_indep.meas_biInter hmeas_comap
  rw [heq, measureReal_def, hmeas_prod, ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  rw [Finset.prod_union hdisj]
  have hprodT : ∏ e ∈ treeEdgeFinset S T, P.real (Z e ⁻¹' target e) =
      p ^ (S.card - 1) := by
    have hterm : ∀ e ∈ treeEdgeFinset S T, P.real (Z e ⁻¹' target e) = p := fun e he ↦ by
      have hset : Z e ⁻¹' target e = {ω | Z e ω = true} := by
        ext ω; simp [target, he]
      rw [hset, hZp e]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_treeEdgeFinset S T hT]
  have hprodC : ∏ e ∈ cutEdgeFinset S, P.real (Z e ⁻¹' target e) =
      (1 - p) ^ (S.card * (Fintype.card V - S.card)) := by
    have hterm : ∀ e ∈ cutEdgeFinset S, P.real (Z e ⁻¹' target e) = 1 - p := fun e he ↦ by
      have heNT : e ∉ treeEdgeFinset S T := Finset.disjoint_right.mp hdisj he
      have hset : Z e ⁻¹' target e = ({ω | Z e ω = true})ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, target]
        cases Z e ω <;> simp [heNT]
      have hm : MeasurableSet {ω | Z e ω = true} := (hZ e) (measurableSet_singleton true)
      rw [hset, probReal_compl_eq_one_sub hm, hZp e]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_cutEdgeFinset S]
  rw [hprodT, hprodC]

/-- **Erdős–Rényi `G(n, p)` component-tree disconnection bound (eq. (2.13) `\label{gilma}`,
repaired from `l = 1`)**: on any finite vertex type `V` with `n := Fintype.card V ≥ 2` and
mutually independent Boolean edge indicators `Z` with `P(Z e = true) = p`,
`P.real {ω | ¬ (edgeGraph (fun e ↦ Z e ω)).Connected} ≤
  ∑ l ∈ Finset.Icc 1 (n / 2), (n.choose l : ℝ) * (l : ℝ) ^ ((l : ℤ) - 2) *
    p ^ (l - 1) * (1 - p) ^ (l * (n - l))`. -/
theorem measureReal_not_connected_le_sum
    {Ω V : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype V]
    (hn : 2 ≤ Fintype.card V)
    {Z : {e : Sym2 V // ¬ e.IsDiag} → Ω → Bool}
    (h_indep : iIndepFun Z P) (hZ : ∀ e, Measurable (Z e))
    {p : ℝ} (hZp : ∀ e, P.real {ω | Z e ω = true} = p) :
    P.real {ω | ¬ (edgeGraph (fun e ↦ Z e ω)).Connected} ≤
      ∑ l ∈ Finset.Icc 1 (Fintype.card V / 2),
        ((Fintype.card V).choose l : ℝ) * (l : ℝ) ^ ((l : ℤ) - 2) *
          p ^ (l - 1) * (1 - p) ^ (l * (Fintype.card V - l)) := by
  classical
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let A (S : Finset V) (T : SimpleGraph S) : Set Ω :=
    {ω | (∀ e ∈ treeEdgeFinset S T, Z e ω = true) ∧ (∀ e ∈ cutEdgeFinset S, Z e ω = false)}
  have hsub : {ω | ¬ (edgeGraph (fun e ↦ Z e ω)).Connected} ⊆
      ⋃ l ∈ Finset.Icc 1 (Fintype.card V / 2),
        ⋃ S ∈ (Finset.univ : Finset V).powersetCard l,
          ⋃ T : {T : SimpleGraph S // T.IsTree}, A S T.1 := by
    intro ω hdisc
    obtain ⟨S, hS1, hS2, hconn, hiso⟩ :=
      exists_small_connected_isolated_subset hn hdisc
    obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hS1, hS2⟩) ?_
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩) ?_
    refine Set.mem_iUnion.mpr ⟨⟨T, hT⟩, ?_⟩
    exact ⟨fun e he ↦ mem_treeEdgeFinset_eq_true hTG he,
      fun e he ↦ mem_cutEdgeFinset_eq_false hiso he⟩
  have hzpow_eq : ∀ l : ℕ, 1 ≤ l → ((l ^ (l - 2) : ℕ) : ℝ) = (l : ℝ) ^ ((l : ℤ) - 2) := by
    intro l hl
    rcases eq_or_lt_of_le hl with rfl | hl2
    · norm_num
    · have hl2' : 2 ≤ l := hl2
      rw [show (l : ℤ) - 2 = ((l - 2 : ℕ) : ℤ) by omega, zpow_natCast, Nat.cast_pow]
  calc
    P.real {ω | ¬ (edgeGraph (fun e ↦ Z e ω)).Connected}
      ≤ P.real (⋃ l ∈ Finset.Icc 1 (Fintype.card V / 2),
          ⋃ S ∈ (Finset.univ : Finset V).powersetCard l,
            ⋃ T : {T : SimpleGraph S // T.IsTree}, A S T.1) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ l ∈ Finset.Icc 1 (Fintype.card V / 2),
          P.real (⋃ S ∈ (Finset.univ : Finset V).powersetCard l,
            ⋃ T : {T : SimpleGraph S // T.IsTree}, A S T.1) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ Finset.Icc 1 (Fintype.card V / 2),
          ∑ S ∈ (Finset.univ : Finset V).powersetCard l,
            P.real (⋃ T : {T : SimpleGraph S // T.IsTree}, A S T.1) := by
        refine Finset.sum_le_sum fun l _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ Finset.Icc 1 (Fintype.card V / 2),
          ∑ S ∈ (Finset.univ : Finset V).powersetCard l,
            ∑ T : {T : SimpleGraph S // T.IsTree}, P.real (A S T.1) := by
        refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun S _ ↦
          measureReal_iUnion_fintype_le _
    _ = ∑ l ∈ Finset.Icc 1 (Fintype.card V / 2),
          ((Fintype.card V).choose l : ℝ) * (l : ℝ) ^ ((l : ℤ) - 2) *
            p ^ (l - 1) * (1 - p) ^ (l * (Fintype.card V - l)) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hS_term : ∀ S ∈ (Finset.univ : Finset V).powersetCard l,
            ∑ T : {T : SimpleGraph S // T.IsTree}, P.real (A S T.1) =
              (l : ℝ) ^ ((l : ℤ) - 2) * p ^ (l - 1) * (1 - p) ^ (l * (Fintype.card V - l)) := by
          intro S hS
          have hScard : S.card = l := (Finset.mem_powersetCard.mp hS).2
          have : Nonempty S := Finset.Nonempty.coe_sort (Finset.card_pos.mp (by omega))
          have hT_term : ∀ T : {T : SimpleGraph S // T.IsTree},
              P.real (A S T.1) = p ^ (l - 1) * (1 - p) ^ (l * (Fintype.card V - l)) := by
            intro ⟨T, hT⟩
            rw [measureReal_tree_cut_event h_indep hZ hZp S T hT, hScard]
          rw [Finset.sum_congr rfl fun T _ ↦ hT_term T, Finset.sum_const, Finset.card_univ,
            SimpleGraph.fintypeCard_isTree S, Fintype.card_coe, hScard, nsmul_eq_mul,
            hzpow_eq l hl1, mul_assoc]
        rw [Finset.sum_congr rfl hS_term, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Erdős–Rényi `G(n, p)` geometric-sum disconnection bound (eq. (2.14) `\label{gilpa}`,
repaired from `l = 1`)**: for `2 ≤ Fintype.card V` and `0 < p`,
`P.real {ω | ¬ (edgeGraph (fun e ↦ Z e ω)).Connected} ≤
  (1 / p) * ∑ l ∈ Finset.Icc 1 (n / 2), (Real.exp 1 * n * p * Real.exp (-(n * p) / 2)) ^ l`. -/
theorem measureReal_not_connected_le_geometric
    {Ω V : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype V]
    (hn : 2 ≤ Fintype.card V)
    {Z : {e : Sym2 V // ¬ e.IsDiag} → Ω → Bool}
    (h_indep : iIndepFun Z P) (hZ : ∀ e, Measurable (Z e))
    {p : ℝ} (hp0 : 0 < p) (hZp : ∀ e, P.real {ω | Z e ω = true} = p) :
    P.real {ω | ¬ (edgeGraph (fun e ↦ Z e ω)).Connected} ≤
      (1 / p) * ∑ l ∈ Finset.Icc 1 (Fintype.card V / 2),
        (Real.exp 1 * (Fintype.card V : ℝ) * p *
          Real.exp (-((Fintype.card V : ℝ) * p) / 2)) ^ l := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  let e₀ : {e : Sym2 V // ¬ e.IsDiag} := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
  have hp1 : p ≤ 1 := (hZp e₀) ▸ measureReal_le_one
  refine (measureReal_not_connected_le_sum hn h_indep hZ hZp).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
  set n : ℕ := Fintype.card V
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
  have h1_le_l : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl1
  have hchoose : (n.choose l : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ l := by
    have h1 : (n.choose l : ℝ) ≤ (n : ℝ) ^ l / (Nat.factorial l : ℝ) :=
      Nat.choose_le_pow_div l n
    have h2 : (l : ℝ) ^ l / (Nat.factorial l : ℝ) ≤ Real.exp (l : ℝ) :=
      Real.pow_div_factorial_le_exp (x := (l : ℝ)) (Nat.cast_nonneg l) l
    have hexp_l : Real.exp (l : ℝ) = (Real.exp 1) ^ l := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_l] at h2
    have hfac_pos : (0 : ℝ) < (Nat.factorial l : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    have hpow_l_pos : (0 : ℝ) < (l : ℝ) ^ l := pow_pos hl_pos l
    have hinv_fac : 1 / (Nat.factorial l : ℝ) ≤ (Real.exp 1 / (l : ℝ)) ^ l := by
      rw [div_pow, le_div_iff₀ hpow_l_pos]
      rw [div_le_iff₀ hfac_pos] at h2
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_iff₀ hfac_pos).mpr (by linarith [h2])
    calc
      (n.choose l : ℝ) ≤ (n : ℝ) ^ l / (Nat.factorial l : ℝ) := h1
      _ = (n : ℝ) ^ l * (1 / (Nat.factorial l : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ l * (Real.exp 1 / (l : ℝ)) ^ l :=
          mul_le_mul_of_nonneg_left hinv_fac (pow_nonneg (Nat.cast_nonneg n) l)
      _ = (Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ l := by rw [← mul_pow]; ring_nf
  have hcomb1 : (n.choose l : ℝ) * (l : ℝ) ^ ((l : ℤ) - 2) ≤
      (Real.exp 1 * (n : ℝ)) ^ l := by
    have hpow_zpow : (Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ l * (l : ℝ) ^ ((l : ℤ) - 2) =
        (Real.exp 1 * (n : ℝ)) ^ l / (l : ℝ) ^ 2 := by
      rw [div_pow, ← zpow_natCast (l : ℝ) l, div_eq_mul_inv, mul_assoc, ← zpow_neg,
        ← zpow_add₀ hl_pos.ne']
      have hexp : -(l : ℤ) + ((l : ℤ) - 2) = -((2 : ℕ) : ℤ) := by ring
      rw [hexp, zpow_neg, zpow_natCast, div_eq_mul_inv]
    have hdiv_le : (Real.exp 1 * (n : ℝ)) ^ l / (l : ℝ) ^ 2 ≤ (Real.exp 1 * (n : ℝ)) ^ l :=
      div_le_self (pow_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg n)) l)
        (by nlinarith)
    have hstep := mul_le_mul_of_nonneg_right hchoose (zpow_nonneg hl_pos.le ((l : ℤ) - 2))
    exact hstep.trans (hpow_zpow ▸ hdiv_le)
  have hp_eq : p ^ (l - 1) = (1 / p) * p ^ l := by
    have hl_sub : l = (l - 1) + 1 := (Nat.sub_add_cancel hl1).symm
    conv_rhs => rw [hl_sub, pow_succ]
    field_simp [hp0.ne']
  have h1mp : (1 - p) ^ (l * (n - l)) ≤ (Real.exp (-((n : ℝ) * p) / 2)) ^ l := by
    have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1mp_exp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have hpow : (1 - p) ^ (l * (n - l)) ≤ (Real.exp (-p)) ^ (l * (n - l)) :=
      pow_le_pow_left₀ h1mp_nn h1mp_exp _
    rw [← Real.exp_nat_mul] at hpow
    rw [← Real.exp_nat_mul]
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have h2l : 2 * l ≤ n := by omega
    have hnl : (n : ℝ) ≤ 2 * ((n - l : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - l) := by omega
      exact_mod_cast this
    have hmul : (n : ℝ) * (l : ℝ) ≤ 2 * ((l * (n - l) : ℕ) : ℝ) := by
      push_cast
      nlinarith
    nlinarith
  calc
    (n.choose l : ℝ) * (l : ℝ) ^ ((l : ℤ) - 2) * p ^ (l - 1) * (1 - p) ^ (l * (n - l))
      ≤ (Real.exp 1 * (n : ℝ)) ^ l * ((1 / p) * p ^ l) *
          (Real.exp (-((n : ℝ) * p) / 2)) ^ l := by
        have h1 : (n.choose l : ℝ) * (l : ℝ) ^ ((l : ℤ) - 2) * p ^ (l - 1) ≤
            (Real.exp 1 * (n : ℝ)) ^ l * ((1 / p) * p ^ l) := by
          rw [← hp_eq]
          exact mul_le_mul_of_nonneg_right hcomb1 (pow_nonneg hp0.le _)
        exact mul_le_mul h1 h1mp (pow_nonneg (sub_nonneg.mpr hp1) _)
          (mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg n)) l)
            (mul_nonneg (one_div_nonneg.mpr hp0.le) (pow_nonneg hp0.le l)))
    _ = (1 / p) * (Real.exp 1 * (n : ℝ) * p * Real.exp (-((n : ℝ) * p) / 2)) ^ l := by
        rw [mul_pow, mul_pow, mul_pow]
        ring

/-- **Erdős–Rényi `G(n, p)` exponential connectivity bound (eqs. (2.14)–(2.15))**: for
`2 ≤ Fintype.card V`, `0 < p`, and `Real.exp 1 * n * p * Real.exp (-(n * p) / 2) ≤ 1 / 2`,
`P.real {ω | ¬ (edgeGraph (fun e ↦ Z e ω)).Connected} ≤
  2 * Real.exp 1 * n * Real.exp (-(n * p) / 2)`. -/
theorem measureReal_not_connected_le_exp
    {Ω V : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype V]
    (hn : 2 ≤ Fintype.card V)
    {Z : {e : Sym2 V // ¬ e.IsDiag} → Ω → Bool}
    (h_indep : iIndepFun Z P) (hZ : ∀ e, Measurable (Z e))
    {p : ℝ} (hp0 : 0 < p) (hZp : ∀ e, P.real {ω | Z e ω = true} = p)
    (hsmall : Real.exp 1 * (Fintype.card V : ℝ) * p *
      Real.exp (-((Fintype.card V : ℝ) * p) / 2) ≤ 1 / 2) :
    P.real {ω | ¬ (edgeGraph (fun e ↦ Z e ω)).Connected} ≤
      2 * Real.exp 1 * (Fintype.card V : ℝ) *
        Real.exp (-((Fintype.card V : ℝ) * p) / 2) := by
  set n : ℕ := Fintype.card V
  set r : ℝ := Real.exp 1 * (n : ℝ) * p * Real.exp (-((n : ℝ) * p) / 2)
  have hr_nn : 0 ≤ r := by positivity
  have hr_ne : r ≠ 1 := by linarith
  have hgeom := measureReal_not_connected_le_geometric hn h_indep hZ hp0 hZp
  have hsum_eq : ∑ l ∈ Finset.Icc 1 (n / 2), r ^ l = r * ∑ k ∈ Finset.range (n / 2), r ^ k := by
    have hbij : Finset.Icc 1 (n / 2) = (Finset.range (n / 2)).map
        ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨l - 1, by omega, Nat.sub_add_cancel h1⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hbij, Finset.sum_map]
    simp_rw [Function.Embedding.coeFn_mk, pow_succ']
    rw [← Finset.mul_sum]
  have hgeom_sum : ∑ k ∈ Finset.range (n / 2), r ^ k ≤ 2 := by
    rw [geom_sum_eq hr_ne]
    have h1mr : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    have hnum : 1 - r ^ (n / 2) ≤ 1 := sub_le_self 1 (pow_nonneg hr_nn _)
    have hrew : (r ^ (n / 2) - 1) / (r - 1) = (1 - r ^ (n / 2)) / (1 - r) := by
      have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
      have hne2 : 1 - r ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    rw [hrew]
    calc
      (1 - r ^ (n / 2)) / (1 - r) ≤ 1 / (1 - r) := div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ 1 / (1 / 2 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) h1mr
      _ = 2 := by norm_num
  calc
    P.real {ω | ¬ (edgeGraph (fun e ↦ Z e ω)).Connected}
      ≤ (1 / p) * ∑ l ∈ Finset.Icc 1 (n / 2), r ^ l := hgeom
    _ = (1 / p) * (r * ∑ k ∈ Finset.range (n / 2), r ^ k) := by rw [hsum_eq]
    _ ≤ (1 / p) * (r * 2) := by gcongr
    _ = 2 * Real.exp 1 * (n : ℝ) * Real.exp (-((n : ℝ) * p) / 2) := by
        dsimp only [r]
        field_simp [hp0.ne']

end ErdosRenyiConnectivity

end Papers.arxiv_2608_08529
