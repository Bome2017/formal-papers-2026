module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, "EML-AirComp: Layered
   Over-the-Air Computation from a Single Nomographic Gate", arXiv:2607.16360 (v1),
   https://arxiv.org/abs/2607.16360v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Papers.arxiv_2607_16360.SingleGate
public import Papers.arxiv_2607_16360.TreeSchedule
public import Papers.arxiv_2607_16360.ErrorPropagation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hierarchical EML-AirComp Example

This module formalizes Section 5 of Onur Günlü, *"EML-AirComp:
Layered Over-the-Air Computation from a Single Nomographic Gate"* (`arXiv:2607.16360v1`,
`main_v3.tex`), verified under standard Lean axioms.

It develops:
1. The four-terminal two-hop hierarchical EML tree `hierarchicalTree` (`\eqref{eq:hier_tree}`)
   on the compact rectangular domain
   $D = [a_1, b_1] \times [c_2, d_2] \times [a_3, b_3] \times [c_4, d_4]$ ($c_2, c_4 > 0$), exact
   first-level output intervals $[\underline{u}_1, \overline{u}_1]$ and
   $[\underline{u}_2, \overline{u}_2]$ (`\eqref{eq:hier_ranges}`) with endpoint attainment and full
   image equality, real-admissibility under $\underline{u}_2 > 0$, gate count $W(T) = 3$, depth
   $\mathrm{depth}(T) = 2$, layer counts $W_1 = 2, W_2 = 1$, and parallel latencies
   $D_1^\star(T) = 3$ and $D_P^\star(T) = 2$ for $P \ge 2$.
2. The deterministic end-to-end error bound and logarithm-positivity condition
   `prop_hierarchical_example` together with its explicit
   rectangle specialization `prop_hierarchical_example_eq_path_bound` of `thm_path_bound`.
3. Standard Gaussian tail quantile tolerances `hierQuantileTol`
   (`\eqref{eq:hier_local_tolerances}`), the high-probability AWGN reliability bound
   `hierarchical_hp_awgn_bound`, and conditioned AWGN and coherent flat-fading peak-power
   guarantees `hierarchical_conditioned_peak_power` and `hierarchical_fading_conditioned_bound`.
4. A concrete product-Gaussian intended-domain non-vacuity witness
   `hierarchicalExample_nonvacuous_witness` on $\Omega = \mathrm{Fin}\,3 \to \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2607_16360.hierarchicalTree`, `Papers.arxiv_2607_16360.hierarchicalTree_def`,
  `Papers.arxiv_2607_16360.hierarchicalDomain`,
  `Papers.arxiv_2607_16360.hierarchicalDomain_def`,
  `Papers.arxiv_2607_16360.mem_hierarchicalDomain_iff`,
  `Papers.arxiv_2607_16360.isCompact_hierarchicalDomain`: four-terminal two-hop hierarchical EML
  tree and compact rectangular operating domain.
- `Papers.arxiv_2607_16360.u1Lower`, `Papers.arxiv_2607_16360.u1Lower_def`,
  `Papers.arxiv_2607_16360.u1Upper`, `Papers.arxiv_2607_16360.u1Upper_def`,
  `Papers.arxiv_2607_16360.u2Lower`, `Papers.arxiv_2607_16360.u2Lower_def`,
  `Papers.arxiv_2607_16360.u2Upper`, `Papers.arxiv_2607_16360.u2Upper_def`,
  `Papers.arxiv_2607_16360.eml_mono_left_anti_right`,
  `Papers.arxiv_2607_16360.hierarchicalTree_eval`,
  `Papers.arxiv_2607_16360.hierarchical_first_level_ranges`,
  `Papers.arxiv_2607_16360.hierarchical_first_level_endpoints`,
  `Papers.arxiv_2607_16360.hierarchical_first_level_image_eq`,
  `Papers.arxiv_2607_16360.hierarchicalTree_isRealAdmissible`: exact first-level output ranges
  and real-admissibility.
- `Papers.arxiv_2607_16360.hierRootGate`, `Papers.arxiv_2607_16360.hierLeftGate`,
  `Papers.arxiv_2607_16360.hierRightGate`, `Papers.arxiv_2607_16360.hierGateIndex`,
  `Papers.arxiv_2607_16360.hierGateAssign`,
  `Papers.arxiv_2607_16360.hierarchicalTree_gateCount`,
  `Papers.arxiv_2607_16360.hierarchicalTree_depth`,
  `Papers.arxiv_2607_16360.hierarchicalTree_layer1`,
  `Papers.arxiv_2607_16360.hierarchicalTree_layer2`,
  `Papers.arxiv_2607_16360.hierarchicalTree_latency_one`,
  `Papers.arxiv_2607_16360.hierarchicalTree_latency_ge_two`: internal gate indexing, gate count,
  depth, layer counts, and parallel schedule latencies.
- `Papers.arxiv_2607_16360.prop_hierarchical_example`,
  `Papers.arxiv_2607_16360.prop_hierarchical_example_eq_path_bound`: end-to-end error bound,
  logarithm-input positivity, and path-bound specialization.
- `Papers.arxiv_2607_16360.gaussianQInv`, `Papers.arxiv_2607_16360.gaussianQInv_def`,
  `Papers.arxiv_2607_16360.gaussianQ_gaussianQInv`,
  `Papers.arxiv_2607_16360.gaussianQInv_gaussianQ`,
  `Papers.arxiv_2607_16360.gaussianQInv_pos`, `Papers.arxiv_2607_16360.hierQuantileTol`,
  `Papers.arxiv_2607_16360.hierQuantileTol_def`,
  `Papers.arxiv_2607_16360.hierQuantileTol_pos`,
  `Papers.arxiv_2607_16360.one_sub_mul_three_ge_one_sub_sum`,
  `Papers.arxiv_2607_16360.hierarchical_hp_awgn_bound`,
  `Papers.arxiv_2607_16360.hierarchical_conditioned_peak_power_awgn`,
  `Papers.arxiv_2607_16360.hierarchical_conditioned_peak_power_fading`,
  `Papers.arxiv_2607_16360.hierarchical_conditioned_peak_power`,
  `Papers.arxiv_2607_16360.hierarchical_fading_conditioned_bound`: Gaussian quantile tolerances,
  high-probability AWGN bound, and conditioned AWGN and fading peak-power guarantees.
- `Papers.arxiv_2607_16360.hierarchicalExample_nonvacuous_witness`: concrete product-Gaussian
  intended-domain non-vacuity witness.

## Source correspondence

`main_v3.tex`:
- `\label{sec:hiererchicalexample}` (`\eqref{eq:hier_tree}`): `hierarchicalTree`,
  `hierarchicalDomain`, `isCompact_hierarchicalDomain`, `hierarchicalTree_eval`,
  `hierarchicalTree_gateCount`, `hierarchicalTree_depth`, `hierarchicalTree_layer1`,
  `hierarchicalTree_layer2`, `hierarchicalTree_latency_one`, `hierarchicalTree_latency_ge_two`.
- `\eqref{eq:hier_ranges}`: `u1Lower`, `u1Upper`, `u2Lower`, `u2Upper`,
  `eml_mono_left_anti_right`, `hierarchical_first_level_ranges`,
  `hierarchical_first_level_endpoints`, `hierarchical_first_level_image_eq`,
  `hierarchicalTree_isRealAdmissible`.
- `\label{prop:hierarchical_example}` (`\eqref{eq:hier_error_bound}`):
  `prop_hierarchical_example`, `prop_hierarchical_example_eq_path_bound`.
- `\eqref{eq:hier_local_tolerances}`: `gaussianQInv`, `gaussianQ_gaussianQInv`,
  `gaussianQInv_gaussianQ`, `gaussianQInv_pos`, `hierQuantileTol`, `hierQuantileTol_pos`,
  `one_sub_mul_three_ge_one_sub_sum`, `hierarchical_hp_awgn_bound`,
  `hierarchical_conditioned_peak_power_awgn`, `hierarchical_conditioned_peak_power_fading`,
  `hierarchical_conditioned_peak_power`, `hierarchical_fading_conditioned_bound`,
  `hierarchicalExample_nonvacuous_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_16360

/-! ### Four-terminal two-hop hierarchical EML tree and exact first-level ranges -/

private abbrev hierTreeRaw : EMLTree 4 :=
  .gate (.gate (.input 0) (.input 1)) (.gate (.input 2) (.input 3))

/-- Four-terminal two-hop hierarchical EML computation tree
$F_T(s) = \mathrm{eml}(\mathrm{eml}(s_0, s_1), \mathrm{eml}(s_2, s_3))$ over four inputs. -/
def hierarchicalTree : EMLTree 4 :=
  .gate (.gate (.input 0) (.input 1)) (.gate (.input 2) (.input 3))

/-- Definitional unfolding of `hierarchicalTree`. -/
theorem hierarchicalTree_def :
    hierarchicalTree = .gate (.gate (.input 0) (.input 1)) (.gate (.input 2) (.input 3)) := rfl

/-- Compact rectangular operating domain
$D = [a_1, b_1] \times [c_2, d_2] \times [a_3, b_3] \times [c_4, d_4] \subset \mathbb{R}^4$
for the four-terminal hierarchical EML tree. -/
def hierarchicalDomain (a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ : ℝ) : Set (Fin 4 → ℝ) :=
  { s | s 0 ∈ Set.Icc a₁ b₁ ∧ s 1 ∈ Set.Icc c₂ d₂ ∧ s 2 ∈ Set.Icc a₃ b₃ ∧ s 3 ∈ Set.Icc c₄ d₄ }

/-- Definitional unfolding of `hierarchicalDomain`. -/
theorem hierarchicalDomain_def (a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ : ℝ) :
    hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ =
      { s | s 0 ∈ Set.Icc a₁ b₁ ∧ s 1 ∈ Set.Icc c₂ d₂ ∧
        s 2 ∈ Set.Icc a₃ b₃ ∧ s 3 ∈ Set.Icc c₄ d₄ } :=
  rfl

/-- Membership characterization for `hierarchicalDomain`. -/
@[simp]
theorem mem_hierarchicalDomain_iff (a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ : ℝ) (s : Fin 4 → ℝ) :
    s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ ↔
      s 0 ∈ Set.Icc a₁ b₁ ∧ s 1 ∈ Set.Icc c₂ d₂ ∧ s 2 ∈ Set.Icc a₃ b₃ ∧ s 3 ∈ Set.Icc c₄ d₄ :=
  Iff.rfl

/-- The rectangular operating domain `hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄` is compact. -/
theorem isCompact_hierarchicalDomain (a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ : ℝ) :
    IsCompact (hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄) := by
  let I : Fin 4 → Set ℝ
    | 0 => Set.Icc a₁ b₁
    | 1 => Set.Icc c₂ d₂
    | 2 => Set.Icc a₃ b₃
    | 3 => Set.Icc c₄ d₄
  have heq : hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ = Set.univ.pi I := by
    ext s
    simp only [mem_hierarchicalDomain_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun ⟨h0, h1, h2, h3⟩ i ↦ ?_, fun h ↦ ⟨h 0, h 1, h 2, h 3⟩⟩
    fin_cases i <;> assumption
  rw [heq]
  refine isCompact_univ_pi fun i ↦ ?_
  fin_cases i <;> exact isCompact_Icc

/-- Exact lower endpoint $\underline{u}_1 = \exp(a_1) - \log(d_2)$ of the first relay's output
range on $[a_1, b_1] \times [c_2, d_2]$. -/
def u1Lower (a₁ d₂ : ℝ) : ℝ :=
  Real.exp a₁ - Real.log d₂

/-- Definitional unfolding of `u1Lower`. -/
theorem u1Lower_def (a₁ d₂ : ℝ) : u1Lower a₁ d₂ = Real.exp a₁ - Real.log d₂ := rfl

/-- Exact upper endpoint $\overline{u}_1 = \exp(b_1) - \log(c_2)$ of the first relay's output
range on $[a_1, b_1] \times [c_2, d_2]$. -/
def u1Upper (b₁ c₂ : ℝ) : ℝ :=
  Real.exp b₁ - Real.log c₂

/-- Definitional unfolding of `u1Upper`. -/
theorem u1Upper_def (b₁ c₂ : ℝ) : u1Upper b₁ c₂ = Real.exp b₁ - Real.log c₂ := rfl

/-- Exact lower endpoint $\underline{u}_2 = \exp(a_3) - \log(d_4)$ of the second relay's output
range on $[a_3, b_3] \times [c_4, d_4]$. -/
def u2Lower (a₃ d₄ : ℝ) : ℝ :=
  Real.exp a₃ - Real.log d₄

/-- Definitional unfolding of `u2Lower`. -/
theorem u2Lower_def (a₃ d₄ : ℝ) : u2Lower a₃ d₄ = Real.exp a₃ - Real.log d₄ := rfl

/-- Exact upper endpoint $\overline{u}_2 = \exp(b_3) - \log(c_4)$ of the second relay's output
range on $[a_3, b_3] \times [c_4, d_4]$. -/
def u2Upper (b₃ c₄ : ℝ) : ℝ :=
  Real.exp b₃ - Real.log c₄

/-- Definitional unfolding of `u2Upper`. -/
theorem u2Upper_def (b₃ c₄ : ℝ) : u2Upper b₃ c₄ = Real.exp b₃ - Real.log c₄ := rfl

/-- Monotonicity of $\mathrm{eml}(u, v) = \exp(u) - \log(v)$ in its left argument $u \in \mathbb{R}$
and antitonicity in its right argument $v \in (0, \infty)$. -/
theorem eml_mono_left_anti_right {u u' v v' : ℝ} (hu : u ≤ u') (hv : 0 < v) (hvv' : v ≤ v') :
    eml u v' ≤ eml u' v := by
  rw [eml_def, eml_def]
  exact sub_le_sub (Real.exp_le_exp.mpr hu) (Real.log_le_log hv hvv')

/-- Evaluation of `hierarchicalTree` on $s \in \mathbb{R}^4$ equals
$\mathrm{eml}(\mathrm{eml}(s_0, s_1), \mathrm{eml}(s_2, s_3))$. -/
@[simp]
theorem hierarchicalTree_eval (s : Fin 4 → ℝ) :
    eval hierarchicalTree s = eml (eml (s 0) (s 1)) (eml (s 2) (s 3)) := by
  rw [hierarchicalTree_def, eval_gate, eval_gate, eval_gate,
    eval_input, eval_input, eval_input, eval_input]

/-- Containment of the first-level gate outputs $U_1 = \mathrm{eml}(s_0, s_1)$ and
$U_2 = \mathrm{eml}(s_2, s_3)$ in $[\underline{u}_1, \overline{u}_1]$ and
$[\underline{u}_2, \overline{u}_2]$ on `hierarchicalDomain`. -/
theorem hierarchical_first_level_ranges {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ : ℝ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    {s : Fin 4 → ℝ} (hs : s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄) :
    eml (s 0) (s 1) ∈ Set.Icc (u1Lower a₁ d₂) (u1Upper b₁ c₂) ∧
      eml (s 2) (s 3) ∈ Set.Icc (u2Lower a₃ d₄) (u2Upper b₃ c₄) := by
  rcases hs with ⟨hs0, hs1, hs2, hs3⟩
  have hs1_pos : 0 < s 1 := lt_of_lt_of_le hc₂ hs1.1
  have hs3_pos : 0 < s 3 := lt_of_lt_of_le hc₄ hs3.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [u1Lower_def, ← eml_def]
    exact eml_mono_left_anti_right hs0.1 hs1_pos hs1.2
  · rw [u1Upper_def, ← eml_def]
    exact eml_mono_left_anti_right hs0.2 hc₂ hs1.1
  · rw [u2Lower_def, ← eml_def]
    exact eml_mono_left_anti_right hs2.1 hs3_pos hs3.2
  · rw [u2Upper_def, ← eml_def]
    exact eml_mono_left_anti_right hs2.2 hc₄ hs3.1

private def mkFour (x₀ x₁ x₂ x₃ : ℝ) : Fin 4 → ℝ
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃

/-- Endpoint attainment for the first-level output ranges: when the coordinate intervals are
nonempty, all four endpoints $\underline{u}_1, \overline{u}_1, \underline{u}_2,
\overline{u}_2$ are achieved on `hierarchicalDomain`. -/
theorem hierarchical_first_level_endpoints {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ : ℝ}
    (hab₁ : a₁ ≤ b₁) (hcd₂ : c₂ ≤ d₂)
    (hab₃ : a₃ ≤ b₃) (hcd₄ : c₄ ≤ d₄) :
    (∃ s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄, eml (s 0) (s 1) = u1Lower a₁ d₂) ∧
      (∃ s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄, eml (s 0) (s 1) = u1Upper b₁ c₂) ∧
      (∃ s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄, eml (s 2) (s 3) = u2Lower a₃ d₄) ∧
      (∃ s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄, eml (s 2) (s 3) = u2Upper b₃ c₄) := by
  refine ⟨⟨mkFour a₁ d₂ a₃ c₄, ⟨left_mem_Icc.mpr hab₁, right_mem_Icc.mpr hcd₂,
      left_mem_Icc.mpr hab₃, left_mem_Icc.mpr hcd₄⟩, eml_def a₁ d₂⟩,
    ⟨mkFour b₁ c₂ a₃ c₄, ⟨right_mem_Icc.mpr hab₁, left_mem_Icc.mpr hcd₂,
      left_mem_Icc.mpr hab₃, left_mem_Icc.mpr hcd₄⟩, eml_def b₁ c₂⟩,
    ⟨mkFour a₁ c₂ a₃ d₄, ⟨left_mem_Icc.mpr hab₁, left_mem_Icc.mpr hcd₂,
      left_mem_Icc.mpr hab₃, right_mem_Icc.mpr hcd₄⟩, eml_def a₃ d₄⟩,
    ⟨mkFour a₁ c₂ b₃ c₄, ⟨left_mem_Icc.mpr hab₁, left_mem_Icc.mpr hcd₂,
      right_mem_Icc.mpr hab₃, left_mem_Icc.mpr hcd₄⟩, eml_def b₃ c₄⟩⟩

/-- Exact image equality for the two first-level relay outputs on `hierarchicalDomain`:
$U_1(D) = [\underline{u}_1, \overline{u}_1]$ and $U_2(D) = [\underline{u}_2, \overline{u}_2]$. -/
theorem hierarchical_first_level_image_eq {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ : ℝ}
    (hab₁ : a₁ ≤ b₁) (hc₂ : 0 < c₂) (hcd₂ : c₂ ≤ d₂)
    (hab₃ : a₃ ≤ b₃) (hc₄ : 0 < c₄) (hcd₄ : c₄ ≤ d₄) :
    (fun s ↦ eml (s 0) (s 1)) '' hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ =
        Set.Icc (u1Lower a₁ d₂) (u1Upper b₁ c₂) ∧
      (fun s ↦ eml (s 2) (s 3)) '' hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ =
        Set.Icc (u2Lower a₃ d₄) (u2Upper b₃ c₄) := by
  refine ⟨Set.Subset.antisymm (fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ (hierarchical_first_level_ranges hc₂ hc₄ hs).1) ?_,
    Set.Subset.antisymm (fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ (hierarchical_first_level_ranges hc₂ hc₄ hs).2) ?_⟩
  · intro y hy
    let g₁ : ℝ → ℝ := fun t ↦ eml ((1 - t) * a₁ + t * b₁) ((1 - t) * d₂ + t * c₂)
    have hmem₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * a₁ + t * b₁ ∈ Set.Icc a₁ b₁ ∧ (1 - t) * d₂ + t * c₂ ∈ Set.Icc c₂ d₂ := by
      intro t ht
      exact ⟨⟨by nlinarith [ht.1, ht.2, hab₁], by nlinarith [ht.1, ht.2, hab₁]⟩,
        ⟨by nlinarith [ht.1, ht.2, hcd₂], by nlinarith [ht.1, ht.2, hcd₂]⟩⟩
    have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 1) := by
      have heq : g₁ = fun t ↦
          Real.exp ((1 - t) * a₁ + t * b₁) - Real.log ((1 - t) * d₂ + t * c₂) :=
        funext fun t ↦ eml_def _ _
      rw [heq]
      refine (Real.continuous_exp.comp (by fun_prop)).continuousOn.sub ?_
      exact (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * d₂ + t * c₂).continuousOn.log
        fun t ht ↦ (lt_of_lt_of_le hc₂ (hmem₁ t ht).2.1).ne'
    have hg₁_0 : g₁ 0 = u1Lower a₁ d₂ := by
      simp [g₁, eml_def, u1Lower_def]
    have hg₁_1 : g₁ 1 = u1Upper b₁ c₂ := by
      simp [g₁, eml_def, u1Upper_def]
    obtain ⟨t, ht, hgt⟩ :=
      intermediate_value_Icc (zero_le_one' ℝ) hg₁_cont ⟨hg₁_0.symm ▸ hy.1, hg₁_1.symm ▸ hy.2⟩
    refine ⟨mkFour ((1 - t) * a₁ + t * b₁) ((1 - t) * d₂ + t * c₂) a₃ c₄, ?_, hgt⟩
    exact ⟨(hmem₁ t ht).1, (hmem₁ t ht).2, left_mem_Icc.mpr hab₃, left_mem_Icc.mpr hcd₄⟩
  · intro y hy
    let g₂ : ℝ → ℝ := fun t ↦ eml ((1 - t) * a₃ + t * b₃) ((1 - t) * d₄ + t * c₄)
    have hmem₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * a₃ + t * b₃ ∈ Set.Icc a₃ b₃ ∧ (1 - t) * d₄ + t * c₄ ∈ Set.Icc c₄ d₄ := by
      intro t ht
      exact ⟨⟨by nlinarith [ht.1, ht.2, hab₃], by nlinarith [ht.1, ht.2, hab₃]⟩,
        ⟨by nlinarith [ht.1, ht.2, hcd₄], by nlinarith [ht.1, ht.2, hcd₄]⟩⟩
    have hg₂_cont : ContinuousOn g₂ (Set.Icc 0 1) := by
      have heq : g₂ = fun t ↦
          Real.exp ((1 - t) * a₃ + t * b₃) - Real.log ((1 - t) * d₄ + t * c₄) :=
        funext fun t ↦ eml_def _ _
      rw [heq]
      refine (Real.continuous_exp.comp (by fun_prop)).continuousOn.sub ?_
      exact (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * d₄ + t * c₄).continuousOn.log
        fun t ht ↦ (lt_of_lt_of_le hc₄ (hmem₂ t ht).2.1).ne'
    have hg₂_0 : g₂ 0 = u2Lower a₃ d₄ := by
      simp [g₂, eml_def, u2Lower_def]
    have hg₂_1 : g₂ 1 = u2Upper b₃ c₄ := by
      simp [g₂, eml_def, u2Upper_def]
    obtain ⟨t, ht, hgt⟩ :=
      intermediate_value_Icc (zero_le_one' ℝ) hg₂_cont ⟨hg₂_0.symm ▸ hy.1, hg₂_1.symm ▸ hy.2⟩
    refine ⟨mkFour a₁ c₂ ((1 - t) * a₃ + t * b₃) ((1 - t) * d₄ + t * c₄), ?_, hgt⟩
    exact ⟨left_mem_Icc.mpr hab₁, left_mem_Icc.mpr hcd₂, (hmem₂ t ht).1, (hmem₂ t ht).2⟩

/-- Real-admissibility of `hierarchicalTree` on `hierarchicalDomain`: whenever $c_2 > 0$,
$c_4 > 0$, and $\underline{u}_2 > 0$, every internal gate's right-child logarithm argument is
strictly positive throughout $D$. -/
theorem hierarchicalTree_isRealAdmissible {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ : ℝ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄) (hu2 : 0 < u2Lower a₃ d₄) :
    IsRealAdmissible hierarchicalTree (hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄) := by
  rw [hierarchicalTree_def, isRealAdmissible_gate_iff,
    isRealAdmissible_gate_iff, isRealAdmissible_gate_iff]
  refine ⟨⟨isRealAdmissible_input _ _, isRealAdmissible_input _ _, fun s hs ↦ ?_⟩,
    ⟨isRealAdmissible_input _ _, isRealAdmissible_input _ _, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
  · rw [eval_input]
    exact lt_of_lt_of_le hc₂ hs.2.1.1
  · rw [eval_input]
    exact lt_of_lt_of_le hc₄ hs.2.2.2.1
  · rw [eval_gate, eval_input, eval_input]
    exact lt_of_lt_of_le hu2 (hierarchical_first_level_ranges hc₂ hc₄ hs).2.1

/-! ### Internal gate indexing, gate count, depth, and parallel schedule latencies -/

/-- Root fusion-center EML gate of `hierarchicalTree`. -/
def hierRootGate : EMLInternalNode hierarchicalTree := ⟨.root, rfl⟩

/-- Definitional unfolding of `hierRootGate`. -/
theorem hierRootGate_def :
    hierRootGate = (⟨.root, rfl⟩ : EMLInternalNode hierarchicalTree) := rfl

/-- Left first-level relay EML gate of `hierarchicalTree` computing $\mathrm{eml}(s_0, s_1)$. -/
def hierLeftGate : EMLInternalNode hierarchicalTree := ⟨.left .root, rfl⟩

/-- Definitional unfolding of `hierLeftGate`. -/
theorem hierLeftGate_def :
    hierLeftGate = (⟨.left .root, rfl⟩ : EMLInternalNode hierarchicalTree) := rfl

/-- Right first-level relay EML gate of `hierarchicalTree` computing $\mathrm{eml}(s_2, s_3)$. -/
def hierRightGate : EMLInternalNode hierarchicalTree := ⟨.right .root, rfl⟩

/-- Definitional unfolding of `hierRightGate`. -/
theorem hierRightGate_def :
    hierRightGate = (⟨.right .root, rfl⟩ : EMLInternalNode hierarchicalTree) := rfl

private lemma hierLeftGate_ne_hierRightGate : hierLeftGate ≠ hierRightGate := by
  intro h
  cases congrArg Subtype.val h

private lemma hierRootGate_ne_hierLeftGate : hierRootGate ≠ hierLeftGate := by
  intro h
  cases congrArg Subtype.val h

private lemma hierRootGate_ne_hierRightGate : hierRootGate ≠ hierRightGate := by
  intro h
  cases congrArg Subtype.val h

/-- Index in `Fin 3` assigned to each internal gate of `hierarchicalTree` (`0` for the left
first-level gate, `1` for the right first-level gate, and `2` for the root gate). -/
def hierGateIndex (q : EMLInternalNode hierarchicalTree) : Fin 3 :=
  if q = hierLeftGate then 0 else if q = hierRightGate then 1 else 2

/-- Definitional unfolding of `hierGateIndex`. -/
theorem hierGateIndex_def (q : EMLInternalNode hierarchicalTree) :
    hierGateIndex q = if q = hierLeftGate then 0 else if q = hierRightGate then 1 else 2 := rfl

@[simp]
theorem hierGateIndex_left : hierGateIndex hierLeftGate = 0 := by
  simp [hierGateIndex_def]

@[simp]
theorem hierGateIndex_right : hierGateIndex hierRightGate = 1 := by
  simp [hierGateIndex_def, hierLeftGate_ne_hierRightGate.symm]

@[simp]
theorem hierGateIndex_root : hierGateIndex hierRootGate = 2 := by
  simp [hierGateIndex_def, hierRootGate_ne_hierLeftGate, hierRootGate_ne_hierRightGate]

/-- Assigns parameters `(x₁, x₂, x₃)` to the left first-level gate, right first-level gate,
and root gate of `hierarchicalTree`, respectively. -/
def hierGateAssign (x₁ x₂ x₃ : ℝ) (q : EMLInternalNode hierarchicalTree) : ℝ :=
  if q = hierLeftGate then x₁ else if q = hierRightGate then x₂ else x₃

/-- Definitional unfolding of `hierGateAssign`. -/
theorem hierGateAssign_def (x₁ x₂ x₃ : ℝ) (q : EMLInternalNode hierarchicalTree) :
    hierGateAssign x₁ x₂ x₃ q =
      if q = hierLeftGate then x₁ else if q = hierRightGate then x₂ else x₃ := rfl

@[simp]
theorem hierGateAssign_left (x₁ x₂ x₃ : ℝ) :
    hierGateAssign x₁ x₂ x₃ hierLeftGate = x₁ := by
  simp [hierGateAssign_def]

@[simp]
theorem hierGateAssign_right (x₁ x₂ x₃ : ℝ) :
    hierGateAssign x₁ x₂ x₃ hierRightGate = x₂ := by
  simp [hierGateAssign_def, hierLeftGate_ne_hierRightGate.symm]

@[simp]
theorem hierGateAssign_root (x₁ x₂ x₃ : ℝ) :
    hierGateAssign x₁ x₂ x₃ hierRootGate = x₃ := by
  simp [hierGateAssign_def, hierRootGate_ne_hierLeftGate, hierRootGate_ne_hierRightGate]

/-- Total number of EML gates in `hierarchicalTree`: $W(T) = 3$. -/
@[simp]
theorem hierarchicalTree_gateCount : gateCount hierarchicalTree = 3 := by
  rw [hierarchicalTree_def]
  simp

/-- Dependency depth of `hierarchicalTree`: $\mathrm{depth}(T) = 2$. -/
@[simp]
theorem hierarchicalTree_depth : depth hierarchicalTree = 2 := by
  rw [hierarchicalTree_def]
  simp

private lemma univ_internalNode_hierarchicalTree :
    (Finset.univ : Finset (EMLInternalNode hierarchicalTree)) =
      {hierLeftGate, hierRightGate, hierRootGate} := by
  symm
  refine Finset.eq_univ_of_card _ ?_
  have h1 : hierLeftGate ∉ ({hierRightGate, hierRootGate} : Finset _) := by
    simp [hierLeftGate_ne_hierRightGate, hierRootGate_ne_hierLeftGate.symm]
  have h2 : hierRightGate ∉ ({hierRootGate} : Finset _) := by
    simp [hierRootGate_ne_hierRightGate.symm]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_singleton, card_internalNode_eq_gateCount, hierarchicalTree_gateCount]

private lemma nodeHeight_hierLeftGate : nodeHeight hierLeftGate.1 = 1 := by
  change nodeHeight (⟨.left .root, rfl⟩ : EMLInternalNode hierTreeRaw).1 = 1
  simp

private lemma nodeHeight_hierRightGate : nodeHeight hierRightGate.1 = 1 := by
  change nodeHeight (⟨.right .root, rfl⟩ : EMLInternalNode hierTreeRaw).1 = 1
  simp

private lemma nodeHeight_hierRootGate : nodeHeight hierRootGate.1 = 2 := by
  change nodeHeight (⟨.root, rfl⟩ : EMLInternalNode hierTreeRaw).1 = 2
  simp

/-- First-layer gate count of `hierarchicalTree`: $W_1 = 2$. -/
@[simp]
theorem hierarchicalTree_layer1 : layerGateCount hierarchicalTree 1 = 2 := by
  rw [layerGateCount_def, univ_internalNode_hierarchicalTree]
  simp only [Finset.filter_insert, Finset.filter_singleton,
    nodeHeight_hierLeftGate, nodeHeight_hierRightGate, nodeHeight_hierRootGate,
    ↓reduceIte, Nat.reduceEqDiff]
  exact Finset.card_pair hierLeftGate_ne_hierRightGate

/-- Second-layer (root) gate count of `hierarchicalTree`: $W_2 = 1$. -/
@[simp]
theorem hierarchicalTree_layer2 : layerGateCount hierarchicalTree 2 = 1 := by
  rw [layerGateCount_def, univ_internalNode_hierarchicalTree]
  simp only [Finset.filter_insert, Finset.filter_singleton,
    nodeHeight_hierLeftGate, nodeHeight_hierRightGate, nodeHeight_hierRootGate,
    ↓reduceIte, Nat.reduceEqDiff]
  exact Finset.card_singleton _

/-- Sequential schedule latency ($P = 1$) of `hierarchicalTree`: $D_1^\star(T) = 3$. -/
@[simp]
theorem hierarchicalTree_latency_one : minScheduleLatency hierarchicalTree 1 = 3 := by
  rw [minScheduleLatency_one, hierarchicalTree_gateCount]

/-- Parallel schedule latency ($P \ge 2$) of `hierarchicalTree`: $D_P^\star(T) = 2$. -/
theorem hierarchicalTree_latency_ge_two {P : ℕ} (hP : 2 ≤ P) :
    minScheduleLatency hierarchicalTree P = 2 := by
  have h1 : 1 ≤ P := by omega
  rw [minScheduleLatency_of_ge_max_layer hierarchicalTree h1, hierarchicalTree_depth]
  intro ℓ hℓ
  rw [hierarchicalTree_depth, Finset.mem_Icc] at hℓ
  have hcases : ℓ = 1 ∨ ℓ = 2 := by omega
  rcases hcases with rfl | rfl
  · rw [hierarchicalTree_layer1]
    exact hP
  · rw [hierarchicalTree_layer2]
    omega

/-! ### End-to-end error bound, positivity, and path-bound specialization -/

/-- End-to-end error bound and root logarithm-argument positivity for the four-terminal
two-hop hierarchical EML-AirComp tree under bounded local gate errors $|\xi_q| \le \eta_q$
($q \in \{1, 2, 3\}$) and $\eta_2 < \underline{u}_2$. -/
theorem prop_hierarchical_example {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ : ℝ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    {s : Fin 4 → ℝ} (hs : s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄)
    (hξ₁ : |ξ₁| ≤ η₁) (hξ₂ : |ξ₂| ≤ η₂) (hξ₃ : |ξ₃| ≤ η₃)
    (hη₂ : η₂ < u2Lower a₃ d₄) :
    let U₁ := eml (s 0) (s 1)
    let U₂ := eml (s 2) (s 3)
    let Uhat₁ := U₁ + ξ₁
    let Uhat₂ := U₂ + ξ₂
    let Fhat := eml Uhat₁ Uhat₂ + ξ₃
    0 < Uhat₂ ∧
      Uhat₁ ∈ Set.Icc (u1Lower a₁ d₂ - η₁) (u1Upper b₁ c₂ + η₁) ∧
      Uhat₂ ∈ Set.Icc (u2Lower a₃ d₄ - η₂) (u2Upper b₃ c₄ + η₂) ∧
      |Fhat - eval hierarchicalTree s| ≤
        Real.exp (u1Upper b₁ c₂ + η₁) * η₁ + η₂ / (u2Lower a₃ d₄ - η₂) + η₃ := by
  dsimp only
  obtain ⟨hU₁, hU₂⟩ := hierarchical_first_level_ranges hc₂ hc₄ hs
  have hη₁_nonneg : 0 ≤ η₁ := (abs_nonneg ξ₁).trans hξ₁
  have hη₂_nonneg : 0 ≤ η₂ := (abs_nonneg ξ₂).trans hξ₂
  obtain ⟨hξ₁_lo, hξ₁_hi⟩ := abs_le.mp hξ₁
  obtain ⟨hξ₂_lo, hξ₂_hi⟩ := abs_le.mp hξ₂
  have hc_pos : 0 < u2Lower a₃ d₄ - η₂ := sub_pos.mpr hη₂
  have hU₁_ext : eml (s 0) (s 1) ∈ Set.Icc (u1Lower a₁ d₂ - η₁) (u1Upper b₁ c₂ + η₁) :=
    ⟨by linarith [hU₁.1], by linarith [hU₁.2]⟩
  have hUhat₁_ext :
      eml (s 0) (s 1) + ξ₁ ∈ Set.Icc (u1Lower a₁ d₂ - η₁) (u1Upper b₁ c₂ + η₁) :=
    ⟨by linarith [hU₁.1], by linarith [hU₁.2]⟩
  have hU₂_ext : eml (s 2) (s 3) ∈ Set.Icc (u2Lower a₃ d₄ - η₂) (u2Upper b₃ c₄ + η₂) :=
    ⟨by linarith [hU₂.1], by linarith [hU₂.2]⟩
  have hUhat₂_ext :
      eml (s 2) (s 3) + ξ₂ ∈ Set.Icc (u2Lower a₃ d₄ - η₂) (u2Upper b₃ c₄ + η₂) :=
    ⟨by linarith [hU₂.1], by linarith [hU₂.2]⟩
  have hUhat₂_pos : 0 < eml (s 2) (s 3) + ξ₂ := lt_of_lt_of_le hc_pos hUhat₂_ext.1
  have hlip := eml_local_lipschitz hc_pos hUhat₁_ext hU₁_ext hUhat₂_ext hU₂_ext
  have hdiff₁ : (eml (s 0) (s 1) + ξ₁) - eml (s 0) (s 1) = ξ₁ := add_sub_cancel_left _ _
  have hdiff₂ : (eml (s 2) (s 3) + ξ₂) - eml (s 2) (s 3) = ξ₂ := add_sub_cancel_left _ _
  rw [hdiff₁, hdiff₂, one_div] at hlip
  refine ⟨hUhat₂_pos, hUhat₁_ext, hUhat₂_ext, ?_⟩
  rw [hierarchicalTree_eval]
  have hsplit : (eml (eml (s 0) (s 1) + ξ₁) (eml (s 2) (s 3) + ξ₂) + ξ₃) -
      eml (eml (s 0) (s 1)) (eml (s 2) (s 3)) =
      (eml (eml (s 0) (s 1) + ξ₁) (eml (s 2) (s 3) + ξ₂) -
        eml (eml (s 0) (s 1)) (eml (s 2) (s 3))) + ξ₃ := by ring
  rw [hsplit]
  have hexp_nonneg : 0 ≤ Real.exp (u1Upper b₁ c₂ + η₁) := Real.exp_nonneg _
  have hinv_nonneg : 0 ≤ (u2Lower a₃ d₄ - η₂)⁻¹ := inv_nonneg.mpr hc_pos.le
  calc
    |(eml (eml (s 0) (s 1) + ξ₁) (eml (s 2) (s 3) + ξ₂) -
        eml (eml (s 0) (s 1)) (eml (s 2) (s 3))) + ξ₃|
        ≤ |eml (eml (s 0) (s 1) + ξ₁) (eml (s 2) (s 3) + ξ₂) -
            eml (eml (s 0) (s 1)) (eml (s 2) (s 3))| + |ξ₃| := abs_add_le _ _
    _ ≤ (Real.exp (u1Upper b₁ c₂ + η₁) * |ξ₁| + (u2Lower a₃ d₄ - η₂)⁻¹ * |ξ₂|) + η₃ :=
          add_le_add hlip hξ₃
    _ ≤ (Real.exp (u1Upper b₁ c₂ + η₁) * η₁ + (u2Lower a₃ d₄ - η₂)⁻¹ * η₂) + η₃ :=
          add_le_add_left
            (add_le_add (mul_le_mul_of_nonneg_left hξ₁ hexp_nonneg)
              (mul_le_mul_of_nonneg_left hξ₂ hinv_nonneg)) η₃
    _ = Real.exp (u1Upper b₁ c₂ + η₁) * η₁ + η₂ / (u2Lower a₃ d₄ - η₂) + η₃ := by
          rw [div_eq_inv_mul]

private lemma leftChild_hierLeftGate :
    leftChild hierLeftGate = (.left (.left .root) : EMLNode hierarchicalTree) :=
  (leftChild_left (.root : EMLNode (.gate (.input 0) (.input 1))) rfl).trans
    (congrArg EMLNode.left (leftChild_root _ _))

private lemma rightChild_hierLeftGate :
    rightChild hierLeftGate = (.left (.right .root) : EMLNode hierarchicalTree) :=
  (rightChild_left (.root : EMLNode (.gate (.input 0) (.input 1))) rfl).trans
    (congrArg EMLNode.left (rightChild_root _ _))

private lemma leftChild_hierRightGate :
    leftChild hierRightGate = (.right (.left .root) : EMLNode hierarchicalTree) :=
  (leftChild_right (.root : EMLNode (.gate (.input 2) (.input 3))) rfl).trans
    (congrArg EMLNode.right (leftChild_root _ _))

private lemma rightChild_hierRightGate :
    rightChild hierRightGate = (.right (.right .root) : EMLNode hierarchicalTree) :=
  (rightChild_right (.root : EMLNode (.gate (.input 2) (.input 3))) rfl).trans
    (congrArg EMLNode.right (rightChild_root _ _))

private lemma leftChild_hierRootGate : leftChild hierRootGate = hierLeftGate.1 := by
  change leftChild (⟨.root, rfl⟩ : EMLInternalNode hierTreeRaw) =
    (.left .root : EMLNode hierTreeRaw)
  rw [leftChild_root]

private lemma rightChild_hierRootGate : rightChild hierRootGate = hierRightGate.1 := by
  change rightChild (⟨.root, rfl⟩ : EMLInternalNode hierTreeRaw) =
    (.right .root : EMLNode hierTreeRaw)
  rw [rightChild_root]

private lemma nodeEval_leftChild_hierLeftGate (s : Fin 4 → ℝ) :
    nodeEval (leftChild hierLeftGate) s = s 0 := by
  rw [leftChild_hierLeftGate]
  change nodeEval (.left (.left .root) : EMLNode hierTreeRaw) s = s 0
  rw [nodeEval_left, nodeEval_left, nodeEval_root, eval_input]

private lemma nodeEval_rightChild_hierLeftGate (s : Fin 4 → ℝ) :
    nodeEval (rightChild hierLeftGate) s = s 1 := by
  rw [rightChild_hierLeftGate]
  change nodeEval (.left (.right .root) : EMLNode hierTreeRaw) s = s 1
  rw [nodeEval_left, nodeEval_right, nodeEval_root, eval_input]

private lemma nodeEval_leftChild_hierRightGate (s : Fin 4 → ℝ) :
    nodeEval (leftChild hierRightGate) s = s 2 := by
  rw [leftChild_hierRightGate]
  change nodeEval (.right (.left .root) : EMLNode hierTreeRaw) s = s 2
  rw [nodeEval_right, nodeEval_left, nodeEval_root, eval_input]

private lemma nodeEval_rightChild_hierRightGate (s : Fin 4 → ℝ) :
    nodeEval (rightChild hierRightGate) s = s 3 := by
  rw [rightChild_hierRightGate]
  change nodeEval (.right (.right .root) : EMLNode hierTreeRaw) s = s 3
  rw [nodeEval_right, nodeEval_right, nodeEval_root, eval_input]

private lemma nodeEval_hierLeftGate (s : Fin 4 → ℝ) :
    nodeEval hierLeftGate.1 s = eml (s 0) (s 1) := by
  rw [nodeEval_internal, nodeEval_leftChild_hierLeftGate, nodeEval_rightChild_hierLeftGate]

private lemma nodeEval_hierRightGate (s : Fin 4 → ℝ) :
    nodeEval hierRightGate.1 s = eml (s 2) (s 3) := by
  rw [nodeEval_internal, nodeEval_leftChild_hierRightGate, nodeEval_rightChild_hierRightGate]

/-- Explicit rectangle bounds `(a, b, c, d)` on `EMLInternalNode hierarchicalTree`
(`[a₁, b₁] × [c₂, d₂]` at `hierLeftGate`, `[a₃, b₃] × [c₄, d₄]` at `hierRightGate`, and
`[u1Lower a₁ d₂ - η₁, u1Upper b₁ c₂ + η₁] × [u2Lower a₃ d₄ - η₂, u2Upper b₃ c₄ + η₂]` at
`hierRootGate`) satisfy the buffered range conditions of `thm_path_bound` and make its
path-sensitivity error bound equal to
$\exp(\overline{u}_1 + \eta_1)\eta_1 + \eta_2 / (\underline{u}_2 - \eta_2) + \eta_3$. -/
theorem prop_hierarchical_example_eq_path_bound
    {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ η₁ η₂ η₃ : ℝ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    (hη₂_nonneg : 0 ≤ η₂) (hη₂ : η₂ < u2Lower a₃ d₄) :
    let D := hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄
    let a := hierGateAssign a₁ a₃ (u1Lower a₁ d₂ - η₁)
    let b := hierGateAssign b₁ b₃ (u1Upper b₁ c₂ + η₁)
    let c := hierGateAssign c₂ c₄ (u2Lower a₃ d₄ - η₂)
    let d := hierGateAssign d₂ d₄ (u2Upper b₃ c₄ + η₂)
    let ε : EMLLeaf hierarchicalTree → ℝ := fun _ ↦ 0
    let η := hierGateAssign η₁ η₂ η₃
    IsCompact D ∧
      IsRealAdmissible hierarchicalTree D ∧
      (∀ q : EMLInternalNode hierarchicalTree, 0 < c q) ∧
      (∀ q : EMLInternalNode hierarchicalTree,
        nodeEval (leftChild q) '' D ⊆
          Set.Icc (a q + errorBudget b c ε η (leftChild q))
            (b q - errorBudget b c ε η (leftChild q))) ∧
      (∀ q : EMLInternalNode hierarchicalTree,
        nodeEval (rightChild q) '' D ⊆
          Set.Icc (c q + errorBudget b c ε η (rightChild q))
            (d q - errorBudget b c ε η (rightChild q))) ∧
      ((∑ i : EMLLeaf hierarchicalTree, pathSensitivity b c i.1 * ε i) +
        ∑ q : EMLInternalNode hierarchicalTree, pathSensitivity b c q.1 * η q =
          Real.exp (u1Upper b₁ c₂ + η₁) * η₁ + η₂ / (u2Lower a₃ d₄ - η₂) + η₃) ∧
      (∀ (Fhat : EMLNode hierarchicalTree → (Fin 4 → ℝ) → ℝ)
        (ξ : EMLInternalNode hierarchicalTree → (Fin 4 → ℝ) → ℝ),
        (∀ s ∈ D, ∀ i : EMLLeaf hierarchicalTree, |Fhat i.1 s - nodeEval i.1 s| ≤ ε i) →
        (∀ s ∈ D, ∀ q : EMLInternalNode hierarchicalTree,
          Fhat q.1 s = eml (Fhat (leftChild q) s) (Fhat (rightChild q) s) + ξ q s ∧
            |ξ q s| ≤ η q) →
        ∀ s ∈ D,
          (∀ q : EMLInternalNode hierarchicalTree,
            Fhat (leftChild q) s ∈ Set.Icc (a q) (b q) ∧
              Fhat (rightChild q) s ∈ Set.Icc (c q) (d q) ∧
              0 < Fhat (rightChild q) s) ∧
            |Fhat .root s - eval hierarchicalTree s| ≤
              Real.exp (u1Upper b₁ c₂ + η₁) * η₁ + η₂ / (u2Lower a₃ d₄ - η₂) + η₃) := by
  dsimp only
  set D := hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄
  set a := hierGateAssign a₁ a₃ (u1Lower a₁ d₂ - η₁)
  set b := hierGateAssign b₁ b₃ (u1Upper b₁ c₂ + η₁)
  set c := hierGateAssign c₂ c₄ (u2Lower a₃ d₄ - η₂)
  set d := hierGateAssign d₂ d₄ (u2Upper b₃ c₄ + η₂)
  set ε : EMLLeaf hierarchicalTree → ℝ := fun _ ↦ 0
  set η := hierGateAssign η₁ η₂ η₃
  have hq_cases : ∀ q : EMLInternalNode hierarchicalTree,
      q = hierLeftGate ∨ q = hierRightGate ∨ q = hierRootGate := by
    intro q
    have hmem : q ∈ ({hierLeftGate, hierRightGate, hierRootGate} : Finset _) := by
      rw [← univ_internalNode_hierarchicalTree]
      exact Finset.mem_univ q
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hD : IsCompact D := isCompact_hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄
  have hadm : IsRealAdmissible hierarchicalTree D :=
    hierarchicalTree_isRealAdmissible hc₂ hc₄ (lt_of_le_of_lt hη₂_nonneg hη₂)
  have hc_pos : ∀ q : EMLInternalNode hierarchicalTree, 0 < c q := by
    intro q
    rcases hq_cases q with rfl | rfl | rfl
    · simpa [c] using hc₂
    · simpa [c] using hc₄
    · simpa [c] using sub_pos.mpr hη₂
  have hleaf_LL : (leftChild hierLeftGate).isLeaf = true := by
    rw [leftChild_hierLeftGate]
    change (.left (.left .root) : EMLNode hierTreeRaw).isLeaf = true
    simp
  have hleaf_LR : (rightChild hierLeftGate).isLeaf = true := by
    rw [rightChild_hierLeftGate]
    change (.left (.right .root) : EMLNode hierTreeRaw).isLeaf = true
    simp
  have hleaf_RL : (leftChild hierRightGate).isLeaf = true := by
    rw [leftChild_hierRightGate]
    change (.right (.left .root) : EMLNode hierTreeRaw).isLeaf = true
    simp
  have hleaf_RR : (rightChild hierRightGate).isLeaf = true := by
    rw [rightChild_hierRightGate]
    change (.right (.right .root) : EMLNode hierTreeRaw).isLeaf = true
    simp
  have hbud_LL : errorBudget b c ε η (leftChild hierLeftGate) = 0 :=
    errorBudget_leaf b c ε η ⟨leftChild hierLeftGate, hleaf_LL⟩
  have hbud_LR : errorBudget b c ε η (rightChild hierLeftGate) = 0 :=
    errorBudget_leaf b c ε η ⟨rightChild hierLeftGate, hleaf_LR⟩
  have hbud_RL : errorBudget b c ε η (leftChild hierRightGate) = 0 :=
    errorBudget_leaf b c ε η ⟨leftChild hierRightGate, hleaf_RL⟩
  have hbud_RR : errorBudget b c ε η (rightChild hierRightGate) = 0 :=
    errorBudget_leaf b c ε η ⟨rightChild hierRightGate, hleaf_RR⟩
  have hbud_L : errorBudget b c ε η hierLeftGate.1 = η₁ := by
    rw [errorBudget_internal, hbud_LL, hbud_LR, mul_zero, mul_zero, zero_add, zero_add]
    simp [η]
  have hbud_R : errorBudget b c ε η hierRightGate.1 = η₂ := by
    rw [errorBudget_internal, hbud_RL, hbud_RR, mul_zero, mul_zero, zero_add, zero_add]
    simp [η]
  have hbufL : ∀ q : EMLInternalNode hierarchicalTree,
      nodeEval (leftChild q) '' D ⊆
        Set.Icc (a q + errorBudget b c ε η (leftChild q))
          (b q - errorBudget b c ε η (leftChild q)) := by
    rintro q _ ⟨s, hs, rfl⟩
    rcases hq_cases q with rfl | rfl | rfl
    · rw [nodeEval_leftChild_hierLeftGate, hbud_LL]
      simp [a, b, hs.1.1, hs.1.2]
    · rw [nodeEval_leftChild_hierRightGate, hbud_RL]
      simp [a, b, hs.2.2.1.1, hs.2.2.1.2]
    · rw [leftChild_hierRootGate, nodeEval_hierLeftGate, hbud_L]
      have hU₁ := (hierarchical_first_level_ranges hc₂ hc₄ hs).1
      simp only [a, b, hierGateAssign_root, sub_add_cancel, add_sub_cancel_right]
      exact hU₁
  have hbufR : ∀ q : EMLInternalNode hierarchicalTree,
      nodeEval (rightChild q) '' D ⊆
        Set.Icc (c q + errorBudget b c ε η (rightChild q))
          (d q - errorBudget b c ε η (rightChild q)) := by
    rintro q _ ⟨s, hs, rfl⟩
    rcases hq_cases q with rfl | rfl | rfl
    · rw [nodeEval_rightChild_hierLeftGate, hbud_LR]
      simp [c, d, hs.2.1.1, hs.2.1.2]
    · rw [nodeEval_rightChild_hierRightGate, hbud_RR]
      simp [c, d, hs.2.2.2.1, hs.2.2.2.2]
    · rw [rightChild_hierRootGate, nodeEval_hierRightGate, hbud_R]
      have hU₂ := (hierarchical_first_level_ranges hc₂ hc₄ hs).2
      simp only [c, d, hierGateAssign_root, sub_add_cancel, add_sub_cancel_right]
      exact hU₂
  have hpath_L : pathSensitivity b c hierLeftGate.1 = Real.exp (u1Upper b₁ c₂ + η₁) := by
    change pathSensitivity (fun q : EMLInternalNode hierTreeRaw ↦ b q)
      (fun q : EMLInternalNode hierTreeRaw ↦ c q) (.left .root) = Real.exp (u1Upper b₁ c₂ + η₁)
    rw [pathSensitivity_left, pathSensitivity_root, mul_one, leftSensitivity_def]
    exact congrArg Real.exp (hierGateAssign_root b₁ b₃ (u1Upper b₁ c₂ + η₁))
  have hpath_R : pathSensitivity b c hierRightGate.1 = (u2Lower a₃ d₄ - η₂)⁻¹ := by
    change pathSensitivity (fun q : EMLInternalNode hierTreeRaw ↦ b q)
      (fun q : EMLInternalNode hierTreeRaw ↦ c q) (.right .root) = (u2Lower a₃ d₄ - η₂)⁻¹
    rw [pathSensitivity_right, pathSensitivity_root, mul_one, rightSensitivity_def]
    exact congrArg Inv.inv (hierGateAssign_root c₂ c₄ (u2Lower a₃ d₄ - η₂))
  have hpath_root : pathSensitivity b c hierRootGate.1 = 1 := by
    rw [hierRootGate_def, pathSensitivity_root]
  have hsum_eq :
      (∑ i : EMLLeaf hierarchicalTree, pathSensitivity b c i.1 * ε i) +
        ∑ q : EMLInternalNode hierarchicalTree, pathSensitivity b c q.1 * η q =
          Real.exp (u1Upper b₁ c₂ + η₁) * η₁ + η₂ / (u2Lower a₃ d₄ - η₂) + η₃ := by
    have hleaf_zero : (∑ i : EMLLeaf hierarchicalTree, pathSensitivity b c i.1 * ε i) = 0 := by
      simp [ε]
    rw [hleaf_zero, zero_add, univ_internalNode_hierarchicalTree]
    have h1 : hierLeftGate ∉ ({hierRightGate, hierRootGate} : Finset _) := by
      simp [hierLeftGate_ne_hierRightGate, hierRootGate_ne_hierLeftGate.symm]
    have h2 : hierRightGate ∉ ({hierRootGate} : Finset _) := by
      simp [hierRootGate_ne_hierRightGate.symm]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      hpath_L, hpath_R, hpath_root]
    simp only [η, hierGateAssign_left, hierGateAssign_right, hierGateAssign_root, one_mul]
    rw [div_eq_inv_mul]
    ring
  refine ⟨hD, hadm, hc_pos, hbufL, hbufR, hsum_eq, ?_⟩
  intro Fhat ξ hleaf hint s hs
  obtain ⟨hrect, _, hroot⟩ :=
    thm_path_bound hierarchicalTree a b c d hc_pos ε η Fhat ξ hleaf hint hbufL hbufR s hs
  rw [hsum_eq] at hroot
  exact ⟨hrect, hroot⟩

/-! ### Gaussian quantile tolerances and conditioned peak-power guarantees -/

/-- Inverse standard Gaussian upper tail function $Q^{-1}(p) = -\Phi^{-1}(p)$ for $p \in (0, 1)$. -/
def gaussianQInv (p : ℝ) : ℝ :=
  -(gaussianReal 0 1).quantile p

/-- Definitional unfolding of `gaussianQInv`. -/
theorem gaussianQInv_def (p : ℝ) : gaussianQInv p = -(gaussianReal 0 1).quantile p := rfl

/-- Right-inverse identity $Q(Q^{-1}(p)) = p$ on $p \in (0, 1)$. -/
theorem gaussianQ_gaussianQInv {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ProbabilityTheory.gaussianQ (gaussianQInv p) = p := by
  rw [gaussianQInv_def]
  exact gaussianQ_neg_quantile_gaussianReal hp

/-- Left-inverse identity $Q^{-1}(Q(x)) = x$ for every $x \in \mathbb{R}$. -/
theorem gaussianQInv_gaussianQ (x : ℝ) :
    gaussianQInv (ProbabilityTheory.gaussianQ x) = x := by
  have hp : ProbabilityTheory.gaussianQ x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨gaussianQ_pos x, gaussianQ_lt_one x⟩
  exact strictAnti_gaussianQ.injective (gaussianQ_gaussianQInv hp)

/-- Strict positivity $Q^{-1}(p) > 0$ for every tail level $p \in (0, 1 / 2)$. -/
theorem gaussianQInv_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2)) :
    0 < gaussianQInv p := by
  rw [gaussianQInv_def]
  exact neg_pos.mpr (quantile_gaussianReal_zero_one_lt_zero hp)

/-- Quantile-calibrated local error tolerance
$\eta_q = \frac{\sigma_q}{A_q} Q^{-1}(\kappa_q / 2)$ for failure probability
$\kappa_q \in (0, 1)$. -/
def hierQuantileTol (σ A κ : ℝ) : ℝ :=
  (σ / A) * gaussianQInv (κ / 2)

/-- Definitional unfolding of `hierQuantileTol`. -/
theorem hierQuantileTol_def (σ A κ : ℝ) :
    hierQuantileTol σ A κ = (σ / A) * gaussianQInv (κ / 2) := rfl

/-- Strict positivity of `hierQuantileTol σ A κ` for $\sigma > 0$, $A > 0$, and
$\kappa \in (0, 1)$. -/
theorem hierQuantileTol_pos {σ A κ : ℝ} (hσ : 0 < σ) (hA : 0 < A) (hκ : κ ∈ Set.Ioo 0 1) :
    0 < hierQuantileTol σ A κ := by
  rw [hierQuantileTol_def]
  have hκ2 : κ / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  exact mul_pos (div_pos hσ hA) (gaussianQInv_pos hκ2)

/-- Three-term union-bound inequality $\prod_{q=1}^3 (1 - \kappa_q) \ge 1 - \sum_{q=1}^3 \kappa_q$
for $\kappa_1, \kappa_2, \kappa_3 \in [0, 1]$. -/
theorem one_sub_mul_three_ge_one_sub_sum {κ₁ κ₂ κ₃ : ℝ}
    (h₁ : κ₁ ∈ Set.Icc 0 1) (h₂ : κ₂ ∈ Set.Icc 0 1) (h₃ : κ₃ ∈ Set.Icc 0 1) :
    1 - (κ₁ + κ₂ + κ₃) ≤ (1 - κ₁) * (1 - κ₂) * (1 - κ₃) := by
  have h12 : 0 ≤ κ₁ * κ₂ * (1 - κ₃) := mul_nonneg (mul_nonneg h₁.1 h₂.1) (sub_nonneg.mpr h₃.2)
  have h13 : 0 ≤ κ₁ * κ₃ := mul_nonneg h₁.1 h₃.1
  have h23 : 0 ≤ κ₂ * κ₃ := mul_nonneg h₂.1 h₃.1
  linarith [show (1 - κ₁) * (1 - κ₂) * (1 - κ₃) =
    1 - (κ₁ + κ₂ + κ₃) + κ₁ * κ₂ * (1 - κ₃) + κ₁ * κ₃ + κ₂ * κ₃ by ring]

/-- High-probability AWGN error and positivity bound for the four-terminal hierarchical EML tree
under quantile-calibrated local tolerances $\eta_q = (\sigma_q / A_q) Q^{-1}(\kappa_q / 2)$ and
mutually independent Gaussian gate errors $\xi_q \sim \mathcal{N}(0, \sigma_q^2 / A_q^2)$. -/
theorem hierarchical_hp_awgn_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ : ℝ} (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    {s : Fin 4 → ℝ} (hs : s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄)
    {κ σ A : Fin 3 → ℝ}
    (hκ : ∀ q : Fin 3, κ q ∈ Set.Ioo 0 1)
    (hσ : ∀ q : Fin 3, 0 < σ q)
    (hA : ∀ q : Fin 3, 0 < A q)
    (hη₂ : hierQuantileTol (σ 1) (A 1) (κ 1) < u2Lower a₃ d₄)
    (ξ : Fin 3 → Ω → ℝ)
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ q : Fin 3, HasLaw (ξ q) (gaussianReal 0 ⟨(σ q / A q) ^ 2, sq_nonneg _⟩) P) :
    let η : Fin 3 → ℝ := fun q ↦ hierQuantileTol (σ q) (A q) (κ q)
    (∀ q : Fin 3, P.real {ω | |ξ q ω| ≤ η q} = 1 - κ q) ∧
      ((1 - κ 0) * (1 - κ 1) * (1 - κ 2) ≤
        P.real {ω |
          |eml (eml (s 0) (s 1) + ξ 0 ω) (eml (s 2) (s 3) + ξ 1 ω) + ξ 2 ω -
            eval hierarchicalTree s| ≤
            Real.exp (u1Upper b₁ c₂ + η 0) * η 0 + η 1 / (u2Lower a₃ d₄ - η 1) + η 2 ∧
          0 < eml (s 2) (s 3) + ξ 1 ω}) ∧
      (1 - (κ 0 + κ 1 + κ 2) ≤ (1 - κ 0) * (1 - κ 1) * (1 - κ 2)) := by
  dsimp only
  let η : Fin 3 → ℝ := fun q ↦ hierQuantileTol (σ q) (A q) (κ q)
  have hprob_q : ∀ q : Fin 3, P.real {ω | |ξ q ω| ≤ η q} = 1 - κ q := by
    intro q
    let v : ℝ≥0 := ⟨(σ q / A q) ^ 2, sq_nonneg _⟩
    have hσA : 0 < σ q / A q := div_pos (hσ q) (hA q)
    have hv : 0 < v := NNReal.coe_pos.mp (sq_pos_of_pos hσA)
    have hη_pos : 0 < η q := hierQuantileTol_pos (hσ q) (hA q) (hκ q)
    have hlaw_q : HasLaw (ξ q) (gaussianReal 0 v) P := hξ_law q
    rw [hlaw_q.measureReal_eq (measurableSet_le continuous_abs.measurable measurable_const),
      gaussianReal_real_abs_le v hv hη_pos.le]
    have hsqrt : Real.sqrt (v : ℝ) = σ q / A q := by
      have hv_coe : (v : ℝ) = (σ q / A q) ^ 2 := rfl
      rw [hv_coe, Real.sqrt_sq hσA.le]
    have harg : η q / Real.sqrt (v : ℝ) = gaussianQInv (κ q / 2) := by
      dsimp only [η]
      rw [hsqrt, hierQuantileTol_def]
      exact mul_div_cancel_left₀ _ hσA.ne'
    have hκ2 : κ q / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [(hκ q).1], by linarith [(hκ q).2]⟩
    rw [harg, gaussianQ_gaussianQInv hκ2]
    ring
  let E_good : Set Ω := ⋂ q : Fin 3, {ω | |ξ q ω| ≤ η q}
  have hmeas_q : ∀ q : Fin 3,
      MeasurableSet[MeasurableSpace.comap (ξ q) inferInstance] {ω | |ξ q ω| ≤ η q} :=
    fun q ↦ ⟨{x : ℝ | |x| ≤ η q},
      measurableSet_le continuous_abs.measurable measurable_const, rfl⟩
  have hE_real : P.real E_good = (1 - κ 0) * (1 - κ 1) * (1 - κ 2) := by
    rw [measureReal_def, hξ_indep.meas_iInter hmeas_q, ENNReal.toReal_prod, Fin.prod_univ_three]
    simp_rw [← measureReal_def, hprob_q]
  have hsub : E_good ⊆
      {ω |
        |eml (eml (s 0) (s 1) + ξ 0 ω) (eml (s 2) (s 3) + ξ 1 ω) + ξ 2 ω -
          eval hierarchicalTree s| ≤
          Real.exp (u1Upper b₁ c₂ + η 0) * η 0 + η 1 / (u2Lower a₃ d₄ - η 1) + η 2 ∧
        0 < eml (s 2) (s 3) + ξ 1 ω} := by
    intro ω hω
    have h0 : |ξ 0 ω| ≤ η 0 := Set.mem_iInter.mp hω 0
    have h1 : |ξ 1 ω| ≤ η 1 := Set.mem_iInter.mp hω 1
    have h2 : |ξ 2 ω| ≤ η 2 := Set.mem_iInter.mp hω 2
    obtain ⟨hpos, _, _, herr⟩ := prop_hierarchical_example hc₂ hc₄ hs h0 h1 h2 hη₂
    exact ⟨herr, hpos⟩
  refine ⟨hprob_q, ?_, ?_⟩
  · rw [← hE_real]
    exact measureReal_mono hsub (measure_ne_top P _)
  · exact one_sub_mul_three_ge_one_sub_sum
      (Set.Ioo_subset_Icc_self (hκ 0))
      (Set.Ioo_subset_Icc_self (hκ 1))
      (Set.Ioo_subset_Icc_self (hκ 2))

private lemma enlarged_root_intervals {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ ξ₁ ξ₂ η₁ η₂ : ℝ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    {s : Fin 4 → ℝ} (hs : s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄)
    (hξ₁ : |ξ₁| ≤ η₁) (hξ₂ : |ξ₂| ≤ η₂) (hη₂ : η₂ < u2Lower a₃ d₄) :
    u1Lower a₁ d₂ - η₁ ≤ u1Upper b₁ c₂ + η₁ ∧
      0 < u2Lower a₃ d₄ - η₂ ∧
      u2Lower a₃ d₄ - η₂ ≤ u2Upper b₃ c₄ + η₂ ∧
      eml (s 0) (s 1) + ξ₁ ∈ Set.Icc (u1Lower a₁ d₂ - η₁) (u1Upper b₁ c₂ + η₁) ∧
      eml (s 2) (s 3) + ξ₂ ∈ Set.Icc (u2Lower a₃ d₄ - η₂) (u2Upper b₃ c₄ + η₂) := by
  obtain ⟨hU₁, hU₂⟩ := hierarchical_first_level_ranges hc₂ hc₄ hs
  have hη₁_nonneg : 0 ≤ η₁ := (abs_nonneg ξ₁).trans hξ₁
  have hη₂_nonneg : 0 ≤ η₂ := (abs_nonneg ξ₂).trans hξ₂
  obtain ⟨hξ₁_lo, hξ₁_hi⟩ := abs_le.mp hξ₁
  obtain ⟨hξ₂_lo, hξ₂_hi⟩ := abs_le.mp hξ₂
  refine ⟨by linarith [hU₁.1, hU₁.2], sub_pos.mpr hη₂, by linarith [hU₂.1, hU₂.2],
    ⟨by linarith [hU₁.1], by linarith [hU₁.2]⟩,
    ⟨by linarith [hU₂.1], by linarith [hU₂.2]⟩⟩

/-- Conditioned AWGN peak-power guarantee at the fusion-center root gate on the bounded-error
event $|\xi_1| \le \eta_1 \wedge |\xi_2| \le \eta_2$ ($\eta_2 < \underline{u}_2$). -/
theorem hierarchical_conditioned_peak_power_awgn
    {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ ξ₁ ξ₂ η₁ η₂ P_L3 P_R3 A₃ : ℝ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    {s : Fin 4 → ℝ} (hs : s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄)
    (hξ₁ : |ξ₁| ≤ η₁) (hξ₂ : |ξ₂| ≤ η₂) (hη₂ : η₂ < u2Lower a₃ d₄)
    (hPL₃ : 0 < P_L3) (hPR₃ : 0 < P_R3) (hA₃ : 0 < A₃)
    (hA₃_le : ENNReal.ofReal A₃ ≤
      awgnMaxScaling P_L3 P_R3 (u1Upper b₁ c₂ + η₁)
        (intervalLogBound (u2Lower a₃ d₄ - η₂) (u2Upper b₃ c₄ + η₂))) :
    let Uhat₁ := eml (s 0) (s 1) + ξ₁
    let Uhat₂ := eml (s 2) (s 3) + ξ₂
    awgnTxLeft A₃ Uhat₁ ^ 2 ≤ P_L3 ∧ awgnTxRight A₃ Uhat₂ ^ 2 ≤ P_R3 := by
  dsimp only
  obtain ⟨h1_le, hc_pos, h2_le, hUhat₁, hUhat₂⟩ :=
    enlarged_root_intervals hc₂ hc₄ hs hξ₁ hξ₂ hη₂
  exact fact_awgn_gate_feasible h1_le hc_pos h2_le hPL₃ hPR₃ hA₃ hA₃_le _ hUhat₁ _ hUhat₂

/-- Conditioned coherent flat-fading peak-power guarantee at the fusion-center root gate on the
bounded-error event $|\xi_1| \le \eta_1 \wedge |\xi_2| \le \eta_2$ ($\eta_2 < \underline{u}_2$)
when channel inversion is feasible ($h_{\mathrm{L}, 3}, h_{\mathrm{R}, 3} \ne 0$). -/
theorem hierarchical_conditioned_peak_power_fading
    {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ ξ₁ ξ₂ η₁ η₂ P_L3 P_R3 A₃ : ℝ} {h_L3 h_R3 : ℂ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    {s : Fin 4 → ℝ} (hs : s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄)
    (hξ₁ : |ξ₁| ≤ η₁) (hξ₂ : |ξ₂| ≤ η₂) (hη₂ : η₂ < u2Lower a₃ d₄)
    (hhL₃ : h_L3 ≠ 0) (hhR₃ : h_R3 ≠ 0)
    (hPL₃ : 0 < P_L3) (hPR₃ : 0 < P_R3) (hA₃ : 0 < A₃)
    (hA₃_le : ENNReal.ofReal A₃ ≤
      fadingMaxScaling P_L3 P_R3 (u1Upper b₁ c₂ + η₁)
        (intervalLogBound (u2Lower a₃ d₄ - η₂) (u2Upper b₃ c₄ + η₂)) h_L3 h_R3) :
    let Uhat₁ := eml (s 0) (s 1) + ξ₁
    let Uhat₂ := eml (s 2) (s 3) + ξ₂
    ‖fadingTxLeft A₃ Uhat₁ h_L3‖ ^ 2 ≤ P_L3 ∧ ‖fadingTxRight A₃ Uhat₂ h_R3‖ ^ 2 ≤ P_R3 := by
  dsimp only
  obtain ⟨h1_le, hc_pos, h2_le, hUhat₁, hUhat₂⟩ :=
    enlarged_root_intervals hc₂ hc₄ hs hξ₁ hξ₂ hη₂
  exact (fact_fading_gate_feasible hhL₃ hhR₃ h1_le hc_pos h2_le hPL₃ hPR₃ hA₃).1
    hA₃_le _ hUhat₁ _ hUhat₂

/-- Conditioned AWGN and coherent flat-fading peak-power guarantees at the fusion-center root
gate on the bounded-error event $|\xi_1| \le \eta_1 \wedge |\xi_2| \le \eta_2$
($\eta_2 < \underline{u}_2$). -/
theorem hierarchical_conditioned_peak_power
    {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ ξ₁ ξ₂ η₁ η₂ P_L3 P_R3 A₃ : ℝ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    {s : Fin 4 → ℝ} (hs : s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄)
    (hξ₁ : |ξ₁| ≤ η₁) (hξ₂ : |ξ₂| ≤ η₂) (hη₂ : η₂ < u2Lower a₃ d₄)
    (hPL₃ : 0 < P_L3) (hPR₃ : 0 < P_R3) (hA₃ : 0 < A₃) :
    let Uhat₁ := eml (s 0) (s 1) + ξ₁
    let Uhat₂ := eml (s 2) (s 3) + ξ₂
    (ENNReal.ofReal A₃ ≤
        awgnMaxScaling P_L3 P_R3 (u1Upper b₁ c₂ + η₁)
          (intervalLogBound (u2Lower a₃ d₄ - η₂) (u2Upper b₃ c₄ + η₂)) →
      awgnTxLeft A₃ Uhat₁ ^ 2 ≤ P_L3 ∧ awgnTxRight A₃ Uhat₂ ^ 2 ≤ P_R3) ∧
    (∀ h_L3 h_R3 : ℂ, h_L3 ≠ 0 → h_R3 ≠ 0 →
      ENNReal.ofReal A₃ ≤
        fadingMaxScaling P_L3 P_R3 (u1Upper b₁ c₂ + η₁)
          (intervalLogBound (u2Lower a₃ d₄ - η₂) (u2Upper b₃ c₄ + η₂)) h_L3 h_R3 →
      ‖fadingTxLeft A₃ Uhat₁ h_L3‖ ^ 2 ≤ P_L3 ∧ ‖fadingTxRight A₃ Uhat₂ h_R3‖ ^ 2 ≤ P_R3) :=
  ⟨fun hA₃_le ↦ hierarchical_conditioned_peak_power_awgn hc₂ hc₄ hs hξ₁ hξ₂ hη₂
      hPL₃ hPR₃ hA₃ hA₃_le,
    fun _ _ hhL₃ hhR₃ hA₃_le ↦ hierarchical_conditioned_peak_power_fading hc₂ hc₄ hs hξ₁ hξ₂ hη₂
      hhL₃ hhR₃ hPL₃ hPR₃ hA₃ hA₃_le⟩

/-- Under coherent flat fading with nonzero channel coefficients $h_{\mathrm{L}, q},
h_{\mathrm{R}, q} \ne 0$, channel-inversion peak-power feasibility
$0 < A_q \le A_{q,\max}^{\mathrm{fad}}$, and bounded noise $|\Re\{Z_q\} / A_q| \le \eta_q$
($\eta_2 < \underline{u}_2$), the three-gate fading estimate satisfies the end-to-end error
bound, logarithm-argument positivity, and all node-wise peak-power constraints. -/
theorem hierarchical_fading_conditioned_bound
    {a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄ η₁ η₂ η₃ : ℝ}
    {P_L1 P_R1 A₁ P_L2 P_R2 A₂ P_L3 P_R3 A₃ : ℝ}
    {h_L1 h_R1 Z₁ h_L2 h_R2 Z₂ h_L3 h_R3 Z₃ : ℂ}
    (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    {s : Fin 4 → ℝ} (hs : s ∈ hierarchicalDomain a₁ b₁ c₂ d₂ a₃ b₃ c₄ d₄)
    (hhL₁ : h_L1 ≠ 0) (hhR₁ : h_R1 ≠ 0) (hhL₂ : h_L2 ≠ 0) (hhR₂ : h_R2 ≠ 0)
    (hhL₃ : h_L3 ≠ 0) (hhR₃ : h_R3 ≠ 0)
    (hPL₁ : 0 < P_L1) (hPR₁ : 0 < P_R1) (hA₁ : 0 < A₁)
    (hPL₂ : 0 < P_L2) (hPR₂ : 0 < P_R2) (hA₂ : 0 < A₂)
    (hPL₃ : 0 < P_L3) (hPR₃ : 0 < P_R3) (hA₃ : 0 < A₃)
    (hA₁_le : ENNReal.ofReal A₁ ≤
      fadingMaxScaling P_L1 P_R1 b₁ (intervalLogBound c₂ d₂) h_L1 h_R1)
    (hA₂_le : ENNReal.ofReal A₂ ≤
      fadingMaxScaling P_L2 P_R2 b₃ (intervalLogBound c₄ d₄) h_L2 h_R2)
    (hA₃_le : ENNReal.ofReal A₃ ≤
      fadingMaxScaling P_L3 P_R3 (u1Upper b₁ c₂ + η₁)
        (intervalLogBound (u2Lower a₃ d₄ - η₂) (u2Upper b₃ c₄ + η₂)) h_L3 h_R3)
    (hZ₁ : |Z₁.re / A₁| ≤ η₁) (hZ₂ : |Z₂.re / A₂| ≤ η₂) (hZ₃ : |Z₃.re / A₃| ≤ η₃)
    (hη₂ : η₂ < u2Lower a₃ d₄) :
    let Uhat₁ := fadingEstimate A₁ (fadingChannelOut A₁ (s 0) (s 1) h_L1 h_R1 Z₁)
    let Uhat₂ := fadingEstimate A₂ (fadingChannelOut A₂ (s 2) (s 3) h_L2 h_R2 Z₂)
    let Fhat := fadingEstimate A₃ (fadingChannelOut A₃ Uhat₁ Uhat₂ h_L3 h_R3 Z₃)
    0 < Uhat₂ ∧
      |Fhat - eval hierarchicalTree s| ≤
        Real.exp (u1Upper b₁ c₂ + η₁) * η₁ + η₂ / (u2Lower a₃ d₄ - η₂) + η₃ ∧
      (‖fadingTxLeft A₁ (s 0) h_L1‖ ^ 2 ≤ P_L1 ∧ ‖fadingTxRight A₁ (s 1) h_R1‖ ^ 2 ≤ P_R1) ∧
      (‖fadingTxLeft A₂ (s 2) h_L2‖ ^ 2 ≤ P_L2 ∧ ‖fadingTxRight A₂ (s 3) h_R2‖ ^ 2 ≤ P_R2) ∧
      (‖fadingTxLeft A₃ Uhat₁ h_L3‖ ^ 2 ≤ P_L3 ∧ ‖fadingTxRight A₃ Uhat₂ h_R3‖ ^ 2 ≤ P_R3) := by
  dsimp only
  have hU₁_eq : fadingEstimate A₁ (fadingChannelOut A₁ (s 0) (s 1) h_L1 h_R1 Z₁) =
      eml (s 0) (s 1) + Z₁.re / A₁ := fadingEstimate_channelOut_eq hhL₁ hhR₁ hA₁ Z₁
  have hU₂_eq : fadingEstimate A₂ (fadingChannelOut A₂ (s 2) (s 3) h_L2 h_R2 Z₂) =
      eml (s 2) (s 3) + Z₂.re / A₂ := fadingEstimate_channelOut_eq hhL₂ hhR₂ hA₂ Z₂
  have hF_eq :
      fadingEstimate A₃
          (fadingChannelOut A₃
            (fadingEstimate A₁ (fadingChannelOut A₁ (s 0) (s 1) h_L1 h_R1 Z₁))
            (fadingEstimate A₂ (fadingChannelOut A₂ (s 2) (s 3) h_L2 h_R2 Z₂))
            h_L3 h_R3 Z₃) =
        eml (eml (s 0) (s 1) + Z₁.re / A₁) (eml (s 2) (s 3) + Z₂.re / A₂) + Z₃.re / A₃ := by
    rw [hU₁_eq, hU₂_eq, fadingEstimate_channelOut_eq hhL₃ hhR₃ hA₃ Z₃]
  obtain ⟨hpos, _, _, herr⟩ := prop_hierarchical_example hc₂ hc₄ hs hZ₁ hZ₂ hZ₃ hη₂
  have hpp1 := (fact_fading_gate_feasible hhL₁ hhR₁ (hs.1.1.trans hs.1.2) hc₂
    (hs.2.1.1.trans hs.2.1.2) hPL₁ hPR₁ hA₁).1 hA₁_le (s 0) hs.1 (s 1) hs.2.1
  have hpp2 := (fact_fading_gate_feasible hhL₂ hhR₂ (hs.2.2.1.1.trans hs.2.2.1.2) hc₄
    (hs.2.2.2.1.trans hs.2.2.2.2) hPL₂ hPR₂ hA₂).1 hA₂_le (s 2) hs.2.2.1 (s 3) hs.2.2.2
  have hpp3 := hierarchical_conditioned_peak_power_fading hc₂ hc₄ hs hZ₁ hZ₂ hη₂
    hhL₃ hhR₃ hPL₃ hPR₃ hA₃ hA₃_le
  rw [hF_eq, hU₁_eq, hU₂_eq]
  exact ⟨hpos, herr, hpp1, hpp2, hpp3⟩

/-! ### Concrete product-Gaussian intended-domain non-vacuity witness -/

private lemma witness_numeric_bounds :
    0 < u2Lower 1 2 ∧
      (1 / 4 : ℝ) < u2Lower 1 2 ∧
      ENNReal.ofReal (1 / 4) ≤ awgnMaxScaling 1 1 1 (intervalLogBound 1 2) ∧
      ENNReal.ofReal (1 / 10) ≤ awgnMaxScaling 1 1 2 (intervalLogBound 1 2) ∧
      ENNReal.ofReal (1 / 30) ≤
        awgnMaxScaling 1 1 (u1Upper 1 1 + 1 / 4)
          (intervalLogBound (u2Lower 1 2 - 1 / 4) (u2Upper 2 1 + 1 / 4)) := by
  have hexp1_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp1_lt : Real.exp 1 < (2.8 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp1_lt_exact : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hexp2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hexp2_gt : (7.29 : ℝ) < Real.exp 2 := by nlinarith
  have hexp2_lt : Real.exp 2 < (7.84 : ℝ) := by nlinarith
  have hexp3_eq : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
  have hexp3_gt : (19.683 : ℝ) < Real.exp 3 := by nlinarith
  have hexp3_lt : Real.exp 3 < (22 : ℝ) := by nlinarith
  have hu2_gt : (2 : ℝ) < u2Lower 1 2 := by
    rw [u2Lower_def]
    linarith
  have hlog12 : intervalLogBound 1 2 = Real.log 2 := by
    rw [intervalLogBound_def, Real.log_one, abs_zero, abs_of_pos hlog2_pos]
    exact max_eq_right hlog2_pos.le
  have hgate1 :
      ENNReal.ofReal (1 / 4) ≤ awgnMaxScaling 1 1 1 (intervalLogBound 1 2) := by
    rw [ofReal_le_awgnMaxScaling_iff zero_lt_one zero_lt_one
      (intervalLogBound_nonneg 1 2) (by norm_num), Real.sqrt_one, hlog12]
    exact ⟨by linarith, by linarith⟩
  have hgate2 :
      ENNReal.ofReal (1 / 10) ≤ awgnMaxScaling 1 1 2 (intervalLogBound 1 2) := by
    rw [ofReal_le_awgnMaxScaling_iff zero_lt_one zero_lt_one
      (intervalLogBound_nonneg 1 2) (by norm_num), Real.sqrt_one, hlog12]
    exact ⟨by linarith, by linarith⟩
  set c_rt : ℝ := u2Lower 1 2 - 1 / 4
  set d_rt : ℝ := u2Upper 2 1 + 1 / 4
  have hc_gt1 : 1 < c_rt := by
    dsimp only [c_rt]
    linarith
  have hd_eq : d_rt = Real.exp 2 + 1 / 4 := by
    simp [d_rt, u2Upper_def]
  have hcd : c_rt ≤ d_rt := by
    have hle : u2Lower 1 2 ≤ u2Upper 2 1 := by
      rw [u2Lower_def, u2Upper_def, ← eml_def, ← eml_def]
      exact eml_mono_left_anti_right (by norm_num) zero_lt_one (by norm_num)
    dsimp only [c_rt, d_rt]
    linarith
  have hlog_rt : intervalLogBound c_rt d_rt = Real.log d_rt := by
    have hc_pos : 0 < c_rt := zero_lt_one.trans hc_gt1
    have hd_pos : 0 < d_rt := lt_of_lt_of_le hc_pos hcd
    rw [intervalLogBound_def, abs_of_pos (Real.log_pos hc_gt1),
      abs_of_pos (Real.log_pos (lt_of_lt_of_le hc_gt1 hcd))]
    exact max_eq_right (Real.log_le_log hc_pos hcd)
  have hlog_d_le3 : Real.log d_rt ≤ 3 := by
    have hd_pos : 0 < d_rt := lt_of_lt_of_le (zero_lt_one.trans hc_gt1) hcd
    rw [Real.log_le_iff_le_exp hd_pos, hd_eq]
    linarith
  have hexp_b_le : Real.exp (u1Upper 1 1 + 1 / 4) ≤ Real.exp 3 := by
    apply Real.exp_le_exp.mpr
    rw [u1Upper_def, Real.log_one, sub_zero]
    linarith
  have hgate3 :
      ENNReal.ofReal (1 / 30) ≤
        awgnMaxScaling 1 1 (u1Upper 1 1 + 1 / 4) (intervalLogBound c_rt d_rt) := by
    rw [ofReal_le_awgnMaxScaling_iff zero_lt_one zero_lt_one
      (intervalLogBound_nonneg c_rt d_rt) (by norm_num), Real.sqrt_one, hlog_rt]
    exact ⟨by linarith, by linarith⟩
  exact ⟨by linarith, by linarith, hgate1, hgate2, hgate3⟩

/-- Concrete product-Gaussian intended-domain non-vacuity witness on
$D = [0, 1] \times [1, 2] \times [1, 2] \times [1, 2] \subset \mathbb{R}^4$ and
$\Omega = \mathrm{Fin}\,3 \to \mathbb{R}$ equipped with the product Gaussian measure
$P = \bigotimes_{q=0}^2 \mathcal{N}(0, (\sigma_q / A_q)^2)$, simultaneously verifying
compactness of $D$, real-admissibility of `hierarchicalTree`, strict logarithm-positivity
margins $0 < \eta_1 < \underline{u}_2$, node-wise AWGN peak-power scaling feasibility on both
nominal and error-enlarged rectangles, mutual independence and Gaussian laws of the coordinate
noise projections $\xi_q(\omega) = \omega_q$, quantile-tolerance calibration
$\eta_q = \frac{\sigma_q}{A_q} Q^{-1}(\kappa_q / 2)$, and strictly positive probability for the
high-probability guarantees of `cor_hp_awgn_tree`, `hierarchical_hp_awgn_bound`, and
`prop_hierarchical_example`. -/
theorem hierarchicalExample_nonvacuous_witness :
    let D := hierarchicalDomain 0 1 1 2 1 2 1 2
    let P_L : Fin 3 → ℝ := fun _ ↦ 1
    let P_R : Fin 3 → ℝ := fun _ ↦ 1
    let σ : Fin 3 → ℝ := fun _ ↦ 1
    let η : Fin 3 → ℝ := fun _ ↦ 1 / 4
    let A : Fin 3 → ℝ := fun q ↦ match q with | 0 => 1 / 4 | 1 => 1 / 10 | 2 => 1 / 30
    let κ : Fin 3 → ℝ := fun q ↦ 2 * ProbabilityTheory.gaussianQ (A q * η q / σ q)
    let P : Measure (Fin 3 → ℝ) :=
      Measure.pi (fun q : Fin 3 ↦ gaussianReal 0 ⟨(σ q / A q) ^ 2, sq_nonneg _⟩)
    let ξ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun q ω ↦ ω q
    D.Nonempty ∧
      IsCompact D ∧
      IsRealAdmissible hierarchicalTree D ∧
      0 < u2Lower 1 2 ∧
      η 1 < u2Lower 1 2 ∧
      (∀ q : Fin 3, 0 < A q) ∧
      (∀ q : Fin 3, κ q ∈ Set.Ioo 0 1) ∧
      (∀ q : Fin 3, hierQuantileTol (σ q) (A q) (κ q) = η q) ∧
      ENNReal.ofReal (A 0) ≤ awgnMaxScaling (P_L 0) (P_R 0) 1 (intervalLogBound 1 2) ∧
      ENNReal.ofReal (A 1) ≤ awgnMaxScaling (P_L 1) (P_R 1) 2 (intervalLogBound 1 2) ∧
      ENNReal.ofReal (A 2) ≤
        awgnMaxScaling (P_L 2) (P_R 2) (u1Upper 1 1 + η 0)
          (intervalLogBound (u2Lower 1 2 - η 1) (u2Upper 2 1 + η 1)) ∧
      IsProbabilityMeasure P ∧
      iIndepFun ξ P ∧
      (∀ q : Fin 3, HasLaw (ξ q) (gaussianReal 0 ⟨(σ q / A q) ^ 2, sq_nonneg _⟩) P) ∧
      0 < (1 - κ 0) * (1 - κ 1) * (1 - κ 2) ∧
      (∀ s ∈ D,
        0 < P.real {ω |
          |eml (eml (s 0) (s 1) + ξ 0 ω) (eml (s 2) (s 3) + ξ 1 ω) + ξ 2 ω -
            eval hierarchicalTree s| ≤
            Real.exp (u1Upper 1 1 + η 0) * η 0 + η 1 / (u2Lower 1 2 - η 1) + η 2 ∧
          0 < eml (s 2) (s 3) + ξ 1 ω}) ∧
      (∀ s ∈ D,
        let a := hierGateAssign 0 1 (u1Lower 0 2 - η 0)
        let b := hierGateAssign 1 2 (u1Upper 1 1 + η 0)
        let c := hierGateAssign 1 1 (u2Lower 1 2 - η 1)
        let d := hierGateAssign 2 2 (u2Upper 2 1 + η 1)
        let ε : EMLLeaf hierarchicalTree → ℝ := fun _ ↦ 0
        let η_tree := hierGateAssign (η 0) (η 1) (η 2)
        let Fhat : EMLNode hierarchicalTree → (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ :=
          fun p s' ω ↦ runSchedule (fun i ↦ nodeEval i.1 s')
            (fun q u v ↦ eml u v + ξ (hierGateIndex q) ω) (postorder hierarchicalTree) p
        (∏ q : EMLInternalNode hierarchicalTree,
          (1 - 2 * ProbabilityTheory.gaussianQ
            (A (hierGateIndex q) * η_tree q / σ (hierGateIndex q)))) ≤
          P.real {ω |
            |Fhat .root s ω - eval hierarchicalTree s| ≤
              (∑ i : EMLLeaf hierarchicalTree, pathSensitivity b c i.1 * ε i) +
                ∑ q : EMLInternalNode hierarchicalTree, pathSensitivity b c q.1 * η_tree q ∧
            ∀ q : EMLInternalNode hierarchicalTree,
              Fhat (leftChild q) s ω ∈ Set.Icc (a q) (b q) ∧
                Fhat (rightChild q) s ω ∈ Set.Icc (c q) (d q) ∧
                0 < Fhat (rightChild q) s ω} ∧
        0 < P.real {ω |
          |Fhat .root s ω - eval hierarchicalTree s| ≤
            (∑ i : EMLLeaf hierarchicalTree, pathSensitivity b c i.1 * ε i) +
              ∑ q : EMLInternalNode hierarchicalTree, pathSensitivity b c q.1 * η_tree q ∧
          ∀ q : EMLInternalNode hierarchicalTree,
            Fhat (leftChild q) s ω ∈ Set.Icc (a q) (b q) ∧
              Fhat (rightChild q) s ω ∈ Set.Icc (c q) (d q) ∧
              0 < Fhat (rightChild q) s ω}) := by
  dsimp only
  set D := hierarchicalDomain 0 1 1 2 1 2 1 2
  set P_L : Fin 3 → ℝ := fun _ ↦ 1
  set P_R : Fin 3 → ℝ := fun _ ↦ 1
  set σ : Fin 3 → ℝ := fun _ ↦ 1
  set η : Fin 3 → ℝ := fun _ ↦ 1 / 4
  set A : Fin 3 → ℝ := fun q ↦ match q with | 0 => 1 / 4 | 1 => 1 / 10 | 2 => 1 / 30
  set κ : Fin 3 → ℝ := fun q ↦ 2 * ProbabilityTheory.gaussianQ (A q * η q / σ q)
  set P : Measure (Fin 3 → ℝ) :=
    Measure.pi (fun q : Fin 3 ↦ gaussianReal 0 ⟨(σ q / A q) ^ 2, sq_nonneg _⟩)
  set ξ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun q ω ↦ ω q
  obtain ⟨hu2_pos, hη1_lt, hgate0, hgate1, hgate2⟩ := witness_numeric_bounds
  have hD_ne : D.Nonempty :=
    ⟨mkFour 0 1 1 1, ⟨by norm_num [mkFour], by norm_num [mkFour],
      by norm_num [mkFour], by norm_num [mkFour]⟩⟩
  have hD_comp : IsCompact D := isCompact_hierarchicalDomain 0 1 1 2 1 2 1 2
  have hadm : IsRealAdmissible hierarchicalTree D :=
    hierarchicalTree_isRealAdmissible zero_lt_one zero_lt_one hu2_pos
  have hA_pos : ∀ q : Fin 3, 0 < A q := by
    intro q
    fin_cases q <;> norm_num [A]
  have hσ_pos : ∀ q : Fin 3, 0 < σ q := fun _ ↦ zero_lt_one
  have hη_pos : ∀ q : Fin 3, 0 < η q := fun _ ↦ by norm_num
  have hκ_mem : ∀ q : Fin 3, κ q ∈ Set.Ioo 0 1 := by
    intro q
    have hx_pos : 0 < A q * η q / σ q := div_pos (mul_pos (hA_pos q) (hη_pos q)) (hσ_pos q)
    refine ⟨mul_pos two_pos (gaussianQ_pos _), ?_⟩
    have hlt := strictAnti_gaussianQ hx_pos
    rw [gaussianQ_zero] at hlt
    dsimp only [κ]
    linarith
  have htol_eq : ∀ q : Fin 3, hierQuantileTol (σ q) (A q) (κ q) = η q := by
    intro q
    have hdiv : κ q / 2 = ProbabilityTheory.gaussianQ (A q * η q / σ q) := by
      dsimp only [κ]
      ring
    rw [hierQuantileTol_def, hdiv, gaussianQInv_gaussianQ]
    field_simp [(hA_pos q).ne', (hσ_pos q).ne']
  have : ∀ q : Fin 3, IsProbabilityMeasure (gaussianReal 0 ⟨(σ q / A q) ^ 2, sq_nonneg _⟩) :=
    fun q ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hξ_indep : iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hξ_law : ∀ q : Fin 3, HasLaw (ξ q) (gaussianReal 0 ⟨(σ q / A q) ^ 2, sq_nonneg _⟩) P :=
    fun q ↦ ⟨(measurable_pi_apply q).aemeasurable, (measurePreserving_eval _ q).map_eq⟩
  have hprod_pos : 0 < (1 - κ 0) * (1 - κ 1) * (1 - κ 2) := by
    have h0 : 0 < 1 - κ 0 := sub_pos.mpr (hκ_mem 0).2
    have h1 : 0 < 1 - κ 1 := sub_pos.mpr (hκ_mem 1).2
    have h2 : 0 < 1 - κ 2 := sub_pos.mpr (hκ_mem 2).2
    positivity
  have hη1_cal : hierQuantileTol (σ 1) (A 1) (κ 1) < u2Lower 1 2 := by
    rw [htol_eq 1]
    exact hη1_lt
  have hhp : ∀ s ∈ D,
      0 < P.real {ω |
        |eml (eml (s 0) (s 1) + ξ 0 ω) (eml (s 2) (s 3) + ξ 1 ω) + ξ 2 ω -
          eval hierarchicalTree s| ≤
          Real.exp (u1Upper 1 1 + η 0) * η 0 + η 1 / (u2Lower 1 2 - η 1) + η 2 ∧
        0 < eml (s 2) (s 3) + ξ 1 ω} := by
    intro s hs
    have hbound :=
      (@hierarchical_hp_awgn_bound _ _ P hP_prob _ _ _ _ _ _ _ _ zero_lt_one zero_lt_one
        s hs κ σ A hκ_mem hσ_pos hA_pos hη1_cal ξ hξ_indep hξ_law).2.1
    simp_rw [htol_eq] at hbound
    exact lt_of_lt_of_le hprod_pos hbound
  have htree : ∀ s ∈ D,
      let a := hierGateAssign 0 1 (u1Lower 0 2 - η 0)
      let b := hierGateAssign 1 2 (u1Upper 1 1 + η 0)
      let c := hierGateAssign 1 1 (u2Lower 1 2 - η 1)
      let d := hierGateAssign 2 2 (u2Upper 2 1 + η 1)
      let ε : EMLLeaf hierarchicalTree → ℝ := fun _ ↦ 0
      let η_tree := hierGateAssign (η 0) (η 1) (η 2)
      let Fhat : EMLNode hierarchicalTree → (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ :=
        fun p s' ω ↦ runSchedule (fun i ↦ nodeEval i.1 s')
          (fun q u v ↦ eml u v + ξ (hierGateIndex q) ω) (postorder hierarchicalTree) p
      (∏ q : EMLInternalNode hierarchicalTree,
        (1 - 2 * ProbabilityTheory.gaussianQ
          (A (hierGateIndex q) * η_tree q / σ (hierGateIndex q)))) ≤
        P.real {ω |
          |Fhat .root s ω - eval hierarchicalTree s| ≤
            (∑ i : EMLLeaf hierarchicalTree, pathSensitivity b c i.1 * ε i) +
              ∑ q : EMLInternalNode hierarchicalTree, pathSensitivity b c q.1 * η_tree q ∧
          ∀ q : EMLInternalNode hierarchicalTree,
            Fhat (leftChild q) s ω ∈ Set.Icc (a q) (b q) ∧
              Fhat (rightChild q) s ω ∈ Set.Icc (c q) (d q) ∧
              0 < Fhat (rightChild q) s ω} ∧
      0 < P.real {ω |
        |Fhat .root s ω - eval hierarchicalTree s| ≤
          (∑ i : EMLLeaf hierarchicalTree, pathSensitivity b c i.1 * ε i) +
            ∑ q : EMLInternalNode hierarchicalTree, pathSensitivity b c q.1 * η_tree q ∧
        ∀ q : EMLInternalNode hierarchicalTree,
          Fhat (leftChild q) s ω ∈ Set.Icc (a q) (b q) ∧
            Fhat (rightChild q) s ω ∈ Set.Icc (c q) (d q) ∧
            0 < Fhat (rightChild q) s ω} := by
    intro s hs
    dsimp only
    set a := hierGateAssign 0 1 (u1Lower 0 2 - η 0)
    set b := hierGateAssign 1 2 (u1Upper 1 1 + η 0)
    set c := hierGateAssign 1 1 (u2Lower 1 2 - η 1)
    set d := hierGateAssign 2 2 (u2Upper 2 1 + η 1)
    set ε : EMLLeaf hierarchicalTree → ℝ := fun _ ↦ 0
    set η_tree := hierGateAssign (η 0) (η 1) (η 2)
    set A_tree : EMLInternalNode hierarchicalTree → ℝ := fun q ↦ A (hierGateIndex q)
    set σ_tree : EMLInternalNode hierarchicalTree → ℝ := fun q ↦ σ (hierGateIndex q)
    set ξ_tree : EMLInternalNode hierarchicalTree → (Fin 3 → ℝ) → ℝ :=
      fun q ω ↦ ξ (hierGateIndex q) ω
    let Fhat : EMLNode hierarchicalTree → (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun p s' ω ↦ runSchedule (fun i ↦ nodeEval i.1 s')
        (fun q u v ↦ eml u v + ξ_tree q ω) (postorder hierarchicalTree) p
    obtain ⟨_, _, hc_tree, hbufL, hbufR, _, _⟩ :=
      prop_hierarchical_example_eq_path_bound zero_lt_one zero_lt_one (hη_pos 1).le hη1_lt
    have hη_tree_pos : ∀ q : EMLInternalNode hierarchicalTree, 0 < η_tree q := by
      intro q
      have hmem : q ∈ ({hierLeftGate, hierRightGate, hierRootGate} : Finset _) := by
        rw [← univ_internalNode_hierarchicalTree]
        exact Finset.mem_univ q
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · simpa [η_tree] using hη_pos 0
      · rcases Finset.mem_insert.mp hmem' with rfl | hmem''
        · simpa [η_tree] using hη_pos 1
        · rw [Finset.mem_singleton.mp hmem'']
          simpa [η_tree] using hη_pos 2
    have hσ_tree_pos : ∀ q : EMLInternalNode hierarchicalTree, 0 < σ_tree q :=
      fun q ↦ hσ_pos (hierGateIndex q)
    have hA_tree_pos : ∀ q : EMLInternalNode hierarchicalTree, 0 < A_tree q :=
      fun q ↦ hA_pos (hierGateIndex q)
    have hinj : Function.Injective hierGateIndex := by
      intro q₁ q₂ heq
      have hmem₁ : q₁ ∈ ({hierLeftGate, hierRightGate, hierRootGate} : Finset _) := by
        rw [← univ_internalNode_hierarchicalTree]
        exact Finset.mem_univ q₁
      have hmem₂ : q₂ ∈ ({hierLeftGate, hierRightGate, hierRootGate} : Finset _) := by
        rw [← univ_internalNode_hierarchicalTree]
        exact Finset.mem_univ q₂
      rcases Finset.mem_insert.mp hmem₁ with rfl | h1' <;>
        rcases Finset.mem_insert.mp hmem₂ with rfl | h2'
      · rfl
      · rcases Finset.mem_insert.mp h2' with rfl | h2''
        · simp at heq
        · rw [Finset.mem_singleton.mp h2''] at heq; simp at heq
      · rcases Finset.mem_insert.mp h1' with rfl | h1''
        · simp at heq
        · rw [Finset.mem_singleton.mp h1''] at heq; simp at heq
      · rcases Finset.mem_insert.mp h1' with rfl | h1'' <;>
          rcases Finset.mem_insert.mp h2' with rfl | h2''
        · rfl
        · rw [Finset.mem_singleton.mp h2''] at heq; simp at heq
        · rw [Finset.mem_singleton.mp h1''] at heq; simp at heq
        · rw [Finset.mem_singleton.mp h1'', Finset.mem_singleton.mp h2'']
    have hξ_tree_indep : iIndepFun ξ_tree P := hξ_indep.precomp hinj
    have hξ_tree_law : ∀ q : EMLInternalNode hierarchicalTree,
        HasLaw (ξ_tree q) (gaussianReal 0 ⟨(σ_tree q / A_tree q) ^ 2, sq_nonneg _⟩) P :=
      fun q ↦ hξ_law (hierGateIndex q)
    have hord := isAdmissibleOrder_postorder hierarchicalTree
    have hleaf : ∀ ω, ∀ i : EMLLeaf hierarchicalTree, |Fhat i.1 s ω - nodeEval i.1 s| ≤ ε i := by
      intro ω i
      have hrun := (runSchedule_eq_of_isAdmissibleOrder
        (fun j ↦ nodeEval j.1 s) (fun q u v ↦ eml u v + ξ_tree q ω) hord).1 i
      change |runSchedule (fun j ↦ nodeEval j.1 s)
        (fun q u v ↦ eml u v + ξ_tree q ω) (postorder hierarchicalTree) i.1 - nodeEval i.1 s| ≤ 0
      rw [hrun, sub_self, abs_zero]
    have hint : ∀ ω, ∀ q : EMLInternalNode hierarchicalTree,
        Fhat q.1 s ω = eml (Fhat (leftChild q) s ω) (Fhat (rightChild q) s ω) + ξ_tree q ω := by
      intro ω q
      exact (runSchedule_eq_of_isAdmissibleOrder
        (fun j ↦ nodeEval j.1 s) (fun q' u v ↦ eml u v + ξ_tree q' ω) hord).2 q
    have hcor := @cor_hp_awgn_tree _ hierarchicalTree D a b c d hc_tree
      ε η_tree σ_tree A_tree hη_tree_pos hσ_tree_pos hA_tree_pos _ _ P hP_prob ξ_tree
      hξ_tree_indep hξ_tree_law s hs Fhat hleaf hint hbufL hbufR
    have hprod_eq :
        (∏ q : EMLInternalNode hierarchicalTree,
          (1 - 2 * ProbabilityTheory.gaussianQ
            (A (hierGateIndex q) * η_tree q / σ (hierGateIndex q)))) =
          (1 - κ 0) * (1 - κ 1) * (1 - κ 2) := by
      rw [univ_internalNode_hierarchicalTree]
      have h1 : hierLeftGate ∉ ({hierRightGate, hierRootGate} : Finset _) := by
        simp [hierLeftGate_ne_hierRightGate, hierRootGate_ne_hierLeftGate.symm]
      have h2 : hierRightGate ∉ ({hierRootGate} : Finset _) := by
        simp [hierRootGate_ne_hierRightGate.symm]
      rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]
      simp [η_tree, κ]
      ring
    refine ⟨hcor, ?_⟩
    rw [hprod_eq] at hcor
    exact lt_of_lt_of_le hprod_pos hcor
  exact ⟨hD_ne, hD_comp, hadm, hu2_pos, hη1_lt, hA_pos, hκ_mem, htol_eq,
    hgate0, hgate1, hgate2, hP_prob, hξ_indep, hξ_law, hprod_pos, hhp, htree⟩

end Papers.arxiv_2607_16360
