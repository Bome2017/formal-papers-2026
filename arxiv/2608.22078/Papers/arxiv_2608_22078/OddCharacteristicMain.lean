module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dzmitry Badziahin, Volodymyr Pavlenkov,
   and Evgeniy Zorin, "Positive Logarithmic Hausdorff Measures of Exceptional Sets for the
   $p$-adic and $t$-adic Littlewood Conjectures", arXiv:2608.22078 (v1),
   https://arxiv.org/abs/2608.22078v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.LogarithmicHausdorff.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_22078.LaiSprangDescent

import Papers.arxiv_2608_22078.TAdicConditional

/-!
# Unconditional Logarithmic Hausdorff Measure of the $t$-adic Exceptional Set in Odd Characteristic

Formalizes the unconditional odd-characteristic logarithmic Hausdorff measure and dimension results
for the Lai–Sprang family $\mathcal{C}_q$ and the $t$-adic Littlewood exceptional set $E_q^{(t)}$
from Section 3.2 of Badziahin, Pavlenkov, and Zorin (`arXiv:2608.22078v1`). Over any finite field
$\mathbb{F}_q$ of odd cardinality $q$, the uniform Diophantine lower bound places $\mathcal{C}_q$
inside $\{\Theta \in \mathbb{I}_q : m_t(\Theta) \ge q^{-2(q-1)}\} \subseteq E_q^{(t)}$, disproving
the function-field $p(t)$-adic Littlewood conjecture unconditionally. Pushing the infinite product
of uniform parameter measures forward along $\mathbf{a} \mapsto \Lambda_{\mathbf{a}}$ yields the
Frostman lower bound $\mathcal{H}^{h_{A_q}}(\mathcal{C}_q) > 0$, dyadic covering yields
$\mathcal{H}^{h_{A_q}}(\mathcal{C}_q) \le (\log q)^{-A_q} < \infty$ and
$\dim_{\log}(\mathcal{C}_q) = A_q$, and inverse-shift similarity amplification yields
$\mathcal{H}^{h_A}(E_q^{(t)}) = \infty$ for all $0 < A \le A_q$,
$\dim_{\log}(E_q^{(t)}) \ge A_q$, and $|E_q^{(t)}| = \mathfrak{c}$.

## Main declarations

- `LaurentSeries.laiSprangFamily_subset_setOf_tAdicMark_ge`,
  `LaurentSeries.setOf_tAdicMark_ge_subset_tAdicExceptionalSet`,
  `LaurentSeries.laiSprangFamily_subset_tAdicExceptionalSet`,
  `LaurentSeries.nonempty_laiSprangFamily`,
  `LaurentSeries.nonempty_tAdicExceptionalSet_of_odd`,
  `LaurentSeries.not_functionFieldPadicLittlewoodConjecture`
- `LaurentSeries.laiSprangVecMeasure`, `LaurentSeries.isProbabilityMeasure_laiSprangVecMeasure`,
  `LaurentSeries.laiSprangVecMeasure_singleton`, `LaurentSeries.laiSprangMeasure`,
  `LaurentSeries.isCompact_laiSprangFamily`, `LaurentSeries.isClosed_laiSprangFamily`,
  `LaurentSeries.measurable_laiSprangSeries`, `LaurentSeries.isProbabilityMeasure_laiSprangMeasure`,
  `LaurentSeries.laiSprangMeasure_compl_laiSprangFamily`,
  `LaurentSeries.laiSprangMeasure_tAdicCylinder_le_inv_pow`,
  `LaurentSeries.laiSprangMeasure_tAdicCylinder_le`,
  `LaurentSeries.exists_frostman_bound_laiSprangFamily`,
  `LaurentSeries.gaugeHausdorffMeasure_laiSprangFamily_pos`
- `LaurentSeries.gaugeHausdorffContent_laiSprangFamily_le`,
  `LaurentSeries.gaugeHausdorffMeasure_laiSprangFamily_le`,
  `LaurentSeries.gaugeHausdorffMeasure_laiSprangFamily_lt_top`,
  `LaurentSeries.gaugeHausdorffMeasure_laiSprangFamily_pos_and_lt_top`,
  `LaurentSeries.logHausdorffDim_laiSprangFamily`,
  `LaurentSeries.cardinal_laiSprangFamily_eq_continuum`
- `LaurentSeries.gaugeHausdorffMeasure_laiSprangExp_tAdicExceptionalSet_eq_top`,
  `LaurentSeries.gaugeHausdorffMeasure_logGauge_tAdicExceptionalSet_eq_top_of_le`,
  `LaurentSeries.laiSprangExp_le_logHausdorffDim_tAdicExceptionalSet`,
  `LaurentSeries.cardinal_tAdicExceptionalSet_eq_continuum_of_odd`,
  `LaurentSeries.tAdicExceptionalSet_infinite_dim_continuum_of_odd`
- `LaurentSeries.tAdicExceptionalSet_zmod3_benchmark`,
  `LaurentSeries.tAdicExceptionalSet_zmod5_benchmark`

## Source correspondence

In `log_hausdorff_measure_Final.tex` (Section 3.2):
- `\label{thm:t-odd-strong}`, `\eqref{eq:family-exceptional}`:
  `LaurentSeries.laiSprangFamily_subset_setOf_tAdicMark_ge`,
  `LaurentSeries.setOf_tAdicMark_ge_subset_tAdicExceptionalSet`,
  `LaurentSeries.laiSprangFamily_subset_tAdicExceptionalSet`,
  `LaurentSeries.nonempty_laiSprangFamily`,
  `LaurentSeries.nonempty_tAdicExceptionalSet_of_odd`,
  `LaurentSeries.not_functionFieldPadicLittlewoodConjecture`.
- `\eqref{eq:parameter-cylinder-bound}`, `\eqref{eq:parameter-frostman}`,
  `\eqref{eq:critical-cover}`, `\eqref{eq:critical-family-measure}`:
  `LaurentSeries.laiSprangVecMeasure`, `LaurentSeries.laiSprangMeasure`,
  `LaurentSeries.isCompact_laiSprangFamily`, `LaurentSeries.isClosed_laiSprangFamily`,
  `LaurentSeries.measurable_laiSprangSeries`, `LaurentSeries.isProbabilityMeasure_laiSprangMeasure`,
  `LaurentSeries.laiSprangMeasure_compl_laiSprangFamily`,
  `LaurentSeries.laiSprangMeasure_tAdicCylinder_le_inv_pow`,
  `LaurentSeries.laiSprangMeasure_tAdicCylinder_le`,
  `LaurentSeries.exists_frostman_bound_laiSprangFamily`,
  `LaurentSeries.gaugeHausdorffMeasure_laiSprangFamily_pos`,
  `LaurentSeries.gaugeHausdorffContent_laiSprangFamily_le`,
  `LaurentSeries.gaugeHausdorffMeasure_laiSprangFamily_le`,
  `LaurentSeries.gaugeHausdorffMeasure_laiSprangFamily_lt_top`,
  `LaurentSeries.gaugeHausdorffMeasure_laiSprangFamily_pos_and_lt_top`,
  `LaurentSeries.logHausdorffDim_laiSprangFamily`,
  `LaurentSeries.cardinal_laiSprangFamily_eq_continuum`.
- `\eqref{eq:slow-variation-hA}`, `\eqref{eq:odd-infinite-measure}`, `\label{thm:t-odd-strong}`
  (dimension and infinite-measure conclusions, plus Section 3.2 remark on $q = 3, 5$):
  `LaurentSeries.gaugeHausdorffMeasure_laiSprangExp_tAdicExceptionalSet_eq_top`,
  `LaurentSeries.gaugeHausdorffMeasure_logGauge_tAdicExceptionalSet_eq_top_of_le`,
  `LaurentSeries.laiSprangExp_le_logHausdorffDim_tAdicExceptionalSet`,
  `LaurentSeries.cardinal_tAdicExceptionalSet_eq_continuum_of_odd`,
  `LaurentSeries.tAdicExceptionalSet_infinite_dim_continuum_of_odd`,
  `LaurentSeries.tAdicExceptionalSet_zmod3_benchmark`,
  `LaurentSeries.tAdicExceptionalSet_zmod5_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter PaperLib Set
open scoped Cardinal ENNReal NNReal Polynomial Topology

namespace LaurentSeries

/-! ### Diophantine inclusion of $\mathcal{C}_q$ into $E_q^{(t)}$ and unconditional nonemptiness -/

section DiophantineInclusion

/-- Over a finite field `Fq` of odd cardinality $q$, every element of the Lai–Sprang family
$\mathcal{C}_q$ satisfies $m_t(\Theta) \ge q^{-2(q - 1)}$. -/
theorem laiSprangFamily_subset_setOf_tAdicMark_ge {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    laiSprangFamily Fq ⊆
      {Θ : TAdicUnitBall Fq |
        (Fintype.card Fq : ℝ) ^ (-(2 * (Fintype.card Fq - 1) : ℤ)) ≤ tAdicMark Fq Θ} := by
  intro Θ hΘ
  obtain ⟨a, rfl⟩ := mem_laiSprangFamily_iff.mp hΘ
  exact zpow_neg_two_mul_card_sub_one_le_tAdicMark_laiSprangSeries hodd a

/-- Over any finite field `Fq`, the uniform superlevel set
$\{\Theta \in \mathbb{I}_q : m_t(\Theta) \ge q^{-2(q - 1)}\}$ is contained in the $t$-adic
Littlewood exceptional set $E_q^{(t)}$. -/
theorem setOf_tAdicMark_ge_subset_tAdicExceptionalSet {Fq : Type*} [Field Fq] [Fintype Fq] :
    {Θ : TAdicUnitBall Fq |
      (Fintype.card Fq : ℝ) ^ (-(2 * (Fintype.card Fq - 1) : ℤ)) ≤ tAdicMark Fq Θ} ⊆
    tAdicExceptionalSet Fq := by
  intro Θ hΘ
  have hq0 : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.card_pos
  exact mem_tAdicExceptionalSet_iff.mpr ((zpow_pos hq0 _).trans_le hΘ)

/-- Over a finite field `Fq` of odd cardinality, the Lai–Sprang family $\mathcal{C}_q$ is contained
in the $t$-adic Littlewood exceptional set $E_q^{(t)}$. -/
theorem laiSprangFamily_subset_tAdicExceptionalSet {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    laiSprangFamily Fq ⊆ tAdicExceptionalSet Fq :=
  (laiSprangFamily_subset_setOf_tAdicMark_ge hodd).trans
    setOf_tAdicMark_ge_subset_tAdicExceptionalSet

/-- Over any finite field `Fq`, the Lai–Sprang family $\mathcal{C}_q$ is nonempty. -/
theorem nonempty_laiSprangFamily (Fq : Type*) [Field Fq] [Fintype Fq] :
    (laiSprangFamily Fq).Nonempty :=
  ⟨laiSprangSeries Fq (fun _ _ ↦ 1), mem_laiSprangFamily_iff.mpr ⟨fun _ _ ↦ 1, rfl⟩⟩

/-- Over any finite field `Fq` of odd cardinality, the $t$-adic Littlewood exceptional set
$E_q^{(t)}$ is unconditionally nonempty. -/
theorem nonempty_tAdicExceptionalSet_of_odd {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    (tAdicExceptionalSet Fq).Nonempty :=
  (nonempty_laiSprangFamily Fq).mono (laiSprangFamily_subset_tAdicExceptionalSet hodd)

/-- Unconditional refutation of `FunctionFieldPadicLittlewoodConjecture`, witnessed at the
irreducible polynomial $t$ over $\mathbb{F}_3$. -/
theorem not_functionFieldPadicLittlewoodConjecture : ¬ FunctionFieldPadicLittlewoodConjecture := by
  intro hconj
  have hodd3 : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; decide
  obtain ⟨Θ, hΘ⟩ := nonempty_tAdicExceptionalSet_of_odd hodd3
  have hfail : ¬ SatisfiesTAdicLittlewood (Fintype.card (ZMod 3) : ℝ) Θ.series :=
    mem_tAdicExceptionalSet_iff_not_satisfiesTAdicLittlewood.mp hΘ
  exact hfail (satisfiesTAdicLittlewood_def _ _ |>.mpr <|
    functionFieldPadicLittlewoodConjecture_def.mp hconj (ZMod 3) Θ.series Polynomial.X
      Polynomial.irreducible_X)

end DiophantineInclusion

/-! ### Product probability measure $\nu$ on $\mathcal{C}_q$ and Frostman lower bound -/

/-- The uniform probability measure on a single dyadic parameter slice
`quadNonresidues Fq → Fqˣ` equipped with the discrete $\sigma$-algebra `⊤`. -/
noncomputable def laiSprangVecMeasure (Fq : Type*) [Field Fq] [Fintype Fq] :
    @MeasureTheory.Measure (quadNonresidues Fq → Fqˣ) ⊤ :=
  let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
  (Nat.card (quadNonresidues Fq → Fqˣ) : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.count

lemma laiSprangVecMeasure_def (Fq : Type*) [Field Fq] [Fintype Fq] :
    laiSprangVecMeasure Fq =
      let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
      (Nat.card (quadNonresidues Fq → Fqˣ) : ℝ≥0∞)⁻¹ • MeasureTheory.Measure.count := rfl

/-- Pushforward Borel measure $\nu$ on $\mathbb{I}_q$ of the infinite product of uniform slice
measures under the parametrization $\mathbf{a} \mapsto \Lambda_{\mathbf{a}}$. -/
noncomputable def laiSprangMeasure (Fq : Type*) [Field Fq] [Fintype Fq] :
    MeasureTheory.Measure (TAdicUnitBall Fq) :=
  let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
  (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ laiSprangVecMeasure Fq).map (laiSprangSeries Fq)

lemma laiSprangMeasure_def (Fq : Type*) [Field Fq] [Fintype Fq] :
    laiSprangMeasure Fq =
      let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
      (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ laiSprangVecMeasure Fq).map
        (laiSprangSeries Fq) := rfl

section ProductMeasureAndFrostman

private lemma one_lt_card_real' (Fq : Type*) [Field Fq] [Fintype Fq] :
    (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card

private lemma zero_lt_card_real' (Fq : Type*) [Field Fq] [Fintype Fq] :
    (0 : ℝ) < (Fintype.card Fq : ℝ) := zero_lt_one.trans (one_lt_card_real' Fq)

private lemma finite_quadNonresidues_arrow_units (Fq : Type*) [Field Fq] [Fintype Fq] :
    Finite (quadNonresidues Fq → Fqˣ) := by
  have _ : Finite Fqˣ := Finite.of_injective Units.val Units.val_injective
  infer_instance

private lemma nonempty_quadNonresidues_arrow_units (Fq : Type*) [Field Fq] [Fintype Fq] :
    Nonempty (quadNonresidues Fq → Fqˣ) := ⟨fun _ ↦ 1⟩

private lemma two_le_laiSprangBranchCount {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) : 2 ≤ laiSprangBranchCount Fq := by
  have hq3 := three_le_card_of_odd hodd
  have hd1 := one_le_halfCardSubOne hodd
  rw [laiSprangBranchCount_def]
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ halfCardSubOne Fq := Nat.pow_le_pow_right (by decide) hd1
    _ ≤ (Fintype.card Fq - 1) ^ halfCardSubOne Fq :=
        Nat.pow_le_pow_left (by omega) (halfCardSubOne Fq)

private lemma continuous_laiSprangSeries_discrete (Fq : Type*) [Field Fq] [Fintype Fq] :
    let _ : TopologicalSpace (quadNonresidues Fq → Fqˣ) := ⊥
    Continuous (laiSprangSeries Fq) := by
  let _ : TopologicalSpace (quadNonresidues Fq → Fqˣ) := ⊥
  have _ : DiscreteTopology (quadNonresidues Fq → Fqˣ) := ⟨rfl⟩
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := one_lt_card_real' Fq
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hq1)
  let S : Set (LaiSprangParams Fq) :=
    (Finset.range K : Set ℕ).pi fun k ↦ ({a k} : Set (quadNonresidues Fq → Fqˣ))
  have hS_open : IsOpen S := isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
  refine Filter.mem_of_superset (hS_open.mem_nhds fun _ _ ↦ rfl) fun a' ha' ↦ ?_
  rw [Set.mem_ofPred_eq]
  have hdist : dist (laiSprangSeries Fq a') (laiSprangSeries Fq a) ≤
      (Fintype.card Fq : ℝ) ^ (-(2 ^ K : ℤ)) :=
    dist_laiSprangSeries_le_of_eq_lt fun k hk ↦ ha' k (Finset.mem_range.mpr hk)
  have hzpow : (Fintype.card Fq : ℝ) ^ (-(2 ^ K : ℤ)) ≤ (Fintype.card Fq : ℝ)⁻¹ ^ K := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    have hlt : (K : ℤ) < (2 ^ K : ℤ) := by exact_mod_cast K.lt_two_pow_self
    exact (zpow_le_zpow_iff_right₀ hq1).mpr (by omega)
  exact (hdist.trans hzpow).trans_lt hK

/-- For any finite field `Fq`, `laiSprangVecMeasure Fq` is a probability measure on
`quadNonresidues Fq → Fqˣ`. -/
theorem isProbabilityMeasure_laiSprangVecMeasure (Fq : Type*) [Field Fq] [Fintype Fq] :
    @MeasureTheory.IsProbabilityMeasure (quadNonresidues Fq → Fqˣ) ⊤
      (laiSprangVecMeasure Fq) := by
  let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
  have _ : Finite (quadNonresidues Fq → Fqˣ) := finite_quadNonresidues_arrow_units Fq
  have _ : Nonempty (quadNonresidues Fq → Fqˣ) := nonempty_quadNonresidues_arrow_units Fq
  refine ⟨?_⟩
  rw [laiSprangVecMeasure_def, smul_apply, MeasureTheory.Measure.count_univ,
    ENat.card_eq_coe_natCard, ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- For odd `#Fq`, every singleton parameter vector has `laiSprangVecMeasure` equal to $B^{-1}$. -/
theorem laiSprangVecMeasure_singleton {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) (v : quadNonresidues Fq → Fqˣ) :
    laiSprangVecMeasure Fq {v} = (laiSprangBranchCount Fq : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
  have _ : DiscreteMeasurableSpace (quadNonresidues Fq → Fqˣ) := ⟨fun _ ↦ trivial⟩
  rw [laiSprangVecMeasure_def, smul_apply, MeasureTheory.Measure.count_singleton, smul_eq_mul,
    mul_one, natCard_quadNonresidues_arrow_units hodd]

/-- For any finite field `Fq`, the Lai–Sprang family $\mathcal{C}_q$ is compact in
$\mathbb{I}_q$. -/
theorem isCompact_laiSprangFamily (Fq : Type*) [Field Fq] [Fintype Fq] :
    IsCompact (laiSprangFamily Fq) := by
  have _ : Finite (quadNonresidues Fq → Fqˣ) := finite_quadNonresidues_arrow_units Fq
  let _ : TopologicalSpace (quadNonresidues Fq → Fqˣ) := ⊥
  have _ : DiscreteTopology (quadNonresidues Fq → Fqˣ) := ⟨rfl⟩
  have _ : CompactSpace (LaiSprangParams Fq) := Pi.compactSpace
  rw [laiSprangFamily_def]
  exact isCompact_range (continuous_laiSprangSeries_discrete Fq)

/-- For any finite field `Fq`, the Lai–Sprang family $\mathcal{C}_q$ is closed in $\mathbb{I}_q$. -/
theorem isClosed_laiSprangFamily (Fq : Type*) [Field Fq] [Fintype Fq] :
    IsClosed (laiSprangFamily Fq) :=
  (isCompact_laiSprangFamily Fq).isClosed

/-- The parametrization `laiSprangSeries Fq` is measurable from the product $\sigma$-algebra of
discrete slice $\sigma$-algebras to the Borel $\sigma$-algebra on `TAdicUnitBall Fq`. -/
theorem measurable_laiSprangSeries (Fq : Type*) [Field Fq] [Fintype Fq] :
    @Measurable (LaiSprangParams Fq) (TAdicUnitBall Fq)
      (@MeasurableSpace.pi ℕ _ fun _ ↦ ⊤) _ (laiSprangSeries Fq) := by
  have _ : Finite (quadNonresidues Fq → Fqˣ) := finite_quadNonresidues_arrow_units Fq
  let _ : TopologicalSpace (quadNonresidues Fq → Fqˣ) := ⊥
  have _ : DiscreteTopology (quadNonresidues Fq → Fqˣ) := ⟨rfl⟩
  let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
  have _ : DiscreteMeasurableSpace (quadNonresidues Fq → Fqˣ) := ⟨fun _ ↦ trivial⟩
  have _ : BorelSpace (quadNonresidues Fq → Fqˣ) := DiscreteMeasurableSpace.toBorelSpace
  have _ : SecondCountableTopology (quadNonresidues Fq → Fqˣ) := Finite.toSecondCountableTopology
  have _ : BorelSpace (LaiSprangParams Fq) := Pi.borelSpace
  exact (continuous_laiSprangSeries_discrete Fq).measurable

/-- For any finite field `Fq`, `laiSprangMeasure Fq` is a Borel probability measure on
$\mathbb{I}_q$. -/
theorem isProbabilityMeasure_laiSprangMeasure (Fq : Type*) [Field Fq] [Fintype Fq] :
    MeasureTheory.IsProbabilityMeasure (laiSprangMeasure Fq) := by
  let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
  have _ : MeasureTheory.IsProbabilityMeasure (laiSprangVecMeasure Fq) :=
    isProbabilityMeasure_laiSprangVecMeasure Fq
  rw [laiSprangMeasure_def]
  exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff
    (measurable_laiSprangSeries Fq).aemeasurable).mpr inferInstance

/-- The measure `laiSprangMeasure Fq` assigns mass zero to the complement of $\mathcal{C}_q$. -/
theorem laiSprangMeasure_compl_laiSprangFamily (Fq : Type*) [Field Fq] [Fintype Fq] :
    laiSprangMeasure Fq (laiSprangFamily Fq)ᶜ = 0 := by
  let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
  have hm : MeasurableSet (laiSprangFamily Fq)ᶜ :=
    (isClosed_laiSprangFamily Fq).isOpen_compl.measurableSet
  rw [laiSprangMeasure_def, MeasureTheory.Measure.map_apply (measurable_laiSprangSeries Fq) hm]
  have hempty : laiSprangSeries Fq ⁻¹' (laiSprangFamily Fq)ᶜ = ∅ := by
    ext a
    simp only [Set.mem_preimage, Set.mem_compl_iff, mem_laiSprangFamily_iff,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact ⟨a, rfl⟩
  rw [hempty, MeasureTheory.measure_empty]

/-- Dyadic-scale cylinder probability bound: if `#Fq` is odd and $(q - 2) 2^k \le N$ for all
$k < K$, then every length-$N$ cylinder has `laiSprangMeasure` at most $B^{-K}$. -/
theorem laiSprangMeasure_tAdicCylinder_le_inv_pow {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) {N K : ℕ}
    (hK : ∀ k < K, (Fintype.card Fq - 2) * 2 ^ k ≤ N) (w : Fin N → Fq) :
    laiSprangMeasure Fq (tAdicCylinder Fq w) ≤
      ((laiSprangBranchCount Fq : ℝ≥0∞) ^ K)⁻¹ := by
  let _ : MeasurableSpace (quadNonresidues Fq → Fqˣ) := ⊤
  have _ : MeasureTheory.IsProbabilityMeasure (laiSprangVecMeasure Fq) :=
    isProbabilityMeasure_laiSprangVecMeasure Fq
  rw [laiSprangMeasure_def,
    MeasureTheory.Measure.map_apply (measurable_laiSprangSeries Fq) (measurableSet_tAdicCylinder w)]
  set pre := laiSprangSeries Fq ⁻¹' tAdicCylinder Fq w
  rcases pre.eq_empty_or_nonempty with hemp | ⟨a₀, ha₀⟩
  · simp [hemp]
  · let box : Set (LaiSprangParams Fq) :=
      (Finset.range K : Set ℕ).pi fun k ↦ ({a₀ k} : Set (quadNonresidues Fq → Fqˣ))
    have hsub : pre ⊆ box := fun a ha k hk ↦
      laiSprangParams_eq_of_mem_tAdicCylinder hodd ha ha₀ (hK k (Finset.mem_range.mp hk))
    calc
      MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ laiSprangVecMeasure Fq) pre
          ≤ MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ laiSprangVecMeasure Fq) box :=
            MeasureTheory.measure_mono hsub
      _ = ∏ k ∈ Finset.range K, laiSprangVecMeasure Fq {a₀ k} :=
            MeasureTheory.Measure.infinitePi_pi _ fun _ _ ↦ trivial
      _ = ∏ _k ∈ Finset.range K, (laiSprangBranchCount Fq : ℝ≥0∞)⁻¹ :=
            Finset.prod_congr rfl fun k _ ↦ laiSprangVecMeasure_singleton hodd (a₀ k)
      _ = ((laiSprangBranchCount Fq : ℝ≥0∞) ^ K)⁻¹ := by
            rw [Finset.prod_const, Finset.card_range, ENNReal.inv_pow]

/-- Cylinder probability bound on $\mathcal{C}_q$: when `#Fq` is odd, every cylinder of positive
length $N \ge 1$ satisfies $\nu([w]) \le (2(q - 1))^{A_q} N^{-A_q}$. -/
theorem laiSprangMeasure_tAdicCylinder_le {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) {N : ℕ} (hN : 0 < N) (w : Fin N → Fq) :
    laiSprangMeasure Fq (tAdicCylinder Fq w) ≤
      ENNReal.ofReal (((2 * ((Fintype.card Fq : ℝ) - 1)) ^ laiSprangExp Fq) *
        (N : ℝ) ^ (-laiSprangExp Fq)) := by
  have _ : MeasureTheory.IsProbabilityMeasure (laiSprangMeasure Fq) :=
    isProbabilityMeasure_laiSprangMeasure Fq
  have hq3 : 3 ≤ Fintype.card Fq := three_le_card_of_odd hodd
  have hq_ge3 : (3 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast hq3
  set q : ℝ := (Fintype.card Fq : ℝ)
  set A : ℝ := laiSprangExp Fq
  have hA_pos : 0 < A := zero_lt_one.trans_le (one_le_laiSprangExp hodd)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2q_pos : 0 < 2 * (q - 1) := by linarith
  by_cases hN_small : N < Fintype.card Fq - 1
  · have hN_lt : (N : ℝ) < 2 * (q - 1) := by
      have h1 : (N : ℝ) < ((Fintype.card Fq - 1 : ℕ) : ℝ) := by exact_mod_cast hN_small
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card Fq), Nat.cast_one] at h1
      linarith
    have h1_le : (1 : ℝ) ≤ (2 * (q - 1)) ^ A * (N : ℝ) ^ (-A) := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, ← Real.div_rpow h2q_pos.le hN_pos.le]
      exact (Real.one_lt_rpow ((one_lt_div hN_pos).mpr hN_lt) hA_pos).le
    calc
      laiSprangMeasure Fq (tAdicCylinder Fq w) ≤ laiSprangMeasure Fq Set.univ :=
        MeasureTheory.measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [MeasureTheory.measure_univ, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal ((2 * (q - 1)) ^ A * (N : ℝ) ^ (-A)) := ENNReal.ofReal_le_ofReal h1_le
  · push Not at hN_small
    set M : ℕ := N / (Fintype.card Fq - 1)
    have hM_pos : 1 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    set K : ℕ := Nat.log 2 M + 1
    have hscales : ∀ k < K, (Fintype.card Fq - 2) * 2 ^ k ≤ N := fun k hk ↦ by
      have hpow : 2 ^ k ≤ M :=
        (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp hk)).trans
          (Nat.pow_log_le_self 2 (by omega))
      calc
        (Fintype.card Fq - 2) * 2 ^ k ≤ (Fintype.card Fq - 1) * M :=
          Nat.mul_le_mul (by omega) hpow
        _ ≤ N := Nat.mul_div_le N (Fintype.card Fq - 1)
    have hM_lt : M < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) M
    have hN_lt_nat : N < 2 * (Fintype.card Fq - 1) * 2 ^ K := by
      have hdiv := Nat.div_add_mod N (Fintype.card Fq - 1)
      have hmod := Nat.mod_lt N (by omega : 0 < Fintype.card Fq - 1)
      have hle1 : N < (Fintype.card Fq - 1) * (M + 1) := by
        rw [← hdiv, mul_add, mul_one]; exact Nat.add_lt_add_left hmod _
      have hle2 : (Fintype.card Fq - 1) * (M + 1) ≤ (Fintype.card Fq - 1) * (2 * M) :=
        Nat.mul_le_mul_left _ (by omega)
      have hle3 : (Fintype.card Fq - 1) * (2 * M) < 2 * (Fintype.card Fq - 1) * 2 ^ K := by
        calc
          (Fintype.card Fq - 1) * (2 * M) = 2 * (Fintype.card Fq - 1) * M := by ring
          _ < 2 * (Fintype.card Fq - 1) * 2 ^ K := Nat.mul_lt_mul_of_pos_left hM_lt (by omega)
      exact (hle1.trans_le hle2).trans hle3
    have hN_le_real : (N : ℝ) ≤ 2 * (q - 1) * ((2 ^ K : ℕ) : ℝ) := by
      have hcast : (N : ℝ) ≤ ((2 * (Fintype.card Fq - 1) * 2 ^ K : ℕ) : ℝ) := by
        exact_mod_cast hN_lt_nat.le
      simpa [q, Nat.cast_sub (by omega : 1 ≤ Fintype.card Fq), mul_assoc] using hcast
    have hBK_eq : ((laiSprangBranchCount Fq : ℝ) ^ K) = ((2 ^ K : ℕ) : ℝ) ^ A := by
      rw [← two_rpow_laiSprangExp hodd, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        mul_comm A, Real.rpow_mul zero_le_two, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hBK_pos : 0 < (laiSprangBranchCount Fq : ℝ) ^ K := by
      have hB2 := two_le_laiSprangBranchCount hodd
      exact pow_pos (by exact_mod_cast (by omega : 0 < laiSprangBranchCount Fq)) K
    have hreal_bound : ((laiSprangBranchCount Fq : ℝ) ^ K)⁻¹ ≤
        (2 * (q - 1)) ^ A * (N : ℝ) ^ (-A) := by
      have hdiv_le : (N : ℝ) / (2 * (q - 1)) ≤ ((2 ^ K : ℕ) : ℝ) := by
        rw [div_le_iff₀ h2q_pos]
        linarith
      have hrpow_le : ((N : ℝ) / (2 * (q - 1))) ^ A ≤ (laiSprangBranchCount Fq : ℝ) ^ K := by
        rw [hBK_eq]
        exact Real.rpow_le_rpow (div_nonneg hN_pos.le h2q_pos.le) hdiv_le hA_pos.le
      have hdiv_pos : 0 < ((N : ℝ) / (2 * (q - 1))) ^ A :=
        Real.rpow_pos_of_pos (div_pos hN_pos h2q_pos) A
      have hinv := inv_anti₀ hdiv_pos hrpow_le
      rwa [Real.div_rpow hN_pos.le h2q_pos.le, inv_div, div_eq_mul_inv,
        ← Real.rpow_neg hN_pos.le] at hinv
    have henn : ((laiSprangBranchCount Fq : ℝ≥0∞) ^ K)⁻¹ =
        ENNReal.ofReal (((laiSprangBranchCount Fq : ℝ) ^ K)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hBK_pos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    exact (laiSprangMeasure_tAdicCylinder_le_inv_pow hodd hscales w).trans
      (henn ▸ ENNReal.ofReal_le_ofReal hreal_bound)

/-- **Ultrametric logarithmic Frostman bound on $\mathcal{C}_q$**: when `#Fq` is odd, there exist
constants $c > 0$ and $r_0 > 0$ such that
$\nu(U) \le c \, h_{A_q}(\mathrm{diam}(U))$ for every subset $U \subseteq \mathbb{I}_q$ with
$\mathrm{diam}(U) \le r_0$. -/
theorem exists_frostman_bound_laiSprangFamily {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    ∃ (c r₀ : ℝ), 0 < c ∧ 0 < r₀ ∧
      ∀ U : Set (TAdicUnitBall Fq), Metric.diam U ≤ r₀ →
        laiSprangMeasure Fq U ≤
          ENNReal.ofReal (c * MeasureTheory.logGauge (laiSprangExp Fq) (Metric.diam U)) := by
  have hq3 : 3 ≤ Fintype.card Fq := three_le_card_of_odd hodd
  have hq_ge3 : (3 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast hq3
  set q : ℝ := (Fintype.card Fq : ℝ)
  set A : ℝ := laiSprangExp Fq
  have hq1 : 1 < q := one_lt_card_real' Fq
  have hq0 : 0 < q := zero_lt_card_real' Fq
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hA_pos : 0 < A := zero_lt_one.trans_le (one_le_laiSprangExp hodd)
  let C_cyl : ℝ := (2 * (q - 1)) ^ A
  let c : ℝ := C_cyl * (2 * Real.log q) ^ A
  let r₀ : ℝ := min (Real.exp (-1) / 2) (q ^ (-3 : ℤ))
  have hCcyl_pos : 0 < C_cyl := Real.rpow_pos_of_pos (by linarith) A
  have hc : 0 < c := mul_pos hCcyl_pos (Real.rpow_pos_of_pos (mul_pos two_pos hlogq) A)
  have hr₀ : 0 < r₀ := lt_min (half_pos (Real.exp_pos (-1))) (zpow_pos hq0 _)
  refine ⟨c, r₀, hc, hr₀, fun U hdiam ↦ ?_⟩
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := U)) with hd0 | hd_pos
  · have hνU_zero : laiSprangMeasure Fq U = 0 := by
      by_contra hne
      obtain ⟨K, hK⟩ := ENNReal.exists_inv_nat_lt hne
      let N : ℕ := (Fintype.card Fq - 2) * 2 ^ K
      have hscales : ∀ k < K, (Fintype.card Fq - 2) * 2 ^ k ≤ N := fun k hk ↦
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk.le)
      have hU_le : Metric.diam U ≤ q ^ (-(N : ℤ) - 1) := by
        rw [← hd0]; exact zpow_nonneg hq0.le _
      obtain ⟨w, hw⟩ := exists_subset_tAdicCylinder_of_diam_le hU_le
      have hB2 : 2 ≤ laiSprangBranchCount Fq := two_le_laiSprangBranchCount hodd
      have hK_lt_BK : K ≤ laiSprangBranchCount Fq ^ K :=
        K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hB2 K)
      have hmeas_le : laiSprangMeasure Fq U ≤ (K : ℝ≥0∞)⁻¹ := by
        calc
          laiSprangMeasure Fq U ≤ laiSprangMeasure Fq (tAdicCylinder Fq w) :=
            MeasureTheory.measure_mono hw
          _ ≤ ((laiSprangBranchCount Fq : ℝ≥0∞) ^ K)⁻¹ :=
            laiSprangMeasure_tAdicCylinder_le_inv_pow hodd hscales w
          _ ≤ (K : ℝ≥0∞)⁻¹ := by
            rw [← Nat.cast_pow, ENNReal.inv_le_inv]
            exact_mod_cast hK_lt_BK
      exact hK.not_ge hmeas_le
    rw [hνU_zero]
    exact zero_le
  · set d := Metric.diam U
    have hd_exp : d < Real.exp (-1) :=
      (hdiam.trans (min_le_left _ _)).trans_lt (half_lt_self (Real.exp_pos (-1)))
    have hd_zpow : d ≤ q ^ (-3 : ℤ) := hdiam.trans (min_le_right _ _)
    let L : ℝ := Real.logb q (1 / d)
    have hL_ge : (3 : ℝ) ≤ L := by
      have hinv : q ^ (3 : ℤ) ≤ 1 / d := by
        have h1 := one_div_le_one_div_of_le hd_pos hd_zpow
        rwa [one_div, ← zpow_neg, neg_neg] at h1
      have hlog := Real.logb_le_logb_of_le hq1 (zpow_pos hq0 _) hinv
      rw [← Real.rpow_intCast, Real.logb_rpow hq0 hq1.ne'] at hlog
      exact_mod_cast hlog
    have hL_nonneg : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 3).trans hL_ge
    let m : ℕ := ⌊L⌋₊
    have hm_ge : 3 ≤ m := Nat.le_floor (by exact_mod_cast hL_ge)
    let N : ℕ := m - 1
    have hN_pos : 0 < N := by omega
    have hdiam_cyl : d ≤ q ^ (-(N : ℤ) - 1) := by
      have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL_nonneg
      have hrpow : q ^ (m : ℝ) ≤ 1 / d := by
        calc
          q ^ (m : ℝ) ≤ q ^ L := (Real.rpow_le_rpow_left_iff hq1).mpr hm_le
          _ = 1 / d := Real.rpow_logb hq0 hq1.ne' (one_div_pos.mpr hd_pos)
      have hzpow_inv : d ≤ (q ^ (m : ℝ))⁻¹ := by
        have h1 := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq0 (m : ℝ)) hrpow
        simpa [one_div] using h1
      have hm_eq : -(N : ℤ) - 1 = -(m : ℤ) := by omega
      rw [hm_eq, zpow_neg, ← Real.rpow_intCast, Int.cast_natCast]
      exact hzpow_inv
    obtain ⟨w, hw⟩ := exists_subset_tAdicCylinder_of_diam_le hdiam_cyl
    have hL_lt : L < 2 * (N : ℝ) := by
      have hlt1 : L < (m : ℝ) + 1 := Nat.lt_floor_add_one L
      have hnat : m + 1 ≤ 2 * N := by omega
      exact hlt1.trans_le (by exact_mod_cast hnat)
    have hlog_pos : 0 < Real.log (1 / d) := by
      have h1 : 1 < 1 / d := (one_lt_div hd_pos).mpr
        (hd_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num)))
      exact Real.log_pos h1
    have hlog_le : Real.log (1 / d) ≤ (2 * Real.log q) * (N : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hL_lt hlogq
      have hL_eq : L * Real.log q = Real.log (1 / d) := by
        dsimp only [L, Real.logb]
        exact div_mul_cancel₀ _ hlogq.ne'
      rw [hL_eq] at hmul
      linarith [hmul.le]
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hreal_bound : C_cyl * (N : ℝ) ^ (-A) ≤ c * MeasureTheory.logGauge A d := by
      have hrpow_le : (Real.log (1 / d)) ^ A ≤ (2 * Real.log q) ^ A * (N : ℝ) ^ A := by
        calc
          (Real.log (1 / d)) ^ A ≤ ((2 * Real.log q) * (N : ℝ)) ^ A :=
            Real.rpow_le_rpow hlog_pos.le hlog_le hA_pos.le
          _ = (2 * Real.log q) ^ A * (N : ℝ) ^ A :=
            Real.mul_rpow (mul_pos two_pos hlogq).le hN_real_pos.le
      have hNA_pos : 0 < (N : ℝ) ^ A := Real.rpow_pos_of_pos hN_real_pos A
      have hlogA_pos : 0 < (Real.log (1 / d)) ^ A := Real.rpow_pos_of_pos hlog_pos A
      have hN_inv : (N : ℝ) ^ (-A) ≤ (2 * Real.log q) ^ A * MeasureTheory.logGauge A d := by
        rw [Real.rpow_neg hN_real_pos.le, inv_eq_one_div,
          MeasureTheory.logGauge_of_lt_exp_neg_one hd_pos hd_exp, mul_one_div,
          div_le_div_iff₀ hNA_pos hlogA_pos, one_mul]
        exact hrpow_le
      calc
        C_cyl * (N : ℝ) ^ (-A) ≤ C_cyl * ((2 * Real.log q) ^ A * MeasureTheory.logGauge A d) :=
          mul_le_mul_of_nonneg_left hN_inv hCcyl_pos.le
        _ = c * MeasureTheory.logGauge A d := by dsimp only [c]; ring
    calc
      laiSprangMeasure Fq U ≤ laiSprangMeasure Fq (tAdicCylinder Fq w) :=
        MeasureTheory.measure_mono hw
      _ ≤ ENNReal.ofReal (C_cyl * (N : ℝ) ^ (-A)) :=
        laiSprangMeasure_tAdicCylinder_le hodd hN_pos w
      _ ≤ ENNReal.ofReal (c * MeasureTheory.logGauge A d) :=
        ENNReal.ofReal_le_ofReal hreal_bound

/-- For any finite field `Fq` of odd cardinality, the Lai–Sprang family $\mathcal{C}_q$ has strictly
positive critical logarithmic Hausdorff measure $\mathcal{H}^{h_{A_q}}(\mathcal{C}_q) > 0$. -/
theorem gaugeHausdorffMeasure_laiSprangFamily_pos {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    0 < MeasureTheory.gaugeHausdorffMeasure
      (MeasureTheory.logGauge (laiSprangExp Fq)) (laiSprangFamily Fq) := by
  obtain ⟨c, r₀, hc, hr₀, hU⟩ := exists_frostman_bound_laiSprangFamily hodd
  have _ : MeasureTheory.IsProbabilityMeasure (laiSprangMeasure Fq) :=
    isProbabilityMeasure_laiSprangMeasure Fq
  exact MeasureTheory.gaugeHausdorffMeasure_pos_of_forall_measurableSet_diam_le
    (MeasureTheory.logGauge_zero _) (laiSprangMeasure_compl_laiSprangFamily Fq) hc hr₀
    fun U _ _ hdiam ↦ hU U hdiam

end ProductMeasureAndFrostman

/-! ### Dyadic covering upper bound and exact logarithmic Hausdorff dimension of $\mathcal{C}_q$ -/

section DyadicCoverAndDimension

/-- Dyadic covering upper bound at scale $\delta = q^{-2^K} < e^{-1}$: when `#Fq` is odd,
$\mathcal{H}^{h_{A_q}}_{q^{-2^K}}(\mathcal{C}_q) \le (\log q)^{-A_q}$. -/
theorem gaugeHausdorffContent_laiSprangFamily_le {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) {K : ℕ}
    (hK : (Fintype.card Fq : ℝ) ^ (-(2 ^ K : ℤ)) < Real.exp (-1)) :
    MeasureTheory.gaugeHausdorffContent (MeasureTheory.logGauge (laiSprangExp Fq))
      ((Fintype.card Fq : ℝ) ^ (-(2 ^ K : ℤ))) (laiSprangFamily Fq) ≤
    ENNReal.ofReal ((Real.log (Fintype.card Fq : ℝ)) ^ (-laiSprangExp Fq)) := by
  classical
  set q : ℝ := (Fintype.card Fq : ℝ)
  set A : ℝ := laiSprangExp Fq
  set δ : ℝ := q ^ (-(2 ^ K : ℤ))
  set f : ℝ → ℝ := MeasureTheory.logGauge A
  have hq1 : 1 < q := one_lt_card_real' Fq
  have hq0 : 0 < q := zero_lt_card_real' Fq
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hA_pos : 0 < A := zero_lt_one.trans_le (one_le_laiSprangExp hodd)
  have hδ_pos : 0 < δ := zpow_pos hq0 _
  let Idx := Fin K → quadNonresidues Fq → Fqˣ
  set M : ℕ := Fintype.card Idx
  have hM_eq : M = laiSprangBranchCount Fq ^ K := by
    dsimp only [M, Idx]
    rw [Fintype.card_fun, Fintype.card_fin, card_quadNonresidues_arrow_units hodd]
  let e : Idx ≃ Fin M := Fintype.equivFin Idx
  let piece : Idx → Set (TAdicUnitBall Fq) := fun p ↦
    laiSprangSeries Fq '' {a : LaiSprangParams Fq | ∀ k : Fin K, a k.1 = p k}
  let t : ℕ → Set (TAdicUnitBall Fq) := fun n ↦
    if hn : n < M then piece (e.symm ⟨n, hn⟩) else ∅
  have hcov : laiSprangFamily Fq ⊆ ⋃ n : ℕ, t n := by
    intro Θ hΘ
    obtain ⟨a, rfl⟩ := mem_laiSprangFamily_iff.mp hΘ
    let p : Idx := fun k ↦ a k.1
    refine Set.mem_iUnion.mpr ⟨(e p).1, ?_⟩
    dsimp only [t]
    rw [dite_eq_left (e p).2, Fin.eta, Equiv.symm_apply_apply]
    exact ⟨a, fun _ ↦ rfl, rfl⟩
  have hdiam_piece : ∀ p : Idx, Metric.ediam (piece p) ≤ ENNReal.ofReal δ := fun p ↦ by
    refine Metric.ediam_le_of_forall_dist_le ?_
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩
    exact dist_laiSprangSeries_le_of_eq_lt fun k hk ↦ (ha₁ ⟨k, hk⟩).trans (ha₂ ⟨k, hk⟩).symm
  have ht_diam : ∀ n : ℕ, Metric.ediam (t n) ≤ ENNReal.ofReal δ := fun n ↦ by
    dsimp only [t]; split_ifs with hn <;> [exact hdiam_piece _; simp]
  have hf_mono : MonotoneOn f (Set.Ioi 0) := (MeasureTheory.monotone_logGauge hA_pos).monotoneOn _
  have htsum : (∑' n : ℕ, MeasureTheory.gaugeWeight f (Metric.ediam (t n))) ≤
      ENNReal.ofReal ((M : ℝ) * f δ) := by
    rw [tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
      have hge : ¬ n < M := mt Finset.mem_range.mpr hn; simp [t, hge]]
    calc
      (∑ n ∈ Finset.range M, MeasureTheory.gaugeWeight f (Metric.ediam (t n)))
          ≤ ∑ _n ∈ Finset.range M, MeasureTheory.gaugeWeight f (ENNReal.ofReal δ) :=
            Finset.sum_le_sum fun n _ ↦ MeasureTheory.gaugeWeight_mono hf_mono (ht_diam n)
      _ = (M : ℝ≥0∞) * ENNReal.ofReal (f δ) := by
            rw [MeasureTheory.gaugeWeight_ofReal_pos f hδ_pos, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
      _ = ENNReal.ofReal ((M : ℝ) * f δ) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
  have hcancel : (M : ℝ) * f δ = (Real.log q) ^ (-A) := by
    have hM_real : (M : ℝ) = ((2 : ℝ) ^ K) ^ A := by
      rw [hM_eq, Nat.cast_pow, ← two_rpow_laiSprangExp hodd, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two, mul_comm A, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have h1div : 1 / δ = q ^ (2 ^ K : ℕ) := by
      dsimp only [δ]
      rw [one_div, ← zpow_neg, neg_neg, show (2 ^ K : ℤ) = ((2 ^ K : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast]
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hlog_δ : (Real.log (1 / δ)) ^ A = ((2 : ℝ) ^ K) ^ A * (Real.log q) ^ A := by
      rw [h1div, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat,
        Real.mul_rpow h2K_pos.le hlogq.le]
    have h2KA_ne : ((2 : ℝ) ^ K) ^ A ≠ 0 := (Real.rpow_pos_of_pos h2K_pos A).ne'
    dsimp only [f]
    rw [hM_real, MeasureTheory.logGauge_of_lt_exp_neg_one hδ_pos hK, hlog_δ,
      Real.rpow_neg hlogq.le]
    field_simp [h2KA_ne]
  rw [MeasureTheory.gaugeHausdorffContent_def]
  exact iInf₂_le_of_le t hcov (iInf_le_of_le ht_diam (hcancel ▸ htsum))

/-- Global covering upper bound on $\mathcal{C}_q$: when `#Fq` is odd,
$\mathcal{H}^{h_{A_q}}(\mathcal{C}_q) \le (\log q)^{-A_q}$. -/
theorem gaugeHausdorffMeasure_laiSprangFamily_le {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge (laiSprangExp Fq))
      (laiSprangFamily Fq) ≤
    ENNReal.ofReal ((Real.log (Fintype.card Fq : ℝ)) ^ (-laiSprangExp Fq)) := by
  rw [MeasureTheory.gaugeHausdorffMeasure_eq_iSup_gaugeHausdorffContent]
  refine iSup₂_le fun δ hδ ↦ ?_
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := one_lt_card_real' Fq
  have hq0 : (0 : ℝ) < (Fintype.card Fq : ℝ) := zero_lt_card_real' Fq
  let target : ℝ := min δ (Real.exp (-1) / 2)
  have htarget_pos : 0 < target := lt_min hδ (half_pos (Real.exp_pos (-1)))
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one htarget_pos (inv_lt_one_of_one_lt₀ hq1)
  set δK : ℝ := (Fintype.card Fq : ℝ) ^ (-(2 ^ K : ℤ))
  have hδK_pos : 0 < δK := zpow_pos hq0 _
  have hδK_lt_target : δK < target := by
    refine (le_trans ?_ le_rfl).trans_lt hK
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    have hlt : (K : ℤ) < (2 ^ K : ℤ) := by exact_mod_cast K.lt_two_pow_self
    exact (zpow_le_zpow_iff_right₀ hq1).mpr (by omega)
  have hδK_le_δ : δK ≤ δ := hδK_lt_target.le.trans (min_le_left _ _)
  have hδK_lt_exp : δK < Real.exp (-1) :=
    (hδK_lt_target.le.trans (min_le_right _ _)).trans_lt (half_lt_self (Real.exp_pos (-1)))
  exact (MeasureTheory.gaugeHausdorffContent_antitone _ _ hδK_pos hδ hδK_le_δ).trans
    (gaugeHausdorffContent_laiSprangFamily_le hodd hδK_lt_exp)

/-- For any finite field `Fq` of odd cardinality, the Lai–Sprang family $\mathcal{C}_q$ has finite
critical logarithmic Hausdorff measure $\mathcal{H}^{h_{A_q}}(\mathcal{C}_q) < \infty$. -/
theorem gaugeHausdorffMeasure_laiSprangFamily_lt_top {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge (laiSprangExp Fq))
      (laiSprangFamily Fq) < ⊤ :=
  (gaugeHausdorffMeasure_laiSprangFamily_le hodd).trans_lt ENNReal.ofReal_lt_top

/-- **Critical logarithmic Hausdorff measure of $\mathcal{C}_q$**: for any finite field `Fq` of odd
cardinality, $0 < \mathcal{H}^{h_{A_q}}(\mathcal{C}_q) < \infty$. -/
theorem gaugeHausdorffMeasure_laiSprangFamily_pos_and_lt_top {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    0 < MeasureTheory.gaugeHausdorffMeasure
          (MeasureTheory.logGauge (laiSprangExp Fq)) (laiSprangFamily Fq) ∧
      MeasureTheory.gaugeHausdorffMeasure
        (MeasureTheory.logGauge (laiSprangExp Fq)) (laiSprangFamily Fq) < ⊤ :=
  ⟨gaugeHausdorffMeasure_laiSprangFamily_pos hodd,
    gaugeHausdorffMeasure_laiSprangFamily_lt_top hodd⟩

/-- For any finite field `Fq` of odd cardinality, the Lai–Sprang family $\mathcal{C}_q$ has exact
logarithmic Hausdorff dimension $\dim_{\log}(\mathcal{C}_q) = A_q$. -/
theorem logHausdorffDim_laiSprangFamily {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    MeasureTheory.logHausdorffDim (laiSprangFamily Fq) = ENNReal.ofReal (laiSprangExp Fq) :=
  MeasureTheory.logHausdorffDim_eq_ofReal_of_pos_of_lt_top
    (zero_lt_one.trans_le (one_le_laiSprangExp hodd))
    (gaugeHausdorffMeasure_laiSprangFamily_pos hodd)
    (gaugeHausdorffMeasure_laiSprangFamily_lt_top hodd)

/-- For any finite field `Fq` of odd cardinality, the Lai–Sprang family $\mathcal{C}_q$ has the
cardinality of the continuum. -/
theorem cardinal_laiSprangFamily_eq_continuum {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    Cardinal.mk (laiSprangFamily Fq) = Cardinal.continuum := by
  have _ : PolishSpace (TAdicUnitBall Fq) := polishSpace_tAdicUnitBall
  exact MeasureTheory.cardinal_eq_continuum_of_isClosed_subset_of_gaugeHausdorffMeasure_pos
    (cardinal_tAdicUnitBall_eq_continuum (Fq := Fq)).le Subset.rfl
    (isClosed_laiSprangFamily Fq) (gaugeHausdorffMeasure_laiSprangFamily_pos hodd)

end DyadicCoverAndDimension

/-! ### Infinite logarithmic Hausdorff measure, dimension, and cardinality of $E_q^{(t)}$ -/

section OddCharacteristicExceptionalSet

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Over a finite field `Fq` of odd cardinality, the $t$-adic Littlewood exceptional set $E_q^{(t)}$
has infinite critical logarithmic Hausdorff measure $\mathcal{H}^{h_{A_q}}(E_q^{(t)}) = \infty$. -/
theorem gaugeHausdorffMeasure_laiSprangExp_tAdicExceptionalSet_eq_top
    (hodd : Odd (Fintype.card Fq)) :
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge (laiSprangExp Fq))
      (tAdicExceptionalSet Fq) = ⊤ :=
  gaugeHausdorffMeasure_logGauge_eq_top_of_subset_tAdicExceptionalSet
    (zero_lt_one.trans_le (one_le_laiSprangExp hodd))
    (laiSprangFamily_subset_tAdicExceptionalSet hodd)
    (gaugeHausdorffMeasure_laiSprangFamily_pos hodd)

/-- Over a finite field `Fq` of odd cardinality, $\mathcal{H}^{h_A}(E_q^{(t)}) = \infty$ for every
exponent $0 < A \le A_q$. -/
theorem gaugeHausdorffMeasure_logGauge_tAdicExceptionalSet_eq_top_of_le
    (hodd : Odd (Fintype.card Fq)) {A : ℝ} (hA0 : 0 < A) (hAle : A ≤ laiSprangExp Fq) :
    MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge A)
      (tAdicExceptionalSet Fq) = ⊤ := by
  have hle_meas := MeasureTheory.Measure.le_iff'.mp
    (MeasureTheory.gaugeHausdorffMeasure_le_smul_of_eventually_le
      (X := TAdicUnitBall Fq) zero_lt_one
      (Eventually.of_forall fun r ↦ by
        simpa using MeasureTheory.logGauge_anti_exponent hAle r))
    (laiSprangFamily Fq)
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_one, one_mul] at hle_meas
  exact gaugeHausdorffMeasure_logGauge_eq_top_of_subset_tAdicExceptionalSet hA0
    (laiSprangFamily_subset_tAdicExceptionalSet hodd)
    ((gaugeHausdorffMeasure_laiSprangFamily_pos hodd).trans_le hle_meas)

/-- Over a finite field `Fq` of odd cardinality, the logarithmic Hausdorff dimension of $E_q^{(t)}$
satisfies $A_q \le \dim_{\log}(E_q^{(t)})$. -/
theorem laiSprangExp_le_logHausdorffDim_tAdicExceptionalSet (hodd : Odd (Fintype.card Fq)) :
    ENNReal.ofReal (laiSprangExp Fq) ≤
      MeasureTheory.logHausdorffDim (tAdicExceptionalSet Fq) := by
  rw [← logHausdorffDim_laiSprangFamily hodd]
  exact MeasureTheory.logHausdorffDim_mono (laiSprangFamily_subset_tAdicExceptionalSet hodd)

/-- Over a finite field `Fq` of odd cardinality, the $t$-adic Littlewood exceptional set $E_q^{(t)}$
has the cardinality of the continuum. -/
theorem cardinal_tAdicExceptionalSet_eq_continuum_of_odd (hodd : Odd (Fintype.card Fq)) :
    Cardinal.mk (tAdicExceptionalSet Fq) = Cardinal.continuum :=
  cardinal_tAdicExceptionalSet_eq_continuum (nonempty_tAdicExceptionalSet_of_odd hodd)

/-- **Unconditional logarithmic Hausdorff size of $E_q^{(t)}$ in odd characteristic**: for any
finite field `Fq` of odd cardinality, $0 < \mathcal{H}^{h_{A_q}}(\mathcal{C}_q) < \infty$,
$\mathcal{H}^{h_A}(E_q^{(t)}) = \infty$ for all $0 < A \le A_q$,
$A_q \le \dim_{\log}(E_q^{(t)})$, and $|E_q^{(t)}| = \mathfrak{c}$. -/
theorem tAdicExceptionalSet_infinite_dim_continuum_of_odd (hodd : Odd (Fintype.card Fq)) :
    (0 < MeasureTheory.gaugeHausdorffMeasure
          (MeasureTheory.logGauge (laiSprangExp Fq)) (laiSprangFamily Fq) ∧
      MeasureTheory.gaugeHausdorffMeasure
        (MeasureTheory.logGauge (laiSprangExp Fq)) (laiSprangFamily Fq) < ⊤) ∧
    (∀ A : ℝ, 0 < A → A ≤ laiSprangExp Fq →
      MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge A)
        (tAdicExceptionalSet Fq) = ⊤) ∧
    ENNReal.ofReal (laiSprangExp Fq) ≤
      MeasureTheory.logHausdorffDim (tAdicExceptionalSet Fq) ∧
    Cardinal.mk (tAdicExceptionalSet Fq) = Cardinal.continuum :=
  ⟨gaugeHausdorffMeasure_laiSprangFamily_pos_and_lt_top hodd,
    fun _ hA0 hAle ↦ gaugeHausdorffMeasure_logGauge_tAdicExceptionalSet_eq_top_of_le hodd hA0 hAle,
    laiSprangExp_le_logHausdorffDim_tAdicExceptionalSet hodd,
    cardinal_tAdicExceptionalSet_eq_continuum_of_odd hodd⟩

end OddCharacteristicExceptionalSet

/-! ### Concrete odd-characteristic benchmarks ($\mathbb{F}_3$ and $\mathbb{F}_5$) -/

section Benchmarks

/-- Unconditional concrete benchmark over $\mathbb{F}_3$ ($q = 3$, $A_3 = 1$): $E_3^{(t)}$ is
nonempty, $\mathcal{H}^{h_1}(E_3^{(t)}) = \infty$, $1 \le \dim_{\log}(E_3^{(t)})$,
$\dim_{\log}(\mathcal{C}_3) = 1$, and $|E_3^{(t)}| = \mathfrak{c}$. -/
theorem tAdicExceptionalSet_zmod3_benchmark :
    (tAdicExceptionalSet (ZMod 3)).Nonempty ∧
      MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 1)
        (tAdicExceptionalSet (ZMod 3)) = ⊤ ∧
      1 ≤ MeasureTheory.logHausdorffDim (tAdicExceptionalSet (ZMod 3)) ∧
      MeasureTheory.logHausdorffDim (laiSprangFamily (ZMod 3)) = 1 ∧
      Cardinal.mk (tAdicExceptionalSet (ZMod 3)) = Cardinal.continuum := by
  have hodd : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; decide
  have hA3 : laiSprangExp (ZMod 3) = 1 := laiSprangExp_zmod3
  refine ⟨nonempty_tAdicExceptionalSet_of_odd hodd, ?_, ?_, ?_,
    cardinal_tAdicExceptionalSet_eq_continuum_of_odd hodd⟩
  · simpa [hA3] using gaugeHausdorffMeasure_laiSprangExp_tAdicExceptionalSet_eq_top hodd
  · simpa [hA3] using laiSprangExp_le_logHausdorffDim_tAdicExceptionalSet hodd
  · simpa [hA3] using logHausdorffDim_laiSprangFamily hodd

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Unconditional concrete benchmark over $\mathbb{F}_5$ ($q = 5$, $A_5 = 4$): $E_5^{(t)}$ is
nonempty, $\mathcal{H}^{h_4}(E_5^{(t)}) = \infty$, $4 \le \dim_{\log}(E_5^{(t)})$,
$\dim_{\log}(\mathcal{C}_5) = 4$, and $|E_5^{(t)}| = \mathfrak{c}$. -/
theorem tAdicExceptionalSet_zmod5_benchmark :
    (tAdicExceptionalSet (ZMod 5)).Nonempty ∧
      MeasureTheory.gaugeHausdorffMeasure (MeasureTheory.logGauge 4)
        (tAdicExceptionalSet (ZMod 5)) = ⊤ ∧
      4 ≤ MeasureTheory.logHausdorffDim (tAdicExceptionalSet (ZMod 5)) ∧
      MeasureTheory.logHausdorffDim (laiSprangFamily (ZMod 5)) = 4 ∧
      Cardinal.mk (tAdicExceptionalSet (ZMod 5)) = Cardinal.continuum := by
  have hodd : Odd (Fintype.card (ZMod 5)) := by rw [ZMod.card]; decide
  have hA5 : laiSprangExp (ZMod 5) = 4 := laiSprangExp_zmod5
  have hofReal4 : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  refine ⟨nonempty_tAdicExceptionalSet_of_odd hodd, ?_, ?_, ?_,
    cardinal_tAdicExceptionalSet_eq_continuum_of_odd hodd⟩
  · simpa [hA5] using gaugeHausdorffMeasure_laiSprangExp_tAdicExceptionalSet_eq_top hodd
  · simpa [hA5, hofReal4] using laiSprangExp_le_logHausdorffDim_tAdicExceptionalSet hodd
  · simpa [hA5, hofReal4] using logHausdorffDim_laiSprangFamily hodd

end Benchmarks

end LaurentSeries
