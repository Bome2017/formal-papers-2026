module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Keslin,
   "A Proof of the Convergence a Lipschitz Upper Confidence Bound",
   arXiv:2608.03081 (V2.tex), https://arxiv.org/abs/2608.03081.
   Original paper copyright (c) 2026 Gregory Keslin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2608_03081.LipschitzClasses
public import Papers.arxiv_2608_03081.MomentAndTailBounds
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Standardized Design Discrepancy, Plausible Optima Control, and Lower Confidence Bound

Formalizes the multi-covariate standardized discrepancy $d^1$, fixed- and random-design product
replication laws, quantile discrepancy cutoff $D_\alpha$, Section 1 plausible-optima Type-I error
control, and the lower confidence bound $\hat{\lambda}_\alpha$ with finite-sample coverage from
Gregory Keslin, *"A Proof of the Convergence a Lipschitz Upper Confidence Bound"*
(`arXiv:2608.03081`, `V2.tex`).

## Main declarations

* **Design discrepancy & class infimum**:
  `Papers.arxiv_2608_03081.designDiscrepancy`,
  `Papers.arxiv_2608_03081.abs_designDiscrepancy_sub_le`,
  `Papers.arxiv_2608_03081.infDesignDiscrepancy`,
  `Papers.arxiv_2608_03081.infDesignDiscrepancy_union`,
  `Papers.arxiv_2608_03081.measurable_infDesignDiscrepancy_lipschitzClass`,
  `Papers.arxiv_2608_03081.measurable_infDesignDiscrepancy_boundedLipschitzClass`.
* **Fixed- and random-design product laws**:
  `Papers.arxiv_2608_03081.fixedDesignRepLaw`,
  `Papers.arxiv_2608_03081.hasLaw_designDiscrepancy_true_coords_fixedDesign`,
  `Papers.arxiv_2608_03081.integral_designDiscrepancy_true_fixedDesign_le`,
  `Papers.arxiv_2608_03081.variance_designDiscrepancy_true_fixedDesign_le`,
  `Papers.arxiv_2608_03081.randomDesignRepLaw`,
  `Papers.arxiv_2608_03081.integral_designDiscrepancy_randomDesign`,
  `Papers.arxiv_2608_03081.integral_designDiscrepancy_true_randomDesign_le`,
  `Papers.arxiv_2608_03081.variance_designDiscrepancy_true_randomDesign_le`.
* **Quantile cutoff & Section 1 plausible optima control**:
  `Papers.arxiv_2608_03081.discrepancyCutoff`,
  `Papers.arxiv_2608_03081.fixedDesignCutoff`,
  `Papers.arxiv_2608_03081.randomDesignCutoff`,
  `Papers.arxiv_2608_03081.measureReal_Ioi_discrepancyCutoff_le`,
  `Papers.arxiv_2608_03081.discrepancyCutoff_div_le`,
  `Papers.arxiv_2608_03081.fixedDesign_plausibleOptima_typeI_error_le`,
  `Papers.arxiv_2608_03081.iSup_screening_fixedDesign_plausibleOptima_typeI_error_le`,
  `Papers.arxiv_2608_03081.iSup_feasibility_fixedDesign_plausibleOptima_typeI_error_le`,
  `Papers.arxiv_2608_03081.randomDesign_plausibleOptima_typeI_error_le`.
* **Lower confidence bound $\hat{\lambda}_\alpha$ & finite-sample coverage**:
  `Papers.arxiv_2608_03081.lipschitzLowerConfidenceBound`,
  `Papers.arxiv_2608_03081.fixedDesign_lipschitzLowerConfidenceBound_coverage`,
  `Papers.arxiv_2608_03081.randomDesign_lipschitzLowerConfidenceBound_coverage`.

## Source correspondence

Corresponds to `V2.tex`:
* Section 1, lines 92–105: `designDiscrepancy`, `infDesignDiscrepancy`, `fixedDesignRepLaw`,
  `hasLaw_designDiscrepancy_true_coords_fixedDesign`, `discrepancyCutoff`, `fixedDesignCutoff`,
  `fixedDesign_plausibleOptima_typeI_error_le`,
  `iSup_screening_fixedDesign_plausibleOptima_typeI_error_le`,
  `iSup_feasibility_fixedDesign_plausibleOptima_typeI_error_le`.
* Section 2, lines 114–119, 137: `randomDesignRepLaw`, `randomDesignCutoff`,
  `lipschitzLowerConfidenceBound`,
  `fixedDesign_lipschitzLowerConfidenceBound_coverage`,
  `randomDesign_lipschitzLowerConfidenceBound_coverage`.
* Section 2, Lemma `\label{lemma: unboundedFiniteN}` line 306: `infDesignDiscrepancy_union`.

## Formalization Notes

In `V2.tex` line 119, coverage is written with strict inequality $\mathbb{P}(\lambda^\star >
\hat{\lambda}_\alpha) \ge 1 - \alpha$; when $\lambda^\star = 0$ and $d^1(\mu) \le D_\alpha$,
$\hat{\lambda}_\alpha = 0 = \lambda^\star$, so the exact non-strict coverage statement is
$\mathbb{P}(\hat{\lambda}_\alpha \le \lambda^\star) \ge 1 - \alpha$
(`fixedDesign_lipschitzLowerConfidenceBound_coverage`,
`randomDesign_lipschitzLowerConfidenceBound_coverage`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_03081

/-! ### Multi-Covariate Standardized Discrepancy $d^1$ -/

section DesignDiscrepancy

private lemma measurable_prod_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℕ × α → β} (hf : ∀ m : ℕ, Measurable fun a : α ↦ f (m, a)) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ ((fun a : α ↦ f (m, a)) ⁻¹' s) := by
    ext ⟨m, a⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod (hf m hs)

private lemma measurable_singleTermDiscrepancy_unc {m : ℕ} :
    Measurable fun q : ℝ × (ℕ → ℝ) ↦ singleTermDiscrepancy m q.1 q.2 := by
  have heq : (fun q : ℝ × (ℕ → ℝ) ↦ singleTermDiscrepancy m q.1 q.2) =
      fun q ↦ √(m : ℝ) * |repSampleMean m q.2 - q.1| / repSampleStd m q.2 := by
    funext q; exact singleTermDiscrepancy_apply m q.1 q.2
  rw [heq]
  exact (measurable_const.mul (continuous_abs.measurable.comp
    (((measurable_repSampleMean m).comp measurable_snd).sub measurable_fst))).div
    ((measurable_repSampleStd m).comp measurable_snd)

private lemma integrable_fin_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (f : Fin k → Ω → ℝ) (hf : ∀ i : Fin k, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : Fin k, f i ω) P := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ))

private lemma integral_fin_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (f : Fin k → Ω → ℝ) (hf : ∀ i : Fin k, Integrable (f i) P) :
    ∫ ω, ∑ i : Fin k, f i ω ∂P = ∑ i : Fin k, ∫ ω, f i ω ∂P := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    rw [integral_add (hf 0) (integrable_fin_sum P (fun i ↦ f i.succ) (fun i ↦ hf i.succ)),
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]

/-- Standardized $L^1$ discrepancy $d^1(\phi, \hat{\mu}, \hat{\sigma})$ across a $k$-point design
`x : Fin k → X` with replication schedule `n : ℕ → X → ℕ` and replication sequences
`y : Fin k → ℕ → ℝ` (`V2.tex` lines 93, 114). -/
def designDiscrepancy {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (φ : X → ℝ) : ℝ :=
  ∑ i : Fin k, singleTermDiscrepancy (n k (x i)) (φ (x i)) (y i)

lemma designDiscrepancy_def {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (φ : X → ℝ) :
    designDiscrepancy k n x y φ =
      ∑ i : Fin k, singleTermDiscrepancy (n k (x i)) (φ (x i)) (y i) := rfl

@[simp, grind =]
lemma designDiscrepancy_apply {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (φ : X → ℝ) :
    designDiscrepancy k n x y φ =
      ∑ i : Fin k, singleTermDiscrepancy (n k (x i)) (φ (x i)) (y i) := rfl

/-- Nonnegativity of `designDiscrepancy`. -/
lemma designDiscrepancy_nonneg {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (φ : X → ℝ) : 0 ≤ designDiscrepancy k n x y φ :=
  Finset.sum_nonneg fun _ _ ↦ singleTermDiscrepancy_nonneg _ _ _

/-- Joint measurability of `designDiscrepancy` in `(x, y)` for a measurable schedule `n k` and
measurable candidate function `φ`. -/
@[fun_prop]
lemma measurable_designDiscrepancy {X : Type*} [MeasurableSpace X] {k : ℕ}
    {n : ℕ → X → ℕ} (hn : Measurable (n k)) {φ : X → ℝ} (hφ : Measurable φ) :
    Measurable fun p : (Fin k → X) × (Fin k → ℕ → ℝ) ↦ designDiscrepancy k n p.1 p.2 φ := by
  simp_rw [designDiscrepancy_apply]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hcoord_x : Measurable fun p : (Fin k → X) × (Fin k → ℕ → ℝ) ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hcoord_y : Measurable fun p : (Fin k → X) × (Fin k → ℕ → ℝ) ↦ p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have htriple : Measurable fun q : ℕ × (ℝ × (ℕ → ℝ)) ↦
      singleTermDiscrepancy q.1 q.2.1 q.2.2 :=
    measurable_prod_nat fun m ↦ measurable_singleTermDiscrepancy_unc (m := m)
  exact htriple.comp ((hn.comp hcoord_x).prodMk ((hφ.comp hcoord_x).prodMk hcoord_y))

/-- Measurability of `designDiscrepancy k n x · φ` for fixed design `x`. -/
@[fun_prop]
lemma measurable_designDiscrepancy_right {X : Type*} {k : ℕ} (n : ℕ → X → ℕ)
    (x : Fin k → X) (φ : X → ℝ) :
    Measurable fun y : Fin k → ℕ → ℝ ↦ designDiscrepancy k n x y φ := by
  simp_rw [designDiscrepancy_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_singleTermDiscrepancy _ _).comp (measurable_pi_apply i)

/-- Uniform-norm Lipschitz bound for `designDiscrepancy` in the candidate function `φ`
(`V2.tex` lines 150–153). -/
theorem abs_designDiscrepancy_sub_le {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) {φ₁ φ₂ : X → ℝ} {δ : ℝ} (hδ : ∀ z : X, |φ₁ z - φ₂ z| ≤ δ) :
    |designDiscrepancy k n x y φ₁ - designDiscrepancy k n x y φ₂| ≤
      δ * ∑ i : Fin k, √(n k (x i) : ℝ) / repSampleStd (n k (x i)) (y i) := by
  rw [designDiscrepancy_apply, designDiscrepancy_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hterm := abs_singleTermDiscrepancy_sub_le (n k (x i)) (φ₁ (x i)) (φ₂ (x i)) (y i)
  refine hterm.trans (mul_le_mul_of_nonneg_right (hδ (x i)) ?_)
  exact div_nonneg (Real.sqrt_nonneg _) (repSampleStd_nonneg _ _)

/-- Infimum of `designDiscrepancy k n x y φ` over a candidate class `S : Set (X → ℝ)`. -/
def infDesignDiscrepancy {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (S : Set (X → ℝ)) : ℝ :=
  sInf ((fun φ ↦ designDiscrepancy k n x y φ) '' S)

lemma infDesignDiscrepancy_def {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (S : Set (X → ℝ)) :
    infDesignDiscrepancy k n x y S = sInf ((fun φ ↦ designDiscrepancy k n x y φ) '' S) := rfl

/-- Nonnegativity of `infDesignDiscrepancy`. -/
lemma infDesignDiscrepancy_nonneg {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) (S : Set (X → ℝ)) : 0 ≤ infDesignDiscrepancy k n x y S := by
  rw [infDesignDiscrepancy_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨φ, -, rfl⟩
  exact designDiscrepancy_nonneg k n x y φ

/-- Upper bound `infDesignDiscrepancy ... S ≤ designDiscrepancy ... φ` whenever `φ ∈ S`. -/
lemma infDesignDiscrepancy_le_of_mem {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) {S : Set (X → ℝ)} {φ : X → ℝ} (hφ : φ ∈ S) :
    infDesignDiscrepancy k n x y S ≤ designDiscrepancy k n x y φ := by
  rw [infDesignDiscrepancy_def]
  refine csInf_le ⟨0, ?_⟩ ⟨φ, hφ, rfl⟩
  rintro _ ⟨ψ, -, rfl⟩
  exact designDiscrepancy_nonneg k n x y ψ

/-- Antitonicity of `infDesignDiscrepancy` on nonempty candidate classes. -/
lemma infDesignDiscrepancy_anti {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) {S₁ S₂ : Set (X → ℝ)} (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) :
    infDesignDiscrepancy k n x y S₂ ≤ infDesignDiscrepancy k n x y S₁ := by
  rw [infDesignDiscrepancy_def, infDesignDiscrepancy_def]
  refine csInf_le_csInf ⟨0, ?_⟩ (hS₁.image _) (Set.image_mono hsub)
  rintro _ ⟨ψ, -, rfl⟩
  exact designDiscrepancy_nonneg k n x y ψ

/-- Infimum over a union of two nonempty candidate classes equals the minimum of the two
infima (`V2.tex` line 306). -/
lemma infDesignDiscrepancy_union {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (x : Fin k → X)
    (y : Fin k → ℕ → ℝ) {S₁ S₂ : Set (X → ℝ)} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    infDesignDiscrepancy k n x y (S₁ ∪ S₂) =
      min (infDesignDiscrepancy k n x y S₁) (infDesignDiscrepancy k n x y S₂) := by
  rw [infDesignDiscrepancy_def, infDesignDiscrepancy_def, infDesignDiscrepancy_def,
    Set.image_union]
  have hbdd : ∀ {T : Set (X → ℝ)}, BddBelow ((fun φ ↦ designDiscrepancy k n x y φ) '' T) := by
    intro T
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, -, rfl⟩
    exact designDiscrepancy_nonneg k n x y ψ
  exact csInf_union hbdd (hS₁.image _) hbdd (hS₂.image _)

private lemma infDesignDiscrepancy_eq_iInf_countable_dense {X : Type*} (k : ℕ)
    (n : ℕ → X → ℕ) (x : Fin k → X) (y : Fin k → ℕ → ℝ) {S D : Set (X → ℝ)}
    (hD_sub : D ⊆ S)
    (hD_dense : ∀ φ ∈ S, ∀ δ > 0, ∃ g ∈ D, ∀ z : X, |g z - φ z| ≤ δ) :
    infDesignDiscrepancy k n x y S = ⨅ g : D, designDiscrepancy k n x y g.1 := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · have hS_empty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun φ hφ ↦ by
      obtain ⟨g, hg, _⟩ := hD_dense φ hφ 1 zero_lt_one
      exact Set.notMem_empty g hg
    have : IsEmpty (∅ : Set (X → ℝ)) := Set.isEmpty_coe_sort.mpr rfl
    rw [infDesignDiscrepancy_def, hS_empty, Set.image_empty, Real.sInf_empty, Real.iInf_of_isEmpty]
  · have : Nonempty D := hD_ne.to_subtype
    have hbdd_D : BddBelow (Set.range fun g : D ↦ designDiscrepancy k n x y g.1) :=
      ⟨0, Set.forall_mem_range.mpr fun g ↦ designDiscrepancy_nonneg k n x y g.1⟩
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun g ↦ infDesignDiscrepancy_le_of_mem k n x y (hD_sub g.2)
    · rw [infDesignDiscrepancy_def]
      refine le_csInf ((hD_ne.mono hD_sub).image _) ?_
      rintro _ ⟨φ, hφ, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set C : ℝ := ∑ i : Fin k, √(n k (x i) : ℝ) / repSampleStd (n k (x i)) (y i)
      have hC_nonneg : 0 ≤ C :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (Real.sqrt_nonneg _) (repSampleStd_nonneg _ _)
      obtain ⟨g, hgD, hg_close⟩ :=
        hD_dense φ hφ (ε / (C + 1)) (div_pos hε (by linarith))
      have hdiff := abs_designDiscrepancy_sub_le k n x y (φ₁ := g) (φ₂ := φ) hg_close
      have hstep : designDiscrepancy k n x y g ≤ designDiscrepancy k n x y φ + ε := by
        have hmul : (ε / (C + 1)) * C ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < C + 1)]
          nlinarith
        linarith [(abs_le.mp hdiff).2]
      exact (ciInf_le hbdd_D ⟨g, hgD⟩).trans hstep

/-- Measurability of `infDesignDiscrepancy k n x y (lipschitzClass L)` on a compact Borel
pseudometric space `X`. -/
@[fun_prop]
lemma measurable_infDesignDiscrepancy_lipschitzClass {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℕ} {n : ℕ → X → ℕ}
    (hn : Measurable (n k)) (L : ℝ) :
    Measurable fun p : (Fin k → X) × (Fin k → ℕ → ℝ) ↦
      infDesignDiscrepancy k n p.1 p.2 (lipschitzClass L) := by
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := exists_countable_dense_lipschitzClass (X := X) L
  have : Countable D := hD_cnt.to_subtype
  have heq : (fun p : (Fin k → X) × (Fin k → ℕ → ℝ) ↦
      infDesignDiscrepancy k n p.1 p.2 (lipschitzClass L)) =
      fun p ↦ ⨅ g : D, designDiscrepancy k n p.1 p.2 g.1 :=
    funext fun p ↦ infDesignDiscrepancy_eq_iInf_countable_dense k n p.1 p.2 hD_sub hD_dense
  rw [heq]
  exact Measurable.iInf fun g ↦
    measurable_designDiscrepancy hn (continuous_of_mem_lipschitzClass (hD_sub g.2)).measurable

/-- Measurability of `infDesignDiscrepancy k n x y (boundedLipschitzClass L u)` on a compact Borel
pseudometric space `X`. -/
@[fun_prop]
lemma measurable_infDesignDiscrepancy_boundedLipschitzClass {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℕ} {n : ℕ → X → ℕ}
    (hn : Measurable (n k)) (L u : ℝ) :
    Measurable fun p : (Fin k → X) × (Fin k → ℕ → ℝ) ↦
      infDesignDiscrepancy k n p.1 p.2 (boundedLipschitzClass L u) := by
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ :=
    exists_countable_dense_boundedLipschitzClass (X := X) L u
  have : Countable D := hD_cnt.to_subtype
  have heq : (fun p : (Fin k → X) × (Fin k → ℕ → ℝ) ↦
      infDesignDiscrepancy k n p.1 p.2 (boundedLipschitzClass L u)) =
      fun p ↦ ⨅ g : D, designDiscrepancy k n p.1 p.2 g.1 :=
    funext fun p ↦ infDesignDiscrepancy_eq_iInf_countable_dense k n p.1 p.2 hD_sub hD_dense
  rw [heq]
  exact Measurable.iInf fun g ↦
    measurable_designDiscrepancy hn
      (continuous_of_mem_lipschitzClass (hD_sub g.2).1).measurable

end DesignDiscrepancy

/-! ### Fixed- and Random-Design Product Replication Laws -/

section ProductDesignLaws

/-- Product Gaussian replication measure across a deterministic $k$-design `x : Fin k → X`. -/
def fixedDesignRepLaw {X : Type*} (k : ℕ) (μ σ : X → ℝ) (x : Fin k → X) :
    Measure (Fin k → ℕ → ℝ) :=
  Measure.pi fun i : Fin k ↦ gaussianRepMeasure μ σ (x i)

lemma fixedDesignRepLaw_def {X : Type*} (k : ℕ) (μ σ : X → ℝ) (x : Fin k → X) :
    fixedDesignRepLaw k μ σ x = Measure.pi fun i : Fin k ↦ gaussianRepMeasure μ σ (x i) := rfl

instance isProbabilityMeasure_fixedDesignRepLaw {X : Type*} (k : ℕ) (μ σ : X → ℝ)
    (x : Fin k → X) : IsProbabilityMeasure (fixedDesignRepLaw k μ σ x) := by
  rw [fixedDesignRepLaw_def]; infer_instance

/-- **Independent Half-Student-$t$ decomposition (`V2.tex` line 98)**: for a deterministic
$k$-design `x : Fin k → X` with `1 < n k (x i)` and `0 < σ (x i)`, the summands
`singleTermDiscrepancy (n k (x i)) (μ (x i)) (y i)` under `fixedDesignRepLaw k μ σ x` are
mutually independent and each follows `halfStudentTMeasure ((n k (x i) : ℝ) - 1) 1`. -/
theorem hasLaw_designDiscrepancy_true_coords_fixedDesign {X : Type*} (k : ℕ) (n : ℕ → X → ℕ)
    (μ σ : X → ℝ) (x : Fin k → X) (hn : ∀ i : Fin k, 1 < n k (x i))
    (hσ : ∀ i : Fin k, 0 < σ (x i)) :
    iIndepFun (fun (i : Fin k) (y : Fin k → ℕ → ℝ) ↦
        singleTermDiscrepancy (n k (x i)) (μ (x i)) (y i)) (fixedDesignRepLaw k μ σ x) ∧
      ∀ i : Fin k, HasLaw (fun y : Fin k → ℕ → ℝ ↦
        singleTermDiscrepancy (n k (x i)) (μ (x i)) (y i))
        (halfStudentTMeasure ((n k (x i) : ℝ) - 1) 1) (fixedDesignRepLaw k μ σ x) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [fixedDesignRepLaw_def]
    exact iIndepFun_pi fun i ↦ (measurable_singleTermDiscrepancy _ _).aemeasurable
  · have heval : HasLaw (Function.eval i : (Fin k → ℕ → ℝ) → ℕ → ℝ)
        (gaussianRepMeasure μ σ (x i)) (fixedDesignRepLaw k μ σ x) := by
      refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
      rw [fixedDesignRepLaw_def, Measure.pi_map_eval]
      simp
    exact (hasLaw_singleTermDiscrepancy_true_gaussianRepMeasure (μ := μ) (σ := σ) (x := x i)
      (hn i) (hσ i)).fun_comp heval

/-- Expectation bound `𝔼[d^1(μ)] ≤ 2 * k` under `fixedDesignRepLaw k μ σ x` when `3 < n k (x i)`
and `0 < σ (x i)`. -/
theorem integral_designDiscrepancy_true_fixedDesign_le {X : Type*} (k : ℕ) (n : ℕ → X → ℕ)
    (μ σ : X → ℝ) (x : Fin k → X) (hn : ∀ i : Fin k, 3 < n k (x i))
    (hσ : ∀ i : Fin k, 0 < σ (x i)) :
    ∫ y, designDiscrepancy k n x y μ ∂fixedDesignRepLaw k μ σ x ≤ 2 * (k : ℝ) := by
  have hcoord : ∀ i : Fin k,
      HasLaw (Function.eval i : (Fin k → ℕ → ℝ) → ℕ → ℝ)
        (gaussianRepMeasure μ σ (x i)) (fixedDesignRepLaw k μ σ x) := fun i ↦ by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    rw [fixedDesignRepLaw_def, Measure.pi_map_eval]
    simp
  have hint : ∀ i : Fin k,
      Integrable (fun y : Fin k → ℕ → ℝ ↦
        singleTermDiscrepancy (n k (x i)) (μ (x i)) (y i)) (fixedDesignRepLaw k μ σ x) := fun i ↦
    (hcoord i).integrable_fun_comp
      (integrable_singleTermDiscrepancy_gaussianRepMeasure
        (lt_trans (by decide : 2 < 3) (hn i)) (hσ i) (μ (x i)))
  simp_rw [designDiscrepancy_apply]
  rw [integral_fin_sum _ _ hint]
  calc
    ∑ i : Fin k, ∫ y, singleTermDiscrepancy (n k (x i)) (μ (x i)) (y i)
        ∂fixedDesignRepLaw k μ σ x
        = ∑ i : Fin k, ∫ z, singleTermDiscrepancy (n k (x i)) (μ (x i)) z
            ∂gaussianRepMeasure μ σ (x i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Function.comp_def (f := singleTermDiscrepancy (n k (x i)) (μ (x i))),
            (hcoord i).integral_comp (by fun_prop)]
    _ ≤ ∑ _i : Fin k, (2 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            integral_singleTermDiscrepancy_true_le_two (hn i) (hσ i)
    _ = 2 * (k : ℝ) := by simp [mul_comm]

/-- Variance bound `Var[d^1(μ)] ≤ 3 * k` under `fixedDesignRepLaw k μ σ x` when `3 < n k (x i)`
and `0 < σ (x i)`. -/
theorem variance_designDiscrepancy_true_fixedDesign_le {X : Type*} (k : ℕ) (n : ℕ → X → ℕ)
    (μ σ : X → ℝ) (x : Fin k → X) (hn : ∀ i : Fin k, 3 < n k (x i))
    (hσ : ∀ i : Fin k, 0 < σ (x i)) :
    Var[fun y ↦ designDiscrepancy k n x y μ; fixedDesignRepLaw k μ σ x] ≤ 3 * (k : ℝ) := by
  have hmem : ∀ i : Fin k,
      MemLp (singleTermDiscrepancy (n k (x i)) (μ (x i))) 2 (gaussianRepMeasure μ σ (x i)) :=
    fun i ↦ (memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_sq_singleTermDiscrepancy_gaussianRepMeasure (hn i) (hσ i) (μ (x i)))
  simp_rw [designDiscrepancy_apply]
  rw [fixedDesignRepLaw_def]
  have hfun : (∑ i : Fin k, fun y : Fin k → ℕ → ℝ ↦
      singleTermDiscrepancy (n k (x i)) (μ (x i)) (y i)) =
      fun y ↦ ∑ i : Fin k, singleTermDiscrepancy (n k (x i)) (μ (x i)) (y i) :=
    funext fun y ↦ Finset.sum_apply y Finset.univ _
  rw [← hfun, variance_sum_pi hmem]
  calc
    ∑ i : Fin k, Var[singleTermDiscrepancy (n k (x i)) (μ (x i)); gaussianRepMeasure μ σ (x i)]
        ≤ ∑ i : Fin k, ∫ z, singleTermDiscrepancy (n k (x i)) (μ (x i)) z ^ 2
            ∂gaussianRepMeasure μ σ (x i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [variance_eq_sub (hmem i)]
          exact sub_le_self _ (sq_nonneg _)
    _ ≤ ∑ _i : Fin k, (3 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            integral_sq_singleTermDiscrepancy_true_le_three (hn i) (hσ i)
    _ = 3 * (k : ℝ) := by simp [mul_comm]

/-- I.i.d. random-design product measure `(π ⊗ₘ gaussianRepKernel μ σ)^{⊗ k}` on
`Fin k → X × (ℕ → ℝ)` (`V2.tex` Assumptions 1 & 6, lines 127, 137). -/
def randomDesignRepLaw {X : Type*} [MeasurableSpace X] (k : ℕ) (π : Measure X)
    (μ σ : X → ℝ) : Measure (Fin k → X × (ℕ → ℝ)) :=
  Measure.pi fun _ : Fin k ↦ designRepLaw π μ σ

lemma randomDesignRepLaw_def {X : Type*} [MeasurableSpace X] (k : ℕ) (π : Measure X)
    (μ σ : X → ℝ) :
    randomDesignRepLaw k π μ σ = Measure.pi fun _ : Fin k ↦ designRepLaw π μ σ := rfl

instance isProbabilityMeasure_randomDesignRepLaw {X : Type*} [MeasurableSpace X] (k : ℕ)
    (π : Measure X) [IsProbabilityMeasure π] (μ σ : X → ℝ) :
    IsProbabilityMeasure (randomDesignRepLaw k π μ σ) := by
  rw [randomDesignRepLaw_def]; infer_instance

/-- Under `randomDesignRepLaw k π μ σ`, the `k` design-replication pairs `ω i` are mutually
independent with law `designRepLaw π μ σ`. -/
theorem iIndepFun_randomDesignRepLaw {X : Type*} [MeasurableSpace X] (k : ℕ) (π : Measure X)
    [IsProbabilityMeasure π] (μ σ : X → ℝ) :
    iIndepFun (fun (i : Fin k) (ω : Fin k → X × (ℕ → ℝ)) ↦ ω i) (randomDesignRepLaw k π μ σ) ∧
      ∀ i : Fin k, HasLaw (fun ω : Fin k → X × (ℕ → ℝ) ↦ ω i)
        (designRepLaw π μ σ) (randomDesignRepLaw k π μ σ) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [randomDesignRepLaw_def]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  · refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    rw [randomDesignRepLaw_def, Measure.pi_map_eval]
    simp

/-- Expectation formula for `designDiscrepancy` under `randomDesignRepLaw k π μ σ` when each
coordinate term is integrable under `designRepLaw π μ σ`. -/
theorem integral_designDiscrepancy_randomDesign {X : Type*} [MeasurableSpace X] (k : ℕ)
    (π : Measure X) [IsProbabilityMeasure π] {n : ℕ → X → ℕ} {μ σ : X → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) {φ : X → ℝ}
    (hint : Integrable (fun p : X × (ℕ → ℝ) ↦
      singleTermDiscrepancy (n k p.1) (φ p.1) p.2) (designRepLaw π μ σ)) :
    ∫ ω, designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) φ
        ∂randomDesignRepLaw k π μ σ =
      (k : ℝ) * ∫ x, (∫ y, singleTermDiscrepancy (n k x) (φ x) y
        ∂gaussianRepMeasure μ σ x) ∂π := by
  have hcoord := (iIndepFun_randomDesignRepLaw k π μ σ).2
  have hint_i : ∀ i : Fin k,
      Integrable (fun ω : Fin k → X × (ℕ → ℝ) ↦
        singleTermDiscrepancy (n k (ω i).1) (φ (ω i).1) (ω i).2)
        (randomDesignRepLaw k π μ σ) := fun i ↦ (hcoord i).integrable_fun_comp hint
  simp_rw [designDiscrepancy_apply]
  rw [integral_fin_sum _ _ hint_i]
  have hsum : ∑ i : Fin k, ∫ ω, singleTermDiscrepancy (n k (ω i).1) (φ (ω i).1) (ω i).2
      ∂randomDesignRepLaw k π μ σ =
      (k : ℝ) * ∫ p, singleTermDiscrepancy (n k p.1) (φ p.1) p.2 ∂designRepLaw π μ σ := by
    have hterm : ∀ i : Fin k,
        ∫ ω, singleTermDiscrepancy (n k (ω i).1) (φ (ω i).1) (ω i).2
          ∂randomDesignRepLaw k π μ σ =
        ∫ p, singleTermDiscrepancy (n k p.1) (φ p.1) p.2 ∂designRepLaw π μ σ := fun i ↦ by
      rw [← Function.comp_def (f := fun p : X × (ℕ → ℝ) ↦
        singleTermDiscrepancy (n k p.1) (φ p.1) p.2),
        (hcoord i).integral_comp hint.aestronglyMeasurable]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, integral_designRepLaw hμ hσ hint]

private lemma measurable_singleTermDiscrepancy_true_pair {X : Type*} [MeasurableSpace X]
    {m : X → ℕ} (hm : Measurable m) {μ : X → ℝ} (hμ : Measurable μ) :
    Measurable fun p : X × (ℕ → ℝ) ↦ singleTermDiscrepancy (m p.1) (μ p.1) p.2 := by
  have htriple : Measurable fun q : ℕ × (ℝ × (ℕ → ℝ)) ↦
      singleTermDiscrepancy q.1 q.2.1 q.2.2 :=
    measurable_prod_nat fun k ↦ measurable_singleTermDiscrepancy_unc (m := k)
  exact htriple.comp
    ((hm.comp measurable_fst).prodMk ((hμ.comp measurable_fst).prodMk measurable_snd))

private lemma integrable_of_lintegral_designRepLaw_le {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] {μ σ : X → ℝ} (hμ : Measurable μ)
    (hσ : Measurable σ) {g : X × (ℕ → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ p, 0 ≤ g p) {C : ℝ}
    (hbound : ∀ x : X, ∫ y, g (x, y) ∂gaussianRepMeasure μ σ x ≤ C)
    (hint_x : ∀ x : X, Integrable (fun y ↦ g (x, y)) (gaussianRepMeasure μ σ x)) :
    Integrable g (designRepLaw π μ σ) := by
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, designRepLaw_def, Measure.lintegral_compProd hg_meas.eNorm]
  have hinner : ∀ x : X, ∫⁻ y, ‖g (x, y)‖ₑ ∂gaussianRepKernel μ σ x ≤ ENNReal.ofReal C := by
    intro x
    rw [gaussianRepKernel_apply_of_measurable hμ hσ]
    have heq : (∫⁻ y, ‖g (x, y)‖ₑ ∂gaussianRepMeasure μ σ x) =
        ENNReal.ofReal (∫ y, g (x, y) ∂gaussianRepMeasure μ σ x) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_x x) (.of_forall fun y ↦ hg_nonneg (x, y))]
      refine lintegral_congr fun y ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg (x, y))]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (hbound x)
  calc
    ∫⁻ x, ∫⁻ y, ‖g (x, y)‖ₑ ∂gaussianRepKernel μ σ x ∂π
        ≤ ∫⁻ _x : X, ENNReal.ofReal C ∂π := lintegral_mono hinner
    _ = ENNReal.ofReal C * π Set.univ := lintegral_const _
    _ = ENNReal.ofReal C := by rw [measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma integrable_singleTermDiscrepancy_true_designRepLaw {X : Type*}
    [MeasurableSpace X] (k : ℕ) (π : Measure X) [IsProbabilityMeasure π]
    {n : ℕ → X → ℕ} (hn_meas : Measurable (n k)) (hn : ∀ x, 3 < n k x)
    {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ) (hσ_pos : ∀ x, 0 < σ x) :
    Integrable (fun p : X × (ℕ → ℝ) ↦
      singleTermDiscrepancy (n k p.1) (μ p.1) p.2) (designRepLaw π μ σ) :=
  integrable_of_lintegral_designRepLaw_le π hμ hσ
    (measurable_singleTermDiscrepancy_true_pair hn_meas hμ)
    (fun p ↦ singleTermDiscrepancy_nonneg _ _ _)
    (fun x ↦ integral_singleTermDiscrepancy_true_le_two (hn x) (hσ_pos x))
    (fun x ↦ integrable_singleTermDiscrepancy_gaussianRepMeasure
      (lt_trans (by decide : 2 < 3) (hn x)) (hσ_pos x) (μ x))

private lemma integrable_sq_singleTermDiscrepancy_true_designRepLaw {X : Type*}
    [MeasurableSpace X] (k : ℕ) (π : Measure X) [IsProbabilityMeasure π]
    {n : ℕ → X → ℕ} (hn_meas : Measurable (n k)) (hn : ∀ x, 3 < n k x)
    {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ) (hσ_pos : ∀ x, 0 < σ x) :
    Integrable (fun p : X × (ℕ → ℝ) ↦
      singleTermDiscrepancy (n k p.1) (μ p.1) p.2 ^ 2) (designRepLaw π μ σ) :=
  integrable_of_lintegral_designRepLaw_le π hμ hσ
    ((measurable_singleTermDiscrepancy_true_pair hn_meas hμ).pow_const 2)
    (fun _ ↦ sq_nonneg _)
    (fun x ↦ integral_sq_singleTermDiscrepancy_true_le_three (hn x) (hσ_pos x))
    (fun x ↦ integrable_sq_singleTermDiscrepancy_gaussianRepMeasure (hn x) (hσ_pos x) (μ x))

/-- Expectation bound `𝔼[d^1(μ)] ≤ 2 * k` under `randomDesignRepLaw k π μ σ`. -/
theorem integral_designDiscrepancy_true_randomDesign_le {X : Type*} [MeasurableSpace X] (k : ℕ)
    (π : Measure X) [IsProbabilityMeasure π] {n : ℕ → X → ℕ} (hn_meas : Measurable (n k))
    (hn : ∀ x, 3 < n k x) {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_pos : ∀ x, 0 < σ x) :
    ∫ ω, designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ
        ∂randomDesignRepLaw k π μ σ ≤ 2 * (k : ℝ) := by
  have hint := integrable_singleTermDiscrepancy_true_designRepLaw k π hn_meas hn hμ hσ hσ_pos
  rw [integral_designDiscrepancy_randomDesign k π hμ hσ hint]
  have hinner : ∫ x, (∫ y, singleTermDiscrepancy (n k x) (μ x) y ∂gaussianRepMeasure μ σ x) ∂π ≤
      (2 : ℝ) := by
    have hconst : ∫ _x : X, (2 : ℝ) ∂π = 2 := by
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    rw [← hconst]
    have hint_x := ((integrable_designRepLaw_iff hμ hσ hint.aestronglyMeasurable).1 hint).2
    refine integral_mono ?_ (integrable_const 2) fun x ↦
      integral_singleTermDiscrepancy_true_le_two (hn x) (hσ_pos x)
    refine hint_x.congr (.of_forall fun x ↦ ?_)
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (singleTermDiscrepancy_nonneg _ _ _)])
  calc
    (k : ℝ) * ∫ x, (∫ y, singleTermDiscrepancy (n k x) (μ x) y ∂gaussianRepMeasure μ σ x) ∂π
        ≤ (k : ℝ) * 2 := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg k)
    _ = 2 * (k : ℝ) := mul_comm _ _

/-- Variance bound `Var[d^1(μ)] ≤ 3 * k` under `randomDesignRepLaw k π μ σ`. -/
theorem variance_designDiscrepancy_true_randomDesign_le {X : Type*} [MeasurableSpace X] (k : ℕ)
    (π : Measure X) [IsProbabilityMeasure π] {n : ℕ → X → ℕ} (hn_meas : Measurable (n k))
    (hn : ∀ x, 3 < n k x) {μ σ : X → ℝ} (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_pos : ∀ x, 0 < σ x) :
    Var[fun ω ↦ designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ;
      randomDesignRepLaw k π μ σ] ≤ 3 * (k : ℝ) := by
  rcases k with _ | k
  · simp_rw [designDiscrepancy_apply, Finset.univ_eq_empty, Finset.sum_empty]
    rw [variance_eq_sub (memLp_const 0)]
    simp
  · have hm_f := measurable_singleTermDiscrepancy_true_pair hn_meas hμ
    have hsq := integrable_sq_singleTermDiscrepancy_true_designRepLaw (k + 1) π hn_meas hn hμ hσ
      hσ_pos
    have hmem : ∀ _i : Fin (k + 1),
        MemLp (fun p : X × (ℕ → ℝ) ↦ singleTermDiscrepancy (n (k + 1) p.1) (μ p.1) p.2) 2
          (designRepLaw π μ σ) := fun _ ↦
      (memLp_two_iff_integrable_sq hm_f.aestronglyMeasurable).2 hsq
    simp_rw [designDiscrepancy_apply]
    rw [randomDesignRepLaw_def]
    have hfun : (∑ _i : Fin (k + 1), fun ω : Fin (k + 1) → X × (ℕ → ℝ) ↦
        singleTermDiscrepancy (n (k + 1) (ω _i).1) (μ (ω _i).1) (ω _i).2) =
        fun ω ↦ ∑ i : Fin (k + 1),
          singleTermDiscrepancy (n (k + 1) (ω i).1) (μ (ω i).1) (ω i).2 :=
      funext fun ω ↦ Finset.sum_apply ω Finset.univ _
    rw [← hfun, variance_sum_pi hmem]
    have hsingle : Var[fun p : X × (ℕ → ℝ) ↦
        singleTermDiscrepancy (n (k + 1) p.1) (μ p.1) p.2; designRepLaw π μ σ] ≤ 3 := by
      rw [variance_eq_sub (hmem 0)]
      refine (sub_le_self _ (sq_nonneg _)).trans ?_
      simp only [Pi.pow_apply]
      rw [integral_designRepLaw hμ hσ hsq]
      have hconst : ∫ _x : X, (3 : ℝ) ∂π = 3 := by
        rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      rw [← hconst]
      have hint_x := ((integrable_designRepLaw_iff hμ hσ hsq.aestronglyMeasurable).1 hsq).2
      refine integral_mono ?_ (integrable_const 3) fun x ↦
        integral_sq_singleTermDiscrepancy_true_le_three (hn x) (hσ_pos x)
      refine hint_x.congr (.of_forall fun x ↦ ?_)
      exact integral_congr_ae (.of_forall fun y ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    calc
      ∑ _i : Fin (k + 1), Var[fun p : X × (ℕ → ℝ) ↦
          singleTermDiscrepancy (n (k + 1) p.1) (μ p.1) p.2; designRepLaw π μ σ]
          ≤ ∑ _i : Fin (k + 1), (3 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hsingle
      _ = 3 * ((k + 1 : ℕ) : ℝ) := by simp [mul_comm]

end ProductDesignLaws

/-! ### Discrepancy Cutoff $D_\alpha$, Plausible Optima Control, and Lower Confidence Bound -/

section CutoffAndCoverage

/-- The $(1 - \alpha)$-quantile discrepancy cutoff $D_\alpha$ of a reference null distribution `ν`
(`V2.tex` line 98). -/
def discrepancyCutoff (ν : Measure ℝ) (α : ℝ) : ℝ :=
  ν.quantile (1 - α)

lemma discrepancyCutoff_def (ν : Measure ℝ) (α : ℝ) :
    discrepancyCutoff ν α = ν.quantile (1 - α) := rfl

/-- Fixed-design $(1 - \alpha)$-quantile discrepancy cutoff $D_\alpha$ of $d^1(\mu)$ under
`fixedDesignRepLaw k μ σ x`. -/
def fixedDesignCutoff {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (μ σ : X → ℝ)
    (x : Fin k → X) (α : ℝ) : ℝ :=
  discrepancyCutoff
    ((fixedDesignRepLaw k μ σ x).map (fun y ↦ designDiscrepancy k n x y μ)) α

lemma fixedDesignCutoff_def {X : Type*} (k : ℕ) (n : ℕ → X → ℕ) (μ σ : X → ℝ)
    (x : Fin k → X) (α : ℝ) :
    fixedDesignCutoff k n μ σ x α = discrepancyCutoff
      ((fixedDesignRepLaw k μ σ x).map (fun y ↦ designDiscrepancy k n x y μ)) α := rfl

/-- Random-design $(1 - \alpha)$-quantile discrepancy cutoff $D_\alpha$ of $d^1(\mu)$ under
`randomDesignRepLaw k π μ σ`. -/
def randomDesignCutoff {X : Type*} [MeasurableSpace X] (k : ℕ) (π : Measure X)
    (n : ℕ → X → ℕ) (μ σ : X → ℝ) (α : ℝ) : ℝ :=
  discrepancyCutoff
    ((randomDesignRepLaw k π μ σ).map
      (fun ω ↦ designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ)) α

lemma randomDesignCutoff_def {X : Type*} [MeasurableSpace X] (k : ℕ) (π : Measure X)
    (n : ℕ → X → ℕ) (μ σ : X → ℝ) (α : ℝ) :
    randomDesignCutoff k π n μ σ α = discrepancyCutoff
      ((randomDesignRepLaw k π μ σ).map
        (fun ω ↦ designDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) μ)) α := rfl

private lemma measureReal_Iic_add_Ioi (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ν.real (Iic x) + ν.real (Ioi x) = 1 := by
  rw [measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
  have h := prob_add_prob_compl (μ := ν) (measurableSet_Iic (a := x))
  rw [compl_Iic] at h
  rw [h, ENNReal.toReal_one]

/-- Upper tail bound `ν.real (Ioi (discrepancyCutoff ν α)) ≤ α` for any probability measure `ν`
and `0 < α` (`V2.tex` line 103). -/
theorem measureReal_Ioi_discrepancyCutoff_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα0 : 0 < α) :
    ν.real (Ioi (discrepancyCutoff ν α)) ≤ α := by
  have hle : 1 - α ≤ cdf ν (discrepancyCutoff ν α) :=
    ν.le_cdf_quantile (by linarith : 1 - α < 1)
  rw [cdf_eq_real] at hle
  have hcompl := measureReal_Iic_add_Ioi ν (discrepancyCutoff ν α)
  linarith

/-- Lower cumulative bound `1 - α ≤ ν.real (Iic (discrepancyCutoff ν α))` for `0 < α`. -/
theorem le_measureReal_Iic_discrepancyCutoff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα0 : 0 < α) :
    1 - α ≤ ν.real (Iic (discrepancyCutoff ν α)) := by
  have hle : 1 - α ≤ cdf ν (discrepancyCutoff ν α) :=
    ν.le_cdf_quantile (by linarith : 1 - α < 1)
  rwa [cdf_eq_real] at hle

/-- Chebyshev upper bound on `discrepancyCutoff (P.map T) α / k`: whenever `MemLp T 2 P`,
`Var[T; P] ≤ 3 * k`, and `3 < k * α * η ^ 2`, the normalized $(1 - \alpha)$-quantile satisfies
`discrepancyCutoff (P.map T) α / k ≤ (∫ ω, T ω ∂P) / k + η`. -/
theorem discrepancyCutoff_div_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT_meas : Measurable T) (hT_mem : MemLp T 2 P)
    {k : ℕ} (hk : 0 < k) (hT_var : Var[T; P] ≤ 3 * (k : ℝ))
    {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (hk_large : 3 < (k : ℝ) * α * η ^ 2) :
    discrepancyCutoff (P.map T) α / (k : ℝ) ≤ (∫ ω, T ω ∂P) / (k : ℝ) + η := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hcheb := meas_ge_le_variance_div_sq hT_mem (c := (k : ℝ) * η) (by positivity)
  have hvar_nonneg : 0 ≤ Var[T; P] := variance_nonneg T P
  have hprob_gt : (P.map T).real (Ioi ((∫ ω, T ω ∂P) + (k : ℝ) * η)) < α := by
    have hsub : T ⁻¹' Ioi ((∫ ω, T ω ∂P) + (k : ℝ) * η) ⊆
        {ω | (k : ℝ) * η ≤ |T ω - P[T]|} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq] at hω ⊢
      exact le_trans (by linarith) (le_abs_self _)
    rw [measureReal_def, Measure.map_apply hT_meas measurableSet_Ioi]
    have hlt1 : P (T ⁻¹' Ioi ((∫ ω, T ω ∂P) + (k : ℝ) * η)) ≤
        ENNReal.ofReal (Var[T; P] / ((k : ℝ) * η) ^ 2) := (measure_mono hsub).trans hcheb
    have hreal_le : (P (T ⁻¹' Ioi ((∫ ω, T ω ∂P) + (k : ℝ) * η))).toReal ≤
        Var[T; P] / ((k : ℝ) * η) ^ 2 := by
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt1).trans ?_
      rw [ENNReal.toReal_ofReal (div_nonneg hvar_nonneg (sq_nonneg _))]
    have hden : 0 < ((k : ℝ) * η) ^ 2 := by positivity
    have hbound : Var[T; P] / ((k : ℝ) * η) ^ 2 < α := by
      rw [div_lt_iff₀ hden]
      calc
        Var[T; P] ≤ 3 * (k : ℝ) := hT_var
        _ < ((k : ℝ) * α * η ^ 2) * (k : ℝ) :=
              mul_lt_mul_of_pos_right hk_large hkR
        _ = α * ((k : ℝ) * η) ^ 2 := by ring
    exact hreal_le.trans_lt hbound
  have _ : IsProbabilityMeasure (P.map T) :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcompl := measureReal_Iic_add_Ioi (P.map T) ((∫ ω, T ω ∂P) + (k : ℝ) * η)
  have hcdf : 1 - α ≤ cdf (P.map T) ((∫ ω, T ω ∂P) + (k : ℝ) * η) := by
    rw [cdf_eq_real]
    linarith
  have hq : discrepancyCutoff (P.map T) α ≤ (∫ ω, T ω ∂P) + (k : ℝ) * η :=
    ((P.map T).quantile_le_iff (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1)).2 hcdf
  rw [div_le_iff₀ hkR]
  calc
    discrepancyCutoff (P.map T) α ≤ (∫ ω, T ω ∂P) + (k : ℝ) * η := hq
    _ = ((∫ ω, T ω ∂P) / (k : ℝ) + η) * (k : ℝ) := by
          field_simp [hkR.ne']

private lemma prob_event_gt_cutoff_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T F : Ω → ℝ} (hT : Measurable T) (hFT : ∀ ω, F ω ≤ T ω)
    {α : ℝ} (hα0 : 0 < α) :
    P.real {ω | discrepancyCutoff (P.map T) α < F ω} ≤ α := by
  have _ : IsProbabilityMeasure (P.map T) :=
    ⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsub : {ω | discrepancyCutoff (P.map T) α < F ω} ⊆
      T ⁻¹' Ioi (discrepancyCutoff (P.map T) α) := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi] at hω ⊢
    exact hω.trans_le (hFT ω)
  calc
    P.real {ω | discrepancyCutoff (P.map T) α < F ω}
        ≤ P.real (T ⁻¹' Ioi (discrepancyCutoff (P.map T) α)) := measureReal_mono hsub
    _ = (P.map T).real (Ioi (discrepancyCutoff (P.map T) α)) := by
          rw [measureReal_def, measureReal_def, Measure.map_apply hT measurableSet_Ioi]
    _ ≤ α := measureReal_Ioi_discrepancyCutoff_le (P.map T) hα0

private lemma prob_cutoff_le_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) {E : Set Ω} {α : ℝ}
    (hsub : ∀ ω, T ω ≤ discrepancyCutoff (P.map T) α → ω ∈ E) (hα0 : 0 < α) :
    1 - α ≤ P.real E := by
  have _ : IsProbabilityMeasure (P.map T) :=
    ⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  calc
    1 - α ≤ (P.map T).real (Iic (discrepancyCutoff (P.map T) α)) :=
          le_measureReal_Iic_discrepancyCutoff (P.map T) hα0
    _ = P.real (T ⁻¹' Iic (discrepancyCutoff (P.map T) α)) := by
          rw [measureReal_def, measureReal_def, Measure.map_apply hT measurableSet_Iic]
    _ ≤ P.real E := measureReal_mono fun ω hω ↦ hsub ω hω

/-- **Section 1 Plausible Optima Type-I error bound (fixed design, `V2.tex` lines 99–105)**:
if `μ ∈ lipschitzClass L_star`, `x₀ ∈ feasibilityAcceptableSet μ c`, and `D_α` is
`fixedDesignCutoff k n μ σ x α`, then the probability of falsely declaring `x₀` unfeasible
is at most `α`. -/
theorem fixedDesign_plausibleOptima_typeI_error_le {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (n : ℕ → X → ℕ) (μ σ : X → ℝ) (x : Fin k → X) {L_star c α : ℝ}
    (hμ : μ ∈ lipschitzClass L_star) {x₀ : X} (hx₀ : x₀ ∈ feasibilityAcceptableSet μ c)
    (hα0 : 0 < α) :
    (fixedDesignRepLaw k μ σ x).real
      {y | fixedDesignCutoff k n μ σ x α <
        infDesignDiscrepancy k n x y (feasibleLipschitzClass L_star c x₀)} ≤ α := by
  rw [fixedDesignCutoff_def]
  exact prob_event_gt_cutoff_le (fixedDesignRepLaw k μ σ x)
    (measurable_designDiscrepancy_right n x μ)
    (fun y ↦ infDesignDiscrepancy_le_of_mem k n x y
      (mem_feasibleLipschitzClass_of_mem_feasibilityAcceptableSet hμ hx₀))
    hα0

/-- Uniform Type-I error bound `⨆ x₀ ∈ feasibilityAcceptableSet μ c, ... ≤ α` in the feasibility
problem (`V2.tex` line 101). -/
theorem iSup_feasibility_fixedDesign_plausibleOptima_typeI_error_le {X : Type*}
    [PseudoMetricSpace X] [Nonempty X] (k : ℕ) (n : ℕ → X → ℕ) (μ σ : X → ℝ) (x : Fin k → X)
    {L_star c α : ℝ} (hμ : μ ∈ lipschitzClass L_star) (hα0 : 0 < α) :
    (⨆ x₀ ∈ feasibilityAcceptableSet μ c,
      (fixedDesignRepLaw k μ σ x).real
        {y | fixedDesignCutoff k n μ σ x α <
          infDesignDiscrepancy k n x y (feasibleLipschitzClass L_star c x₀)}) ≤ α := by
  refine ciSup_le fun x₀ ↦ ?_
  by_cases hx₀ : x₀ ∈ feasibilityAcceptableSet μ c
  · simp only [hx₀, ciSup_unique]
    exact fixedDesign_plausibleOptima_typeI_error_le k n μ σ x hμ hx₀ hα0
  · simp [hx₀, hα0.le]

/-- Uniform Type-I error bound `⨆ x₀ ∈ screeningAcceptableSet μ, ... ≤ α` in the screening
problem (`V2.tex` lines 85, 101). -/
theorem iSup_screening_fixedDesign_plausibleOptima_typeI_error_le {X : Type*}
    [PseudoMetricSpace X] [Nonempty X] (k : ℕ) (n : ℕ → X → ℕ) (μ σ : X → ℝ) (x : Fin k → X)
    {L_star α : ℝ} (hμ : μ ∈ lipschitzClass L_star) (hα0 : 0 < α) :
    (⨆ x₀ ∈ screeningAcceptableSet μ,
      (fixedDesignRepLaw k μ σ x).real
        {y | fixedDesignCutoff k n μ σ x α <
          infDesignDiscrepancy k n x y (feasibleLipschitzClass L_star (μ x₀) x₀)}) ≤ α := by
  refine ciSup_le fun x₀ ↦ ?_
  by_cases hx₀ : x₀ ∈ screeningAcceptableSet μ
  · simp only [hx₀, ciSup_unique]
    exact fixedDesign_plausibleOptima_typeI_error_le k n μ σ x hμ (le_refl (μ x₀)) hα0
  · simp [hx₀, hα0.le]

/-- **Section 1 Plausible Optima Type-I error bound (random design, `V2.tex` lines 99–105)**:
under `randomDesignRepLaw k π μ σ`, the Type-I error at any `x₀ ∈ feasibilityAcceptableSet μ c`
is at most `α`. -/
theorem randomDesign_plausibleOptima_typeI_error_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (k : ℕ) (π : Measure X) [IsProbabilityMeasure π] {n : ℕ → X → ℕ}
    (hn : Measurable (n k)) {μ σ : X → ℝ} (hμ_meas : Measurable μ) {L_star c α : ℝ}
    (hμ : μ ∈ lipschitzClass L_star) {x₀ : X} (hx₀ : x₀ ∈ feasibilityAcceptableSet μ c)
    (hα0 : 0 < α) :
    (randomDesignRepLaw k π μ σ).real
      {ω | randomDesignCutoff k π n μ σ α <
        infDesignDiscrepancy k n (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
          (feasibleLipschitzClass L_star c x₀)} ≤ α := by
  have hpair : Measurable fun ω : Fin k → X × (ℕ → ℝ) ↦
      ((fun i ↦ (ω i).1), (fun i ↦ (ω i).2)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  rw [randomDesignCutoff_def]
  exact prob_event_gt_cutoff_le (randomDesignRepLaw k π μ σ)
    ((measurable_designDiscrepancy hn hμ_meas).comp hpair)
    (fun ω ↦ infDesignDiscrepancy_le_of_mem k n _ _
      (mem_feasibleLipschitzClass_of_mem_feasibilityAcceptableSet hμ hx₀))
    hα0

/-- Lower confidence bound $\hat{\lambda}_\alpha$ on the Lipschitz constant obtained by test
inversion (`V2.tex` line 117):
`sInf {L : ℝ | 0 ≤ L ∧ infDesignDiscrepancy k n x y (lipschitzClass L) ≤ D_α}`. -/
def lipschitzLowerConfidenceBound {X : Type*} [PseudoMetricSpace X] (k : ℕ) (n : ℕ → X → ℕ)
    (x : Fin k → X) (y : Fin k → ℕ → ℝ) (D_α : ℝ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ infDesignDiscrepancy k n x y (lipschitzClass L) ≤ D_α}

lemma lipschitzLowerConfidenceBound_def {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (n : ℕ → X → ℕ) (x : Fin k → X) (y : Fin k → ℕ → ℝ) (D_α : ℝ) :
    lipschitzLowerConfidenceBound k n x y D_α =
      sInf {L : ℝ | 0 ≤ L ∧ infDesignDiscrepancy k n x y (lipschitzClass L) ≤ D_α} := rfl

/-- Nonnegativity of `lipschitzLowerConfidenceBound`. -/
lemma lipschitzLowerConfidenceBound_nonneg {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (n : ℕ → X → ℕ) (x : Fin k → X) (y : Fin k → ℕ → ℝ) (D_α : ℝ) :
    0 ≤ lipschitzLowerConfidenceBound k n x y D_α := by
  rw [lipschitzLowerConfidenceBound_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1

/-- Deterministic upper bound `lipschitzLowerConfidenceBound ... ≤ L_star` whenever `0 ≤ L_star`
and `infDesignDiscrepancy k n x y (lipschitzClass L_star) ≤ D_α`. -/
lemma lipschitzLowerConfidenceBound_le_of_le {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (n : ℕ → X → ℕ) (x : Fin k → X) (y : Fin k → ℕ → ℝ) {D_α L_star : ℝ}
    (hL : 0 ≤ L_star) (hinf : infDesignDiscrepancy k n x y (lipschitzClass L_star) ≤ D_α) :
    lipschitzLowerConfidenceBound k n x y D_α ≤ L_star := by
  rw [lipschitzLowerConfidenceBound_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hL, hinf⟩

/-- Deterministic lower bound `L ≤ lipschitzLowerConfidenceBound ...` whenever
`D_α < infDesignDiscrepancy k n x y (lipschitzClass L)` and the feasible `L`-set is nonempty. -/
lemma le_lipschitzLowerConfidenceBound_of_lt {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (n : ℕ → X → ℕ) (x : Fin k → X) (y : Fin k → ℕ → ℝ) {D_α L L_star : ℝ}
    (hgt : D_α < infDesignDiscrepancy k n x y (lipschitzClass L))
    (hL_star : 0 ≤ L_star)
    (hinf_star : infDesignDiscrepancy k n x y (lipschitzClass L_star) ≤ D_α) :
    L ≤ lipschitzLowerConfidenceBound k n x y D_α := by
  rw [lipschitzLowerConfidenceBound_def]
  refine le_csInf ⟨L_star, hL_star, hinf_star⟩ fun L' hL' ↦ ?_
  by_contra hnot
  push Not at hnot
  have hsub : lipschitzClass (X := X) L' ⊆ lipschitzClass L := lipschitzClass_mono hnot.le
  have hne : (lipschitzClass (X := X) L').Nonempty := lipschitzClass_nonempty_iff.mpr hL'.1
  have hanti := infDesignDiscrepancy_anti k n x y hne hsub
  linarith [hL'.2]

/-- **Finite-sample coverage of $\hat{\lambda}_\alpha$ (fixed design, `V2.tex` line 119)**:
when `μ ∈ lipschitzClass L_star` and `0 < α`,
`1 - α ≤ (fixedDesignRepLaw k μ σ x).real {y | lipschitzLowerConfidenceBound k n x y D_α ≤ L_star}`.
-/
theorem fixedDesign_lipschitzLowerConfidenceBound_coverage {X : Type*} [PseudoMetricSpace X]
    (k : ℕ) (n : ℕ → X → ℕ) (μ σ : X → ℝ) (x : Fin k → X) {L_star α : ℝ}
    (hμ : μ ∈ lipschitzClass L_star) (hα0 : 0 < α) :
    1 - α ≤ (fixedDesignRepLaw k μ σ x).real
      {y | lipschitzLowerConfidenceBound k n x y (fixedDesignCutoff k n μ σ x α) ≤ L_star} := by
  rw [fixedDesignCutoff_def]
  exact prob_cutoff_le_event (fixedDesignRepLaw k μ σ x)
    (measurable_designDiscrepancy_right n x μ)
    (fun y hy ↦ lipschitzLowerConfidenceBound_le_of_le k n x y hμ.1
      ((infDesignDiscrepancy_le_of_mem k n x y hμ).trans hy))
    hα0

/-- **Finite-sample coverage of $\hat{\lambda}_\alpha$ (random design, `V2.tex` line 119)**:
when `μ ∈ lipschitzClass L_star` and `0 < α`,
`1 - α ≤ (randomDesignRepLaw k π μ σ).real {ω | lipschitzLowerConfidenceBound ... ≤ L_star}`. -/
theorem randomDesign_lipschitzLowerConfidenceBound_coverage {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (k : ℕ) (π : Measure X) [IsProbabilityMeasure π] {n : ℕ → X → ℕ}
    (hn : Measurable (n k)) {μ σ : X → ℝ} (hμ_meas : Measurable μ) {L_star α : ℝ}
    (hμ : μ ∈ lipschitzClass L_star) (hα0 : 0 < α) :
    1 - α ≤ (randomDesignRepLaw k π μ σ).real
      {ω | lipschitzLowerConfidenceBound k n (fun i ↦ (ω i).1)
        (fun i ↦ (ω i).2) (randomDesignCutoff k π n μ σ α) ≤ L_star} := by
  have hpair : Measurable fun ω : Fin k → X × (ℕ → ℝ) ↦
      ((fun i ↦ (ω i).1), (fun i ↦ (ω i).2)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  rw [randomDesignCutoff_def]
  exact prob_cutoff_le_event (randomDesignRepLaw k π μ σ)
    ((measurable_designDiscrepancy hn hμ_meas).comp hpair)
    (fun ω hω ↦ lipschitzLowerConfidenceBound_le_of_le k n _ _ hμ.1
      ((infDesignDiscrepancy_le_of_mem k n _ _ hμ).trans hω))
    hα0

end CutoffAndCoverage

end Papers.arxiv_2608_03081
