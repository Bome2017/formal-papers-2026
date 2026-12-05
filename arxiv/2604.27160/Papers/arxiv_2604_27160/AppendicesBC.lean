module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gnewuch, Peter Kritzer, Klaus
   Ritter, "Embeddings of Reproducing Kernel Hilbert Spaces with General Weights",
   arXiv:2604.27160 (v1), https://arxiv.org/abs/2604.27160v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2604_27160.SumOperator

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Order.Zorn

/-!
# Finite Measures on Coordinate Subsets and Maximal Completely Monotone Weights

Formalization of Appendices B and C of Michael Gnewuch, Peter Kritzer, and Klaus Ritter,
*Embeddings of Reproducing Kernel Hilbert Spaces with General Weights* (`arXiv:2604.27160v1`),
under standard Lean axioms:
1. Identification of finite measures on the power set of $\mathcal{U}_d$ with summable weights
   $\mathcal{S}_{d,1}$ (densities with respect to counting measure), cumulative distribution
   functions $\gamma^\uparrow = T^\uparrow_{d,1} \gamma$, discrete derivatives
   $T^\downarrow_{d,1} \gamma^\uparrow = \gamma$, iterated difference formulas, and the
   measure-continuity derivation of the $\sigma$-continuity property of $\mathcal{A}_\infty$.
2. Existence of maximal completely monotone minorants in
   $\Gamma = \{\widetilde{\gamma} \in \mathcal{M}_d : \widetilde{\gamma} \le \gamma\}$ via Zorn's
   lemma, together with an explicit two-dimensional weight $\gamma \in \mathcal{W}_2 \setminus
   \mathcal{M}_2$ admitting distinct maximal elements in $\Gamma$ and therefore no greatest
   element.

## Main declarations

* `Papers.arxiv_2604_27160.measurableSpace_subset_eq_top`,
  `Papers.arxiv_2604_27160.measureToWeight`, `Papers.arxiv_2604_27160.weightToMeasure`,
  `Papers.arxiv_2604_27160.finiteMeasureSummableWeightEquiv`: verification that the canonical
  `MeasurableSpace (Subset d)` coincides with the power-set $\sigma$-algebra `⊤`, and the
  bijection between finite measures on $\mathcal{U}_d$ and summable weights $\mathcal{S}_{d,1}$.
* `Papers.arxiv_2604_27160.sumOp_one_eq_weightToMeasure`,
  `Papers.arxiv_2604_27160.invSumOp_sumOp`,
  `Papers.arxiv_2604_27160.diffOp_sumOp_one_eq_weightToMeasure`,
  `Papers.arxiv_2604_27160.converse_cdf_representation`: cumulative distribution function,
  derivative-equals-density, iterated difference, and converse CDF identities.
* `Papers.arxiv_2604_27160.tailDisjointSet`, `Papers.arxiv_2604_27160.iInter_tailDisjointSet`,
  `Papers.arxiv_2604_27160.iUnion_iInter_tailDisjointSet`,
  `Papers.arxiv_2604_27160.sumOp_one_eq_weightToMeasure_iUnion_iInter`,
  `Papers.arxiv_2604_27160.limUnder_diffOp_sumOp_one_eq_weightToMeasure_iInter`,
  `Papers.arxiv_2604_27160.tendsto_limUnder_diffOp_sumOp_one`: sets $A(s,r)$ and the
  $\sigma$-continuity limit derivation on $\mathcal{U}_\infty$.
* `Papers.arxiv_2604_27160.cmLowerCone`,
  `Papers.arxiv_2604_27160.exists_maximal_cmLowerCone_of_isWeight`,
  `Papers.arxiv_2604_27160.exists_maximal_cmLowerCone`: lower cone $\Gamma$ and existence of
  maximal completely monotone minorants.
* `Papers.arxiv_2604_27160.linearSumOp`, `Papers.arxiv_2604_27160.linearInvSumOp`,
  `Papers.arxiv_2604_27160.linearSumEquiv`,
  `Papers.arxiv_2604_27160.isCompletelyMonotone_fin_iff_linearInvSumOp_nonneg`: unconstrained
  linear sum operator $T$ and inverse $T^{-1}$ on $\mathbb{R}^{\mathcal{U}_d}$ for finite $d$.
* `Papers.arxiv_2604_27160.exmpGamma`, `Papers.arxiv_2604_27160.exmpEta`,
  `Papers.arxiv_2604_27160.exmpZeta`,
  `Papers.arxiv_2604_27160.maximal_cmLowerCone_exmpEta_zero`,
  `Papers.arxiv_2604_27160.maximal_cmLowerCone_exmpZeta_zero`,
  `Papers.arxiv_2604_27160.not_exists_isGreatest_cmLowerCone_exmpGamma`: explicit $d = 2$
  counterexample showing $\Gamma$ need not possess a greatest element.

## Source correspondence

`Gnewuch_Kritzer_Ritter_2026.tex` (`arXiv:2604.27160v1`):
* Appendix B (`\label{r8}`, lines 3320–3382): `measurableSpace_subset_eq_top`, `measureToWeight`,
  `weightToMeasure`, `finiteMeasureSummableWeightEquiv`, `sumOp_one_eq_weightToMeasure`,
  `invSumOp_sumOp`, `diffOp_sumOp_one_eq_weightToMeasure`, `tailDisjointSet`,
  `iInter_tailDisjointSet`, `iUnion_iInter_tailDisjointSet`,
  `sumOp_one_eq_weightToMeasure_iUnion_iInter`,
  `limUnder_diffOp_sumOp_one_eq_weightToMeasure_iInter`,
  `tendsto_weightToMeasure_iInter_tailDisjointSet`, `tendsto_limUnder_diffOp_sumOp_one`,
  `converse_cdf_representation`.
* Appendix C (`\label{a3}`, lines 3383–3521): `cmLowerCone`, Lemma `\label{Lemma:Zorn}`
  (`exists_maximal_cmLowerCone_of_isWeight`, `exists_maximal_cmLowerCone`), and the unnumbered
  Example (lines 3459–3520: `linearSumOp`, `linearInvSumOp`, `linearSumEquiv`,
  `isCompletelyMonotone_fin_iff_linearInvSumOp_nonneg`, `exmpGamma`, `exmpEta`, `exmpZeta`,
  `maximal_cmLowerCone_exmpEta_zero`, `maximal_cmLowerCone_exmpZeta_zero`,
  `not_exists_isGreatest_cmLowerCone_exmpGamma`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open MeasureTheory

namespace Papers.arxiv_2604_27160

/-! ### Appendix B: Finite Measures, CDFs, and Densities on $\mathcal{U}_d$ -/

/-- The canonical measurable space on $\mathcal{U}_d$ is the discrete power-set $\sigma$-algebra
`⊤`. -/
theorem measurableSpace_subset_eq_top (d : Dim) :
    (inferInstance : MeasurableSpace (Subset d)) = ⊤ :=
  MeasurableSpace.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ MeasurableSet.of_discrete⟩

/-- Pointwise singleton-mass weight $\gamma_u := \mu(\{u\})$ associated to a measure $\mu$ on
the power set of $\mathcal{U}_d$. -/
noncomputable def measureToWeight {d : Dim} (μ : Measure (Subset d)) (u : Subset d) : ℝ :=
  (μ {u}).toReal

theorem measureToWeight_def {d : Dim} (μ : Measure (Subset d)) :
    measureToWeight μ = fun u ↦ (μ {u}).toReal := by rfl

@[simp, grind =]
theorem measureToWeight_apply {d : Dim} (μ : Measure (Subset d)) (u : Subset d) :
    measureToWeight μ u = (μ {u}).toReal := by rfl

/-- Measure on the power set of $\mathcal{U}_d$ having density
$w \mapsto \mathrm{ofReal}(\gamma_w)$ with respect to counting measure. -/
noncomputable def weightToMeasure {d : Dim} (γ : Subset d → ℝ) : Measure (Subset d) :=
  Measure.count.withDensity (fun w ↦ ENNReal.ofReal (γ w))

theorem weightToMeasure_def {d : Dim} (γ : Subset d → ℝ) :
    weightToMeasure γ = Measure.count.withDensity (fun w ↦ ENNReal.ofReal (γ w)) := by rfl

/-- Indicator-sum evaluation of `weightToMeasure γ` on any subset $A \subseteq \mathcal{U}_d$. -/
theorem weightToMeasure_apply_indicator {d : Dim} (γ : Subset d → ℝ) (A : Set (Subset d)) :
    weightToMeasure γ A = ∑' w : Subset d, A.indicator (fun w ↦ ENNReal.ofReal (γ w)) w := by
  rw [weightToMeasure_def, withDensity_apply _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count]

/-- `weightToMeasure γ` evaluates on any subset $A \subseteq \mathcal{U}_d$ by summing
$\mathrm{ofReal}(\gamma_w)$ over $w \in A$. -/
@[simp, grind =]
theorem weightToMeasure_apply {d : Dim} (γ : Subset d → ℝ) (A : Set (Subset d)) :
    weightToMeasure γ A = ∑' w : A, ENNReal.ofReal (γ w) := by
  rw [weightToMeasure_apply_indicator, ← tsum_subtype A (fun w ↦ ENNReal.ofReal (γ w))]

/-- Singleton evaluation of `weightToMeasure γ`. -/
theorem weightToMeasure_singleton {d : Dim} (γ : Subset d → ℝ) (u : Subset d) :
    weightToMeasure γ {u} = ENNReal.ofReal (γ u) := by
  rw [weightToMeasure_apply_indicator]
  simp [Set.indicator]

/-- For any summable weight $\gamma \in \mathcal{S}_{d,1}$, `weightToMeasure γ` is a finite
measure on $\mathcal{U}_d$. -/
theorem isFiniteMeasure_weightToMeasure {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight 1 γ) : IsFiniteMeasure (weightToMeasure γ) := by
  have hs : Summable γ := (isSummableWeight_one_iff_summable.mp hγ).2
  refine ⟨?_⟩
  rw [weightToMeasure_apply_indicator, Set.indicator_univ,
    ← ENNReal.ofReal_tsum_of_nonneg hγ.nonneg hs]
  exact ENNReal.ofReal_lt_top

/-- Real-valued indicator-sum evaluation of `weightToMeasure γ` on $A \subseteq \mathcal{U}_d$
for $\gamma \in \mathcal{S}_{d,1}$. -/
theorem toReal_weightToMeasure_indicator {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight 1 γ) (A : Set (Subset d)) :
    (weightToMeasure γ A).toReal = ∑' w : Subset d, A.indicator γ w := by
  have hs : Summable γ := (isSummableWeight_one_iff_summable.mp hγ).2
  have hnn : ∀ w : Subset d, 0 ≤ A.indicator γ w :=
    fun w ↦ Set.indicator_nonneg (fun v _ ↦ hγ.nonneg v) w
  have hsA : Summable (A.indicator γ) :=
    Summable.of_nonneg_of_le hnn (fun w ↦ Set.indicator_le_self' (fun v _ ↦ hγ.nonneg v) w) hs
  have hcongr : A.indicator (fun w : Subset d ↦ ENNReal.ofReal (γ w)) =
      fun w ↦ ENNReal.ofReal (A.indicator γ w) :=
    funext fun w ↦ by by_cases hw : w ∈ A <;> simp [hw]
  rw [weightToMeasure_apply_indicator, hcongr, ← ENNReal.ofReal_tsum_of_nonneg hnn hsA,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- Real-valued set evaluation $\mu(A) = \sum_{w \in A} \gamma_w$ for
$\mu = \mathrm{weightToMeasure}(\gamma)$ when $\gamma \in \mathcal{S}_{d,1}$. -/
theorem toReal_weightToMeasure_apply {d : Dim} {γ : Subset d → ℝ} (hγ : IsSummableWeight 1 γ)
    (A : Set (Subset d)) :
    (weightToMeasure γ A).toReal = ∑' w : A, γ w := by
  rw [toReal_weightToMeasure_indicator hγ, ← tsum_subtype]

/-- Recovering a nonnegative weight $\gamma \in \mathcal{W}_d$ from the singleton masses of
`weightToMeasure γ`. -/
theorem measureToWeight_weightToMeasure_of_isWeight {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsWeight γ) : measureToWeight (weightToMeasure γ) = γ := by
  ext u
  rw [measureToWeight_apply, weightToMeasure_singleton, ENNReal.toReal_ofReal (hγ.nonneg u)]

/-- Recovering a summable weight $\gamma \in \mathcal{S}_{d,1}$ from `weightToMeasure γ`. -/
theorem measureToWeight_weightToMeasure {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight 1 γ) : measureToWeight (weightToMeasure γ) = γ :=
  measureToWeight_weightToMeasure_of_isWeight hγ.isWeight

private lemma measure_eq_tsum_indicator {d : Dim} (μ : Measure (Subset d))
    (A : Set (Subset d)) :
    μ A = ∑' w : Subset d, A.indicator (fun w ↦ μ {w}) w := by
  classical
  let f : Subset d → Set (Subset d) := fun w ↦ if w ∈ A then {w} else ∅
  have hA : A = ⋃ w : Subset d, f w := by
    ext x
    simp only [Set.mem_iUnion, f]
    exact ⟨fun hx ↦ ⟨x, by simp [hx]⟩, fun ⟨w, hw⟩ ↦ by
      by_cases hwA : w ∈ A
      · simp only [hwA, ↓reduceIte, Set.mem_singleton_iff] at hw
        exact hw ▸ hwA
      · simp [hwA] at hw⟩
  have hdisj : Pairwise fun w₁ w₂ ↦ Disjoint (f w₁) (f w₂) := fun w₁ w₂ hne ↦ by
    dsimp only [f]
    split_ifs <;> simp [hne]
  conv_lhs => rw [hA]
  rw [measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete)]
  exact tsum_congr fun w ↦ by by_cases hw : w ∈ A <;> simp [f, hw]

/-- For any measure $\mu$ on $\mathcal{U}_d$, `measureToWeight μ` is a nonnegative weight. -/
theorem isWeight_measureToWeight {d : Dim} (μ : Measure (Subset d)) :
    IsWeight (measureToWeight μ) :=
  isWeight_iff.mpr fun _ ↦ ENNReal.toReal_nonneg

/-- For any finite measure $\mu$ on $\mathcal{U}_d$, the singleton-mass weight `measureToWeight μ`
belongs to $\mathcal{S}_{d,1}$. -/
theorem isSummableWeight_measureToWeight {d : Dim} (μ : Measure (Subset d))
    [IsFiniteMeasure μ] : IsSummableWeight 1 (measureToWeight μ) := by
  refine isSummableWeight_one_iff_summable.mpr ⟨isWeight_measureToWeight μ, ?_⟩
  refine summable_of_sum_le (c := (μ Set.univ).toReal) (fun _ ↦ ENNReal.toReal_nonneg) fun F ↦ ?_
  have hsum_toReal : (∑ w ∈ F, measureToWeight μ w) = (∑ w ∈ F, μ {w}).toReal := by
    simp only [measureToWeight_apply]
    exact (ENNReal.toReal_sum fun w _ ↦ measure_ne_top μ {w}).symm
  rw [hsum_toReal]
  refine ENNReal.toReal_mono (measure_ne_top μ Set.univ) ?_
  rw [measure_eq_tsum_indicator μ Set.univ, Set.indicator_univ]
  have hs_enn : Summable (fun w : Subset d ↦ μ {w}) := CompleteLattice.summable
  exact hs_enn.sum_le_tsum F (fun _ _ ↦ zero_le)

/-- Every finite measure $\mu$ on $\mathcal{U}_d$ is recovered from its singleton-mass density
`measureToWeight μ` with respect to counting measure. -/
@[simp]
theorem weightToMeasure_measureToWeight {d : Dim} (μ : Measure (Subset d))
    [IsFiniteMeasure μ] : weightToMeasure (measureToWeight μ) = μ := by
  ext A _
  rw [weightToMeasure_apply_indicator, measure_eq_tsum_indicator μ A]
  exact tsum_congr fun w ↦ by by_cases hw : w ∈ A <;> simp [hw]

/-- Real-valued set evaluation $\mu(A) = \sum_{w \in A} \mu(\{w\})$ for any finite measure $\mu$
on $\mathcal{U}_d$. -/
theorem toReal_measure_eq_tsum_measureToWeight {d : Dim} (μ : Measure (Subset d))
    [IsFiniteMeasure μ] (A : Set (Subset d)) :
    (μ A).toReal = ∑' w : A, measureToWeight μ w := by
  have h := toReal_weightToMeasure_apply (isSummableWeight_measureToWeight μ) A
  rwa [weightToMeasure_measureToWeight μ] at h

/-- Equivalence between finite measures on the power set of $\mathcal{U}_d$ and summable weights
$\mathcal{S}_{d,1}$. -/
noncomputable def finiteMeasureSummableWeightEquiv (d : Dim) :
    {μ : Measure (Subset d) // IsFiniteMeasure μ} ≃
      {γ : Subset d → ℝ // IsSummableWeight 1 γ} where
  toFun μ := ⟨measureToWeight μ.1,
    have _ : IsFiniteMeasure μ.1 := μ.2
    isSummableWeight_measureToWeight μ.1⟩
  invFun γ := ⟨weightToMeasure γ.1, isFiniteMeasure_weightToMeasure γ.2⟩
  left_inv μ := by
    have _ : IsFiniteMeasure μ.1 := μ.2
    exact Subtype.ext (weightToMeasure_measureToWeight μ.1)
  right_inv γ := Subtype.ext (measureToWeight_weightToMeasure γ.2)

theorem finiteMeasureSummableWeightEquiv_def (d : Dim) :
    (finiteMeasureSummableWeightEquiv d :
      {μ : Measure (Subset d) // IsFiniteMeasure μ} →
        {γ : Subset d → ℝ // IsSummableWeight 1 γ}) =
      fun μ ↦ ⟨measureToWeight μ.1,
        have _ : IsFiniteMeasure μ.1 := μ.2
        isSummableWeight_measureToWeight μ.1⟩ := by rfl

@[simp, grind =]
theorem finiteMeasureSummableWeightEquiv_apply (d : Dim)
    (μ : {μ : Measure (Subset d) // IsFiniteMeasure μ}) :
    (finiteMeasureSummableWeightEquiv d μ).1 = measureToWeight μ.1 := by rfl

@[simp, grind =]
theorem finiteMeasureSummableWeightEquiv_symm_apply (d : Dim)
    (γ : {γ : Subset d → ℝ // IsSummableWeight 1 γ}) :
    ((finiteMeasureSummableWeightEquiv d).symm γ).1 = weightToMeasure γ.1 := by rfl

/-! ### Cumulative Distribution Functions, Discrete Derivatives, and $\sigma$-Continuity -/

/-- Cumulative distribution function representation
$(T^\uparrow_{d,1} \gamma)_u = \mu(\{w \in \mathcal{U}_d : u \subseteq w\})$ for
$\gamma \in \mathcal{S}_{d,1}$ and $\mu = \mathrm{weightToMeasure}(\gamma)$. -/
theorem sumOp_one_eq_weightToMeasure {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight 1 γ) (u : Subset d) :
    sumOp 1 γ u = (weightToMeasure γ {w : Subset d | u ⊆ w}).toReal := by
  rw [toReal_weightToMeasure_indicator hγ, sumOp_apply]
  exact tsum_congr fun w ↦ by by_cases hw : u ⊆ w <;> simp [hw]

/-- Cumulative distribution function formula directly in terms of a finite measure $\mu$ on
$\mathcal{U}_d$. -/
theorem sumOp_one_measureToWeight {d : Dim} (μ : Measure (Subset d)) [IsFiniteMeasure μ]
    (u : Subset d) :
    sumOp 1 (measureToWeight μ) u = (μ {w : Subset d | u ⊆ w}).toReal := by
  rw [sumOp_one_eq_weightToMeasure (isSummableWeight_measureToWeight μ),
    weightToMeasure_measureToWeight]

/-- Unified left-inverse ("derivative of the CDF equals the density") identity
$T^\downarrow_{d,C} (T^\uparrow_{d,C} \gamma) = \gamma$ across all dimensions
$d \in \mathbb{N}_+ \cup \{\infty\}$ for $C > 0$ and $\gamma \in \mathcal{S}_{d,C}$. -/
theorem invSumOp_sumOp {d : Dim} {C : ℝ} (hC : 0 < C) {γ : Subset d → ℝ}
    (hγ : IsSummableWeight C γ) : invSumOp C (sumOp C γ) = γ := by
  cases d with
  | fin _ => exact invSumOp_sumOp_fin hC γ
  | inf => exact invSumOp_sumOp_inf hC hγ

/-- For any finite measure $\mu$ on $\mathcal{U}_d$, applying the discrete derivative
$T^\downarrow_{d,1}$ to its CDF $T^\uparrow_{d,1} (\mathrm{measureToWeight}\,\mu)$ recovers its
density `measureToWeight μ`. -/
theorem invSumOp_one_sumOp_one_measureToWeight {d : Dim} (μ : Measure (Subset d))
    [IsFiniteMeasure μ] :
    invSumOp 1 (sumOp 1 (measureToWeight μ)) = measureToWeight μ :=
  invSumOp_sumOp zero_lt_one (isSummableWeight_measureToWeight μ)

/-- Iterated difference measure representation
$(\Delta_v (T^\uparrow_{d,1} \gamma))_u = \mu(\{w \in \mathcal{U}_d : u \subseteq w \wedge
v \cap w = \emptyset\})$ for $\gamma \in \mathcal{S}_{d,1}$. -/
theorem diffOp_sumOp_one_eq_weightToMeasure {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsSummableWeight 1 γ) (v u : Subset d) :
    diffOp v (sumOp 1 γ) u =
      (weightToMeasure γ {w : Subset d | u ⊆ w ∧ Disjoint v w}).toReal := by
  rw [diffOp_sumOp hγ v u, toReal_weightToMeasure_indicator hγ]
  exact tsum_congr fun w ↦ by
    by_cases hu : u ⊆ w <;> by_cases hd : Disjoint v w <;> simp [hu, hd, disjoint_comm]

/-- Iterated difference formula directly in terms of a finite measure $\mu$ on $\mathcal{U}_d$. -/
theorem diffOp_sumOp_one_measureToWeight {d : Dim} (μ : Measure (Subset d))
    [IsFiniteMeasure μ] (v u : Subset d) :
    diffOp v (sumOp 1 (measureToWeight μ)) u =
      (μ {w : Subset d | u ⊆ w ∧ Disjoint v w}).toReal := by
  rw [diffOp_sumOp_one_eq_weightToMeasure (isSummableWeight_measureToWeight μ),
    weightToMeasure_measureToWeight]

/-- The set $A(s, r) = \{w \in \mathcal{U}_\infty : ([s] \setminus [r]) \cap w = \emptyset\}$
used in the measure-continuity derivation of $\sigma$-continuity on $\mathcal{U}_\infty$. -/
def tailDisjointSet (s r : ℕ+) : Set (Subset .inf) :=
  {w : Subset .inf | Disjoint (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) w}

theorem tailDisjointSet_def (s r : ℕ+) :
    tailDisjointSet s r = {w : Subset .inf |
      Disjoint (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) w} := by rfl

@[simp, grind =]
theorem mem_tailDisjointSet_iff {s r : ℕ+} {w : Subset .inf} :
    w ∈ tailDisjointSet s r ↔
      Disjoint (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) w := by rfl

/-- For fixed $r \in \mathbb{N}_+$, $s \mapsto A(s, r)$ is antitone. -/
theorem antitone_tailDisjointSet (r : ℕ+) : Antitone (fun s : ℕ+ ↦ tailDisjointSet s r) :=
  fun _ _ hs _ hw ↦
    hw.mono_left (Finset.sdiff_subset_sdiff (prefixSet_mono hs) Finset.Subset.rfl)

/-- For fixed $s \in \mathbb{N}_+$, $r \mapsto A(s, r)$ is monotone. -/
theorem monotone_tailDisjointSet (s : ℕ+) : Monotone (fun r : ℕ+ ↦ tailDisjointSet s r) :=
  fun _ _ hr _ hw ↦
    hw.mono_left (Finset.sdiff_subset_sdiff Finset.Subset.rfl (prefixSet_mono hr))

/-- Intersection identity $\bigcap_{s \in \mathbb{N}_+} A(s, r) =
\{w \in \mathcal{U}_\infty : \max w \le r\}$. -/
theorem iInter_tailDisjointSet (r : ℕ+) :
    (⋂ s : ℕ+, tailDisjointSet s r) = {w : Subset .inf | maxIdx w ≤ r} := by
  ext w
  simp only [Set.mem_iInter, mem_tailDisjointSet_iff, Set.mem_ofPred_eq, maxIdx_le_iff]
  constructor
  · intro h j hjw
    have hdisj := h j.1
    have hj_mem : j ∈ prefixSet .inf (Coord.mkInf j.1) := mem_prefixSet_iff.mpr le_rfl
    have hj_not_sdiff :
        j ∉ prefixSet .inf (Coord.mkInf j.1) \ prefixSet .inf (Coord.mkInf r) :=
      Finset.disjoint_right.mp hdisj hjw
    have hj_r : j ∈ prefixSet .inf (Coord.mkInf r) := by
      by_contra hnot
      exact hj_not_sdiff (Finset.mem_sdiff.mpr ⟨hj_mem, hnot⟩)
    exact mem_prefixSet_iff.mp hj_r
  · intro h s
    refine Finset.disjoint_left.mpr fun j hj_sdiff hjw ↦ ?_
    have hj_not_r : ¬ j ≤ Coord.mkInf r :=
      mem_prefixSet_iff.not.mp (Finset.mem_sdiff.mp hj_sdiff).2
    exact hj_not_r (h j hjw)

/-- Exhaustion identity $\bigcup_{r \in \mathbb{N}_+} \bigcap_{s \in \mathbb{N}_+} A(s, r) =
\mathcal{U}_\infty$. -/
theorem iUnion_iInter_tailDisjointSet :
    (⋃ r : ℕ+, ⋂ s : ℕ+, tailDisjointSet s r) = Set.univ := by
  ext w
  simp only [iInter_tailDisjointSet, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨(maxIdx w).succPNat, by simp [Nat.succPNat_coe]⟩

/-- Exhaustion of $\{w \in \mathcal{U}_\infty : u \subseteq w\}$ by the nested sets
$\{w \in A(s, r) : u \subseteq w\}$. -/
theorem iUnion_iInter_tailDisjointSet_inter_supsets (u : Subset .inf) :
    (⋃ r : ℕ+, ⋂ s : ℕ+, {w ∈ tailDisjointSet s r | u ⊆ w}) = {w : Subset .inf | u ⊆ w} := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr⟩
    exact (hr 1).2
  · intro huw
    have hmem : w ∈ ⋃ r : ℕ+, ⋂ s : ℕ+, tailDisjointSet s r := by
      rw [iUnion_iInter_tailDisjointSet]
      trivial
    rcases Set.mem_iUnion.mp hmem with ⟨r, hr⟩
    exact ⟨r, fun s ↦ ⟨Set.mem_iInter.mp hr s, huw⟩⟩

/-- Measure representation
$\gamma^\uparrow_u = \mu(\bigcup_{r \in \mathbb{N}_+} \bigcap_{s \in \mathbb{N}_+}
\{w \in A(s, r) : u \subseteq w\})$ for $\gamma \in \mathcal{S}_{\infty,1}$. -/
theorem sumOp_one_eq_weightToMeasure_iUnion_iInter
    {γ : Subset .inf → ℝ} (hγ : IsSummableWeight 1 γ) (u : Subset .inf) :
    sumOp 1 γ u =
      (weightToMeasure γ (⋃ r : ℕ+, ⋂ s : ℕ+, {w ∈ tailDisjointSet s r | u ⊆ w})).toReal := by
  rw [iUnion_iInter_tailDisjointSet_inter_supsets, sumOp_one_eq_weightToMeasure hγ]

/-- Inner limit identity
$\lim_{s \to \infty} (\Delta_{[s] \setminus [r]} \gamma^\uparrow)_u =
\mu(\bigcap_{s \in \mathbb{N}_+} \{w \in A(s, r) : u \subseteq w\})$, proved via downward
$\sigma$-continuity of the finite measure $\mu = \mathrm{weightToMeasure}(\gamma)$. -/
theorem limUnder_diffOp_sumOp_one_eq_weightToMeasure_iInter
    {γ : Subset .inf → ℝ} (hγ : IsSummableWeight 1 γ) (r : ℕ+) (u : Subset .inf) :
    (Filter.limUnder Filter.atTop fun s : ℕ+ ↦
      diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r))
        (sumOp 1 γ) u) =
      (weightToMeasure γ (⋂ s : ℕ+, {w ∈ tailDisjointSet s r | u ⊆ w})).toReal := by
  have _ : IsFiniteMeasure (weightToMeasure γ) := isFiniteMeasure_weightToMeasure hγ
  let B : ℕ+ → Set (Subset .inf) := fun s ↦ {w ∈ tailDisjointSet s r | u ⊆ w}
  have hanti : Antitone B := fun s₁ s₂ hs w hw ↦
    ⟨antitone_tailDisjointSet r hs hw.1, hw.2⟩
  have ht_meas : Filter.Tendsto (fun s : ℕ+ ↦ weightToMeasure γ (B s)) Filter.atTop
      (nhds (weightToMeasure γ (⋂ s : ℕ+, B s))) :=
    tendsto_measure_iInter_atTop (fun _ ↦ MeasurableSet.of_discrete.nullMeasurableSet) hanti
      ⟨1, measure_ne_top (weightToMeasure γ) (B 1)⟩
  have ht_real : Filter.Tendsto (fun s : ℕ+ ↦ (weightToMeasure γ (B s)).toReal) Filter.atTop
      (nhds (weightToMeasure γ (⋂ s : ℕ+, B s)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top (weightToMeasure γ) _)).tendsto.comp ht_meas
  have hdiff_eq : (fun s : ℕ+ ↦ diffOp
        (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r)) (sumOp 1 γ) u) =
      fun s ↦ (weightToMeasure γ (B s)).toReal := by
    ext s
    rw [diffOp_sumOp_one_eq_weightToMeasure hγ]
    congr 2
    ext w
    simp [B, and_comm]
  rw [hdiff_eq]
  exact ht_real.limUnder_eq

/-- Outer limit identity
$\lim_{r \to \infty} \mu(\bigcap_{s \in \mathbb{N}_+} \{w \in A(s, r) : u \subseteq w\}) =
\mu(\bigcup_{r \in \mathbb{N}_+} \bigcap_{s \in \mathbb{N}_+} \{w \in A(s, r) : u \subseteq w\})$,
proved via upward $\sigma$-continuity of $\mu = \mathrm{weightToMeasure}(\gamma)$. -/
theorem tendsto_weightToMeasure_iInter_tailDisjointSet
    {γ : Subset .inf → ℝ} (hγ : IsSummableWeight 1 γ) (u : Subset .inf) :
    Filter.Tendsto
      (fun r : ℕ+ ↦ (weightToMeasure γ (⋂ s : ℕ+, {w ∈ tailDisjointSet s r | u ⊆ w})).toReal)
      Filter.atTop
      (nhds (weightToMeasure γ
        (⋃ r : ℕ+, ⋂ s : ℕ+, {w ∈ tailDisjointSet s r | u ⊆ w})).toReal) := by
  have _ : IsFiniteMeasure (weightToMeasure γ) := isFiniteMeasure_weightToMeasure hγ
  let C : ℕ+ → Set (Subset .inf) := fun r ↦ ⋂ s : ℕ+, {w ∈ tailDisjointSet s r | u ⊆ w}
  have hmono : Monotone C := fun r₁ r₂ hr w hw ↦
    Set.mem_iInter.mpr fun s ↦
      let hws := Set.mem_iInter.mp hw s
      ⟨monotone_tailDisjointSet s hr hws.1, hws.2⟩
  have ht_meas : Filter.Tendsto (fun r : ℕ+ ↦ weightToMeasure γ (C r)) Filter.atTop
      (nhds (weightToMeasure γ (⋃ r : ℕ+, C r))) :=
    tendsto_measure_iUnion_atTop hmono
  exact (ENNReal.continuousAt_toReal (measure_ne_top (weightToMeasure γ) _)).tendsto.comp ht_meas

/-- Measure-continuity derivation of
$\lim_{r \to \infty} \lim_{s \to \infty} (\Delta_{[s] \setminus [r]} \gamma^\uparrow)_u =
\gamma^\uparrow_u$ for every $\gamma \in \mathcal{S}_{\infty,1}$ and $u \in \mathcal{U}_\infty$. -/
theorem tendsto_limUnder_diffOp_sumOp_one {γ : Subset .inf → ℝ}
    (hγ : IsSummableWeight 1 γ) (u : Subset .inf) :
    Filter.Tendsto (fun r : ℕ+ ↦ Filter.limUnder Filter.atTop fun s : ℕ+ ↦
      diffOp (prefixSet .inf (Coord.mkInf s) \ prefixSet .inf (Coord.mkInf r))
        (sumOp 1 γ) u) Filter.atTop (nhds (sumOp 1 γ u)) := by
  have ht := tendsto_weightToMeasure_iInter_tailDisjointSet hγ u
  rw [← sumOp_one_eq_weightToMeasure_iUnion_iInter hγ u] at ht
  exact ht.congr fun r ↦ (limUnder_diffOp_sumOp_one_eq_weightToMeasure_iInter hγ r u).symm

/-- Measure-continuity proof that $\gamma^\uparrow = T^\uparrow_{\infty,1} \gamma$ belongs to
$\mathcal{A}_\infty$ for every $\gamma \in \mathcal{S}_{\infty,1}$. -/
theorem isSigmaContCM_sumOp_one_via_measure {γ : Subset .inf → ℝ}
    (hγ : IsSummableWeight 1 γ) : IsSigmaContCM (sumOp 1 γ) :=
  isSigmaContCM_iff.mpr
    ⟨isCompletelyMonotone_sumOp zero_lt_one hγ, tendsto_limUnder_diffOp_sumOp_one hγ⟩

/-- Converse cumulative distribution function representation: every
$\gamma \in T^\uparrow_{d,1}(\mathcal{S}_{d,1})$ satisfies
$\gamma^\downarrow := T^\downarrow_{d,1} \gamma \in \mathcal{S}_{d,1}$,
$T^\uparrow_{d,1} \gamma^\downarrow = \gamma$, and $\gamma_u = \mu(\{w : u \subseteq w\})$ for
the finite measure $\mu$ with density $\gamma^\downarrow$. -/
theorem converse_cdf_representation {d : Dim} {γ : Subset d → ℝ}
    (hγ : γ ∈ sumOp 1 '' {η : Subset d → ℝ | IsSummableWeight 1 η}) :
    IsSummableWeight 1 (invSumOp 1 γ) ∧
      sumOp 1 (invSumOp 1 γ) = γ ∧
      ∀ u : Subset d,
        γ u = (weightToMeasure (invSumOp 1 γ) {w : Subset d | u ⊆ w}).toReal := by
  rcases hγ with ⟨η, hη, rfl⟩
  have hη' : IsSummableWeight 1 η := hη
  have hinv : invSumOp 1 (sumOp 1 η) = η := invSumOp_sumOp zero_lt_one hη'
  refine ⟨by rwa [hinv], congrArg (sumOp 1) hinv, fun u ↦ ?_⟩
  rw [hinv, sumOp_one_eq_weightToMeasure hη' u]

/-! ### Appendix C: Maximal Completely Monotone Weights -/

/-- The lower cone
$\Gamma = \{\widetilde{\gamma} \in \mathcal{M}_d : \widetilde{\gamma} \le \gamma\}$ of completely
monotone weights dominated pointwise by $\gamma$. -/
def cmLowerCone {d : Dim} (γ : Subset d → ℝ) : Set (Subset d → ℝ) :=
  {η | IsCompletelyMonotone η ∧ η ≤ γ}

theorem cmLowerCone_def {d : Dim} (γ : Subset d → ℝ) :
    cmLowerCone γ = {η | IsCompletelyMonotone η ∧ η ≤ γ} := by rfl

@[simp, grind =]
theorem mem_cmLowerCone_iff {d : Dim} {γ η : Subset d → ℝ} :
    η ∈ cmLowerCone γ ↔ IsCompletelyMonotone η ∧ η ≤ γ := by rfl

/-- For every weight $\gamma \in \mathcal{W}_d$, the trivial zero weight belongs to $\Gamma$. -/
theorem zero_mem_cmLowerCone {d : Dim} {γ : Subset d → ℝ} (hγ : IsWeight γ) :
    (0 : Subset d → ℝ) ∈ cmLowerCone γ :=
  ⟨⟨isWeight_zero, fun _ _ ↦ by simp⟩, fun u ↦ hγ.nonneg u⟩

/-- For every weight $\gamma \in \mathcal{W}_d$, the set $\Gamma$ is nonempty. -/
theorem cmLowerCone_nonempty {d : Dim} {γ : Subset d → ℝ} (hγ : IsWeight γ) :
    (cmLowerCone γ).Nonempty :=
  ⟨0, zero_mem_cmLowerCone hγ⟩

private lemma exists_max_of_finset_subset_chain {α : Type*} [Preorder α] {c : Set α}
    (hc : IsChain (· ≤ ·) c) {F : Finset α} (hF_ne : F.Nonempty) (hFc : (F : Set α) ⊆ c) :
    ∃ m ∈ F, ∀ x ∈ F, x ≤ m := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hF_ne Finset.not_nonempty_empty
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ (Finset.mem_singleton.mp hx).le⟩
    · have hsc : (s : Set α) ⊆ c :=
        Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert a s)) hFc
      obtain ⟨m, hms, hm_ge⟩ := ih hs_ne hsc
      have hac : a ∈ c := hFc (Finset.mem_insert_self a s)
      have hmc : m ∈ c := hsc hms
      rcases hc.total hac hmc with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hms, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact ham
        · exact hm_ge x hxs
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact le_rfl
        · exact (hm_ge x hxs).trans hma

/-- The pointwise supremum of any nonempty chain of completely monotone weights bounded above by a
weight $\gamma \in \mathcal{W}_d$ is again completely monotone and bounded above by $\gamma$. -/
theorem isCompletelyMonotone_sSup_chain {d : Dim} {γ : Subset d → ℝ}
    {c : Set (Subset d → ℝ)} (hc_sub : c ⊆ cmLowerCone γ) (hc : IsChain (· ≤ ·) c)
    (hc_ne : c.Nonempty) :
    (fun u ↦ sSup ((· u) '' c)) ∈ cmLowerCone γ := by
  classical
  let γ_hat : Subset d → ℝ := fun u ↦ sSup ((· u) '' c)
  have hne_u : ∀ u : Subset d, ((· u) '' c).Nonempty := fun u ↦ hc_ne.image (· u)
  have hbdd_u : ∀ u : Subset d, BddAbove ((· u) '' c) := fun u ↦
    ⟨γ u, by rintro _ ⟨η, hη, rfl⟩; exact (mem_cmLowerCone_iff.mp (hc_sub hη)).2 u⟩
  have hle_hat : ∀ {η : Subset d → ℝ}, η ∈ c → ∀ u : Subset d, η u ≤ γ_hat u :=
    fun hη u ↦ le_csSup (hbdd_u u) (Set.mem_image_of_mem (· u) hη)
  have hhat_le : γ_hat ≤ γ := fun u ↦
    csSup_le (hne_u u) (by rintro _ ⟨η, hη, rfl⟩; exact (mem_cmLowerCone_iff.mp (hc_sub hη)).2 u)
  refine mem_cmLowerCone_iff.mpr ⟨isCompletelyMonotone_of_diffOp_nonneg fun u v ↦ ?_, hhat_le⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 : ℝ) ^ v.card
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ v.card := by positivity
  have hδ : 0 < δ := div_pos hε hpow_pos
  have hex_w : ∀ w : Subset d, ∃ η ∈ c, γ_hat (u ∪ w) - η (u ∪ w) ≤ δ := fun w ↦ by
    obtain ⟨_, ⟨η, hη, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup (hne_u (u ∪ w)) (sub_lt_self (γ_hat (u ∪ w)) hδ)
    exact ⟨η, hη, by linarith⟩
  choose η hη_mem hη_approx using hex_w
  let F : Finset (Subset d → ℝ) := v.powerset.image η
  have hF_ne : F.Nonempty :=
    ⟨η ∅, Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset v), rfl⟩⟩
  have hF_sub : (F : Set (Subset d → ℝ)) ⊆ c := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨w, _, rfl⟩
    exact hη_mem w
  obtain ⟨η_max, hmax_F, hmax_ge⟩ := exists_max_of_finset_subset_chain hc hF_ne hF_sub
  have hmax_c : η_max ∈ c := hF_sub hmax_F
  have hmax_cm : IsCompletelyMonotone η_max := (mem_cmLowerCone_iff.mp (hc_sub hmax_c)).1
  have hdiff_bound : ∀ w ∈ v.powerset,
      0 ≤ γ_hat (u ∪ w) - η_max (u ∪ w) ∧ γ_hat (u ∪ w) - η_max (u ∪ w) ≤ δ := by
    intro w hw
    have h1 : η w (u ∪ w) ≤ η_max (u ∪ w) :=
      hmax_ge (η w) (Finset.mem_image_of_mem η hw) (u ∪ w)
    have h2 : η_max (u ∪ w) ≤ γ_hat (u ∪ w) := hle_hat hmax_c (u ∪ w)
    exact ⟨sub_nonneg.mpr h2, by linarith [hη_approx w]⟩
  have hsum_err : ∑ w ∈ v.powerset, (γ_hat (u ∪ w) - η_max (u ∪ w)) ≤ ε := by
    calc ∑ w ∈ v.powerset, (γ_hat (u ∪ w) - η_max (u ∪ w))
        ≤ ∑ _w ∈ v.powerset, δ := Finset.sum_le_sum fun w hw ↦ (hdiff_bound w hw).2
      _ = (2 : ℝ) ^ v.card * (ε / (2 : ℝ) ^ v.card) := by simp [δ, Finset.card_powerset]
      _ = ε := mul_div_cancel₀ ε hpow_pos.ne'
  have hdecomp : diffOp v η_max u - diffOp v γ_hat u ≤
      ∑ w ∈ v.powerset, (γ_hat (u ∪ w) - η_max (u ∪ w)) := by
    rw [diffOp_apply, diffOp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hnn : 0 ≤ γ_hat (u ∪ w) - η_max (u ∪ w) := (hdiff_bound w hw).1
    rcases neg_one_pow_eq_or ℝ w.card with hsign | hsign <;> rw [hsign] <;> linarith
  linarith [hmax_cm.diffOp_nonneg v u]

/-- For every weight $\gamma \in \mathcal{W}_d$, the set
$\Gamma = \{\widetilde{\gamma} \in \mathcal{M}_d : \widetilde{\gamma} \le \gamma\}$ contains a
maximal element. -/
theorem exists_maximal_cmLowerCone_of_isWeight {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsWeight γ) : ∃ γ_star, Maximal (· ∈ cmLowerCone γ) γ_star := by
  obtain ⟨γ_star, _, hmax⟩ := zorn_le_nonempty₀ (cmLowerCone γ)
    (fun c hc_sub hc y hyc ↦
      ⟨fun u ↦ sSup ((· u) '' c),
        isCompletelyMonotone_sSup_chain hc_sub hc ⟨y, hyc⟩,
        fun z hzc u ↦ le_csSup
          ⟨γ u, by rintro _ ⟨η, hη, rfl⟩; exact (mem_cmLowerCone_iff.mp (hc_sub hη)).2 u⟩
          (Set.mem_image_of_mem (· u) hzc)⟩)
    0 (zero_mem_cmLowerCone hγ)
  exact ⟨γ_star, hmax⟩

/-- For every $\gamma \in \mathcal{W}_d \setminus \mathcal{M}_d$, the set $\Gamma$ contains a
maximal element $\gamma^\ast$, and every such element satisfies the strict inequality
$\gamma^\ast < \gamma$. -/
theorem exists_maximal_cmLowerCone {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsWeight γ) (hnot : ¬ IsCompletelyMonotone γ) :
    ∃ γ_star, Maximal (· ∈ cmLowerCone γ) γ_star ∧ γ_star < γ := by
  obtain ⟨γ_star, hmax⟩ := exists_maximal_cmLowerCone_of_isWeight hγ
  have hmem := mem_cmLowerCone_iff.mp hmax.prop
  refine ⟨γ_star, hmax, lt_of_le_of_ne hmem.2 ?_⟩
  rintro rfl
  exact hnot hmem.1

/-! ### Finite-Dimensional Linear Sum Operator and the $d = 2$ Non-Greatest Counterexample -/

/-- The unconstrained linear sum operator $T = T^\uparrow_{n,1}$ on $\mathbb{R}^{\mathcal{U}_n}$,
mapping $\eta \mapsto (u \mapsto \sum_{v \supseteq u} \eta_v)$. -/
def linearSumOp {n : ℕ+} : (Subset (.fin n) → ℝ) →ₗ[ℝ] (Subset (.fin n) → ℝ) where
  toFun η u := ∑ v ∈ Finset.univ with u ⊆ v, η v
  map_add' η₁ η₂ := by ext u; simp [Finset.sum_add_distrib]
  map_smul' c η := by ext u; simp [Finset.mul_sum]

theorem linearSumOp_def {n : ℕ+} :
    (linearSumOp : (Subset (.fin n) → ℝ) → (Subset (.fin n) → ℝ)) =
      fun η u ↦ ∑ v ∈ Finset.univ with u ⊆ v, η v := by rfl

@[simp, grind =]
theorem linearSumOp_apply {n : ℕ+} (η : Subset (.fin n) → ℝ) (u : Subset (.fin n)) :
    linearSumOp η u = ∑ v ∈ Finset.univ with u ⊆ v, η v := by rfl

/-- Agreement of `linearSumOp` with `sumOp 1` on $\mathbb{R}^{\mathcal{U}_n}$. -/
theorem linearSumOp_eq_sumOp_one {n : ℕ+} (η : Subset (.fin n) → ℝ) :
    linearSumOp η = sumOp 1 η := by
  ext u; rw [linearSumOp_apply, sumOp_fin_eq_sum]; simp

/-- The unconstrained linear inverse sum operator $T^{-1} = T^\downarrow_{n,1}$ on
$\mathbb{R}^{\mathcal{U}_n}$, mapping
$\eta \mapsto (u \mapsto \sum_{v \supseteq u} (-1)^{|v| - |u|} \eta_v)$. -/
def linearInvSumOp {n : ℕ+} : (Subset (.fin n) → ℝ) →ₗ[ℝ] (Subset (.fin n) → ℝ) where
  toFun η u := ∑ v ∈ Finset.univ with u ⊆ v, (-1 : ℝ) ^ (v.card - u.card) * η v
  map_add' η₁ η₂ := by ext u; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c η := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem linearInvSumOp_def {n : ℕ+} :
    (linearInvSumOp : (Subset (.fin n) → ℝ) → (Subset (.fin n) → ℝ)) =
      fun η u ↦ ∑ v ∈ Finset.univ with u ⊆ v, (-1 : ℝ) ^ (v.card - u.card) * η v := by rfl

@[simp, grind =]
theorem linearInvSumOp_apply {n : ℕ+} (η : Subset (.fin n) → ℝ) (u : Subset (.fin n)) :
    linearInvSumOp η u = ∑ v ∈ Finset.univ with u ⊆ v, (-1 : ℝ) ^ (v.card - u.card) * η v := by
  rfl

/-- Agreement of `linearInvSumOp` with `invSumOp 1` on $\mathbb{R}^{\mathcal{U}_n}$. -/
theorem linearInvSumOp_eq_invSumOp_one {n : ℕ+} (η : Subset (.fin n) → ℝ) :
    linearInvSumOp η = invSumOp 1 η := by
  ext u; rw [linearInvSumOp_apply, invSumOp_fin_eq_sum]; simp

/-- Linear automorphism $T : \mathbb{R}^{\mathcal{U}_n} \simeqₗ[\mathbb{R}]
\mathbb{R}^{\mathcal{U}_n}$ with inverse $T^{-1} = \mathrm{linearInvSumOp}$. -/
def linearSumEquiv (n : ℕ+) : (Subset (.fin n) → ℝ) ≃ₗ[ℝ] (Subset (.fin n) → ℝ) :=
  LinearEquiv.ofLinearMap linearSumOp linearInvSumOp
    (LinearMap.ext fun η ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, linearInvSumOp_eq_invSumOp_one,
        linearSumOp_eq_sumOp_one, sumOp_invSumOp_fin zero_lt_one])
    (LinearMap.ext fun η ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, linearSumOp_eq_sumOp_one,
        linearInvSumOp_eq_invSumOp_one, invSumOp_sumOp_fin zero_lt_one])

theorem linearSumEquiv_def (n : ℕ+) :
    (linearSumEquiv n).toLinearMap = linearSumOp := by rfl

@[simp, grind =]
theorem linearSumEquiv_apply {n : ℕ+} (η : Subset (.fin n) → ℝ) :
    linearSumEquiv n η = linearSumOp η := by rfl

@[simp, grind =]
theorem linearSumEquiv_symm_apply {n : ℕ+} (η : Subset (.fin n) → ℝ) :
    (linearSumEquiv n).symm η = linearInvSumOp η := by rfl

/-- In finite dimension $n$, an arbitrary family $\eta \in \mathbb{R}^{\mathcal{U}_n}$ is
completely monotone ($\eta \in \mathcal{M}_n$) if and only if $T^{-1} \eta \ge 0$ pointwise. -/
theorem isCompletelyMonotone_fin_iff_linearInvSumOp_nonneg {n : ℕ+}
    {η : Subset (.fin n) → ℝ} :
    IsCompletelyMonotone η ↔ ∀ u : Subset (.fin n), 0 ≤ linearInvSumOp η u := by
  rw [linearInvSumOp_eq_invSumOp_one]
  constructor
  · exact fun hη u ↦ invSumOp_nonneg hη u
  · intro hnn
    have hS : IsSummableWeight 1 (invSumOp 1 η) :=
      isSummableWeight_fin_iff.mpr (isWeight_iff.mpr hnn)
    simpa only [sumOp_invSumOp_fin zero_lt_one η] using isCompletelyMonotone_sumOp zero_lt_one hS

/-- First coordinate $1 \in [2]$. -/
def coord2₁ : Coord (.fin 2) := Coord.mkFin 1 (by decide)

/-- Second coordinate $2 \in [2]$. -/
def coord2₂ : Coord (.fin 2) := Coord.mkFin 2 (by decide)

theorem coord2₁_def : coord2₁ = Coord.mkFin 1 (by decide) := by rfl

theorem coord2₂_def : coord2₂ = Coord.mkFin 2 (by decide) := by rfl

private lemma coord2₁_ne_coord2₂ : coord2₁ ≠ coord2₂ := by decide

private lemma coord_fin_two_cases (j : Coord (.fin 2)) : j = coord2₁ ∨ j = coord2₂ := by
  rcases j with ⟨⟨k, hk0⟩, hkle⟩
  have hk2 : k ≤ 2 := hkle
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · left; rfl
  · right; rfl

private lemma subset_fin_two_cases (u : Subset (.fin 2)) :
    u = ∅ ∨ u = {coord2₁} ∨ u = {coord2₂} ∨ u = {coord2₁, coord2₂} := by
  by_cases h1 : coord2₁ ∈ u <;> by_cases h2 : coord2₂ ∈ u
  · right; right; right
    ext j; rcases coord_fin_two_cases j with rfl | rfl <;> simp [h1, h2]
  · right; left
    ext j; rcases coord_fin_two_cases j with rfl | rfl <;> simp [h1, h2, coord2₁_ne_coord2₂.symm]
  · right; right; left
    ext j; rcases coord_fin_two_cases j with rfl | rfl <;> simp [h1, h2, coord2₁_ne_coord2₂]
  · left
    ext j; rcases coord_fin_two_cases j with rfl | rfl <;> simp [h1, h2]

private lemma univ_subset_fin_two :
    (Finset.univ : Finset (Subset (.fin 2))) = {∅, {coord2₁}, {coord2₂}, {coord2₁, coord2₂}} := by
  ext u
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact subset_fin_two_cases u

private lemma linearInvSumOp_fin_two_eval (η : Subset (.fin 2) → ℝ) :
    linearInvSumOp η ∅ = η ∅ - η {coord2₁} - η {coord2₂} + η {coord2₁, coord2₂} ∧
      linearInvSumOp η {coord2₁} = η {coord2₁} - η {coord2₁, coord2₂} ∧
      linearInvSumOp η {coord2₂} = η {coord2₂} - η {coord2₁, coord2₂} ∧
      linearInvSumOp η {coord2₁, coord2₂} = η {coord2₁, coord2₂} := by
  have hne01 : (∅ : Subset (.fin 2)) ≠ {coord2₁} := by decide
  have hne02 : (∅ : Subset (.fin 2)) ≠ {coord2₂} := by decide
  have hne012 : (∅ : Subset (.fin 2)) ≠ {coord2₁, coord2₂} := by decide
  have hne12 : ({coord2₁} : Subset (.fin 2)) ≠ {coord2₂} := by decide
  have hne1_12 : ({coord2₁} : Subset (.fin 2)) ≠ {coord2₁, coord2₂} := by decide
  have hne2_12 : ({coord2₂} : Subset (.fin 2)) ≠ {coord2₁, coord2₂} := by decide
  have hc12 : ({coord2₁, coord2₂} : Subset (.fin 2)).card = 2 := by decide
  have hs0 : (Finset.univ.filter ((∅ : Subset (.fin 2)) ⊆ ·)) =
      {∅, {coord2₁}, {coord2₂}, {coord2₁, coord2₂}} := by rw [univ_subset_fin_two]; decide
  have hs1 : (Finset.univ.filter (({coord2₁} : Subset (.fin 2)) ⊆ ·)) =
      {{coord2₁}, {coord2₁, coord2₂}} := by rw [univ_subset_fin_two]; decide
  have hs2 : (Finset.univ.filter (({coord2₂} : Subset (.fin 2)) ⊆ ·)) =
      {{coord2₂}, {coord2₁, coord2₂}} := by rw [univ_subset_fin_two]; decide
  have hs12 : (Finset.univ.filter (({coord2₁, coord2₂} : Subset (.fin 2)) ⊆ ·)) =
      {{coord2₁, coord2₂}} := by rw [univ_subset_fin_two]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [linearInvSumOp_apply, hs0]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne01, hne02, hne012,
      hne12, hne1_12, hne2_12, or_self, not_false_eq_true, Finset.sum_singleton,
      Finset.card_empty, Finset.card_singleton, hc12]
    ring
  · rw [linearInvSumOp_apply, hs1]
    simp only [Finset.sum_insert, Finset.mem_singleton, hne1_12, not_false_eq_true,
      Finset.sum_singleton, Finset.card_singleton, hc12]
    ring
  · rw [linearInvSumOp_apply, hs2]
    simp only [Finset.sum_insert, Finset.mem_singleton, hne2_12, not_false_eq_true,
      Finset.sum_singleton, Finset.card_singleton, hc12]
    ring
  · rw [linearInvSumOp_apply, hs12]
    simp [hc12]

/-- The two-dimensional weight $\gamma \in \mathcal{W}_2$ given by
$\gamma_\emptyset = 5$, $\gamma_{\{1\}} = 5$, $\gamma_{\{2\}} = 3$, and $\gamma_{\{1,2\}} = 1$. -/
def exmpGamma (u : Subset (.fin 2)) : ℝ :=
  if coord2₁ ∈ u then (if coord2₂ ∈ u then 1 else 5) else (if coord2₂ ∈ u then 3 else 5)

theorem exmpGamma_def :
    exmpGamma = fun u ↦
      if coord2₁ ∈ u then (if coord2₂ ∈ u then 1 else 5)
      else (if coord2₂ ∈ u then 3 else 5) := by rfl

@[simp, grind =] theorem exmpGamma_empty : exmpGamma ∅ = 5 := by simp [exmpGamma]

@[simp, grind =] theorem exmpGamma_singleton_one : exmpGamma {coord2₁} = 5 := by
  simp [exmpGamma, coord2₁_ne_coord2₂.symm]

@[simp, grind =] theorem exmpGamma_singleton_two : exmpGamma {coord2₂} = 3 := by
  simp [exmpGamma, coord2₁_ne_coord2₂]

@[simp, grind =] theorem exmpGamma_pair : exmpGamma {coord2₁, coord2₂} = 1 := by simp [exmpGamma]

/-- `exmpGamma` is a nonnegative weight ($\gamma \in \mathcal{W}_2$). -/
theorem isWeight_exmpGamma : IsWeight exmpGamma :=
  isWeight_iff.mpr fun u ↦ by
    rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl <;> norm_num

/-- Explicit values of $T^{-1} \gamma$ on $\mathcal{U}_2$:
$(T^{-1} \gamma)_\emptyset = -2$, $(T^{-1} \gamma)_{\{1\}} = 4$, $(T^{-1} \gamma)_{\{2\}} = 2$,
and $(T^{-1} \gamma)_{\{1,2\}} = 1$. -/
theorem linearInvSumOp_exmpGamma :
    linearInvSumOp exmpGamma ∅ = -2 ∧
      linearInvSumOp exmpGamma {coord2₁} = 4 ∧
      linearInvSumOp exmpGamma {coord2₂} = 2 ∧
      linearInvSumOp exmpGamma {coord2₁, coord2₂} = 1 := by
  obtain ⟨h0, h1, h2, h12⟩ := linearInvSumOp_fin_two_eval exmpGamma
  rw [h0, h1, h2, h12]; norm_num

/-- `exmpGamma` is not completely monotone ($\gamma \notin \mathcal{M}_2$). -/
theorem not_isCompletelyMonotone_exmpGamma : ¬ IsCompletelyMonotone exmpGamma := by
  rw [isCompletelyMonotone_fin_iff_linearInvSumOp_nonneg]
  exact fun h ↦ by linarith [h ∅, linearInvSumOp_exmpGamma.1]

/-- First one-parameter family $\eta^{(\varepsilon)} \in \mathbb{R}^{\mathcal{U}_2}$ with
$\eta^{(\varepsilon)}_\emptyset = 5$, $\eta^{(\varepsilon)}_{\{1\}} = 5$,
$\eta^{(\varepsilon)}_{\{2\}} = 1 + \varepsilon$, and $\eta^{(\varepsilon)}_{\{1,2\}} = 1$. -/
def exmpEta (ε : ℝ) (u : Subset (.fin 2)) : ℝ :=
  if coord2₁ ∈ u then (if coord2₂ ∈ u then 1 else 5) else (if coord2₂ ∈ u then 1 + ε else 5)

theorem exmpEta_def (ε : ℝ) :
    exmpEta ε = fun u ↦
      if coord2₁ ∈ u then (if coord2₂ ∈ u then 1 else 5)
      else (if coord2₂ ∈ u then 1 + ε else 5) := by rfl

@[simp, grind =] theorem exmpEta_empty (ε : ℝ) : exmpEta ε ∅ = 5 := by simp [exmpEta]

@[simp, grind =] theorem exmpEta_singleton_one (ε : ℝ) : exmpEta ε {coord2₁} = 5 := by
  simp [exmpEta, coord2₁_ne_coord2₂.symm]

@[simp, grind =] theorem exmpEta_singleton_two (ε : ℝ) : exmpEta ε {coord2₂} = 1 + ε := by
  simp [exmpEta, coord2₁_ne_coord2₂]

@[simp, grind =] theorem exmpEta_pair (ε : ℝ) : exmpEta ε {coord2₁, coord2₂} = 1 := by
  simp [exmpEta]

/-- For $\varepsilon \ge 0$, $\eta^{(\varepsilon)} \in \mathcal{W}_2$. -/
theorem isWeight_exmpEta {ε : ℝ} (hε : 0 ≤ ε) : IsWeight (exmpEta ε) :=
  isWeight_iff.mpr fun u ↦ by
    rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl <;>
      simp only [exmpEta_empty, exmpEta_singleton_one, exmpEta_singleton_two, exmpEta_pair] <;>
      linarith

/-- Order interval characterization: $\eta^{(0)} \le \widetilde{\gamma} \le \gamma$ if and only if
$\widetilde{\gamma} = \eta^{(\varepsilon)}$ for some $\varepsilon \in [0, 2]$. -/
theorem exmpEta_zero_le_and_le_exmpGamma_iff {γ' : Subset (.fin 2) → ℝ} :
    exmpEta 0 ≤ γ' ∧ γ' ≤ exmpGamma ↔ ∃ ε ∈ Set.Icc (0 : ℝ) 2, γ' = exmpEta ε := by
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨γ' {coord2₂} - 1, ⟨?_, ?_⟩, ?_⟩
    · have h := hlo {coord2₂}; simp at h; linarith
    · have h := hhi {coord2₂}; simp at h; linarith
    · ext u
      rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl
      · linarith [hlo ∅, hhi ∅, exmpEta_empty 0, exmpGamma_empty,
          exmpEta_empty (γ' {coord2₂} - 1)]
      · linarith [hlo {coord2₁}, hhi {coord2₁}, exmpEta_singleton_one 0,
          exmpGamma_singleton_one, exmpEta_singleton_one (γ' {coord2₂} - 1)]
      · simp
      · linarith [hlo {coord2₁, coord2₂}, hhi {coord2₁, coord2₂}, exmpEta_pair 0,
          exmpGamma_pair, exmpEta_pair (γ' {coord2₂} - 1)]
  · rintro ⟨ε, ⟨hε0, hε2⟩, rfl⟩
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩ <;>
      (rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl <;>
        simp only [exmpEta_empty, exmpEta_singleton_one, exmpEta_singleton_two, exmpEta_pair,
          exmpGamma_empty, exmpGamma_singleton_one, exmpGamma_singleton_two, exmpGamma_pair] <;>
        linarith)

/-- Explicit values of $T^{-1} \eta^{(\varepsilon)}$ on $\mathcal{U}_2$:
$(T^{-1} \eta^{(\varepsilon)})_\emptyset = -\varepsilon$,
$(T^{-1} \eta^{(\varepsilon)})_{\{1\}} = 4$,
$(T^{-1} \eta^{(\varepsilon)})_{\{2\}} = \varepsilon$, and
$(T^{-1} \eta^{(\varepsilon)})_{\{1,2\}} = 1$. -/
theorem linearInvSumOp_exmpEta (ε : ℝ) :
    linearInvSumOp (exmpEta ε) ∅ = -ε ∧
      linearInvSumOp (exmpEta ε) {coord2₁} = 4 ∧
      linearInvSumOp (exmpEta ε) {coord2₂} = ε ∧
      linearInvSumOp (exmpEta ε) {coord2₁, coord2₂} = 1 := by
  obtain ⟨h0, h1, h2, h12⟩ := linearInvSumOp_fin_two_eval (exmpEta ε)
  rw [h0, h1, h2, h12]
  simp only [exmpEta_empty, exmpEta_singleton_one, exmpEta_singleton_two, exmpEta_pair]
  exact ⟨by ring, by ring, by ring, trivial⟩

/-- $\eta^{(\varepsilon)} \in \mathcal{M}_2$ if and only if $\varepsilon = 0$. -/
theorem isCompletelyMonotone_exmpEta_iff {ε : ℝ} :
    IsCompletelyMonotone (exmpEta ε) ↔ ε = 0 := by
  rw [isCompletelyMonotone_fin_iff_linearInvSumOp_nonneg]
  obtain ⟨h0, h1, h2, h12⟩ := linearInvSumOp_exmpEta ε
  refine ⟨fun h ↦ by linarith [h ∅, h {coord2₂}], ?_⟩
  rintro rfl u
  rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl <;> linarith

/-- $\eta^{(0)}$ is a maximal element of $\Gamma = \mathrm{cmLowerCone}(\gamma)$. -/
theorem maximal_cmLowerCone_exmpEta_zero :
    Maximal (· ∈ cmLowerCone exmpGamma) (exmpEta 0) := by
  have hle : exmpEta 0 ≤ exmpGamma := fun u ↦ by
    rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨mem_cmLowerCone_iff.mpr ⟨isCompletelyMonotone_exmpEta_iff.mpr rfl, hle⟩,
    fun γ' hγ' hge ↦ ?_⟩
  have hγ'_mem := mem_cmLowerCone_iff.mp hγ'
  obtain ⟨ε, _, rfl⟩ := exmpEta_zero_le_and_le_exmpGamma_iff.mp ⟨hge, hγ'_mem.2⟩
  rw [isCompletelyMonotone_exmpEta_iff.mp hγ'_mem.1]

/-- Second one-parameter family $\zeta^{(\varepsilon)} \in \mathbb{R}^{\mathcal{U}_2}$ with
$\zeta^{(\varepsilon)}_\emptyset = 5$, $\zeta^{(\varepsilon)}_{\{1\}} = 3 + \varepsilon$,
$\zeta^{(\varepsilon)}_{\{2\}} = 3$, and $\zeta^{(\varepsilon)}_{\{1,2\}} = 1$. -/
def exmpZeta (ε : ℝ) (u : Subset (.fin 2)) : ℝ :=
  if coord2₁ ∈ u then (if coord2₂ ∈ u then 1 else 3 + ε) else (if coord2₂ ∈ u then 3 else 5)

theorem exmpZeta_def (ε : ℝ) :
    exmpZeta ε = fun u ↦
      if coord2₁ ∈ u then (if coord2₂ ∈ u then 1 else 3 + ε)
      else (if coord2₂ ∈ u then 3 else 5) := by rfl

@[simp, grind =] theorem exmpZeta_empty (ε : ℝ) : exmpZeta ε ∅ = 5 := by simp [exmpZeta]

@[simp, grind =] theorem exmpZeta_singleton_one (ε : ℝ) : exmpZeta ε {coord2₁} = 3 + ε := by
  simp [exmpZeta, coord2₁_ne_coord2₂.symm]

@[simp, grind =] theorem exmpZeta_singleton_two (ε : ℝ) : exmpZeta ε {coord2₂} = 3 := by
  simp [exmpZeta, coord2₁_ne_coord2₂]

@[simp, grind =] theorem exmpZeta_pair (ε : ℝ) : exmpZeta ε {coord2₁, coord2₂} = 1 := by
  simp [exmpZeta]

/-- For $\varepsilon \ge 0$, $\zeta^{(\varepsilon)} \in \mathcal{W}_2$. -/
theorem isWeight_exmpZeta {ε : ℝ} (hε : 0 ≤ ε) : IsWeight (exmpZeta ε) :=
  isWeight_iff.mpr fun u ↦ by
    rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl <;>
      simp only [exmpZeta_empty, exmpZeta_singleton_one, exmpZeta_singleton_two, exmpZeta_pair] <;>
      linarith

/-- Order interval characterization: $\zeta^{(0)} \le \widetilde{\gamma} \le \gamma$ if and only if
$\widetilde{\gamma} = \zeta^{(\varepsilon)}$ for some $\varepsilon \in [0, 2]$. -/
theorem exmpZeta_zero_le_and_le_exmpGamma_iff {γ' : Subset (.fin 2) → ℝ} :
    exmpZeta 0 ≤ γ' ∧ γ' ≤ exmpGamma ↔ ∃ ε ∈ Set.Icc (0 : ℝ) 2, γ' = exmpZeta ε := by
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨γ' {coord2₁} - 3, ⟨?_, ?_⟩, ?_⟩
    · have h := hlo {coord2₁}; simp at h; linarith
    · have h := hhi {coord2₁}; simp at h; linarith
    · ext u
      rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl
      · linarith [hlo ∅, hhi ∅, exmpZeta_empty 0, exmpGamma_empty,
          exmpZeta_empty (γ' {coord2₁} - 3)]
      · simp
      · linarith [hlo {coord2₂}, hhi {coord2₂}, exmpZeta_singleton_two 0,
          exmpGamma_singleton_two, exmpZeta_singleton_two (γ' {coord2₁} - 3)]
      · linarith [hlo {coord2₁, coord2₂}, hhi {coord2₁, coord2₂}, exmpZeta_pair 0,
          exmpGamma_pair, exmpZeta_pair (γ' {coord2₁} - 3)]
  · rintro ⟨ε, ⟨hε0, hε2⟩, rfl⟩
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩ <;>
      (rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl <;>
        simp only [exmpZeta_empty, exmpZeta_singleton_one, exmpZeta_singleton_two, exmpZeta_pair,
          exmpGamma_empty, exmpGamma_singleton_one, exmpGamma_singleton_two, exmpGamma_pair] <;>
        linarith)

/-- Explicit values of $T^{-1} \zeta^{(\varepsilon)}$ on $\mathcal{U}_2$:
$(T^{-1} \zeta^{(\varepsilon)})_\emptyset = -\varepsilon$,
$(T^{-1} \zeta^{(\varepsilon)})_{\{1\}} = 2 + \varepsilon$,
$(T^{-1} \zeta^{(\varepsilon)})_{\{2\}} = 2$, and
$(T^{-1} \zeta^{(\varepsilon)})_{\{1,2\}} = 1$. -/
theorem linearInvSumOp_exmpZeta (ε : ℝ) :
    linearInvSumOp (exmpZeta ε) ∅ = -ε ∧
      linearInvSumOp (exmpZeta ε) {coord2₁} = 2 + ε ∧
      linearInvSumOp (exmpZeta ε) {coord2₂} = 2 ∧
      linearInvSumOp (exmpZeta ε) {coord2₁, coord2₂} = 1 := by
  obtain ⟨h0, h1, h2, h12⟩ := linearInvSumOp_fin_two_eval (exmpZeta ε)
  rw [h0, h1, h2, h12]
  simp only [exmpZeta_empty, exmpZeta_singleton_one, exmpZeta_singleton_two, exmpZeta_pair]
  exact ⟨by ring, by ring, by ring, trivial⟩

/-- For $\varepsilon \ge 0$, $\zeta^{(\varepsilon)} \in \mathcal{M}_2$ if and only if
$\varepsilon = 0$. -/
theorem isCompletelyMonotone_exmpZeta_iff {ε : ℝ} (hε : 0 ≤ ε) :
    IsCompletelyMonotone (exmpZeta ε) ↔ ε = 0 := by
  rw [isCompletelyMonotone_fin_iff_linearInvSumOp_nonneg]
  obtain ⟨h0, h1, h2, h12⟩ := linearInvSumOp_exmpZeta ε
  refine ⟨fun h ↦ by linarith [h ∅], ?_⟩
  rintro rfl u
  rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl <;> linarith

/-- $\zeta^{(0)}$ is a maximal element of $\Gamma = \mathrm{cmLowerCone}(\gamma)$. -/
theorem maximal_cmLowerCone_exmpZeta_zero :
    Maximal (· ∈ cmLowerCone exmpGamma) (exmpZeta 0) := by
  have hle : exmpZeta 0 ≤ exmpGamma := fun u ↦ by
    rcases subset_fin_two_cases u with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨mem_cmLowerCone_iff.mpr ⟨(isCompletelyMonotone_exmpZeta_iff le_rfl).mpr rfl, hle⟩,
    fun γ' hγ' hge ↦ ?_⟩
  have hγ'_mem := mem_cmLowerCone_iff.mp hγ'
  obtain ⟨ε, hε, rfl⟩ := exmpZeta_zero_le_and_le_exmpGamma_iff.mp ⟨hge, hγ'_mem.2⟩
  rw [(isCompletelyMonotone_exmpZeta_iff hε.1).mp hγ'_mem.1]

/-- The two maximal elements $\eta^{(0)}$ and $\zeta^{(0)}$ of $\Gamma$ are distinct. -/
theorem exmpEta_zero_ne_exmpZeta_zero : exmpEta 0 ≠ exmpZeta 0 := by
  intro h
  have h1 := congrFun h {coord2₁}
  simp only [exmpEta_singleton_one, exmpZeta_singleton_one] at h1
  norm_num at h1

/-- The lower cone $\Gamma = \mathrm{cmLowerCone}(\gamma)$ for $\gamma = \mathrm{exmpGamma}$ does
not contain a greatest element. -/
theorem not_exists_isGreatest_cmLowerCone_exmpGamma :
    ¬ ∃ m, IsGreatest (cmLowerCone exmpGamma) m := by
  rintro ⟨m, hm_mem, hm_ub⟩
  have hη : m = exmpEta 0 := le_antisymm
    (maximal_cmLowerCone_exmpEta_zero.le_of_ge hm_mem (hm_ub maximal_cmLowerCone_exmpEta_zero.prop))
    (hm_ub maximal_cmLowerCone_exmpEta_zero.prop)
  have hζ : m = exmpZeta 0 := le_antisymm
    (maximal_cmLowerCone_exmpZeta_zero.le_of_ge hm_mem
      (hm_ub maximal_cmLowerCone_exmpZeta_zero.prop))
    (hm_ub maximal_cmLowerCone_exmpZeta_zero.prop)
  exact exmpEta_zero_ne_exmpZeta_zero (hη.symm.trans hζ)

/-- There exists a weight $\gamma \in \mathcal{W}_2 \setminus \mathcal{M}_2$ whose lower cone
$\Gamma = \{\widetilde{\gamma} \in \mathcal{M}_2 : \widetilde{\gamma} \le \gamma\}$ has no
greatest element. -/
theorem exists_isWeight_not_isGreatest_cmLowerCone :
    ∃ γ : Subset (.fin 2) → ℝ,
      IsWeight γ ∧ ¬ IsCompletelyMonotone γ ∧ ¬ ∃ m, IsGreatest (cmLowerCone γ) m :=
  ⟨exmpGamma, isWeight_exmpGamma, not_isCompletelyMonotone_exmpGamma,
    not_exists_isGreatest_cmLowerCone_exmpGamma⟩

end Papers.arxiv_2604_27160
