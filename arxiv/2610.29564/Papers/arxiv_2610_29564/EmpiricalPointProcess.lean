module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2610_29564.Model
public import Papers.arxiv_2610_29564.PointProcessApproximation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Empirical Hub Point Process and Truncated Functional Convergence

This module constructs the empirical rescaled weak-hub point process
$\Pi_n = \sum_{j \in \mathcal{W}_\delta} \delta_{\varepsilon_n W_j}$ on $(0, \infty]$ (`PPPSpace`),
proves its vague convergence in distribution to the power-law Poisson point process $\Pi$, and
deduces convergence in distribution $F_\eta(\Pi_n) \xrightarrow{d} F_\eta(\Pi)$ for each
truncation level $\eta > 0$ under standard Lean axioms.

## Main declarations

- **Empirical hub point process $\Pi_n$**:
  `Papers.arxiv_2610_29564.weakHubsWeight`,
  `Papers.arxiv_2610_29564.empiricalHubSubsetMeasure`,
  `Papers.arxiv_2610_29564.empiricalHubWeightMeasure`,
  `Papers.arxiv_2610_29564.empiricalHubMeasure`,
  `Papers.arxiv_2610_29564.isIntegerValued_empiricalHubSubsetMeasure`,
  `Papers.arxiv_2610_29564.isIntegerValued_empiricalHubWeightMeasure`,
  `Papers.arxiv_2610_29564.isIntegerValued_empiricalHubMeasure`,
  `Papers.arxiv_2610_29564.measurable_empiricalHubSubsetMeasure`,
  `Papers.arxiv_2610_29564.measurable_empiricalHubWeightMeasure`,
  `Papers.arxiv_2610_29564.measurable_empiricalHubMeasure`,
  `Papers.arxiv_2610_29564.indepFun_empiricalHubSubsetMeasure_restrict`,
  `Papers.arxiv_2610_29564.integral_empiricalHubSubsetMeasure`,
  `Papers.arxiv_2610_29564.integral_empiricalHubWeightMeasure`,
  `Papers.arxiv_2610_29564.integral_empiricalHubMeasure`,
  `Papers.arxiv_2610_29564.psiFunctional_empiricalHubSubsetMeasure`,
  `Papers.arxiv_2610_29564.psiFunctional_empiricalHubWeightMeasure`,
  `Papers.arxiv_2610_29564.psiFunctional_empiricalHubMeasure`.
- **Vague convergence $\Pi_n \xrightarrow{d} \Pi$**:
  `Papers.arxiv_2610_29564.tendsto_probabilityMeasure_empiricalHubWeightMeasure_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_probabilityMeasure_empiricalHubMeasure_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_empiricalHubWeightMeasure_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_empiricalHubMeasure_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_empiricalHubWeightMeasure`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_empiricalHubMeasure`.
- **Continuous mapping for $F_\eta$**:
  `Papers.arxiv_2610_29564.tendstoInDistribution_giantCompApprox_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_giantCompApprox`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Definition 3.1 (`\label{defofPin}`, lines 1121–1126): `weakHubsWeight`,
  `empiricalHubSubsetMeasure`, `empiricalHubWeightMeasure`, `empiricalHubMeasure`.
- Section 3.2, Lemma 3.7 (`\label{PPPCOLORLLARY}`, lines 1264–1296):
  `tendstoInDistribution_empiricalHubMeasure_of_tendsto`,
  `tendstoInDistribution_empiricalHubMeasure`.
- Section 3.3, Lemma 3.9 (`\label{B0}`, lines 1328–1351):
  `tendstoInDistribution_giantCompApprox_of_tendsto`,
  `tendstoInDistribution_giantCompApprox`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. Empirical weak-hub point process $\Pi_n$ -/

/-- The $\delta$-core of weak-hub indices $\{j \in [n] : W_j > n^{(1 - \delta) / \alpha}\}$ as a
function of the weight vector $w : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def weakHubsWeight (n : ℕ) (α δ : ℝ) (w : Fin n → ℝ) : Finset (Fin n) :=
  let _ := Classical.decPred (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j)
  Finset.univ.filter (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j)

/-- Definitional unfolding of `weakHubsWeight`. -/
theorem weakHubsWeight_def (n : ℕ) (α δ : ℝ) (w : Fin n → ℝ) :
    weakHubsWeight n α δ w =
      let _ := Classical.decPred (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j)
      Finset.univ.filter (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j) := rfl

@[simp, grind =]
theorem mem_weakHubsWeight_iff {n : ℕ} {α δ : ℝ} {w : Fin n → ℝ} {j : Fin n} :
    j ∈ weakHubsWeight n α δ w ↔ (n : ℝ) ^ ((1 - δ) / α) < w j := by
  simp [weakHubsWeight]

@[simp, grind =]
theorem weakHubsWeight_fst (n : ℕ) (α δ : ℝ) (ω : SampleSpace n) :
    weakHubsWeight n α δ ω.1 = weakHubs n α δ ω := by
  ext j; simp

/-- Empirical rescaled weak-hub point measure restricted to a vertex subset $S \subseteq [n]$:
$\sum_{j \in S \cap \mathcal{W}_\delta(w)} \delta_{\varepsilon w_j}$ in `PPPSpace`. -/
def empiricalHubSubsetMeasure (n : ℕ) (S : Finset (Fin n)) (α δ ε : ℝ)
    (w : Fin n → ℝ) : PPPSpace :=
  let _ := Classical.decPred (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j)
  ∑ j ∈ S.filter (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j),
    LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (ε * w j))

/-- Definitional unfolding of `empiricalHubSubsetMeasure`. -/
theorem empiricalHubSubsetMeasure_def (n : ℕ) (S : Finset (Fin n)) (α δ ε : ℝ)
    (w : Fin n → ℝ) :
    empiricalHubSubsetMeasure n S α δ ε w =
      let _ := Classical.decPred (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j)
      ∑ j ∈ S.filter (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j),
        LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (ε * w j)) := rfl

/-- Empirical rescaled weak-hub point measure $\Pi_n(w) = \sum_{j \in \mathcal{W}_\delta(w)}
\delta_{\varepsilon w_j}$ on the weight space $\mathrm{Fin}\,n \to \mathbb{R}$. -/
def empiricalHubWeightMeasure (n : ℕ) (α δ ε : ℝ) (w : Fin n → ℝ) : PPPSpace :=
  ∑ j ∈ weakHubsWeight n α δ w,
    LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (ε * w j))

/-- Definitional unfolding of `empiricalHubWeightMeasure`. -/
theorem empiricalHubWeightMeasure_def (n : ℕ) (α δ ε : ℝ) (w : Fin n → ℝ) :
    empiricalHubWeightMeasure n α δ ε w =
      ∑ j ∈ weakHubsWeight n α δ w,
        LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (ε * w j)) := rfl

/-- Empirical rescaled weak-hub point process
$\Pi_n(\omega) = \sum_{j \in \mathcal{W}_\delta(\omega)} \delta_{\varepsilon W_j(\omega)}$ on
`SampleSpace n` with values in `PPPSpace = LocallyFiniteMeasure PosENNReal`. -/
def empiricalHubMeasure (n : ℕ) (α δ ε : ℝ) (ω : SampleSpace n) : PPPSpace :=
  ∑ j ∈ weakHubs n α δ ω,
    LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (ε * ω.1 j))

/-- Definitional unfolding of `empiricalHubMeasure`. -/
theorem empiricalHubMeasure_def (n : ℕ) (α δ ε : ℝ) (ω : SampleSpace n) :
    empiricalHubMeasure n α δ ε ω =
      ∑ j ∈ weakHubs n α δ ω,
        LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (ε * ω.1 j)) := rfl

@[simp, grind =]
theorem empiricalHubMeasure_eq_weightMeasure (n : ℕ) (α δ ε : ℝ) (ω : SampleSpace n) :
    empiricalHubMeasure n α δ ε ω = empiricalHubWeightMeasure n α δ ε ω.1 := by
  rw [empiricalHubMeasure_def, empiricalHubWeightMeasure_def, weakHubsWeight_fst]

@[simp, grind =]
theorem empiricalHubSubsetMeasure_univ (n : ℕ) (α δ ε : ℝ) (w : Fin n → ℝ) :
    empiricalHubSubsetMeasure n Finset.univ α δ ε w = empiricalHubWeightMeasure n α δ ε w :=
  rfl

/-- If no vertex in $T \subseteq [n]$ exceeds the weak-hub threshold, then
`empiricalHubWeightMeasure` agrees with `empiricalHubSubsetMeasure` on `Finset.univ \ T`. -/
theorem empiricalHubWeightMeasure_eq_subset_sdiff {n : ℕ} (T : Finset (Fin n)) (α δ ε : ℝ)
    {w : Fin n → ℝ} (hT : ∀ i ∈ T, ¬ (n : ℝ) ^ ((1 - δ) / α) < w i) :
    empiricalHubWeightMeasure n α δ ε w =
      empiricalHubSubsetMeasure n (Finset.univ \ T) α δ ε w := by
  classical
  rw [← empiricalHubSubsetMeasure_univ, empiricalHubSubsetMeasure_def,
    empiricalHubSubsetMeasure_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  exact ⟨fun hj ↦ ⟨fun hjT ↦ hT j hjT hj, hj⟩, fun h ↦ h.2⟩

/-- `empiricalHubSubsetMeasure n S` depends only on the coordinates of `w` in `S`. -/
theorem empiricalHubSubsetMeasure_congr {n : ℕ} (S : Finset (Fin n)) (α δ ε : ℝ)
    {w w' : Fin n → ℝ} (h : ∀ j ∈ S, w j = w' j) :
    empiricalHubSubsetMeasure n S α δ ε w = empiricalHubSubsetMeasure n S α δ ε w' := by
  classical
  rw [empiricalHubSubsetMeasure_def, empiricalHubSubsetMeasure_def]
  have hfilt : S.filter (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j) =
      S.filter (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w' j) :=
    Finset.filter_congr fun j hj ↦ by rw [h j hj]
  refine Finset.sum_congr hfilt fun j hj ↦ ?_
  rw [h j (Finset.mem_of_mem_filter j hj)]

private lemma isIntegerValued_finsetSum_dirac {ι : Type*} (F : Finset ι) (z : ι → PosENNReal) :
    ((∑ j ∈ F, LocallyFiniteMeasure.dirac (z j) : PPPSpace) :
      Measure PosENNReal).IsIntegerValued := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, LocallyFiniteMeasure.toMeasure_add,
      LocallyFiniteMeasure.toMeasure_dirac]
    exact (Measure.isIntegerValued_dirac (z a)).add ih

/-- Every realization of `empiricalHubSubsetMeasure` is an integer-valued point measure. -/
theorem isIntegerValued_empiricalHubSubsetMeasure (n : ℕ) (S : Finset (Fin n))
    (α δ ε : ℝ) (w : Fin n → ℝ) :
    (empiricalHubSubsetMeasure n S α δ ε w : Measure PosENNReal).IsIntegerValued :=
  isIntegerValued_finsetSum_dirac _ _

/-- Every realization of `empiricalHubWeightMeasure` is an integer-valued point measure. -/
theorem isIntegerValued_empiricalHubWeightMeasure (n : ℕ) (α δ ε : ℝ) (w : Fin n → ℝ) :
    (empiricalHubWeightMeasure n α δ ε w : Measure PosENNReal).IsIntegerValued :=
  isIntegerValued_finsetSum_dirac _ _

/-- Every realization of `empiricalHubMeasure` is an integer-valued point measure. -/
theorem isIntegerValued_empiricalHubMeasure (n : ℕ) (α δ ε : ℝ) (ω : SampleSpace n) :
    (empiricalHubMeasure n α δ ε ω : Measure PosENNReal).IsIntegerValued :=
  isIntegerValued_finsetSum_dirac _ _

/-- Measurability of `empiricalHubSubsetMeasure n S α δ ε`. -/
@[fun_prop]
theorem measurable_empiricalHubSubsetMeasure (n : ℕ) (S : Finset (Fin n)) (α δ ε : ℝ) :
    Measurable (empiricalHubSubsetMeasure n S α δ ε) := by
  classical
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have heq : (fun w : Fin n → ℝ ↦ (empiricalHubSubsetMeasure n S α δ ε w : Measure PosENNReal) B) =
      fun w ↦ ∑ j ∈ S, if (n : ℝ) ^ ((1 - δ) / α) < w j then
        B.indicator 1 (posENNRealOfRealOrTop (ε * w j)) else 0 := by
    ext w
    have hdirac (j : Fin n) :
        ((if (n : ℝ) ^ ((1 - δ) / α) < w j then
            LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (ε * w j)) else 0 : PPPSpace) :
          Measure PosENNReal) B =
          if (n : ℝ) ^ ((1 - δ) / α) < w j then
            B.indicator 1 (posENNRealOfRealOrTop (ε * w j)) else 0 := by
      split_ifs <;> simp [LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' _ hB]
    rw [empiricalHubSubsetMeasure_def, Finset.sum_filter, LocallyFiniteMeasure.toMeasure_sum,
      ← Measure.sum_coe_finset, Measure.sum_apply _ hB, tsum_fintype]
    trans ∑ b : S, if (n : ℝ) ^ ((1 - δ) / α) < w b.1 then
        B.indicator 1 (posENNRealOfRealOrTop (ε * w b.1)) else 0
    · exact Finset.sum_congr rfl fun b _ ↦ hdirac b.1
    · exact Finset.sum_coe_sort S fun j ↦ if (n : ℝ) ^ ((1 - δ) / α) < w j then
        B.indicator 1 (posENNRealOfRealOrTop (ε * w j)) else 0
  rw [heq]
  refine Finset.measurable_sum S fun j _ ↦ ?_
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j)) ?_
    measurable_const
  exact (measurable_one.indicator hB).comp
    (measurable_posENNRealOfRealOrTop.comp (measurable_const.mul (measurable_pi_apply j)))

/-- Measurability of `empiricalHubWeightMeasure n α δ ε`. -/
@[fun_prop]
theorem measurable_empiricalHubWeightMeasure (n : ℕ) (α δ ε : ℝ) :
    Measurable (empiricalHubWeightMeasure n α δ ε) := by
  rw [show empiricalHubWeightMeasure n α δ ε = empiricalHubSubsetMeasure n Finset.univ α δ ε from
    funext fun _ ↦ rfl]
  exact measurable_empiricalHubSubsetMeasure n Finset.univ α δ ε

/-- Measurability of `empiricalHubMeasure n α δ ε` on `SampleSpace n`. -/
@[fun_prop]
theorem measurable_empiricalHubMeasure (n : ℕ) (α δ ε : ℝ) :
    Measurable (empiricalHubMeasure n α δ ε) := by
  rw [show empiricalHubMeasure n α δ ε = empiricalHubWeightMeasure n α δ ε ∘ Prod.fst from
    funext fun ω ↦ empiricalHubMeasure_eq_weightMeasure n α δ ε ω]
  exact (measurable_empiricalHubWeightMeasure n α δ ε).comp measurable_fst

/-- Under `weightLaw n α`, `empiricalHubSubsetMeasure n S α δ ε` is independent of the coordinates
`T.restrict` on any disjoint vertex subset `T`. -/
theorem indepFun_empiricalHubSubsetMeasure_restrict (n : ℕ) {S T : Finset (Fin n)}
    (hST : Disjoint S T) (α δ ε : ℝ) :
    IndepFun (empiricalHubSubsetMeasure n S α δ ε) T.restrict (weightLaw n α) := by
  classical
  let φ : (S → ℝ) → PPPSpace := fun u ↦
    ∑ j : S, if (n : ℝ) ^ ((1 - δ) / α) < u j then
      LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (ε * u j)) else 0
  have hφ_meas : Measurable φ := by
    rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have heq : (fun u : S → ℝ ↦ (φ u : Measure PosENNReal) B) =
        fun u ↦ ∑ j : S, if (n : ℝ) ^ ((1 - δ) / α) < u j then
          B.indicator 1 (posENNRealOfRealOrTop (ε * u j)) else 0 := by
      have hdirac (u : S → ℝ) (j : S) :
          ((if (n : ℝ) ^ ((1 - δ) / α) < u j then
              LocallyFiniteMeasure.dirac (posENNRealOfRealOrTop (ε * u j)) else 0 : PPPSpace) :
            Measure PosENNReal) B =
            if (n : ℝ) ^ ((1 - δ) / α) < u j then
              B.indicator 1 (posENNRealOfRealOrTop (ε * u j)) else 0 := by
        split_ifs <;> simp [LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' _ hB]
      ext u
      dsimp only [φ]
      rw [LocallyFiniteMeasure.toMeasure_sum, ← Measure.sum_coe_finset, Measure.sum_apply _ hB,
        tsum_fintype]
      trans ∑ b : (Finset.univ : Finset S), if (n : ℝ) ^ ((1 - δ) / α) < u b.1 then
          B.indicator 1 (posENNRealOfRealOrTop (ε * u b.1)) else 0
      · exact Finset.sum_congr rfl fun b _ ↦ hdirac u b.1
      · exact Finset.sum_coe_sort Finset.univ fun j ↦ if (n : ℝ) ^ ((1 - δ) / α) < u j then
          B.indicator 1 (posENNRealOfRealOrTop (ε * u j)) else 0
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j)) ?_
      measurable_const
    exact (measurable_one.indicator hB).comp
      (measurable_posENNRealOfRealOrTop.comp (measurable_const.mul (measurable_pi_apply j)))
  have hcomp : empiricalHubSubsetMeasure n S α δ ε = φ ∘ S.restrict := by
    ext w
    dsimp only [Function.comp_apply, φ]
    rw [empiricalHubSubsetMeasure_def, Finset.sum_filter, ← Finset.sum_coe_sort S]
    rfl
  rw [hcomp]
  exact ((iIndepFun_eval_weightLaw n α).indepFun_finset S T hST
    (fun i ↦ measurable_pi_apply i)).comp hφ_meas measurable_id

private lemma integrable_and_integral_finsetSum_dirac {ι : Type*} (F : Finset ι)
    (z : ι → PosENNReal) {g : PosENNReal → ℝ} (hg : Measurable g) :
    Integrable g ((∑ j ∈ F, LocallyFiniteMeasure.dirac (z j) : PPPSpace) : Measure PosENNReal) ∧
      (∫ x, g x ∂((∑ j ∈ F, LocallyFiniteMeasure.dirac (z j) : PPPSpace) : Measure PosENNReal)) =
        ∑ j ∈ F, g (z j) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    have hint_a : Integrable g (Measure.dirac (z a)) := by
      refine ⟨hg.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_dirac' _ hg.eNorm]
      exact eNorm_lt_top
    rw [Finset.sum_insert ha, LocallyFiniteMeasure.toMeasure_add,
      LocallyFiniteMeasure.toMeasure_dirac]
    refine ⟨hint_a.add_measure ih.1, ?_⟩
    rw [integral_add_measure hint_a ih.1, integral_dirac' g (z a) hg.stronglyMeasurable, ih.2,
      Finset.sum_insert ha]

/-- Integral of a measurable function against `empiricalHubSubsetMeasure`. -/
theorem integral_empiricalHubSubsetMeasure (n : ℕ) (S : Finset (Fin n)) (α δ ε : ℝ)
    (w : Fin n → ℝ) {g : PosENNReal → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂(empiricalHubSubsetMeasure n S α δ ε w : Measure PosENNReal) =
      let _ := Classical.decPred (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j)
      ∑ j ∈ S.filter (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j),
        g (posENNRealOfRealOrTop (ε * w j)) := by
  rw [empiricalHubSubsetMeasure_def]
  exact (integrable_and_integral_finsetSum_dirac _ _ hg).2

/-- Integral of a measurable function against `empiricalHubWeightMeasure`. -/
theorem integral_empiricalHubWeightMeasure (n : ℕ) (α δ ε : ℝ) (w : Fin n → ℝ)
    {g : PosENNReal → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂(empiricalHubWeightMeasure n α δ ε w : Measure PosENNReal) =
      ∑ j ∈ weakHubsWeight n α δ w, g (posENNRealOfRealOrTop (ε * w j)) := by
  rw [empiricalHubWeightMeasure_def]
  exact (integrable_and_integral_finsetSum_dirac _ _ hg).2

/-- Integral of a measurable function against `empiricalHubMeasure`. -/
theorem integral_empiricalHubMeasure (n : ℕ) (α δ ε : ℝ) (ω : SampleSpace n)
    {g : PosENNReal → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂(empiricalHubMeasure n α δ ε ω : Measure PosENNReal) =
      ∑ j ∈ weakHubs n α δ ω, g (posENNRealOfRealOrTop (ε * ω.1 j)) := by
  rw [empiricalHubMeasure_def]
  exact (integrable_and_integral_finsetSum_dirac _ _ hg).2

/-- Finite product evaluation of `psiFunctional u` on `empiricalHubSubsetMeasure`. -/
theorem psiFunctional_empiricalHubSubsetMeasure {n : ℕ} (S : Finset (Fin n)) {α δ ε u : ℝ}
    (hε : 0 < ε) (hu : 0 < u) {w : Fin n → ℝ}
    (hw : ∀ j ∈ S, (n : ℝ) ^ ((1 - δ) / α) < w j → 0 < w j) :
    psiFunctional u (empiricalHubSubsetMeasure n S α δ ε w) =
      let _ := Classical.decPred (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j)
      ∏ j ∈ S.filter (fun j : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < w j),
        (1 - min (u * (ε * w j)) 1) := by
  rw [empiricalHubSubsetMeasure_def]
  refine psiFunctional_finsetSum_dirac _ (fun j hj ↦ ?_) hu
  have hj' := Finset.mem_filter.mp hj
  exact mul_pos hε (hw j hj'.1 hj'.2)

/-- Finite product evaluation of `psiFunctional u` on `empiricalHubWeightMeasure`:
$\psi_u(\Pi_n(w)) = \prod_{j \in \mathcal{W}_\delta(w)} (1 - \min(u \varepsilon w_j, 1))$. -/
theorem psiFunctional_empiricalHubWeightMeasure {n : ℕ} {α δ ε u : ℝ}
    (hε : 0 < ε) (hu : 0 < u) {w : Fin n → ℝ}
    (hw : ∀ j ∈ weakHubsWeight n α δ w, 0 < w j) :
    psiFunctional u (empiricalHubWeightMeasure n α δ ε w) =
      ∏ j ∈ weakHubsWeight n α δ w, (1 - min (u * (ε * w j)) 1) := by
  rw [empiricalHubWeightMeasure_def]
  exact psiFunctional_finsetSum_dirac _ (fun j hj ↦ mul_pos hε (hw j hj)) hu

/-- Finite product evaluation of `psiFunctional u` on `empiricalHubMeasure`:
$\psi_u(\Pi_n(\omega)) = \prod_{j \in \mathcal{W}_\delta(\omega)}
  (1 - \min(u \varepsilon W_j, 1))$. -/
theorem psiFunctional_empiricalHubMeasure {n : ℕ} {α δ ε u : ℝ}
    (hε : 0 < ε) (hu : 0 < u) {ω : SampleSpace n}
    (hw : ∀ j ∈ weakHubs n α δ ω, 0 < ω.1 j) :
    psiFunctional u (empiricalHubMeasure n α δ ε ω) =
      ∏ j ∈ weakHubs n α δ ω, (1 - min (u * (ε * ω.1 j)) 1) := by
  rw [empiricalHubMeasure_def]
  exact psiFunctional_finsetSum_dirac _ (fun j hj ↦ mul_pos hε (hw j hj)) hu

/-! ### 2. Vague convergence $\Pi_n \xrightarrow{d} \Pi$ -/

private lemma setIntegral_Ioi_comp_mul_left {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) :
    ∫ y in Ioi ε, f y = ε * ∫ x in Ioi (1 : ℝ), f (ε * x) := by
  let φ : ℝ → ℝ := fun x ↦ ε * x
  have himg : φ '' Ioi (1 : ℝ) = Ioi ε := by
    ext y; simp only [φ, mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by nlinarith,
      fun hy ↦ ⟨y / ε, (one_lt_div hε).mpr hy, mul_div_cancel₀ y hε.ne'⟩⟩
  have hinj : InjOn φ (Ioi 1) := fun _ _ _ _ h ↦ mul_left_cancel₀ hε.ne' h
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt φ ε (Ioi 1) x := fun x _ ↦ by
    simpa [φ] using ((hasDerivAt_id x).const_mul ε).hasDerivWithinAt
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj f
  rw [himg] at hsub
  simpa only [abs_of_pos hε, smul_eq_mul, φ, integral_const_mul] using hsub

private lemma tendsto_one_sub_pow_exp_neg {c : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * c n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 - c n) ^ n) atTop (𝓝 (Real.exp (-L))) := by
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have hdiv := hlim.div_atTop tendsto_natCast_atTop_atTop
    refine hdiv.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact mul_div_cancel_left₀ (c n) (Nat.cast_ne_zero.mpr hn)
  have hev_half : ∀ᶠ n in atTop, |c n| < 1 / 2 :=
    (hc0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn
  have hsq0 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * c n * c n)) atTop (𝓝 0) := by
    simpa using (hlim.mul hc0).const_mul 2
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - c n)) atTop (𝓝 (-L)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hlim.neg.sub hsq0) hlim.neg ?_ ?_
    · filter_upwards [hev_half] with n hn
      have hcn_lt : c n < 1 / 2 := (abs_lt.mp hn).2
      have hpos : 0 < 1 - c n := by linarith
      have h12 : (1 / 2 : ℝ) ≤ 1 - c n := by linarith
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have hrem : (1 - c n)⁻¹ - 1 = c n + (c n) ^ 2 / (1 - c n) := by
        field_simp [hpos.ne']; ring
      have hquad : (c n) ^ 2 / (1 - c n) ≤ 2 * (c n) ^ 2 := by
        rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg (c n)]
      have hpt : -c n - 2 * (c n) ^ 2 ≤ Real.log (1 - c n) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg n)
      linarith [show (n : ℝ) * (-c n - 2 * (c n) ^ 2) =
        -((n : ℝ) * c n) - 2 * ((n : ℝ) * c n * c n) by ring]
    · filter_upwards [hev_half] with n hn
      have hpos : 0 < 1 - c n := by linarith [(abs_lt.mp hn).2]
      have hpt : Real.log (1 - c n) ≤ -c n := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hmul := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg n)
      linarith [show (n : ℝ) * (-c n) = -((n : ℝ) * c n) by ring]
  refine ((Real.continuous_exp.tendsto (-L)).comp hlog).congr' ?_
  filter_upwards [hev_half] with n hn
  have hpos : 0 < 1 - c n := by linarith [(abs_lt.mp hn).2]
  dsimp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log hpos]

private lemma tendsto_eps_zero_of_tendsto_mul_rpow {α lam : ℝ} (hα : 0 < α)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto ε atTop (𝓝 0) := by
  have hrpow0 : Tendsto (fun n : ℕ ↦ (ε n) ^ α) atTop (𝓝 0) := by
    refine (hε_lim.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact mul_div_cancel_left₀ ((ε n) ^ α) (Nat.cast_ne_zero.mpr hn)
  have hcont : Tendsto (fun n : ℕ ↦ ((ε n) ^ α) ^ (1 / α)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (0 : ℝ) ^ (1 / α) from (Real.zero_rpow (one_div_ne_zero hα.ne')).symm]
    exact ((Real.continuous_rpow_const (one_div_pos.mpr hα).le).tendsto 0).comp hrpow0
  refine hcont.congr' ?_
  filter_upwards [hε_pos] with n hn
  rw [← Real.rpow_mul hn.le, mul_one_div_cancel hα.ne', Real.rpow_one]

private lemma tendsto_eps_mul_weakHubThr_zero {α lam δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) ^ ((1 - δ) / α)) atTop (𝓝 0) := by
  have hnd : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hprod0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (ε n) ^ α) * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa using hε_lim.mul hnd
  have hrpow0 : Tendsto (fun n : ℕ ↦ (ε n * (n : ℝ) ^ ((1 - δ) / α)) ^ α) atTop (𝓝 0) := by
    refine hprod0.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hε_pos] with n hn hpos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.mul_rpow hpos.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hα.ne',
      show ((n : ℝ) * (ε n) ^ α) * (n : ℝ) ^ (-δ) =
        (ε n) ^ α * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-δ)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hn_pos, show (1 : ℝ) + -δ = 1 - δ by ring]
  have hcont : Tendsto (fun n : ℕ ↦ ((ε n * (n : ℝ) ^ ((1 - δ) / α)) ^ α) ^ (1 / α))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (0 : ℝ) ^ (1 / α) from (Real.zero_rpow (one_div_ne_zero hα.ne')).symm]
    exact ((Real.continuous_rpow_const (one_div_pos.mpr hα).le).tendsto 0).comp hrpow0
  refine hcont.congr' ?_
  filter_upwards [hε_pos] with n hpos
  have hnn : 0 ≤ ε n * (n : ℝ) ^ ((1 - δ) / α) :=
    mul_nonneg hpos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [← Real.rpow_mul hnn, mul_one_div_cancel hα.ne', Real.rpow_one]

private lemma integral_exp_neg_integral_pppLaw {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {f : C_c(PosENNReal, ℝ)} (hf : ∀ z, 0 ≤ f z) :
    ∫ μ : PPPSpace, Real.exp (- ∫ z, f z ∂(μ : Measure PosENNReal))
        ∂(pppLaw α lam : Measure PPPSpace) =
      Real.exp (- ∫ z, (1 - Real.exp (- f z)) ∂pppIntensity α lam) := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let φ : PosENNReal → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z)
  have hφ_meas : Measurable φ := f.continuous.measurable.ennreal_ofReal
  have hlhs_int : Integrable
      (fun μ : PPPSpace ↦ Real.exp (- ∫ z, f z ∂(μ : Measure PosENNReal))) P :=
    Integrable.of_bound
      (LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.aestronglyMeasurable 1
      (ae_of_all _ fun μ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf)))
  have hlhs_enn : ENNReal.ofReal
      (∫ μ : PPPSpace, Real.exp (- ∫ z, f z ∂(μ : Measure PosENNReal)) ∂P) =
      P.laplaceFunctional LocallyFiniteMeasure.toMeasure φ := by
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      Measure.laplaceFunctional_def]
    refine lintegral_congr fun μ ↦ ?_
    have hnn : 0 ≤ ∫ z, f z ∂(μ : Measure PosENNReal) := integral_nonneg hf
    have hlint : ∫⁻ z, φ z ∂(μ : Measure PosENNReal) =
        ENNReal.ofReal (∫ z, f z ∂(μ : Measure PosENNReal)) :=
      (ofReal_integral_eq_lintegral_ofReal f.integrable (ae_of_all _ hf)).symm
    rw [hlint, ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le,
      ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.expNeg_coe]
    congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_pos _).le]
  obtain ⟨a, ha, hsupp⟩ := exists_subset_Ici_of_isCompact_posENNReal f.hasCompactSupport
  have h1m_int : Integrable (fun z : PosENNReal ↦ 1 - Real.exp (- f z))
      (pppIntensity α lam) := by
    let S := Set.Ici (posENNRealOfReal a ha)
    have hS_int : Integrable (S.indicator (fun _ : PosENNReal ↦ (1 : ℝ)))
        (pppIntensity α lam) := by
      refine (integrableOn_const (hs := ?_)).integrable_indicator measurableSet_Ici
      rw [pppIntensity_Ici hα hlam ha]; exact ENNReal.ofReal_ne_top
    refine Integrable.mono' hS_int
      (continuous_const.sub
        (Real.continuous_exp.comp f.continuous.neg)).measurable.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have h0 : 0 ≤ 1 - Real.exp (- f z) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf z)))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      linarith [Real.exp_pos (- f z)]
    · have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hsupp hm)
      simp [hz, hf0]
  have hrhs_enn : (ENNReal.expNeg
      (∫⁻ z, (1 - (ENNReal.expNeg (φ z) : ℝ≥0∞)) ∂pppIntensity α lam) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (- ∫ z, (1 - Real.exp (- f z)) ∂pppIntensity α lam)) := by
    have hpt (z : PosENNReal) :
        1 - (ENNReal.expNeg (φ z) : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (- f z)) := by
      have hexp_eq : (ENNReal.expNeg (φ z) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (- f z)) := by
        dsimp only [φ]
        rw [ENNReal.ofReal_eq_coe_nnreal (hf z), ENNReal.expNeg_coe,
          ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
        congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_pos _).le]
      rw [hexp_eq, ← ENNReal.ofReal_one,
        ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
    simp_rw [hpt]
    have hnn_int : 0 ≤ ∫ z, (1 - Real.exp (- f z)) ∂pppIntensity α lam :=
      integral_nonneg fun z ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf z)))
    rw [← ofReal_integral_eq_lintegral_ofReal h1m_int
      (ae_of_all _ fun z ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf z)))),
      ENNReal.ofReal_eq_coe_nnreal hnn_int, ENNReal.expNeg_coe,
      ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
    congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_pos _).le]
  have heq_enn : ENNReal.ofReal
      (∫ μ : PPPSpace, Real.exp (- ∫ z, f z ∂(μ : Measure PosENNReal)) ∂P) =
      ENNReal.ofReal (Real.exp (- ∫ z, (1 - Real.exp (- f z)) ∂pppIntensity α lam)) :=
    hlhs_enn.trans
      (((isPoissonRandomMeasure_pppLaw α lam).laplaceFunctional_eq_expNeg hφ_meas).trans hrhs_enn)
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le).mp heq_enn

private lemma laplace_empiricalHubWeightMeasure_tendsto {α lam δ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {f : C_c(PosENNReal, ℝ)} (hf : ∀ z, 0 ≤ f z) :
    Tendsto (fun n : ℕ ↦
        ∫ w, Real.exp (- ∫ z, f z
          ∂(empiricalHubWeightMeasure n α δ (ε n) w : Measure PosENNReal))
          ∂weightLaw n α)
      atTop (𝓝 (∫ μ : PPPSpace, Real.exp (- ∫ z, f z ∂(μ : Measure PosENNReal))
        ∂(pppLaw α lam : Measure PPPSpace))) := by
  let thr : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((1 - δ) / α)
  let c : ℕ → ℝ := fun n ↦
    ∫ x, (if thr n < x then 1 - Real.exp (- f (posENNRealOfRealOrTop (ε n * x))) else 0)
      ∂paretoLaw α
  have hlhs_eq (n : ℕ) :
      ∫ w, Real.exp (- ∫ z, f z
          ∂(empiricalHubWeightMeasure n α δ (ε n) w : Measure PosENNReal))
          ∂weightLaw n α =
        (1 - c n) ^ n := by
    have hpt (w : Fin n → ℝ) :
        Real.exp (- ∫ z, f z
            ∂(empiricalHubWeightMeasure n α δ (ε n) w : Measure PosENNReal)) =
          ∏ j : Fin n,
            Real.exp (- if thr n < w j then f (posENNRealOfRealOrTop (ε n * w j)) else 0) := by
      rw [integral_empiricalHubWeightMeasure n α δ (ε n) w (g := fun z ↦ f z)
          f.continuous.measurable,
        weakHubsWeight_def, Finset.sum_filter, ← Finset.sum_neg_distrib, Real.exp_sum]
    simp_rw [hpt]
    rw [weightLaw_def, integral_fintype_prod_eq_prod
      (f := fun (_ : Fin n) (x : ℝ) ↦
        Real.exp (- if thr n < x then f (posENNRealOfRealOrTop (ε n * x)) else 0)),
      Finset.prod_const, Finset.card_fin]
    congr 1
    have hint_g : Integrable (fun x : ℝ ↦
        if thr n < x then 1 - Real.exp (- f (posENNRealOfRealOrTop (ε n * x))) else 0)
        (paretoLaw α) := by
      have hm : Measurable (fun x : ℝ ↦
          if thr n < x then 1 - Real.exp (- f (posENNRealOfRealOrTop (ε n * x))) else 0) :=
        Measurable.ite (measurableSet_lt measurable_const measurable_id)
          (measurable_const.sub (Real.continuous_exp.measurable.comp
            (f.continuous.measurable.comp
              (measurable_posENNRealOfRealOrTop.comp (measurable_const.mul measurable_id))).neg))
          measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      split_ifs
      · have h0 : 0 ≤ 1 - Real.exp (- f (posENNRealOfRealOrTop (ε n * x))) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf _)))
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        linarith [Real.exp_pos (- f (posENNRealOfRealOrTop (ε n * x)))]
      · simp
    have h1_sub (x : ℝ) :
        Real.exp (- if thr n < x then f (posENNRealOfRealOrTop (ε n * x)) else 0) =
          1 - (if thr n < x then 1 - Real.exp (- f (posENNRealOfRealOrTop (ε n * x))) else 0) := by
      split_ifs <;> simp
    simp_rw [h1_sub]
    rw [integral_sub (integrable_const 1) hint_g, integral_const, probReal_univ, one_smul]
  simp_rw [hlhs_eq]
  rw [integral_exp_neg_integral_pppLaw hα hlam hf]
  refine tendsto_one_sub_pow_exp_neg ?_
  obtain ⟨a, ha, hsupp⟩ := exists_subset_Ici_of_isCompact_posENNReal f.hasCompactSupport
  let G : ℝ → ℝ := fun y ↦
    (1 - Real.exp (- f (posENNRealOfRealOrTop y))) * (α * y ^ (-(α + 1)))
  have hlim_max : Tendsto (fun n : ℕ ↦ max (ε n) (ε n * thr n)) atTop (𝓝 0) := by
    simpa only [max_self] using (tendsto_eps_zero_of_tendsto_mul_rpow hα hε_pos hε_lim).max
      (tendsto_eps_mul_weakHubThr_zero hα hδ hε_pos hε_lim)
  have hnc_ev : (fun n : ℕ ↦ (n : ℝ) * c n) =ᶠ[atTop]
      fun n : ℕ ↦ ((n : ℝ) * (ε n) ^ α) * ∫ y in Ioi (0 : ℝ), G y := by
    filter_upwards [hε_pos, hlim_max.eventually (gt_mem_nhds ha)] with n hpos hmax_lt
    dsimp only [c]
    rw [integral_paretoLaw_eq_setIntegral_Ioi hα]
    let H : ℝ → ℝ := fun y ↦ if ε n * thr n < y then G y else 0
    have hH_scale : EqOn
        (fun x : ℝ ↦ (α * x ^ (-(α + 1))) •
          (if thr n < x then 1 - Real.exp (- f (posENNRealOfRealOrTop (ε n * x))) else 0))
        (fun x : ℝ ↦ (ε n) ^ (α + 1) * H (ε n * x)) (Ioi (1 : ℝ)) := by
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      simp only [smul_eq_mul, H, G, mul_lt_mul_iff_right₀ hpos]
      split_ifs with htx
      · rw [Real.mul_rpow hpos.le hx0.le,
          show (ε n) ^ (α + 1) * ((1 - Real.exp (- f (posENNRealOfRealOrTop (ε n * x)))) *
            (α * ((ε n) ^ (-(α + 1)) * x ^ (-(α + 1))))) =
            ((ε n) ^ (α + 1) * (ε n) ^ (-(α + 1))) *
              ((α * x ^ (-(α + 1))) *
                (1 - Real.exp (- f (posENNRealOfRealOrTop (ε n * x))))) by ring,
          ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
      · simp
    rw [setIntegral_congr_fun measurableSet_Ioi hH_scale, integral_const_mul]
    have hsub := setIntegral_Ioi_comp_mul_left hpos H
    have hdiv : ∫ x in Ioi (1 : ℝ), H (ε n * x) = (ε n)⁻¹ * ∫ y in Ioi (ε n), H y := by
      rw [hsub, inv_mul_cancel_left₀ hpos.ne']
    rw [hdiv, ← mul_assoc ((ε n) ^ (α + 1)),
      show (ε n) ^ (α + 1) * (ε n)⁻¹ = (ε n) ^ α by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring]
    have hind_eq : (Ioi (ε n)).indicator H = (Ioi (0 : ℝ)).indicator G := by
      ext y
      by_cases hy0 : 0 < y
      · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy0)]
        by_cases hgt : max (ε n) (ε n * thr n) < y
        · have hy_eps : ε n < y := (le_max_left _ _).trans_lt hgt
          have hy_thr : ε n * thr n < y := (le_max_right _ _).trans_lt hgt
          rw [indicator_of_mem (show y ∈ Ioi (ε n) from hy_eps)]
          dsimp only [H]; rw [ite_eq_left hy_thr]
        · have hya : y < a := (not_lt.mp hgt).trans_lt hmax_lt
          have hnmem : posENNRealOfReal y hy0 ∉ Set.Ici (posENNRealOfReal a ha) := by
            rw [mem_Ici, posENNRealOfReal_le_iff ha hy0]; exact not_le.mpr hya
          have hf0 : f (posENNRealOfRealOrTop y) = 0 := by
            rw [posENNRealOfRealOrTop_of_pos hy0]
            exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnmem (hsupp hm)
          have hG0 : G y = 0 := by simp [G, hf0]
          rw [hG0]
          by_cases hy_eps : y ∈ Ioi (ε n)
          · rw [indicator_of_mem hy_eps]; dsimp only [H]; split_ifs <;> simp [hG0]
          · rw [indicator_of_notMem hy_eps]
      · have hneps : y ∉ Ioi (ε n) := fun h ↦ hy0 (hpos.trans h)
        rw [indicator_of_notMem hneps, indicator_of_notMem hy0]
    have hint_eq : ∫ y in Ioi (ε n), H y = ∫ y in Ioi (0 : ℝ), G y := by
      rw [← integral_indicator measurableSet_Ioi, hind_eq, integral_indicator measurableSet_Ioi]
    rw [hint_eq, ← mul_assoc]
  have htarget : lam * ∫ y in Ioi (0 : ℝ), G y =
      ∫ z, (1 - Real.exp (- f z)) ∂pppIntensity α lam := by
    rw [integral_pppIntensity hα hlam (g := fun z ↦ 1 - Real.exp (- f z))
        (measurable_const.sub (Real.continuous_exp.measurable.comp f.continuous.measurable.neg)),
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [G]; ring)
  rw [← htarget]
  exact (hε_lim.mul_const (∫ y in Ioi (0 : ℝ), G y)).congr' hnc_ev.symm

/-- Vague convergence in law of `empiricalHubWeightMeasure` under `weightLaw n α` to `pppLaw α lam`
whenever `0 < α`, `0 < lam`, `0 < δ`, `ε n > 0` eventually, and `n * (ε n) ^ α → lam`. -/
theorem tendsto_probabilityMeasure_empiricalHubWeightMeasure_of_tendsto {α lam δ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map ⟨weightLaw n α, inferInstance⟩
        (empiricalHubWeightMeasure n α δ (ε n)))
      atTop (𝓝 (pppLaw α lam)) := by
  have hid : pppLaw α lam =
      ProbabilityMeasure.map ⟨(pppLaw α lam : Measure PPPSpace), inferInstance⟩ id :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
  rw [hid]
  exact (ProbabilityTheory.tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
    (fun n ↦ measurable_empiricalHubWeightMeasure n α δ (ε n)) measurable_id).mpr
    fun f hf ↦ laplace_empiricalHubWeightMeasure_tendsto hα hlam hδ hε_pos hε_lim hf

/-- Vague convergence in law of `empiricalHubMeasure` under `modelLaw n α (ε n)` to `pppLaw α lam`
whenever `0 < α`, `0 < lam`, `0 < δ`, `ε n > 0` eventually, and `n * (ε n) ^ α → lam`. -/
theorem tendsto_probabilityMeasure_empiricalHubMeasure_of_tendsto {α lam δ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map ⟨modelLaw n α (ε n), inferInstance⟩
        (empiricalHubMeasure n α δ (ε n)))
      atTop (𝓝 (pppLaw α lam)) := by
  refine (tendsto_probabilityMeasure_empiricalHubWeightMeasure_of_tendsto
    hα hlam hδ hε_pos hε_lim).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (weightLaw n α).map (empiricalHubWeightMeasure n α δ (ε n)) =
    (modelLaw n α (ε n)).map (empiricalHubMeasure n α δ (ε n))
  rw [← map_fst_modelLaw n α (ε n),
    Measure.map_map (measurable_empiricalHubWeightMeasure n α δ (ε n)) measurable_fst]
  rfl

/-- Vague convergence in distribution of `empiricalHubWeightMeasure` under `weightLaw n α` to `Π`
(`pppLaw α lam`) under general scaling $n \varepsilon_n^\alpha \to \lambda$. -/
theorem tendstoInDistribution_empiricalHubWeightMeasure_of_tendsto {α lam δ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution (fun n : ℕ ↦ empiricalHubWeightMeasure n α δ (ε n)) atTop
      (id : PPPSpace → PPPSpace) (fun n ↦ weightLaw n α) (pppLaw α lam : Measure PPPSpace) where
  forall_aemeasurable n := (measurable_empiricalHubWeightMeasure n α δ (ε n)).aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    have h := tendsto_probabilityMeasure_empiricalHubWeightMeasure_of_tendsto
      hα hlam hδ hε_pos hε_lim
    rw [show (⟨(pppLaw α lam : Measure PPPSpace).map id, inferInstance⟩ :
        ProbabilityMeasure PPPSpace) = pppLaw α lam from
      ProbabilityMeasure.toMeasure_injective Measure.map_id]
    exact h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective
      (ProbabilityMeasure.toMeasure_map ⟨weightLaw n α, inferInstance⟩)

/-- Vague convergence in distribution $\Pi_n \xrightarrow{d} \Pi$ of `empiricalHubMeasure` under
`modelLaw n α (ε n)` to `pppLaw α lam` under $n \varepsilon_n^\alpha \to \lambda$. -/
theorem tendstoInDistribution_empiricalHubMeasure_of_tendsto {α lam δ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution (fun n : ℕ ↦ empiricalHubMeasure n α δ (ε n)) atTop
      (id : PPPSpace → PPPSpace) (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) where
  forall_aemeasurable n := (measurable_empiricalHubMeasure n α δ (ε n)).aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    have h := tendsto_probabilityMeasure_empiricalHubMeasure_of_tendsto hα hlam hδ hε_pos hε_lim
    rw [show (⟨(pppLaw α lam : Measure PPPSpace).map id, inferInstance⟩ :
        ProbabilityMeasure PPPSpace) = pppLaw α lam from
      ProbabilityMeasure.toMeasure_injective Measure.map_id]
    exact h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective
      (ProbabilityMeasure.toMeasure_map ⟨modelLaw n α (ε n), inferInstance⟩)

private lemma tendsto_nat_mul_canonicalEps_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (canonicalEps α lam n) ^ α) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [canonicalEps_rpow_alpha hα hlam hn,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Vague convergence in distribution of `empiricalHubWeightMeasure` under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendstoInDistribution_empiricalHubWeightMeasure {α lam δ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ) :
    TendstoInDistribution (fun n : ℕ ↦ empiricalHubWeightMeasure n α δ (canonicalEps α lam n))
      atTop (id : PPPSpace → PPPSpace) (fun n ↦ weightLaw n α)
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_empiricalHubWeightMeasure_of_tendsto hα hlam hδ
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα hlam)

/-- Vague convergence in distribution $\Pi_n \xrightarrow{d} \Pi$ under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendstoInDistribution_empiricalHubMeasure {α lam δ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ) :
    TendstoInDistribution (fun n : ℕ ↦ empiricalHubMeasure n α δ (canonicalEps α lam n))
      atTop (id : PPPSpace → PPPSpace) (fun n ↦ modelLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_empiricalHubMeasure_of_tendsto hα hlam hδ
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα hlam)

/-! ### 3. Continuous mapping for $F_\eta$: $F_\eta(\Pi_n) \xrightarrow{d} F_\eta(\Pi)$ -/

/-- Convergence in distribution $F_\eta(\Pi_n) \xrightarrow{d} F_\eta(\Pi)$ under general scaling
$n \varepsilon_n^\alpha \to \lambda$, by vague continuity of `giantCompApprox α η`. -/
theorem tendstoInDistribution_giantCompApprox_of_tendsto {α lam δ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ) (η : ℝ) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦
        giantCompApprox α η (empiricalHubMeasure n α δ (ε n) ω))
      atTop (giantCompApprox α η) (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) :=
  TendstoInDistribution.continuous_comp (g := giantCompApprox α η)
    (continuous_giantCompApprox hα η)
    (tendstoInDistribution_empiricalHubMeasure_of_tendsto hα hlam hδ hε_pos hε_lim)

/-- Convergence in distribution $F_\eta(\Pi_n) \xrightarrow{d} F_\eta(\Pi)$ under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendstoInDistribution_giantCompApprox {α lam δ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hδ : 0 < δ) (η : ℝ) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦
        giantCompApprox α η (empiricalHubMeasure n α δ (canonicalEps α lam n) ω))
      atTop (giantCompApprox α η) (fun n ↦ modelLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_giantCompApprox_of_tendsto hα hlam hδ η
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα hlam)

end Papers.arxiv_2610_29564
