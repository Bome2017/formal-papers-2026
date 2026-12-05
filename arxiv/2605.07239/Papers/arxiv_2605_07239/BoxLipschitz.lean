module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Yinghao Zheng, Marco
   Molinaro, Amitabh Basu, "Sample Complexity of Stochastic Optimization with Integer
   Variables", arXiv:2605.07239 (v1), https://arxiv.org/abs/2605.07239v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07239.Defs
public import Papers.arxiv_2605_07239.TestingAndPacking

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Papers.arxiv_2605_07239.SubgaussianChaining

/-!
# Tight Sample Complexity for Lipschitz Stochastic Optimization over a Box

Anchored uniform convergence upper bounds and matching information-theoretic proper-learning lower
bounds for $1$-Lipschitz stochastic optimization over $\ell_\infty$ boxes $B_R^{(\infty)}$ and
their feasible subsets, including the integer lattice box $B_R^{(\infty)} \cap \mathbb{Z}^d$.

## Main declarations

- `Papers.arxiv_2605_07239.linftyIntSet_subset_linftyBall`,
  `Papers.arxiv_2605_07239.linfty_anchoredUC_upper`,
  `Papers.arxiv_2605_07239.linftySubset_anchoredUC_upper`,
  `Papers.arxiv_2605_07239.linftyIntSet_anchoredUC_upper`: anchored uniform convergence
  sample complexity upper bounds $O((R^2 / \varepsilon^2)(d + \log(1 / \delta)))$ over
  $B_R^{(\infty)}$, arbitrary subsets $X \subseteq B_R^{(\infty)}$, and $B_R^{(\infty)} \cap
  \mathbb{Z}^d$.
- `Papers.arxiv_2605_07239.linftyLowerLoss`,
  `Papers.arxiv_2605_07239.linftyDimDist`,
  `Papers.arxiv_2605_07239.linftyConfDist`,
  `Papers.arxiv_2605_07239.linftyDimFamily`,
  `Papers.arxiv_2605_07239.linftyConfFamily`,
  `Papers.arxiv_2605_07239.linftyLowerFamily`: coordinate-wise biased coin linear loss
  family $\mathfrak{D}^{\mathrm{lin}} = \mathfrak{D}^{\mathrm{dim}} \cup
  \mathfrak{D}^{\mathrm{conf}}$ on $[d] \times \{\pm 1\}$.
- `Papers.arxiv_2605_07239.linfty_opt_lower`,
  `Papers.arxiv_2605_07239.linftyIntSet_opt_lower`,
  `Papers.arxiv_2605_07239.thm_linfty_sampleComplexity`: matching lower bounds
  $\Omega((R^2 / \varepsilon^2)(d + \log(1 / \delta)))$ over $B_R^{(\infty)}$ and its integer
  analogue over $B_R^{(\infty)} \cap \mathbb{Z}^d$.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`), proved under
standard Lean axioms:
- Theorem 3.1 (`\label{thm:upper-bound}`, Appendix `\label{app:linfty-proofs}`):
  `linfty_anchoredUC_upper`, `linftySubset_anchoredUC_upper`, `linfty_opt_lower`,
  `thm_linfty_sampleComplexity`.
- Integer-box remark (Section 3, line 434): `linftyIntSet_anchoredUC_upper`,
  `linftyIntSet_opt_lower`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2605_07239

/-! ### 1. Anchored Uniform Convergence Upper Bounds over $\ell_\infty$ Boxes -/

/-- The integer box $B_R^{(\infty)} \cap \mathbb{Z}^d$ is a subset of $B_R^{(\infty)}$. -/
lemma linftyIntSet_subset_linftyBall (d : ℕ) (R : ℝ) : linftyIntSet d R ⊆ linftyBall d R := by
  rw [linftyIntSet_def]
  exact inter_subset_left

/-- Anchored uniform convergence upper bound over $B_R^{(\infty)}$: there exists an absolute
constant $C > 0$ such that for all $d \in \mathbb{N}$, $R > 0$, measurable $1$-Lipschitz loss maps
$f : B_R^{(\infty)} \times \mathcal{Z} \to \mathbb{R}$, probability distribution families
$\mathfrak{D}$, $\varepsilon > 0$, and $\delta \in (0, 1)$,
$m_{B_R^{(\infty)}}^{\mathrm{a-UC}}(\varepsilon, \delta; \mathfrak{D}) \le
\lceil C (R^2 / \varepsilon^2)(d + \log(1 / \delta)) \rceil$. -/
theorem linfty_anchoredUC_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {R : ℝ}, 0 < R →
      ∀ {Z : Type*} [MeasurableSpace Z] {f : (Fin d → ℝ) → Z → ℝ},
        (∀ x ∈ linftyBall d R, Measurable (f x)) →
        (∀ z, LipschitzOnWith 1 (fun x ↦ f x z) (linftyBall d R)) →
        ∀ (𝔇 : Set (Measure Z)), (∀ D ∈ 𝔇, IsProbabilityMeasure D) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          anchoredUCSampleComplexity (linftyBall d R) f ε δ 𝔇 ≤
            Nat.ceil (C * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ))) := by
  obtain ⟨C, hC_pos, huc⟩ := anchoredUCSampleComplexity_le_of_covering
  refine ⟨C, hC_pos, fun {d R} hR {Z} _ {f} hmeas hlip 𝔇 hprob {ε δ} hε hδ0 hδ1 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
    have hpos : 0 < C * (R ^ 2 / ε ^ 2) * (((0 : ℕ) : ℝ) + Real.log (1 / δ)) := by
      simp only [Nat.cast_zero, zero_add]; positivity
    have hm_ge1 : 1 ≤ Nat.ceil (C * (R ^ 2 / ε ^ 2) * (((0 : ℕ) : ℝ) + Real.log (1 / δ))) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have h1 : IsUCSampleSize (linftyBall 0 R) (anchoredLoss f) ε δ 𝔇 1 := by
      rw [isUCSampleSize_iff]
      refine ⟨Nat.one_pos, fun D hD ↦ ?_⟩
      have _ : IsProbabilityMeasure D := hprob D hD
      have huniv : {S : Fin 1 → Z | ∀ x ∈ linftyBall 0 R,
          |populationLoss (anchoredLoss f) D x - empiricalLoss (anchoredLoss f) S x| ≤ ε} =
          univ := by
        ext S; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro x _
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0, populationLoss_anchoredLoss_zero, empiricalLoss_anchoredLoss_zero, sub_self,
          abs_zero]
        exact hε.le
      rw [huniv, probReal_univ]; linarith
    exact (anchoredUCSampleComplexity_le_of_isUCSampleSize h1).trans (by exact_mod_cast hm_ge1)
  · have hK_comp : IsCompact (linftyBall d R) := by
      rw [linftyBall_def]; exact isCompact_closedBall 0 R
    have h0 : (0 : Fin d → ℝ) ∈ linftyBall d R := zero_mem_linftyBall hR.le
    have hK_rad : ∀ x ∈ linftyBall d R, ‖x‖ ≤ R := fun _ hx ↦ mem_linftyBall_iff.mp hx
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hcov : ∀ η : ℝ, 0 < η → η < 1 →
        (Metric.externalCoveringNumber (Real.toNNReal (η * R)) (linftyBall d R) : ℝ≥0∞) ≤
          ENNReal.ofReal ((3 / η) ^ (d : ℝ)) := fun η hη0 hη1 ↦ by
      have hvol := externalCoveringNumber_le_volumetric ⟨0, h0⟩ hK_rad (mul_pos hη0 hR)
      rw [Module.finrank_fin_fun] at hvol
      refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_natCast]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have heq : 1 + 2 * R / (η * R) = (η + 2) / η := by field_simp [hR.ne', hη0.ne']
      rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hη0.le
    exact huc hK_comp h0 hR hK_rad hmeas hlip hd1 hcov 𝔇 hprob hε hδ0 hδ1

/-- Anchored uniform convergence upper bound inherited by any subset $X \subseteq B_R^{(\infty)}$
via domain monotonicity. -/
theorem linftySubset_anchoredUC_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {R : ℝ}, 0 < R → ∀ {X : Set (Fin d → ℝ)},
      X ⊆ linftyBall d R → ∀ {Z : Type*} [MeasurableSpace Z] {f : (Fin d → ℝ) → Z → ℝ},
        (∀ x ∈ linftyBall d R, Measurable (f x)) →
        (∀ z, LipschitzOnWith 1 (fun x ↦ f x z) (linftyBall d R)) →
        ∀ (𝔇 : Set (Measure Z)), (∀ D ∈ 𝔇, IsProbabilityMeasure D) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          anchoredUCSampleComplexity X f ε δ 𝔇 ≤
            Nat.ceil (C * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ))) := by
  obtain ⟨C, hC_pos, huc⟩ := linfty_anchoredUC_upper
  exact ⟨C, hC_pos, fun {d R} hR {X} hX {Z} _ {f} hmeas hlip 𝔇 hprob {ε δ} hε hδ0 hδ1 ↦
    (anchoredUCSampleComplexity_anti_set hX f ε δ 𝔇 hprob).trans
      (huc hR hmeas hlip 𝔇 hprob hε hδ0 hδ1)⟩

/-- Anchored uniform convergence upper bound over the integer box
$X_R^{(\infty)} = B_R^{(\infty)} \cap \mathbb{Z}^d$. -/
theorem linftyIntSet_anchoredUC_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {R : ℝ}, 0 < R →
      ∀ {Z : Type*} [MeasurableSpace Z] {f : (Fin d → ℝ) → Z → ℝ},
        (∀ x ∈ linftyBall d R, Measurable (f x)) →
        (∀ z, LipschitzOnWith 1 (fun x ↦ f x z) (linftyBall d R)) →
        ∀ (𝔇 : Set (Measure Z)), (∀ D ∈ 𝔇, IsProbabilityMeasure D) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          anchoredUCSampleComplexity (linftyIntSet d R) f ε δ 𝔇 ≤
            Nat.ceil (C * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ))) := by
  obtain ⟨C, hC_pos, huc⟩ := linftySubset_anchoredUC_upper
  exact ⟨C, hC_pos, fun {d R} hR {Z} _ {f} hmeas hlip 𝔇 hprob {ε δ} hε hδ0 hδ1 ↦
    huc hR (linftyIntSet_subset_linftyBall d R) hmeas hlip 𝔇 hprob hε hδ0 hδ1⟩

/-! ### 2. Linear Lower-Bound Instance Family on `[d] × {±1}` -/

/-- The coordinate-wise signed linear loss $f(\mathbf{x}; (j, k)) = -k x_j$ on
$\mathbb{R}^d \times ([d] \times \{\pm 1\})$, with $\{\pm 1\}$ encoded via `Bool` and
`boolSign`. -/
def linftyLowerLoss (d : ℕ) (x : Fin d → ℝ) (z : Fin d × Bool) : ℝ :=
  -(boolSign z.2) * x z.1

lemma linftyLowerLoss_def (d : ℕ) (x : Fin d → ℝ) (z : Fin d × Bool) :
    linftyLowerLoss d x z = -(boolSign z.2) * x z.1 := by rfl

@[simp]
lemma linftyLowerLoss_apply (d : ℕ) (x : Fin d → ℝ) (z : Fin d × Bool) :
    linftyLowerLoss d x z = -(boolSign z.2) * x z.1 := by rfl

/-- For every fixed $\mathbf{x} \in \mathbb{R}^d$, $z \mapsto f(\mathbf{x}; z)$ is measurable on
the finite sample space `Fin d × Bool`. -/
lemma measurable_linftyLowerLoss (d : ℕ) (x : Fin d → ℝ) :
    Measurable (linftyLowerLoss d x) :=
  measurable_of_countable _

/-- For every $z = (j, k) \in [d] \times \{\pm 1\}$, $\mathbf{x} \mapsto -k x_j$ is globally
$1$-Lipschitz with respect to $\|\cdot\|_\infty$ on `Fin d → ℝ`. -/
lemma lipschitzWith_linftyLowerLoss (d : ℕ) (z : Fin d × Bool) :
    LipschitzWith 1 (fun x ↦ linftyLowerLoss d x z) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, linftyLowerLoss_apply,
      linftyLowerLoss_apply, show -(boolSign z.2) * x z.1 - -(boolSign z.2) * y z.1 =
        -(boolSign z.2) * (x z.1 - y z.1) by ring,
      abs_mul, abs_neg, abs_boolSign, one_mul]
    simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) z.1

/-- For every subset $X \subseteq \mathbb{R}^d$ and $z \in [d] \times \{\pm 1\}$,
$\mathbf{x} \mapsto f(\mathbf{x}; z)$ is $1$-Lipschitz on $X$ with respect to
$\|\cdot\|_\infty$. -/
lemma lipschitzOnWith_linftyLowerLoss (d : ℕ) (X : Set (Fin d → ℝ)) (z : Fin d × Bool) :
    LipschitzOnWith 1 (fun x ↦ linftyLowerLoss d x z) X :=
  (lipschitzWith_linftyLowerLoss d z).lipschitzOnWith

/-- For every $z \in [d] \times \{\pm 1\}$, $\mathbf{x} \mapsto f(\mathbf{x}; z)$ is
$\mathbb{R}$-linear on `Fin d → ℝ`. -/
lemma isLinearMap_linftyLowerLoss (d : ℕ) (z : Fin d × Bool) :
    IsLinearMap ℝ (fun x ↦ linftyLowerLoss d x z) where
  map_add x y := by simp [mul_add]
  map_smul c x := by simp; ring

private lemma bool_add_boolSign_sum (a : ℝ) :
    ((1 + a * boolSign true) / 2) + ((1 + a * boolSign false) / 2) = 1 := by
  simp only [boolSign_true, boolSign_false]; ring

private noncomputable def linftyDimPMF (d : ℕ) (hd : 1 ≤ d) (b : Fin d → Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : PMF (Fin d × Bool) :=
  PMF.ofFintype
    (fun z ↦ ENNReal.ofReal ((d : ℝ)⁻¹ * ((1 + ρ * boolSign z.2 * boolSign (b z.1)) / 2)))
    (by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hnn : ∀ z : Fin d × Bool,
          0 ≤ (d : ℝ)⁻¹ * ((1 + ρ * boolSign z.2 * boolSign (b z.1)) / 2) := fun z ↦ by
        have h1 : |ρ * boolSign z.2 * boolSign (b z.1)| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_boolSign, abs_boolSign, mul_one, mul_one, abs_of_nonneg hρ0]
          exact hρ1
        exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (by linarith [abs_le.mp h1])
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnn z), Fintype.sum_prod_type]
      have hinner : ∀ j : Fin d,
          ∑ k : Bool, (d : ℝ)⁻¹ * ((1 + ρ * boolSign k * boolSign (b j)) / 2) = (d : ℝ)⁻¹ :=
        fun j ↦ by
          rw [Fintype.sum_bool, ← mul_add, show ρ * boolSign true * boolSign (b j) =
            (ρ * boolSign (b j)) * boolSign true by ring,
            show ρ * boolSign false * boolSign (b j) =
              (ρ * boolSign (b j)) * boolSign false by ring,
            bool_add_boolSign_sum, mul_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hd_pos.ne', ENNReal.ofReal_one])

/-- Dimension-term hard distribution $D_{\mathbf{b}, \rho}^{\mathrm{dim}}$ on $[d] \times
\{\pm 1\}$, assigning probability $\frac{1}{d} \cdot \frac{1 + \rho k b_j}{2}$ to $(j, k)$. -/
noncomputable def linftyDimDist (d : ℕ) (hd : 1 ≤ d) (b : Fin d → Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : Measure (Fin d × Bool) :=
  (linftyDimPMF d hd b ρ hρ0 hρ1).toMeasure

/-- `linftyDimDist d hd b ρ hρ0 hρ1` is a probability measure on `Fin d × Bool`. -/
instance instIsProbabilityMeasureLinftyDimDist (d : ℕ) (hd : 1 ≤ d) (b : Fin d → Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (linftyDimDist d hd b ρ hρ0 hρ1) := by
  dsimp [linftyDimDist]; infer_instance

lemma linftyDimDist_real_singleton (d : ℕ) (hd : 1 ≤ d) (b : Fin d → Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z : Fin d × Bool) :
    (linftyDimDist d hd b ρ hρ0 hρ1).real {z} =
      (d : ℝ)⁻¹ * ((1 + ρ * boolSign z.2 * boolSign (b z.1)) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : |ρ * boolSign z.2 * boolSign (b z.1)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_boolSign, abs_boolSign, mul_one, mul_one, abs_of_nonneg hρ0]
    exact hρ1
  have hnn : 0 ≤ (d : ℝ)⁻¹ * ((1 + ρ * boolSign z.2 * boolSign (b z.1)) / 2) :=
    mul_nonneg (inv_nonneg.mpr hd_pos.le) (by linarith [abs_le.mp h1])
  rw [linftyDimDist, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), linftyDimPMF,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]

private lemma integrable_of_finite_real {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ) :
    Integrable g μ := by
  have _ : Fintype α := Fintype.ofFinite α
  exact Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable
    (∑ a : α, |g a|) (ae_of_all μ fun a ↦ by
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (fun x _ ↦ abs_nonneg (g x)) (Finset.mem_univ a))

/-- Population loss under $D_{\mathbf{b}, \rho}^{\mathrm{dim}}$ evaluates to
$F_{\mathbf{b}}(\mathbf{x}) = -\frac{\rho}{d} \langle \mathbf{b}, \mathbf{x} \rangle$. -/
lemma populationLoss_linftyDimDist (d : ℕ) (hd : 1 ≤ d) (b : Fin d → Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : Fin d → ℝ) :
    populationLoss (linftyLowerLoss d) (linftyDimDist d hd b ρ hρ0 hρ1) x =
      -(ρ / (d : ℝ)) * ∑ j : Fin d, boolSign (b j) * x j := by
  rw [populationLoss_apply, integral_fintype (integrable_of_finite_real _ (linftyLowerLoss d x)),
    Fintype.sum_prod_type]
  simp_rw [smul_eq_mul, linftyDimDist_real_singleton, linftyLowerLoss_apply, Fintype.sum_bool,
    boolSign_true, boolSign_false]
  have hterm : ∀ j : Fin d,
      (d : ℝ)⁻¹ * ((1 + ρ * 1 * boolSign (b j)) / 2) * (-1 * x j) +
        (d : ℝ)⁻¹ * ((1 + ρ * -1 * boolSign (b j)) / 2) * (- -1 * x j) =
      -(ρ / (d : ℝ)) * (boolSign (b j) * x j) := fun j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]

private noncomputable def linftyConfPMF (d : ℕ) (hd : 1 ≤ d) (b : Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : PMF (Fin d × Bool) :=
  PMF.ofFintype
    (fun z ↦ if z.1 = ⟨0, hd⟩ then
      ENNReal.ofReal ((1 + ρ * boolSign z.2 * boolSign b) / 2) else 0)
    (by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ j : Fin d,
          (∑ k : Bool, if (j, k).1 = ⟨0, hd⟩ then
            ENNReal.ofReal ((1 + ρ * boolSign k * boolSign b) / 2) else 0) =
          if j = ⟨0, hd⟩ then 1 else 0 := fun j ↦ by
        split_ifs with hj
        · have h1 : |ρ * boolSign b| ≤ 1 := by
            rw [abs_mul, abs_boolSign, mul_one, abs_of_nonneg hρ0]; exact hρ1
          have hnn1 : 0 ≤ (1 + ρ * boolSign true * boolSign b) / 2 := by
            simp only [boolSign_true]; linarith [abs_le.mp h1]
          have hnn2 : 0 ≤ (1 + ρ * boolSign false * boolSign b) / 2 := by
            simp only [boolSign_false]; linarith [abs_le.mp h1]
          rw [Fintype.sum_bool, ← ENNReal.ofReal_add hnn1 hnn2,
            show ρ * boolSign true * boolSign b = (ρ * boolSign b) * boolSign true by ring,
            show ρ * boolSign false * boolSign b = (ρ * boolSign b) * boolSign false by ring,
            bool_add_boolSign_sum, ENNReal.ofReal_one]
        · simp
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp)

/-- Confidence-term hard distribution $D_{b, \rho}^{\mathrm{conf}}$ on $[d] \times \{\pm 1\}$,
supported on $\{0\} \times \{\pm 1\}$ with
$D_{b, \rho}^{\mathrm{conf}}(0, k) = (1 + \rho k b) / 2$. -/
noncomputable def linftyConfDist (d : ℕ) (hd : 1 ≤ d) (b : Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : Measure (Fin d × Bool) :=
  (linftyConfPMF d hd b ρ hρ0 hρ1).toMeasure

/-- `linftyConfDist d hd b ρ hρ0 hρ1` is a probability measure on `Fin d × Bool`. -/
instance instIsProbabilityMeasureLinftyConfDist (d : ℕ) (hd : 1 ≤ d) (b : Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (linftyConfDist d hd b ρ hρ0 hρ1) := by
  dsimp [linftyConfDist]; infer_instance

lemma linftyConfDist_real_singleton (d : ℕ) (hd : 1 ≤ d) (b : Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z : Fin d × Bool) :
    (linftyConfDist d hd b ρ hρ0 hρ1).real {z} =
      if z.1 = ⟨0, hd⟩ then (1 + ρ * boolSign z.2 * boolSign b) / 2 else 0 := by
  rw [linftyConfDist, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), linftyConfPMF,
    PMF.ofFintype_apply]
  split_ifs with hz
  · have h1 : |ρ * boolSign z.2 * boolSign b| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_boolSign, abs_boolSign, mul_one, mul_one, abs_of_nonneg hρ0]
      exact hρ1
    exact ENNReal.toReal_ofReal (by linarith [abs_le.mp h1])
  · simp

private lemma linftyConfDist_eq_map (d : ℕ) (hd : 1 ≤ d) (b : Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    linftyConfDist d hd b ρ hρ0 hρ1 =
      (pmOneBernoulli (ρ * boolSign b)
        (by cases b <;> simp [boolSign_def] <;> linarith)
        (by cases b <;> simp [boolSign_def] <;> linarith)).map
        (fun k : Bool ↦ ((⟨0, hd⟩ : Fin d), k)) := by
  rw [Measure.ext_iff_singleton]
  rintro ⟨j, k⟩
  let g : Bool → Fin d × Bool := fun k' ↦ ((⟨0, hd⟩ : Fin d), k')
  have hg : Measurable g := measurable_of_countable g
  rw [Measure.map_apply hg (measurableSet_singleton (j, k)), linftyConfDist,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (j, k)), linftyConfPMF,
    PMF.ofFintype_apply]
  dsimp only
  by_cases hj : j = ⟨0, hd⟩
  · subst hj
    have hpre : g ⁻¹' {((⟨0, hd⟩ : Fin d), k)} = {k} := by
      ext k'; simp [g]
    simp only [↓reduceIte]
    rw [hpre]
    conv_rhs =>
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
        pmOneBernoulli_real_singleton]
    congr 1; ring
  · have hpre : g ⁻¹' {(j, k)} = ∅ := by
      ext k'; simp [g, Ne.symm hj]
    simp [hj, hpre]

/-- Population loss under $D_{b, \rho}^{\mathrm{conf}}$ evaluates to
$F_b(\mathbf{x}) = -\rho b x_0$. -/
lemma populationLoss_linftyConfDist (d : ℕ) (hd : 1 ≤ d) (b : Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : Fin d → ℝ) :
    populationLoss (linftyLowerLoss d) (linftyConfDist d hd b ρ hρ0 hρ1) x =
      -ρ * boolSign b * x ⟨0, hd⟩ := by
  rw [populationLoss_apply, integral_fintype (integrable_of_finite_real _ (linftyLowerLoss d x)),
    Fintype.sum_prod_type]
  simp_rw [smul_eq_mul, linftyConfDist_real_singleton, linftyLowerLoss_apply]
  have hterm : ∀ j : Fin d,
      (∑ k : Bool, (if (j, k).1 = ⟨0, hd⟩ then
        (1 + ρ * boolSign k * boolSign b) / 2 else 0) * (-(boolSign k) * x j)) =
      if j = ⟨0, hd⟩ then -ρ * boolSign b * x ⟨0, hd⟩ else 0 := fun j ↦ by
    split_ifs with hj
    · subst hj
      simp only [Fintype.sum_bool, boolSign_true, boolSign_false]
      ring
    · simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Dimension-term distribution subfamily $\mathfrak{D}^{\mathrm{dim}}$ on
$[d] \times \{\pm 1\}$. -/
def linftyDimFamily (d : ℕ) (hd : 1 ≤ d) : Set (Measure (Fin d × Bool)) :=
  {D | ∃ (b : Fin d → Bool) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2),
    D = linftyDimDist d hd b ρ hρ0.le (by linarith)}

lemma linftyDimFamily_def (d : ℕ) (hd : 1 ≤ d) :
    linftyDimFamily d hd =
      {D | ∃ (b : Fin d → Bool) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2),
        D = linftyDimDist d hd b ρ hρ0.le (by linarith)} := by rfl

@[simp]
lemma mem_linftyDimFamily_iff {d : ℕ} {hd : 1 ≤ d} {D : Measure (Fin d × Bool)} :
    D ∈ linftyDimFamily d hd ↔
      ∃ (b : Fin d → Bool) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2),
        D = linftyDimDist d hd b ρ hρ0.le (by linarith) := by rfl

/-- Confidence-term distribution subfamily $\mathfrak{D}^{\mathrm{conf}}$ on $[d] \times
\{\pm 1\}$. -/
def linftyConfFamily (d : ℕ) (hd : 1 ≤ d) : Set (Measure (Fin d × Bool)) :=
  {D | ∃ (b : Bool) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2),
    D = linftyConfDist d hd b ρ hρ0.le (by linarith)}

lemma linftyConfFamily_def (d : ℕ) (hd : 1 ≤ d) :
    linftyConfFamily d hd =
      {D | ∃ (b : Bool) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2),
        D = linftyConfDist d hd b ρ hρ0.le (by linarith)} := by rfl

@[simp]
lemma mem_linftyConfFamily_iff {d : ℕ} {hd : 1 ≤ d} {D : Measure (Fin d × Bool)} :
    D ∈ linftyConfFamily d hd ↔
      ∃ (b : Bool) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2),
        D = linftyConfDist d hd b ρ hρ0.le (by linarith) := by rfl

/-- The combined linear lower-bound family $\mathfrak{D}^{\mathrm{lin}} =
\mathfrak{D}^{\mathrm{dim}} \cup \mathfrak{D}^{\mathrm{conf}}$ on $[d] \times \{\pm 1\}$. -/
def linftyLowerFamily (d : ℕ) (hd : 1 ≤ d) : Set (Measure (Fin d × Bool)) :=
  linftyDimFamily d hd ∪ linftyConfFamily d hd

lemma linftyLowerFamily_def (d : ℕ) (hd : 1 ≤ d) :
    linftyLowerFamily d hd = linftyDimFamily d hd ∪ linftyConfFamily d hd := by rfl

@[simp]
lemma mem_linftyLowerFamily_iff {d : ℕ} {hd : 1 ≤ d} {D : Measure (Fin d × Bool)} :
    D ∈ linftyLowerFamily d hd ↔
      D ∈ linftyDimFamily d hd ∨ D ∈ linftyConfFamily d hd := by rfl

/-- Every distribution in `linftyLowerFamily d hd` is a probability measure. -/
lemma isProbabilityMeasure_of_mem_linftyLowerFamily {d : ℕ} {hd : 1 ≤ d}
    {D : Measure (Fin d × Bool)} (hD : D ∈ linftyLowerFamily d hd) :
    IsProbabilityMeasure D := by
  rcases mem_linftyLowerFamily_iff.mp hD with h | h
  · obtain ⟨b, ρ, hρ0, hρ1, rfl⟩ := h; infer_instance
  · obtain ⟨b, ρ, hρ0, hρ1, rfl⟩ := h; infer_instance

/-! ### 3. Information-Theoretic Lower Bounds and Tight Characterization -/

private lemma pi_linftyDimDist_real_singleton (d : ℕ) (hd : 1 ≤ d) (b : Fin d → Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) (S : Fin m → Fin d × Bool) :
    (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0 hρ1).real {S} =
      ∏ i : Fin m, (d : ℝ)⁻¹ * ((1 + ρ * boolSign (S i).2 * boolSign (b (S i).1)) / 2) := by
  have hpi : (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0 hρ1) {S} =
      ∏ i : Fin m, linftyDimDist d hd b ρ hρ0 hρ1 {S i} := Measure.pi_singleton _ S
  rw [Measure.real_def, hpi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ linftyDimDist_real_singleton d hd b ρ hρ0 hρ1 (S i)

private lemma linfty_dim_fiber_kl_bound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (ι : Type*) [Fintype ι] [DecidableEq ι] (y : (ι → Bool) → ℝ) (hy : ∀ k, |y k| ≤ 1) :
    (1 / 2 : ℝ) *
      |∑ k : ι → Bool, (∏ i : ι, (1 + ρ * boolSign (k i)) / 2) * y k -
        ∑ k : ι → Bool, (∏ i : ι, (1 - ρ * boolSign (k i)) / 2) * y k| ≤
      ρ * √(2 * (Fintype.card ι : ℝ)) := by
  let Pplus : Measure (ι → Bool) :=
    Measure.pi fun _ : ι ↦ pmOneBernoulli ρ (by linarith) (by linarith)
  let Pminus : Measure (ι → Bool) :=
    Measure.pi fun _ : ι ↦ pmOneBernoulli (-ρ) (by linarith) (by linarith)
  have hPplus : ∀ k : ι → Bool, Pplus.real {k} = ∏ i : ι, (1 + ρ * boolSign (k i)) / 2 := by
    intro k
    rw [Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ pmOneBernoulli_real_singleton ρ _ _ (k i)
  have hPminus : ∀ k : ι → Bool, Pminus.real {k} = ∏ i : ι, (1 - ρ * boolSign (k i)) / 2 := by
    intro k
    rw [Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.real_def, pmOneBernoulli_real_singleton (-ρ) _ _ (k i)]
    ring
  have hIntPlus : ∫ k, y k ∂Pplus =
      ∑ k : ι → Bool, (∏ i : ι, (1 + ρ * boolSign (k i)) / 2) * y k := by
    rw [integral_fintype (integrable_of_finite_real Pplus y)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, hPplus k]
  have hIntMinus : ∫ k, y k ∂Pminus =
      ∑ k : ι → Bool, (∏ i : ι, (1 - ρ * boolSign (k i)) / 2) * y k := by
    rw [integral_fintype (integrable_of_finite_real Pminus y)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, hPminus k]
  have hkl_le : InformationTheory.klDiv Pplus Pminus ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (4 * ρ ^ 2)) := by
    rw [klDiv_pi_eq_sum]
    calc ∑ _ : ι, InformationTheory.klDiv (pmOneBernoulli ρ _ _) (pmOneBernoulli (-ρ) _ _)
        ≤ ∑ _ : ι, ENNReal.ofReal (4 * ρ ^ 2) :=
          Finset.sum_le_sum fun _ _ ↦ klDiv_pmOneBernoulli_le hρ0 hρ1
      _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (4 * ρ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (4 * ρ ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hkl_fin : InformationTheory.klDiv Pplus Pminus ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hkl_toReal : (InformationTheory.klDiv Pplus Pminus).toReal ≤
      (Fintype.card ι : ℝ) * (4 * ρ ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hkl_le
  have hpinsker := half_abs_integral_sub_le_sqrt_klDiv Pplus Pminus hkl_fin
    (measurable_of_countable y) hy
  rw [hIntPlus, hIntMinus] at hpinsker
  refine hpinsker.trans ((Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hkl_toReal zero_le_two)
    ).trans_eq ?_)
  have hsq : ((Fintype.card ι : ℝ) * (4 * ρ ^ 2)) / 2 = ρ ^ 2 * (2 * (Fintype.card ι : ℝ)) := by
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0]

private noncomputable def linftyFiberWeight {d m : ℕ} (ρ : ℝ) (j : Fin d)
    (brest : {l : Fin d // l ≠ j} → Bool) (J : Fin m → Fin d)
    (Kout : {i : Fin m // J i ≠ j} → Bool) : ℝ :=
  (2 ^ (d - 1) : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ m *
    ∏ i : {i : Fin m // J i ≠ j},
      (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2

private lemma linftyFiberWeight_nonneg {d m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (j : Fin d) (brest : {l : Fin d // l ≠ j} → Bool) (J : Fin m → Fin d)
    (Kout : {i : Fin m // J i ≠ j} → Bool) :
    0 ≤ linftyFiberWeight ρ j brest J Kout := by
  refine mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (Finset.prod_nonneg fun ⟨i, hi⟩ _ ↦ ?_)
  have h1 : |ρ * boolSign (Kout ⟨i, hi⟩) * boolSign (brest ⟨J i, hi⟩)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_boolSign, abs_boolSign, mul_one, mul_one, abs_of_nonneg hρ0]
    exact hρ1
  linarith [abs_le.mp h1]

private lemma linftyFiberWeight_kout_prod_sum {d m : ℕ} (ρ : ℝ) (j : Fin d)
    (brest : {l : Fin d // l ≠ j} → Bool) (J : Fin m → Fin d) :
    ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
      (∏ i : {i : Fin m // J i ≠ j},
        (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2) = 1 := by
  classical
  have hprod := Fintype.prod_sum (ι := {i : Fin m // J i ≠ j}) (κ := fun _ ↦ Bool)
    (fun i k ↦ (1 + ρ * boolSign k * boolSign (brest ⟨J i.1, i.2⟩)) / 2)
  have hprod_symm :
      (∑ Kout : {i : Fin m // J i ≠ j} → Bool,
        ∏ i : {i : Fin m // J i ≠ j},
          (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2) =
      ∏ i : {i : Fin m // J i ≠ j},
        ∑ k : Bool, (1 + ρ * boolSign k * boolSign (brest ⟨J i.1, i.2⟩)) / 2 := hprod.symm
  rw [hprod_symm]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool,
    show ρ * boolSign true * boolSign (brest ⟨J i.1, i.2⟩) =
      (ρ * boolSign (brest ⟨J i.1, i.2⟩)) * boolSign true by ring,
    show ρ * boolSign false * boolSign (brest ⟨J i.1, i.2⟩) =
      (ρ * boolSign (brest ⟨J i.1, i.2⟩)) * boolSign false by ring,
    bool_add_boolSign_sum]

private lemma card_fun_ne_bool (d : ℕ) (j : Fin d) :
    Fintype.card ({l : Fin d // l ≠ j} → Bool) = 2 ^ (d - 1) := by
  classical
  have hsub : Fintype.card {l : Fin d // l ≠ j} = d - 1 := by
    have _ : Unique {l : Fin d // l = j} :=
      ⟨⟨⟨j, rfl⟩⟩, fun ⟨l, hl⟩ ↦ Subtype.ext hl⟩
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [Fintype.card_fun, Fintype.card_bool, hsub]

private lemma linftyFiberWeight_sum_one {d m : ℕ} (hd : 1 ≤ d) (ρ : ℝ) (j : Fin d) :
    ∑ brest : {l : Fin d // l ≠ j} → Bool, ∑ J : Fin m → Fin d,
      ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
        linftyFiberWeight ρ j brest J Kout = 1 := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hinner1 : ∀ (brest : {l : Fin d // l ≠ j} → Bool) (J : Fin m → Fin d),
      ∑ Kout : {i : Fin m // J i ≠ j} → Bool, linftyFiberWeight ρ j brest J Kout =
        (2 ^ (d - 1) : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ m := fun brest J ↦ by
    simp_rw [linftyFiberWeight, ← Finset.mul_sum, linftyFiberWeight_kout_prod_sum, mul_one]
  simp_rw [hinner1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Fintype.card_fun, card_fun_ne_bool d j]
  push_cast
  rw [inv_pow]
  field_simp [hd_pos.ne']

private lemma linftyFiberWeight_mean_card {d m : ℕ} (hd : 1 ≤ d) (ρ : ℝ) (j : Fin d) :
    ∑ brest : {l : Fin d // l ≠ j} → Bool, ∑ J : Fin m → Fin d,
      ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
        linftyFiberWeight ρ j brest J Kout *
          (2 * (Fintype.card {i : Fin m // J i = j} : ℝ)) =
      2 * (m : ℝ) / (d : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hKout : ∀ (brest : {l : Fin d // l ≠ j} → Bool) (J : Fin m → Fin d),
      ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
        linftyFiberWeight ρ j brest J Kout *
          (2 * (Fintype.card {i : Fin m // J i = j} : ℝ)) =
      (2 ^ (d - 1) : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ m *
        (2 * (Fintype.card {i : Fin m // J i = j} : ℝ)) := fun brest J ↦ by
    simp_rw [← Finset.sum_mul, linftyFiberWeight, ← Finset.mul_sum,
      linftyFiberWeight_kout_prod_sum, mul_one]
  simp_rw [hKout]
  have hJ_sum : ∑ J : Fin m → Fin d, (Fintype.card {i : Fin m // J i = j} : ℝ) =
      (m : ℝ) * (d : ℝ) ^ (m - 1) := by
    have hcard_eq : ∀ J : Fin m → Fin d,
        (Fintype.card {i : Fin m // J i = j} : ℝ) =
          ∑ i : Fin m, if J i = j then (1 : ℝ) else 0 := fun J ↦ by
      rw [Fintype.card_subtype, Finset.sum_boole]
    simp_rw [hcard_eq]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin m,
        ∑ J : Fin m → Fin d, (if J i = j then (1 : ℝ) else 0) = (d : ℝ) ^ (m - 1) := fun i ↦ by
      let ei : (Fin m → Fin d) ≃ Fin d × ({k : Fin m // k ≠ i} → Fin d) :=
        { toFun := fun J ↦ (J i, fun k ↦ J k.1)
          invFun := fun p k ↦ if h : k = i then p.1 else p.2 ⟨k, h⟩
          left_inv := fun J ↦ by
            ext k
            by_cases h : k = i <;> simp [h]
          right_inv := fun ⟨x, f⟩ ↦ by
            ext1
            · simp
            · ext ⟨k, hk⟩; simp [hk] }
      have hsub_m : Fintype.card {k : Fin m // k ≠ i} = m - 1 := by
        have _ : Unique {k : Fin m // k = i} := ⟨⟨⟨i, rfl⟩⟩, fun ⟨k, hk⟩ ↦ Subtype.ext hk⟩
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [Fintype.sum_equiv ei _ (fun p ↦ if p.1 = j then (1 : ℝ) else 0) (fun J ↦ by
        simp [ei])]
      rw [Fintype.sum_prod_type' (fun x _ ↦ if x = j then (1 : ℝ) else 0)]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        hsub_m, nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Nat.cast_pow]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hJ_mul : ∀ _brest : {l : Fin d // l ≠ j} → Bool,
      ∑ J : Fin m → Fin d, (2 ^ (d - 1) : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ m *
        (2 * (Fintype.card {i : Fin m // J i = j} : ℝ)) =
      (2 ^ (d - 1) : ℝ)⁻¹ * (2 * (m : ℝ) / (d : ℝ)) := fun _ ↦ by
    simp_rw [show ∀ J : Fin m → Fin d, (2 ^ (d - 1) : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ m *
        (2 * (Fintype.card {i : Fin m // J i = j} : ℝ)) =
      ((2 ^ (d - 1) : ℝ)⁻¹ * 2 * (d : ℝ)⁻¹ ^ m) *
        (Fintype.card {i : Fin m // J i = j} : ℝ) from fun _ ↦ by ring]
    rw [← Finset.mul_sum, hJ_sum]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hpow : (d : ℝ) ^ m = (d : ℝ) ^ (m - 1) * d := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [inv_pow, hpow]
      field_simp [hd_pos.ne']
  rw [show (∑ brest : {l : Fin d // l ≠ j} → Bool,
      ∑ J : Fin m → Fin d, (2 ^ (d - 1) : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ m *
        (2 * (Fintype.card {i : Fin m // J i = j} : ℝ))) =
      ∑ _ : {l : Fin d // l ≠ j} → Bool, (2 ^ (d - 1) : ℝ)⁻¹ * (2 * (m : ℝ) / (d : ℝ)) from
    Finset.sum_congr rfl fun brest _ ↦ hJ_mul brest]
  rw [Finset.sum_const, Finset.card_univ, card_fun_ne_bool d j, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (d - 1) two_ne_zero), one_mul]

private def sampleFiberCombine {d m : ℕ} (j : Fin d) (J : Fin m → Fin d)
    (Kout : {i : Fin m // J i ≠ j} → Bool) (Kin : {i : Fin m // J i = j} → Bool) :
    Fin m → Fin d × Bool :=
  fun i ↦ (J i, if h : J i = j then Kin ⟨i, h⟩ else Kout ⟨i, h⟩)

private lemma linfty_dim_coord_sum_eq {d m : ℕ} (hd : 1 ≤ d) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (Y : (Fin m → Fin d × Bool) → Fin d → ℝ) (j : Fin d) :
    ∑ b : Fin d → Bool, ∑ S : Fin m → Fin d × Bool,
      (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0 (by linarith)).real {S} *
        (boolSign (b j) * Y S j) =
    ∑ brest : {l : Fin d // l ≠ j} → Bool,
    ∑ J : Fin m → Fin d,
    ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
      ((d : ℝ)⁻¹ ^ m * ∏ i : {i : Fin m // J i ≠ j},
        (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2) *
      (∑ Kin : {i : Fin m // J i = j} → Bool,
          (∏ i : {i : Fin m // J i = j}, (1 + ρ * boolSign (Kin i)) / 2) *
            Y (sampleFiberCombine j J Kout Kin) j -
        ∑ Kin : {i : Fin m // J i = j} → Bool,
          (∏ i : {i : Fin m // J i = j}, (1 - ρ * boolSign (Kin i)) / 2) *
            Y (sampleFiberCombine j J Kout Kin) j) := by
  classical
  let bCombine (bj : Bool) (brest : {l : Fin d // l ≠ j} → Bool) : Fin d → Bool :=
    fun l ↦ if h : l = j then bj else brest ⟨l, h⟩
  let hbEquiv : (Fin d → Bool) ≃ Bool × ({l : Fin d // l ≠ j} → Bool) :=
    { toFun := fun b ↦ (b j, fun l ↦ b l.1)
      invFun := fun p ↦ bCombine p.1 p.2
      left_inv := fun b ↦ by
        ext l; dsimp [bCombine]; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨bj, brest⟩ ↦ by
        ext1
        · simp [bCombine]
        · ext ⟨l, hl⟩; simp [bCombine, hl] }
  let eS : (Fin m → Fin d × Bool) ≃
      Σ J : Fin m → Fin d, ({i : Fin m // J i ≠ j} → Bool) × ({i : Fin m // J i = j} → Bool) :=
    { toFun := fun S ↦ ⟨fun i ↦ (S i).1, (fun i ↦ (S i.1).2, fun i ↦ (S i.1).2)⟩
      invFun := fun ⟨J, Kout, Kin⟩ ↦ sampleFiberCombine j J Kout Kin
      left_inv := fun S ↦ by ext i <;> simp [sampleFiberCombine]
      right_inv := fun ⟨J, Kout, Kin⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext1
        · funext ⟨i, hi⟩
          dsimp [sampleFiberCombine]
          exact dite_eq_right hi
        · funext ⟨i, hi⟩
          dsimp [sampleFiberCombine]
          exact dite_eq_left hi }
  rw [Fintype.sum_equiv hbEquiv _ (fun p ↦ ∑ S : Fin m → Fin d × Bool,
    (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd (bCombine p.1 p.2) ρ hρ0
      (by linarith)).real {S} * (boolSign (bCombine p.1 p.2 j) * Y S j)) (fun b ↦ by
      have hbc : bCombine (hbEquiv b).1 (hbEquiv b).2 = b := hbEquiv.left_inv b
      rw [hbc])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun brest _ ↦ ?_
  have hS_rew : ∀ bj : Bool,
      (∑ S : Fin m → Fin d × Bool,
        (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd (bCombine bj brest) ρ hρ0
          (by linarith)).real {S} * (boolSign (bCombine bj brest j) * Y S j)) =
      ∑ J : Fin m → Fin d, ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
        ∑ Kin : {i : Fin m // J i = j} → Bool,
          ((d : ℝ)⁻¹ ^ m *
            (∏ i : {i : Fin m // J i ≠ j},
              (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2) *
            (∏ i : {i : Fin m // J i = j},
              (1 + ρ * boolSign (Kin i) * boolSign bj) / 2)) *
            (boolSign bj * Y (sampleFiberCombine j J Kout Kin) j) := fun bj ↦ by
    rw [Fintype.sum_equiv eS _ (fun p ↦
      (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd (bCombine bj brest) ρ hρ0
        (by linarith)).real {sampleFiberCombine j p.1 p.2.1 p.2.2} *
        (boolSign bj * Y (sampleFiberCombine j p.1 p.2.1 p.2.2) j)) (fun S ↦ by
        have hS_eq : sampleFiberCombine j (eS S).1 (eS S).2.1 (eS S).2.2 = S := eS.left_inv S
        have hbj : bCombine bj brest j = bj := by simp [bCombine]
        rw [hS_eq, hbj])]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Kout _ ↦ Finset.sum_congr rfl fun Kin _ ↦ ?_
    dsimp only
    rw [pi_linftyDimDist_real_singleton, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hsplit := Fintype.prod_subtype_mul_prod_subtype (p := fun i : Fin m ↦ J i = j)
      (fun i ↦ (1 + ρ * boolSign (sampleFiberCombine j J Kout Kin i).2 *
        boolSign (bCombine bj brest (sampleFiberCombine j J Kout Kin i).1)) / 2)
    rw [← hsplit, mul_comm (∏ i : {i // J i = j}, _)]
    have hprod_eq :
        (∏ i : {i : Fin m // J i ≠ j},
          (1 + ρ * boolSign (sampleFiberCombine j J Kout Kin i.1).2 *
            boolSign (bCombine bj brest (sampleFiberCombine j J Kout Kin i.1).1)) / 2) *
        (∏ i : {i : Fin m // J i = j},
          (1 + ρ * boolSign (sampleFiberCombine j J Kout Kin i.1).2 *
            boolSign (bCombine bj brest (sampleFiberCombine j J Kout Kin i.1).1)) / 2) =
        (∏ i : {i : Fin m // J i ≠ j},
          (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2) *
        (∏ i : {i : Fin m // J i = j}, (1 + ρ * boolSign (Kin i) * boolSign bj) / 2) := by
      congr 1
      · refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
        simp [sampleFiberCombine, bCombine, hi]
      · refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
        simp [sampleFiberCombine, bCombine, hi]
    rw [hprod_eq]
    ring
  rw [Fintype.sum_bool, hS_rew true, hS_rew false, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Kout _ ↦ ?_
  simp only [boolSign_true, boolSign_false, mul_one, mul_neg, one_mul, neg_one_mul]
  let c : ℝ := (d : ℝ)⁻¹ ^ m * ∏ i : {i : Fin m // J i ≠ j},
    (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2
  have h1 :
      (∑ x : {i : Fin m // J i = j} → Bool,
        (c * ∏ i : {i : Fin m // J i = j}, (1 + ρ * boolSign (x i)) / 2) *
          Y (sampleFiberCombine j J Kout x) j) =
      c * ∑ x : {i : Fin m // J i = j} → Bool,
        (∏ i : {i : Fin m // J i = j}, (1 + ρ * boolSign (x i)) / 2) *
          Y (sampleFiberCombine j J Kout x) j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 :
      (∑ x : {i : Fin m // J i = j} → Bool,
        -((c * ∏ i : {i : Fin m // J i = j}, (1 + -(ρ * boolSign (x i))) / 2) *
          Y (sampleFiberCombine j J Kout x) j)) =
      -(c * ∑ x : {i : Fin m // J i = j} → Bool,
        (∏ i : {i : Fin m // J i = j}, (1 - ρ * boolSign (x i)) / 2) *
          Y (sampleFiberCombine j J Kout x) j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [← sub_eq_add_neg]; ring
  change (∑ x : {i : Fin m // J i = j} → Bool,
      (c * ∏ i : {i : Fin m // J i = j}, (1 + ρ * boolSign (x i)) / 2) *
        Y (sampleFiberCombine j J Kout x) j) +
    (∑ x : {i : Fin m // J i = j} → Bool,
      -((c * ∏ i : {i : Fin m // J i = j}, (1 + -(ρ * boolSign (x i))) / 2) *
        Y (sampleFiberCombine j J Kout x) j)) =
    c * (∑ Kin : {i : Fin m // J i = j} → Bool,
        (∏ i : {i : Fin m // J i = j}, (1 + ρ * boolSign (Kin i)) / 2) *
          Y (sampleFiberCombine j J Kout Kin) j -
      ∑ Kin : {i : Fin m // J i = j} → Bool,
        (∏ i : {i : Fin m // J i = j}, (1 - ρ * boolSign (Kin i)) / 2) *
          Y (sampleFiberCombine j J Kout Kin) j)
  rw [h1, h2, ← sub_eq_add_neg, ← mul_sub]

private lemma linfty_dim_coord_corr_le {d : ℕ} (hd : 1 ≤ d) {m : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (Y : (Fin m → Fin d × Bool) → Fin d → ℝ)
    (hY : ∀ S j, |Y S j| ≤ 1) (j : Fin d) :
    ((2 ^ d : ℝ)⁻¹ * ∑ b : Fin d → Bool, ∑ S : Fin m → Fin d × Bool,
      (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0 (by linarith)).real {S} *
        (boolSign (b j) * Y S j)) ≤
      ρ * √(2 * (m : ℝ) / (d : ℝ)) := by
  classical
  have h2pow : (2 ^ d : ℝ)⁻¹ * 2 = (2 ^ (d - 1) : ℝ)⁻¹ := by
    have hpow : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [hpow, mul_inv, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
  have hfib :
      ((2 ^ d : ℝ)⁻¹ * ∑ b : Fin d → Bool, ∑ S : Fin m → Fin d × Bool,
        (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0 (by linarith)).real {S} *
          (boolSign (b j) * Y S j)) ≤
      ∑ brest : {l : Fin d // l ≠ j} → Bool, ∑ J : Fin m → Fin d,
        ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
          linftyFiberWeight ρ j brest J Kout *
            (ρ * √(2 * (Fintype.card {i : Fin m // J i = j} : ℝ))) := by
    rw [linfty_dim_coord_sum_eq hd hρ0 hρ1 Y j, Finset.mul_sum]
    refine Finset.sum_le_sum fun brest _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Kout _ ↦ ?_
    have hprod_nn : 0 ≤ (d : ℝ)⁻¹ ^ m * ∏ i : {i : Fin m // J i ≠ j},
        (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2 := by
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun ⟨i, hi⟩ _ ↦ ?_)
      have h1 : |ρ * boolSign (Kout ⟨i, hi⟩) * boolSign (brest ⟨J i, hi⟩)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_boolSign, abs_boolSign, mul_one, mul_one, abs_of_nonneg hρ0]
        exact hρ1.trans (by norm_num)
      linarith [abs_le.mp h1]
    have hkl := linfty_dim_fiber_kl_bound hρ0 hρ1 {i : Fin m // J i = j}
      (fun Kin ↦ Y (sampleFiberCombine j J Kout Kin) j) (fun Kin ↦ hY _ j)
    have hdiff_le :
        (∑ Kin : {i : Fin m // J i = j} → Bool,
            (∏ i : {i : Fin m // J i = j}, (1 + ρ * boolSign (Kin i)) / 2) *
              Y (sampleFiberCombine j J Kout Kin) j -
          ∑ Kin : {i : Fin m // J i = j} → Bool,
            (∏ i : {i : Fin m // J i = j}, (1 - ρ * boolSign (Kin i)) / 2) *
              Y (sampleFiberCombine j J Kout Kin) j) ≤
          2 * (ρ * √(2 * (Fintype.card {i : Fin m // J i = j} : ℝ))) :=
      (le_abs_self _).trans (by linarith [hkl])
    have hterm_le := mul_le_mul_of_nonneg_left hdiff_le hprod_nn
    have hw_eq : (2 ^ d : ℝ)⁻¹ * (((d : ℝ)⁻¹ ^ m * ∏ i : {i : Fin m // J i ≠ j},
        (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2) * 2) =
        linftyFiberWeight ρ j brest J Kout := by
      dsimp only [linftyFiberWeight]; linear_combination
        ((d : ℝ)⁻¹ ^ m * ∏ i : {i : Fin m // J i ≠ j},
          (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2) * h2pow
    calc (2 ^ d : ℝ)⁻¹ * (((d : ℝ)⁻¹ ^ m * ∏ i : {i : Fin m // J i ≠ j},
            (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2) *
          (∑ Kin : {i : Fin m // J i = j} → Bool,
              (∏ i : {i : Fin m // J i = j}, (1 + ρ * boolSign (Kin i)) / 2) *
                Y (sampleFiberCombine j J Kout Kin) j -
            ∑ Kin : {i : Fin m // J i = j} → Bool,
              (∏ i : {i : Fin m // J i = j}, (1 - ρ * boolSign (Kin i)) / 2) *
                Y (sampleFiberCombine j J Kout Kin) j))
        ≤ (2 ^ d : ℝ)⁻¹ * (((d : ℝ)⁻¹ ^ m * ∏ i : {i : Fin m // J i ≠ j},
            (1 + ρ * boolSign (Kout i) * boolSign (brest ⟨J i.1, i.2⟩)) / 2) *
            (2 * (ρ * √(2 * (Fintype.card {i : Fin m // J i = j} : ℝ))))) :=
          mul_le_mul_of_nonneg_left hterm_le (by positivity)
      _ = linftyFiberWeight ρ j brest J Kout *
            (ρ * √(2 * (Fintype.card {i : Fin m // J i = j} : ℝ))) := by
          rw [← hw_eq]; ring
  let ιT := {l : Fin d // l ≠ j} → Bool
  let κT := Σ J : Fin m → Fin d, {i : Fin m // J i ≠ j} → Bool
  let T := ιT × κT
  let wt : T → ℝ := fun t ↦ linftyFiberWeight ρ j t.1 t.2.1 t.2.2
  let nt : T → ℝ := fun t ↦ 2 * (Fintype.card {i : Fin m // t.2.1 i = j} : ℝ)
  have hwt_nn : ∀ t, 0 ≤ wt t := fun t ↦
    linftyFiberWeight_nonneg hρ0 (hρ1.trans (by norm_num)) j t.1 t.2.1 t.2.2
  have hnt_nn : ∀ t, 0 ≤ nt t := fun _ ↦ by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset T)
    (fun t ↦ √(wt t)) (fun t ↦ √(wt t) * √(nt t))
  have hcs_lhs : ∑ t : T, √(wt t) * (√(wt t) * √(nt t)) = ∑ t : T, wt t * √(nt t) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hwt_nn t)]
  have hcs_rhs1 : ∑ t : T, (√(wt t)) ^ 2 = 1 := by
    calc ∑ t : T, (√(wt t)) ^ 2
        = ∑ t : T, wt t := Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (hwt_nn t)
      _ = ∑ brest : ιT, ∑ J : Fin m → Fin d, ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
            linftyFiberWeight ρ j brest J Kout := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun brest _ ↦ ?_
          rw [Fintype.sum_sigma]
      _ = 1 := linftyFiberWeight_sum_one hd ρ j
  have hcs_rhs2 : ∑ t : T, (√(wt t) * √(nt t)) ^ 2 = 2 * (m : ℝ) / (d : ℝ) := by
    calc ∑ t : T, (√(wt t) * √(nt t)) ^ 2
        = ∑ t : T, wt t * nt t := Finset.sum_congr rfl fun t _ ↦ by
          rw [mul_pow, Real.sq_sqrt (hwt_nn t), Real.sq_sqrt (hnt_nn t)]
      _ = ∑ brest : ιT, ∑ J : Fin m → Fin d, ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
            linftyFiberWeight ρ j brest J Kout *
              (2 * (Fintype.card {i : Fin m // J i = j} : ℝ)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun brest _ ↦ ?_
          rw [Fintype.sum_sigma]
      _ = 2 * (m : ℝ) / (d : ℝ) := linftyFiberWeight_mean_card hd ρ j
  rw [hcs_lhs, hcs_rhs1, hcs_rhs2, one_mul] at hcs
  have hsqrt_le : ∑ t : T, wt t * √(nt t) ≤ √(2 * (m : ℝ) / (d : ℝ)) :=
    Real.le_sqrt_of_sq_le hcs
  refine hfib.trans ?_
  calc ∑ brest : ιT, ∑ J : Fin m → Fin d, ∑ Kout : {i : Fin m // J i ≠ j} → Bool,
        linftyFiberWeight ρ j brest J Kout *
          (ρ * √(2 * (Fintype.card {i : Fin m // J i = j} : ℝ)))
      = ρ * ∑ t : T, wt t * √(nt t) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun brest _ ↦ ?_
        rw [Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Kout _ ↦ by dsimp only [wt, nt]; ring
    _ ≤ ρ * √(2 * (m : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le hρ0

private lemma linfty_dim_lower_core {d : ℕ} (hd : 1 ≤ d) {X : Set (Fin d → ℝ)} {M : ℝ}
    (hM : 0 < M) (hX_sub : X ⊆ linftyBall d M)
    (hX_vert : ∀ b : Fin d → Bool, (fun j : Fin d ↦ M * boolSign (b j)) ∈ X)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεM : ε ≤ (1 / 8) * M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {m : ℕ} (hm : IsOptSampleSize X (linftyLowerLoss d) ε δ (linftyDimFamily d hd) m) :
    M ^ 2 * (d : ℝ) / (512 * ε ^ 2) ≤ (m : ℝ) := by
  by_contra! hm_lt
  rw [isOptSampleSize_iff] at hm
  obtain ⟨_, A, hA, hsucc⟩ := hm
  rw [isProperRule_iff] at hA
  let ρ : ℝ := 4 * ε / M
  have hρ0 : 0 < ρ := div_pos (mul_pos (by norm_num) hε0) hM
  have hρ_le : ρ ≤ 1 / 2 := (div_le_iff₀ hM).mpr (by linarith)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let Y : (Fin m → Fin d × Bool) → Fin d → ℝ := fun S j ↦ A S j / M
  have hY : ∀ S j, |Y S j| ≤ 1 := fun S j ↦ by
    have hmem := (mem_linftyBall_iff_forall_abs_le hM.le).mp (hX_sub (hA.2 S)) j
    rw [abs_div, abs_of_pos hM, div_le_one hM]
    exact hmem
  have hlower_b : ∀ b : Fin d → Bool,
      (5 / 16 : ℝ) ≤ ∑ S : Fin m → Fin d × Bool,
        (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0.le (by linarith)).real {S} *
          ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) := by
    intro b
    let D := linftyDimDist d hd b ρ hρ0.le (by linarith)
    let P := Measure.pi fun _ : Fin m ↦ D
    have hD_mem : D ∈ linftyDimFamily d hd := ⟨b, ρ, hρ0, hρ_le, rfl⟩
    let xStar : Fin d → ℝ := fun j ↦ M * boolSign (b j)
    let E : Set (Fin m → Fin d × Bool) :=
      {S : Fin m → Fin d × Bool |
        populationLoss (linftyLowerLoss d) D (A S) -
          populationLoss (linftyLowerLoss d) D xStar ≤ ε}
    have hsub : {S : Fin m → Fin d × Bool | ∀ x ∈ X,
        populationLoss (linftyLowerLoss d) D (A S) -
          populationLoss (linftyLowerLoss d) D x ≤ ε} ⊆ E :=
      fun _ hS ↦ hS xStar (hX_vert b)
    have hP_ge : (3 / 4 : ℝ) ≤ P.real E :=
      ((by linarith : (3 / 4 : ℝ) ≤ 1 - δ).trans (hsucc D hD_mem)).trans (measureReal_mono hsub)
    have hF_star : populationLoss (linftyLowerLoss d) D xStar = -ρ * M := by
      rw [populationLoss_linftyDimDist]
      have hsum : ∑ j : Fin d, boolSign (b j) * xStar j = (d : ℝ) * M := by
        simp_rw [xStar, show ∀ j : Fin d, boolSign (b j) * (M * boolSign (b j)) =
            M * (boolSign (b j) ^ 2) from fun _ ↦ by ring,
          sq_boolSign, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsum]; field_simp [hd_pos.ne']
    have hF_diff : ∀ S,
        populationLoss (linftyLowerLoss d) D (A S) - populationLoss (linftyLowerLoss d) D xStar =
          ρ * M * (1 - (d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) := fun S ↦ by
      rw [populationLoss_linftyDimDist, hF_star]
      have hsum : ∑ j : Fin d, boolSign (b j) * A S j =
          M * ∑ j : Fin d, boolSign (b j) * Y S j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Y]; field_simp [hM.ne']
      rw [hsum]; field_simp [hd_pos.ne']; ring
    have hE_good : ∀ S ∈ E, (3 / 4 : ℝ) ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j := by
      intro S hS
      have h1 : ρ * M * (1 - (d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) ≤ ε :=
        (hF_diff S) ▸ hS
      have hρM : ρ * M = 4 * ε := by dsimp only [ρ]; field_simp [hM.ne']
      rw [hρM] at h1
      nlinarith
    have h_bdd : ∀ S, (-1 : ℝ) ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j := fun S ↦ by
      have hterm : ∀ j : Fin d, (-1 : ℝ) ≤ boolSign (b j) * Y S j := fun j ↦ by
        have h1 : |boolSign (b j) * Y S j| ≤ 1 := by
          rw [abs_mul, abs_boolSign, one_mul]; exact hY S j
        exact (abs_le.mp h1).1
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one] at hsum
      have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
      rwa [mul_neg, inv_mul_cancel₀ hd_pos.ne'] at this
    classical
    let Efin : Finset (Fin m → Fin d × Bool) := Finset.univ.filter (· ∈ E)
    have hP_sum_all : ∑ S : Fin m → Fin d × Bool, P.real {S} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ]
      exact probReal_univ
    have hPE_sum : P.real E = ∑ S ∈ Efin, P.real {S} := by
      rw [sum_measureReal_singleton]
      congr 1; ext S; simp [Efin]
    have hPEc_sum : 1 - P.real E = ∑ S ∈ Efinᶜ, P.real {S} := by
      have hadd := (Finset.sum_add_sum_compl Efin (fun S ↦ P.real {S})).symm
      rw [hP_sum_all, ← hPE_sum] at hadd
      linarith
    have hsplit :
        ∑ S : Fin m → Fin d × Bool,
          P.real {S} * ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) =
        ∑ S ∈ Efin, P.real {S} * ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) +
          ∑ S ∈ Efinᶜ, P.real {S} * ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) :=
      (Finset.sum_add_sum_compl Efin _).symm
    have hs1 : (3 / 4 : ℝ) * P.real E ≤
        ∑ S ∈ Efin, P.real {S} * ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) := by
      rw [hPE_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hE_good S (Finset.mem_filter.mp hS).2) measureReal_nonneg
    have hs2 : -(1 - P.real E) ≤
        ∑ S ∈ Efinᶜ, P.real {S} * ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) := by
      rw [hPEc_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (h_bdd S) (measureReal_nonneg (μ := P) (s := {S}))
      linarith
    linarith
  have havg_lower : (5 / 16 : ℝ) ≤ (2 ^ d : ℝ)⁻¹ * ∑ b : Fin d → Bool,
      ∑ S : Fin m → Fin d × Bool,
        (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0.le (by linarith)).real {S} *
          ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) := by
    have hsum := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin d → Bool))) ↦
      hlower_b b
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (2 ^ d : ℝ)⁻¹)
    rw [← mul_assoc] at hmul
    push_cast at hmul
    rwa [inv_mul_cancel₀ (pow_ne_zero d two_ne_zero), one_mul] at hmul
  have hswap :
      (2 ^ d : ℝ)⁻¹ * ∑ b : Fin d → Bool, ∑ S : Fin m → Fin d × Bool,
        (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0.le (by linarith)).real {S} *
          ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) =
      (d : ℝ)⁻¹ * ∑ j : Fin d, (2 ^ d : ℝ)⁻¹ * ∑ b : Fin d → Bool,
        ∑ S : Fin m → Fin d × Bool,
          (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0.le (by linarith)).real {S} *
            (boolSign (b j) * Y S j) := by
    have hinner_swap : ∀ b : Fin d → Bool,
        (∑ S : Fin m → Fin d × Bool,
          (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0.le (by linarith)).real {S} *
            ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j)) =
        (d : ℝ)⁻¹ * ∑ j : Fin d, ∑ S : Fin m → Fin d × Bool,
          (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0.le (by linarith)).real {S} *
            (boolSign (b j) * Y S j) := fun b ↦ by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun S _ ↦ by ring
    simp_rw [hinner_swap, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← mul_assoc, mul_comm (2 ^ d : ℝ)⁻¹ (d : ℝ)⁻¹, mul_assoc,
      Finset.mul_sum]
  have havg_upper :
      (2 ^ d : ℝ)⁻¹ * ∑ b : Fin d → Bool, ∑ S : Fin m → Fin d × Bool,
        (Measure.pi fun _ : Fin m ↦ linftyDimDist d hd b ρ hρ0.le (by linarith)).real {S} *
          ((d : ℝ)⁻¹ * ∑ j : Fin d, boolSign (b j) * Y S j) ≤
      ρ * √(2 * (m : ℝ) / (d : ℝ)) := by
    rw [hswap]
    have hcoord := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      linfty_dim_coord_corr_le hd hρ0.le hρ_le Y hY j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcoord
    have hmul := mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr hd_pos.le)
    exact hmul.trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul])
  have hrad_le : ρ * √(2 * (m : ℝ) / (d : ℝ)) ≤ 1 / 4 := by
    have h1 : 2 * (m : ℝ) / (d : ℝ) ≤ (M / (16 * ε)) ^ 2 := by
      rw [div_le_iff₀ hd_pos]
      have h2 : (m : ℝ) ≤ M ^ 2 * (d : ℝ) / (512 * ε ^ 2) := hm_lt.le
      calc 2 * (m : ℝ) ≤ 2 * (M ^ 2 * (d : ℝ) / (512 * ε ^ 2)) := by linarith
        _ = (M / (16 * ε)) ^ 2 * (d : ℝ) := by field_simp [hε0.ne']; ring
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    calc ρ * √(2 * (m : ℝ) / (d : ℝ)) ≤ ρ * (M / (16 * ε)) :=
          mul_le_mul_of_nonneg_left h2 hρ0.le
      _ = 1 / 4 := by dsimp only [ρ]; field_simp [hM.ne', hε0.ne']; ring
  linarith

private lemma linfty_conf_lower_core {d : ℕ} (hd : 1 ≤ d) {X : Set (Fin d → ℝ)} {M : ℝ}
    (hM : 0 < M) (hX_vert : ∀ b : Fin d → Bool, (fun j : Fin d ↦ M * boolSign (b j)) ∈ X)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεM : ε ≤ (1 / 8) * M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {m : ℕ} (hm : IsOptSampleSize X (linftyLowerLoss d) ε δ (linftyConfFamily d hd) m) :
    M ^ 2 / (64 * ε ^ 2) * Real.log (1 / δ) ≤ (m : ℝ) := by
  rw [isOptSampleSize_iff] at hm
  obtain ⟨_, A, hA, hsucc⟩ := hm
  rw [isProperRule_iff] at hA
  let ρ : ℝ := 2 * ε / M
  have hρ0 : 0 < ρ := div_pos (mul_pos zero_lt_two hε0) hM
  have hρ_le : ρ ≤ 1 / 2 := (div_le_iff₀ hM).mpr (by linarith)
  let Dpos := linftyConfDist d hd true ρ hρ0.le (by linarith)
  let Dneg := linftyConfDist d hd false ρ hρ0.le (by linarith)
  have hDpos_mem : Dpos ∈ linftyConfFamily d hd := ⟨true, ρ, hρ0, hρ_le, rfl⟩
  have hDneg_mem : Dneg ∈ linftyConfFamily d hd := ⟨false, ρ, hρ0, hρ_le, rfl⟩
  let Ppos := Measure.pi fun _ : Fin m ↦ Dpos
  let Pneg := Measure.pi fun _ : Fin m ↦ Dneg
  let j0 : Fin d := ⟨0, hd⟩
  let E : Set (Fin m → Fin d × Bool) := {S : Fin m → Fin d × Bool | 0 < A S j0}
  have hE_meas : MeasurableSet E :=
    ((continuous_apply j0).measurable.comp hA.1) measurableSet_Ioi
  let xStarPos : Fin d → ℝ := fun _ ↦ M
  let xStarNeg : Fin d → ℝ := fun _ ↦ -M
  have hxStarPos_mem : xStarPos ∈ X := by
    convert hX_vert (fun _ ↦ true) using 1; ext _; simp [xStarPos]
  have hxStarNeg_mem : xStarNeg ∈ X := by
    convert hX_vert (fun _ ↦ false) using 1; ext _; simp [xStarNeg]
  have hsub_pos : {S : Fin m → Fin d × Bool | ∀ x ∈ X,
      populationLoss (linftyLowerLoss d) Dpos (A S) -
        populationLoss (linftyLowerLoss d) Dpos x ≤ ε} ⊆ E := by
    intro S hS
    have h1 := hS xStarPos hxStarPos_mem
    rw [populationLoss_linftyConfDist, populationLoss_linftyConfDist] at h1
    simp only [boolSign_true, mul_one, xStarPos] at h1
    have hρM : ρ * M = 2 * ε := by dsimp only [ρ]; field_simp [hM.ne']
    have h2 : ρ * M - ρ * A S j0 ≤ ε := by linarith
    rw [hρM] at h2
    have h3 : ρ * (M / 2) ≤ ρ * A S j0 := by
      have : ρ * (M / 2) = ε := by dsimp only [ρ]; field_simp [hM.ne']
      linarith
    have h4 : M / 2 ≤ A S j0 := (mul_le_mul_iff_right₀ hρ0).mp h3
    exact lt_of_lt_of_le (by linarith) h4
  have hsub_neg : {S : Fin m → Fin d × Bool | ∀ x ∈ X,
      populationLoss (linftyLowerLoss d) Dneg (A S) -
        populationLoss (linftyLowerLoss d) Dneg x ≤ ε} ⊆ Eᶜ := by
    intro S hS
    have h1 := hS xStarNeg hxStarNeg_mem
    rw [populationLoss_linftyConfDist, populationLoss_linftyConfDist] at h1
    simp only [boolSign_false, mul_neg, mul_one, neg_neg, xStarNeg] at h1
    have hρM : ρ * M = 2 * ε := by dsimp only [ρ]; field_simp [hM.ne']
    have h2 : ρ * M + ρ * A S j0 ≤ ε := by linarith
    rw [hρM] at h2
    have h3 : ρ * A S j0 ≤ -(ρ * (M / 2)) := by
      have : ρ * (M / 2) = ε := by dsimp only [ρ]; field_simp [hM.ne']
      linarith
    have h4 : A S j0 ≤ -(M / 2) := (mul_le_mul_iff_right₀ hρ0).mp (by linarith)
    exact not_lt.mpr (h4.trans (by linarith))
  have hPE : 1 - δ ≤ Ppos.real E := (hsucc Dpos hDpos_mem).trans (measureReal_mono hsub_pos)
  have hQE : Pneg.real E ≤ δ := by
    have h1 : 1 - δ ≤ Pneg.real Eᶜ := (hsucc Dneg hDneg_mem).trans (measureReal_mono hsub_neg)
    rw [probReal_compl_eq_one_sub hE_meas] at h1
    linarith
  have hkl_single : InformationTheory.klDiv Dpos Dneg ≤ ENNReal.ofReal (4 * ρ ^ 2) := by
    dsimp only [Dpos, Dneg]
    rw [linftyConfDist_eq_map, linftyConfDist_eq_map]
    refine (klDiv_map_le _ _ (measurable_of_countable _)).trans ?_
    have hpos_eq : ρ * boolSign true = ρ := by simp
    have hneg_eq : ρ * boolSign false = -ρ := by simp
    simpa [hpos_eq, hneg_eq] using klDiv_pmOneBernoulli_le hρ0.le hρ_le
  have hkl_prod : InformationTheory.klDiv Ppos Pneg ≤
      ENNReal.ofReal ((m : ℝ) * (4 * ρ ^ 2)) := by
    dsimp only [Ppos, Pneg]
    rw [klDiv_pi_const]
    calc ((m : ℝ≥0∞) * InformationTheory.klDiv Dpos Dneg)
        ≤ (m : ℝ≥0∞) * ENNReal.ofReal (4 * ρ ^ 2) := mul_le_mul_right hkl_single (m : ℝ≥0∞)
      _ = ENNReal.ofReal ((m : ℝ) * (4 * ρ ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  have hkl_fin : InformationTheory.klDiv Ppos Pneg ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_prod
  have hkl_sep := toReal_klDiv_ge_of_event_separation Ppos Pneg hkl_fin hE_meas hδ0 hδ1 hPE hQE
  have hkl_toReal : (InformationTheory.klDiv Ppos Pneg).toReal ≤ (m : ℝ) * (4 * ρ ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hkl_prod
  have hlog_cmp : (1 / 2 : ℝ) * Real.log (1 / δ) ≤ Real.log (1 / (2 * δ)) := by
    have hpow : 1 / δ ≤ (1 / (2 * δ)) ^ (2 : ℕ) := by
      rw [div_pow, one_pow, div_le_div_iff₀ hδ0 (by positivity)]
      nlinarith
    have h1 := Real.log_le_log (one_div_pos.mpr hδ0) hpow
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  have hlog_step : (1 / 4 : ℝ) * Real.log (1 / δ) ≤ (m : ℝ) * (4 * ρ ^ 2) := by
    linarith [hlog_cmp, hkl_sep, hkl_toReal]
  have hρ_sq : 4 * ρ ^ 2 = 16 * ε ^ 2 / M ^ 2 := by dsimp only [ρ]; ring
  rw [hρ_sq] at hlog_step
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc M ^ 2 * Real.log (1 / δ)
      = 4 * M ^ 2 * ((1 / 4 : ℝ) * Real.log (1 / δ)) := by ring
    _ ≤ 4 * M ^ 2 * ((m : ℝ) * (16 * ε ^ 2 / M ^ 2)) :=
        mul_le_mul_of_nonneg_left hlog_step (by positivity)
    _ = (m : ℝ) * (64 * ε ^ 2) := by field_simp [hM.ne']; ring

private lemma linftyBoxSubset_opt_lower {d : ℕ} (hd : 1 ≤ d) {X : Set (Fin d → ℝ)} {M : ℝ}
    (hM : 0 < M) (hX_sub : X ⊆ linftyBall d M)
    (hX_vert : ∀ b : Fin d → Bool, (fun j : Fin d ↦ M * boolSign (b j)) ∈ X)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεM : ε ≤ (1 / 8) * M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 1024 : ℝ) * (M ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ))) ≤
      (optSampleComplexity X (linftyLowerLoss d) ε δ (linftyLowerFamily d hd) : ℝ≥0∞) := by
  rw [ofReal_le_optSampleComplexity_iff]
  intro m hm
  rw [isOptSampleSize_iff] at hm
  have hm_dim : IsOptSampleSize X (linftyLowerLoss d) ε δ (linftyDimFamily d hd) m := by
    rw [isOptSampleSize_iff]
    exact ⟨hm.1, let ⟨A, hA, hD⟩ := hm.2; ⟨A, hA, fun D h ↦ hD D (Or.inl h)⟩⟩
  have hm_conf : IsOptSampleSize X (linftyLowerLoss d) ε δ (linftyConfFamily d hd) m := by
    rw [isOptSampleSize_iff]
    exact ⟨hm.1, let ⟨A, hA, hD⟩ := hm.2; ⟨A, hA, fun D h ↦ hD D (Or.inr h)⟩⟩
  have h1 := linfty_dim_lower_core hd hM hX_sub hX_vert hε0 hεM hδ0 hδ1 hm_dim
  have h2 := linfty_conf_lower_core hd hM hX_vert hε0 hεM hδ0 hδ1 hm_conf
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have h3 : (1 / 512 : ℝ) * (M ^ 2 / ε ^ 2) * Real.log (1 / δ) ≤ (m : ℝ) := by
    have hcoeff : (1 / 512 : ℝ) * (M ^ 2 / ε ^ 2) * Real.log (1 / δ) ≤
        M ^ 2 / (64 * ε ^ 2) * Real.log (1 / δ) := by
      have hdiv : (1 / 512 : ℝ) * (M ^ 2 / ε ^ 2) ≤ M ^ 2 / (64 * ε ^ 2) := by
        rw [show M ^ 2 / (64 * ε ^ 2) = (1 / 64 : ℝ) * (M ^ 2 / ε ^ 2) by ring]
        gcongr; norm_num
      exact mul_le_mul_of_nonneg_right hdiv hlog_nn
    exact hcoeff.trans h2
  have h1' : (1 / 512 : ℝ) * (M ^ 2 / ε ^ 2) * (d : ℝ) ≤ (m : ℝ) := by
    linarith [show (1 / 512 : ℝ) * (M ^ 2 / ε ^ 2) * (d : ℝ) = M ^ 2 * (d : ℝ) / (512 * ε ^ 2) by
      ring]
  linarith

/-- Optimal proper-algorithm sample complexity lower bound over $B_R^{(\infty)}$
(`\label{thm:upper-bound}`, second claim): for every $d \ge 1$, $R \ge 1$,
$0 < \varepsilon \le (1 / 8) R$, and $0 < \delta \le 1 / 4$,
$m_{B_R^{(\infty)}}^\star(\varepsilon, \delta; \mathfrak{D}^{\mathrm{lin}}) \ge
\frac{1}{1024} \frac{R^2}{\varepsilon^2} (d + \log(1 / \delta))$. -/
theorem linfty_opt_lower {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεR : ε ≤ (1 / 8) * R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 1024 : ℝ) * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ))) ≤
      (optSampleComplexity (linftyBall d R) (linftyLowerLoss d) ε δ
        (linftyLowerFamily d hd) : ℝ≥0∞) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  exact linftyBoxSubset_opt_lower hd hR_pos Subset.rfl (fun b ↦ by
    rw [mem_linftyBall_iff_forall_abs_le hR_pos.le]
    intro j; rw [abs_mul, abs_of_pos hR_pos, abs_boolSign, mul_one]) hε0 hεR hδ0 hδ1

/-- Optimal proper-algorithm sample complexity lower bound over the integer box
$X_R^{(\infty)} = B_R^{(\infty)} \cap \mathbb{Z}^d$ (Section 3, line 434): for every $d \ge 1$,
$R \ge 1$, $0 < \varepsilon \le (1 / 8) \lfloor R \rfloor$, and $0 < \delta \le 1 / 4$,
$m_{X_R^{(\infty)}}^\star(\varepsilon, \delta; \mathfrak{D}^{\mathrm{lin}}) \ge
\frac{1}{1024} \frac{\lfloor R \rfloor^2}{\varepsilon^2} (d + \log(1 / \delta))$. -/
theorem linftyIntSet_opt_lower {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεR : ε ≤ (1 / 8) * (⌊R⌋₊ : ℝ)) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 1024 : ℝ) * ((⌊R⌋₊ : ℝ) ^ 2 / ε ^ 2) *
        ((d : ℝ) + Real.log (1 / δ))) ≤
      (optSampleComplexity (linftyIntSet d R) (linftyLowerLoss d) ε δ
        (linftyLowerFamily d hd) : ℝ≥0∞) := by
  have hfloor1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hfloor_pos : (0 : ℝ) < (⌊R⌋₊ : ℝ) := Nat.cast_pos.mpr hfloor1
  have hsub : linftyIntSet d R ⊆ linftyBall d (⌊R⌋₊ : ℝ) := fun x hx ↦ by
    rw [mem_linftyIntSet_iff] at hx
    rw [mem_linftyBall_iff_forall_abs_le hfloor_pos.le]
    intro j
    obtain ⟨z, hz⟩ := hx.2 j
    have hxz : |x j| ≤ R := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm x j).trans hx.1
    have hz_abs : (z.natAbs : ℝ) = |x j| := by
      rw [hz, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hnat : z.natAbs ≤ ⌊R⌋₊ := Nat.le_floor (hz_abs ▸ hxz)
    exact hz_abs ▸ (by exact_mod_cast hnat)
  have hvert : ∀ b : Fin d → Bool, (fun j : Fin d ↦ (⌊R⌋₊ : ℝ) * boolSign (b j)) ∈
      linftyIntSet d R := fun b ↦ by
    rw [mem_linftyIntSet_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [← mem_linftyBall_iff, mem_linftyBall_iff_forall_abs_le (by linarith)]
      intro j
      rw [abs_mul, abs_of_pos hfloor_pos, abs_boolSign, mul_one]
      exact Nat.floor_le (by linarith)
    · cases b j
      · exact ⟨-(⌊R⌋₊ : ℤ), by simp [boolSign_false]⟩
      · exact ⟨(⌊R⌋₊ : ℤ), by simp [boolSign_true]⟩
  exact linftyBoxSubset_opt_lower hd hfloor_pos hsub hvert hε0 hεR hδ0 hδ1

/-- **Theorem 3.1**: Complete sample complexity characterization for
$1$-Lipschitz stochastic optimization over the $\ell_\infty$-ball $B_R^{(\infty)}$.
1. There exists an absolute constant $C > 0$ such that for all $d \in \mathbb{N}$, $R > 0$,
   measurable $1$-Lipschitz losses $f$ on $B_R^{(\infty)}$, probability distribution families
   $\mathfrak{D}$, $\varepsilon > 0$, and $\delta \in (0, 1)$,
   $m_{B_R^{(\infty)}}^{\mathrm{a-UC}}(\varepsilon, \delta; \mathfrak{D}) \le
   \lceil C (R^2 / \varepsilon^2)(d + \log(1 / \delta)) \rceil$.
2. There exist absolute constants $c, c_0 > 0$ ($c = 1 / 1024$, $c_0 = 1 / 8$) such that for all
   $d \ge 1$ and $R \ge 1$, there exists a family $\mathfrak{D}^{\mathrm{lin}}$ of probability
   distributions over $1$-Lipschitz linear functions on $[d] \times \{\pm 1\}$ with
   $m_{B_R^{(\infty)}}^\star(\varepsilon, \delta; \mathfrak{D}^{\mathrm{lin}}) \ge
   c (R^2 / \varepsilon^2)(d + \log(1 / \delta))$ for all $0 < \varepsilon \le c_0 R$ and
   $0 < \delta \le 1 / 4$. -/
theorem thm_linfty_sampleComplexity :
    (∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {R : ℝ}, 0 < R →
      ∀ {Z : Type*} [MeasurableSpace Z] {f : (Fin d → ℝ) → Z → ℝ},
        (∀ x ∈ linftyBall d R, Measurable (f x)) →
        (∀ z, LipschitzOnWith 1 (fun x ↦ f x z) (linftyBall d R)) →
        ∀ (𝔇 : Set (Measure Z)), (∀ D ∈ 𝔇, IsProbabilityMeasure D) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          anchoredUCSampleComplexity (linftyBall d R) f ε δ 𝔇 ≤
            Nat.ceil (C * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)))) ∧
    (∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ ∀ {d : ℕ} {R : ℝ}, 1 ≤ d → 1 ≤ R →
      ∃ (Z : Type) (_ : MeasurableSpace Z) (f : (Fin d → ℝ) → Z → ℝ)
        (𝔇 : Set (Measure Z)),
        (∀ x, Measurable (f x)) ∧
        (∀ z, LipschitzOnWith 1 (fun x ↦ f x z) (linftyBall d R)) ∧
        (∀ z, IsLinearMap ℝ (fun x ↦ f x z)) ∧
        (∀ D ∈ 𝔇, IsProbabilityMeasure D) ∧
        ∀ {ε δ : ℝ}, 0 < ε → ε ≤ c₀ * R → 0 < δ → δ ≤ 1 / 4 →
          ENNReal.ofReal (c * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ))) ≤
            (optSampleComplexity (linftyBall d R) f ε δ 𝔇 : ℝ≥0∞)) := by
  refine ⟨linfty_anchoredUC_upper, 1 / 1024, 1 / 8, by norm_num, by norm_num, fun hd hR ↦ ?_⟩
  exact ⟨Fin _ × Bool, inferInstance, linftyLowerLoss _, linftyLowerFamily _ hd,
    measurable_linftyLowerLoss _, lipschitzOnWith_linftyLowerLoss _ _,
    isLinearMap_linftyLowerLoss _, fun _ hD ↦ isProbabilityMeasure_of_mem_linftyLowerFamily hD,
    fun hε0 hεR hδ0 hδ1 ↦ linfty_opt_lower hd hR hε0 hεR hδ0 hδ1⟩

end Papers.arxiv_2605_07239
