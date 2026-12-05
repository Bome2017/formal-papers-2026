module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Vershynin, "Two friendly proofs of
   the Berry-Esseen theorem", arXiv:2602.06234 (v2), https://arxiv.org/abs/2602.06234. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Berry-Esseen Error Function and Variance Reduction (Part II, Section 10)

This file formalizes Definition 10.1 (`stein: def: delta n`) and the variance-reduction bound
(`stein: eq: leave-one-out variance`) from Section 10 of Roman Vershynin's preprint
"Two friendly proofs of the Berry-Esseen theorem" (`arXiv:2602.06234v2`).

## Main definitions

* `Papers.«arxiv-2602.06234».berryEsseenDelta`: the universal Berry-Esseen error `δ_n(ρ)`.

## Main results

* `Papers.«arxiv-2602.06234».ksDist_le_berryEsseenDelta`: universe-polymorphic Kolmogorov
  distance bound via pushforward to the product space `Fin n → ℝ`.
* `Papers.«arxiv-2602.06234».integral_sq_cube_le_integral_abs_cube_sq`: Lyapunov's inequality
  `(𝔼[Y^2])^3 ≤ (𝔼[|Y|^3])^2`.
* `Papers.«arxiv-2602.06234».sum_abs_cube_gt_one_third_of_sq_gt_half`: the variance-reduction
  bound showing that if some summand has variance `> 1/2`, then `∑ E[|X_j|^3] > 1/3`.
* `Papers.«arxiv-2602.06234».berryEsseenDelta_rademacher_witness`: strict positivity
  `0 < δ_1(1)` witnessed by a Rademacher random variable.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06234

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-- **Berry-Esseen error function `δ_n(ρ)` (`stein: def: delta n`)**:
the infimum of all `δ > 0` such that `sup_{a ∈ ℝ} |P(S_n ≤ a) - P(G ≤ a)| ≤ δ` for every sum
`S_n = ∑ k : Fin n, X k` of `n` independent mean-zero random variables with unit total variance
`∑ k, 𝔼[X_k^2] = 1` and third-moment sum `∑ k, 𝔼[|X_k|^3] ≤ ρ^3`. -/
def berryEsseenDelta (n : ℕ) (ρ : ℝ) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin n → Ω → ℝ),
      (∀ k, AEMeasurable (X k) P) →
      iIndepFun X P →
      (∀ k, ∫ ω, X k ω ∂P = 0) →
      (∀ k, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) →
      (∑ k, ∫ ω, X k ω ^ 2 ∂P = 1) →
      (∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3) →
      sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k, X k ω) ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|) ≤ δ}

/-- Definitional unfolding of `berryEsseenDelta`. -/
lemma berryEsseenDelta_def (n : ℕ) (ρ : ℝ) :
    berryEsseenDelta n ρ =
      sInf {δ : ℝ | 0 < δ ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : Fin n → Ω → ℝ),
          (∀ k, AEMeasurable (X k) P) →
          iIndepFun X P →
          (∀ k, ∫ ω, X k ω ∂P = 0) →
          (∀ k, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) →
          (∑ k, ∫ ω, X k ω ^ 2 ∂P = 1) →
          (∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3) →
          sSup (Set.range fun a : ℝ ↦
            |P.real {ω | (∑ k, X k ω) ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|) ≤ δ} := by
  rfl

private lemma ksDist_pointwise_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → ℝ) (a : ℝ) :
    |P.real {ω | S ω ≤ a} - (gaussianReal 0 1).real (Set.Iic a)| ≤ 1 := by
  have h1 : 0 ≤ P.real {ω | S ω ≤ a} := measureReal_nonneg
  have h2 : P.real {ω | S ω ≤ a} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h3 : 0 ≤ (gaussianReal 0 1).real (Set.Iic a) := measureReal_nonneg
  have h4 : (gaussianReal 0 1).real (Set.Iic a) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma ksDist_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → ℝ) :
    sSup (Set.range fun a : ℝ ↦
      |P.real {ω | S ω ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|) ≤ 1 := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  exact ksDist_pointwise_le_one P S a

private lemma one_mem_berryEsseenDelta_set (n : ℕ) (ρ : ℝ) :
    (1 : ℝ) ∈ {δ : ℝ | 0 < δ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin n → Ω → ℝ),
        (∀ k, AEMeasurable (X k) P) →
        iIndepFun X P →
        (∀ k, ∫ ω, X k ω ∂P = 0) →
        (∀ k, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) →
        (∑ k, ∫ ω, X k ω ^ 2 ∂P = 1) →
        (∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3) →
        sSup (Set.range fun a : ℝ ↦
          |P.real {ω | (∑ k, X k ω) ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|) ≤ δ} :=
  ⟨zero_lt_one, fun _ _ P _ X _ _ _ _ _ _ ↦ ksDist_le_one P (fun ω ↦ ∑ k, X k ω)⟩

private lemma bddBelow_berryEsseenDelta_set (n : ℕ) (ρ : ℝ) :
    BddBelow {δ : ℝ | 0 < δ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin n → Ω → ℝ),
        (∀ k, AEMeasurable (X k) P) →
        iIndepFun X P →
        (∀ k, ∫ ω, X k ω ∂P = 0) →
        (∀ k, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) →
        (∑ k, ∫ ω, X k ω ^ 2 ∂P = 1) →
        (∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3) →
        sSup (Set.range fun a : ℝ ↦
          |P.real {ω | (∑ k, X k ω) ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|) ≤ δ} :=
  ⟨0, fun _ hδ ↦ hδ.1.le⟩

/-- `berryEsseenDelta n ρ` is nonnegative. -/
lemma berryEsseenDelta_nonneg (n : ℕ) (ρ : ℝ) : 0 ≤ berryEsseenDelta n ρ :=
  Real.sInf_nonneg fun _ hδ ↦ hδ.1.le

/-- `berryEsseenDelta n ρ` is at most `1`. -/
lemma berryEsseenDelta_le_one (n : ℕ) (ρ : ℝ) : berryEsseenDelta n ρ ≤ 1 :=
  csInf_le (bddBelow_berryEsseenDelta_set n ρ) (one_mem_berryEsseenDelta_set n ρ)

/-- `berryEsseenDelta n` is monotone in `ρ`. -/
lemma berryEsseenDelta_mono {n : ℕ} {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    berryEsseenDelta n ρ₁ ≤ berryEsseenDelta n ρ₂ := by
  have hpow : ρ₁ ^ 3 ≤ ρ₂ ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h
  refine csInf_le_csInf (bddBelow_berryEsseenDelta_set n ρ₁)
    ⟨1, one_mem_berryEsseenDelta_set n ρ₂⟩ ?_
  intro δ ⟨hδ_pos, hδ⟩
  exact ⟨hδ_pos, fun Ω _ P _ X hm hi h0 h3 hv hρ ↦
    hδ Ω P X hm hi h0 h3 hv (hρ.trans hpow)⟩

/-- Upper bound criterion for `berryEsseenDelta n ρ`. -/
lemma berryEsseenDelta_le_of_forall {n : ℕ} {ρ B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin n → Ω → ℝ),
      (∀ k, AEMeasurable (X k) P) →
      iIndepFun X P →
      (∀ k, ∫ ω, X k ω ∂P = 0) →
      (∀ k, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) →
      (∑ k, ∫ ω, X k ω ^ 2 ∂P = 1) →
      (∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3) →
      sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k, X k ω) ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|) ≤ B) :
    berryEsseenDelta n ρ ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine csInf_le (bddBelow_berryEsseenDelta_set n ρ) ?_
  exact ⟨by linarith, fun Ω _ P _ X hm hi h0 h3 hv hρ ↦
    (h Ω P X hm hi h0 h3 hv hρ).trans (by linarith)⟩

/-- Universe-polymorphic Kolmogorov distance bound by `berryEsseenDelta n ρ`. -/
theorem ksDist_le_berryEsseenDelta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ} {ρ : ℝ}
    (hX_meas : ∀ k, AEMeasurable (X k) P)
    (hX_indep : iIndepFun X P)
    (hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hX3 : ∀ k, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    (hvar : ∑ k, ∫ ω, X k ω ^ 2 ∂P = 1)
    (hρ : ∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3) :
    sSup (Set.range fun a : ℝ ↦
      |P.real {ω | (∑ k, X k ω) ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|) ≤
      berryEsseenDelta n ρ := by
  let P₀ : Measure (Fin n → ℝ) := Measure.pi (fun k ↦ P.map (X k))
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ x k
  have hpi : P.map (fun ω k ↦ X k ω) = P₀ :=
    (iIndepFun_iff_map_fun_eq_pi_map hX_meas).mp hX_indep
  have hXfun : AEMeasurable (fun ω k ↦ X k ω) P := AEMeasurable.of_eval hX_meas
  have hY_meas : ∀ k, AEMeasurable (Y k) P₀ := fun k ↦ (measurable_pi_apply k).aemeasurable
  have hY_indep : iIndepFun Y P₀ :=
    iIndepFun_pi (μ := fun k ↦ P.map (X k)) (X := fun _ (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id.aemeasurable)
  have hmap_k : ∀ k, P₀.map (Y k) = P.map (X k) := fun k ↦ by
    rw [← hpi, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable hXfun]
    rfl
  have hsum_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ k, x k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have hmap_sum : P₀.map (fun x : Fin n → ℝ ↦ ∑ k, x k) = P.map (fun ω ↦ ∑ k, X k ω) := by
    rw [← hpi, AEMeasurable.map_map_of_aemeasurable hsum_meas.aemeasurable hXfun]
    rfl
  have hXsum_meas : AEMeasurable (fun ω ↦ ∑ k, X k ω) P :=
    hsum_meas.comp_aemeasurable hXfun
  have hY_int : ∀ (k : Fin n) (g : ℝ → ℝ), Continuous g →
      ∫ x, g (Y k x) ∂P₀ = ∫ ω, g (X k ω) ∂P := fun k g hg ↦ by
    have h1 : ∫ y, g y ∂P₀.map (Y k) = ∫ x, g (Y k x) ∂P₀ :=
      integral_map (hY_meas k) hg.aestronglyMeasurable
    have h2 : ∫ y, g y ∂P.map (X k) = ∫ ω, g (X k ω) ∂P :=
      integral_map (hX_meas k) hg.aestronglyMeasurable
    rw [← h1, hmap_k k, h2]
  have hY_mean : ∀ k, ∫ x, Y k x ∂P₀ = 0 := fun k ↦
    (hY_int k id continuous_id).trans (hX_mean k)
  have hY_sq : ∀ k, ∫ x, Y k x ^ 2 ∂P₀ = ∫ ω, X k ω ^ 2 ∂P := fun k ↦
    hY_int k (fun y ↦ y ^ 2) (continuous_pow 2)
  have hY_cube : ∀ k, ∫ x, |Y k x| ^ (3 : ℕ) ∂P₀ = ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := fun k ↦
    hY_int k (fun y ↦ |y| ^ (3 : ℕ)) (continuous_abs.pow 3)
  have hY3 : ∀ k, Integrable (fun x ↦ |Y k x| ^ (3 : ℕ)) P₀ := fun k ↦ by
    have hf : AEStronglyMeasurable (fun y : ℝ ↦ |y| ^ (3 : ℕ)) (P.map (X k)) :=
      (continuous_abs.pow 3).aestronglyMeasurable
    have hmap_int : Integrable (fun y : ℝ ↦ |y| ^ (3 : ℕ)) (P.map (X k)) :=
      (integrable_map_measure hf (hX_meas k)).mpr (hX3 k)
    rw [← hmap_k k] at hmap_int hf
    exact (integrable_map_measure hf (hY_meas k)).mp hmap_int
  have hY_var : ∑ k, ∫ x, Y k x ^ 2 ∂P₀ = 1 := by
    simp_rw [hY_sq]
    exact hvar
  have hY_ρ : ∑ k, ∫ x, |Y k x| ^ (3 : ℕ) ∂P₀ ≤ ρ ^ 3 := by
    simp_rw [hY_cube]
    exact hρ
  have hcdf : ∀ a : ℝ,
      P.real {ω | (∑ k, X k ω) ≤ a} = P₀.real {x | (∑ k, Y k x) ≤ a} := fun a ↦ by
    change P.real ((fun ω ↦ ∑ k, X k ω) ⁻¹' Set.Iic a) =
      P₀.real ((fun x ↦ ∑ k, x k) ⁻¹' Set.Iic a)
    simp only [Measure.real]
    congr 1
    rw [← Measure.map_apply_of_aemeasurable hXsum_meas measurableSet_Iic,
      ← hmap_sum, Measure.map_apply hsum_meas measurableSet_Iic]
  simp_rw [hcdf]
  refine le_csInf ⟨1, one_mem_berryEsseenDelta_set n ρ⟩ ?_
  rintro δ ⟨_, hδ⟩
  exact hδ (Fin n → ℝ) P₀ Y hY_meas hY_indep hY_mean hY3 hY_var hY_ρ

/-- Square-integrability follows from third-moment integrability on a probability space. -/
lemma integrable_sq_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (hY3 : Integrable (fun ω ↦ |Y ω| ^ (3 : ℕ)) P) :
    Integrable (fun ω ↦ Y ω ^ 2) P := by
  refine (hY3.add (integrable_const (1 : ℝ))).mono' (hY.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Y ω))]
  simp only [Pi.add_apply]
  have h := abs_nonneg (Y ω)
  by_cases h1 : |Y ω| ≤ 1
  · nlinarith [sq_abs (Y ω), pow_nonneg h 3]
  · push Not at h1
    nlinarith [sq_abs (Y ω), sq_nonneg (|Y ω|)]

/-- Integrability follows from third-moment integrability on a probability space. -/
lemma integrable_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (hY3 : Integrable (fun ω ↦ |Y ω| ^ (3 : ℕ)) P) :
    Integrable Y P := by
  refine (hY3.add (integrable_const (1 : ℝ))).mono' hY.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have h := abs_nonneg (Y ω)
  by_cases h1 : |Y ω| ≤ 1
  · nlinarith [pow_nonneg h 3]
  · push Not at h1
    nlinarith [sq_nonneg (|Y ω| - 1)]

/-- Lyapunov's moment inequality `(𝔼[Y^2])^3 ≤ (𝔼[|Y|^3])^2`. -/
lemma integral_sq_cube_le_integral_abs_cube_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (hY3 : Integrable (fun ω ↦ |Y ω| ^ (3 : ℕ)) P) :
    (∫ ω, Y ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, |Y ω| ^ (3 : ℕ) ∂P) ^ 2 := by
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := integrable_sq_of_integrable_abs_cube hY hY3
  set a := ∫ ω, Y ω ^ 2 ∂P
  set b := ∫ ω, |Y ω| ^ (3 : ℕ) ∂P
  have ha : 0 ≤ a := integral_nonneg fun ω ↦ sq_nonneg (Y ω)
  have hb : 0 ≤ b := integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (Y ω)) 3
  have hbound : ∀ t : ℝ, 0 ≤ t → 3 * t ^ 2 * a ≤ 2 * t ^ 3 * b + 1 := fun t ht ↦ by
    have hpt : ∀ ω, 3 * t ^ 2 * Y ω ^ 2 ≤ 2 * t ^ 3 * |Y ω| ^ (3 : ℕ) + 1 := fun ω ↦ by
      have hu : 0 ≤ t * |Y ω| := mul_nonneg ht (abs_nonneg _)
      have hsq : Y ω ^ 2 = |Y ω| ^ 2 := (sq_abs (Y ω)).symm
      rw [hsq]
      nlinarith [sq_nonneg (t * |Y ω| - 1)]
    have hrhs_int : Integrable (fun ω ↦ 2 * t ^ 3 * |Y ω| ^ (3 : ℕ) + 1) P :=
      (hY3.const_mul (2 * t ^ 3)).add (integrable_const 1)
    have hint := integral_mono (hY2.const_mul (3 * t ^ 2)) hrhs_int hpt
    rw [integral_const_mul, integral_add (hY3.const_mul (2 * t ^ 3)) (integrable_const 1),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
    exact hint
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have ha0 : a = 0 := by
      by_contra hane
      have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hane)
      have h1 := hbound (max 1 a⁻¹) (le_trans zero_le_one (le_max_left _ _))
      rw [← hb0, mul_zero, zero_add] at h1
      have hge1 : 1 ≤ max 1 a⁻¹ := le_max_left _ _
      have hgeinv : a⁻¹ ≤ max 1 a⁻¹ := le_max_right _ _
      have hmul : 1 ≤ (max 1 a⁻¹) ^ 2 * a := by
        have h2 : a⁻¹ * a = 1 := inv_mul_cancel₀ hapos.ne'
        calc (1 : ℝ) = 1 * (a⁻¹ * a) := by rw [h2, mul_one]
          _ ≤ max 1 a⁻¹ * (max 1 a⁻¹ * a) := by gcongr
          _ = (max 1 a⁻¹) ^ 2 * a := by ring
      nlinarith
    rw [ha0, ← hb0]
    norm_num
  · have h1 := hbound (a / b) (div_nonneg ha hb)
    have h2 : 3 * (a / b) ^ 2 * a * b ^ 2 ≤ (2 * (a / b) ^ 3 * b + 1) * b ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
    have hbne : b ≠ 0 := hbpos.ne'
    have hlhs : 3 * (a / b) ^ 2 * a * b ^ 2 = 3 * a ^ 3 := by field_simp
    have hrhs : (2 * (a / b) ^ 3 * b + 1) * b ^ 2 = 2 * a ^ 3 + b ^ 2 := by field_simp
    linarith

/-- Product moment inequality `𝔼[Y^2] * 𝔼[|Y|] ≤ 𝔼[|Y|^3]`. -/
lemma integral_sq_mul_integral_abs_le_integral_abs_cube {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (hY3 : Integrable (fun ω ↦ |Y ω| ^ (3 : ℕ)) P) :
    (∫ ω, Y ω ^ 2 ∂P) * (∫ ω, |Y ω| ∂P) ≤ ∫ ω, |Y ω| ^ (3 : ℕ) ∂P := by
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := integrable_sq_of_integrable_abs_cube hY hY3
  have hY1 : Integrable (fun ω ↦ |Y ω|) P := (integrable_of_integrable_abs_cube hY hY3).abs
  set a := ∫ ω, Y ω ^ 2 ∂P
  set c := ∫ ω, |Y ω| ∂P
  set b := ∫ ω, |Y ω| ^ (3 : ℕ) ∂P
  have ha : 0 ≤ a := integral_nonneg fun ω ↦ sq_nonneg (Y ω)
  have hc : 0 ≤ c := integral_nonneg fun ω ↦ abs_nonneg (Y ω)
  have hb : 0 ≤ b := integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (Y ω)) 3
  have hcs : c ^ 2 ≤ a := by
    have hnn : 0 ≤ ∫ ω, (|Y ω| - c) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hexp : (fun ω ↦ (|Y ω| - c) ^ 2) =
        fun ω ↦ Y ω ^ 2 - 2 * c * |Y ω| + c ^ 2 := by
      ext ω
      rw [← sq_abs (Y ω)]
      ring
    have hsub_int : Integrable (fun ω ↦ Y ω ^ 2 - 2 * c * |Y ω|) P :=
      hY2.sub (hY1.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hY2 (hY1.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hnn
    nlinarith
  have hlyap : a ^ 3 ≤ b ^ 2 := integral_sq_cube_le_integral_abs_cube_sq hY hY3
  have hsq : (a * c) ^ 2 ≤ b ^ 2 := by
    calc (a * c) ^ 2 = a ^ 2 * c ^ 2 := by ring
      _ ≤ a ^ 2 * a := mul_le_mul_of_nonneg_left hcs (sq_nonneg a)
      _ = a ^ 3 := by ring
      _ ≤ b ^ 2 := hlyap
  nlinarith [mul_nonneg ha hc]

/-- **Variance-reduction bound (`stein: eq: leave-one-out variance`)**:
if some summand has second moment `> 1/2`, then `∑_j 𝔼[|X_j|^3] > 1/3`. -/
lemma sum_abs_cube_gt_one_third_of_sq_gt_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ k, AEMeasurable (X k) P)
    (hX3 : ∀ k, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    {k : Fin n} (hk : (1 / 2 : ℝ) < ∫ ω, X k ω ^ 2 ∂P) :
    (1 / 3 : ℝ) < ∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P := by
  have hlyap : (∫ ω, X k ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, |X k ω| ^ (3 : ℕ) ∂P) ^ 2 :=
    integral_sq_cube_le_integral_abs_cube_sq (hX_meas k) (hX3 k)
  have hle_sum : ∫ ω, |X k ω| ^ (3 : ℕ) ∂P ≤ ∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P :=
    Finset.single_le_sum (f := fun j ↦ ∫ ω, |X j ω| ^ (3 : ℕ) ∂P)
      (fun j _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3)
      (Finset.mem_univ k)
  have hk_nn : 0 ≤ ∫ ω, |X k ω| ^ (3 : ℕ) ∂P :=
    integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
  have hsum_nn : 0 ≤ ∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P := le_trans hk_nn hle_sum
  have hpow : (1 / 2 : ℝ) ^ 3 < (∫ ω, X k ω ^ 2 ∂P) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)) hk
  nlinarith

/-- For independent mean-zero random variables with finite third moments,
`Var(∑ k, X k) = 1` implies `∑ k, 𝔼[X_k^2] = 1`. -/
lemma sum_integral_sq_eq_one_of_variance_sum_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ k, AEMeasurable (X k) P)
    (hX_indep : iIndepFun X P)
    (hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hX3 : ∀ k, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    (hvar : Var[fun ω ↦ ∑ k, X k ω; P] = 1) :
    ∑ k, ∫ ω, X k ω ^ 2 ∂P = 1 := by
  have hmem : ∀ k, MemLp (X k) 2 P := fun k ↦
    (memLp_two_iff_integrable_sq (hX_meas k).aestronglyMeasurable).mpr
      (integrable_sq_of_integrable_abs_cube (hX_meas k) (hX3 k))
  have hsum_eq : (fun ω ↦ ∑ k, X k ω) = ∑ k, X k := by
    ext ω
    simp
  rw [hsum_eq, IndepFun.variance_sum (fun k _ ↦ hmem k)
    (fun i _ j _ hij ↦ hX_indep.indepFun hij)] at hvar
  simpa [variance_of_integral_eq_zero (hX_meas _) (hX_mean _)] using hvar

/-- Base case `n = 0`: `δ_0(ρ) = 0`. -/
lemma berryEsseenDelta_zero (ρ : ℝ) : berryEsseenDelta 0 ρ = 0 := by
  refine le_antisymm ?_ (berryEsseenDelta_nonneg 0 ρ)
  refine berryEsseenDelta_le_of_forall le_rfl ?_
  intro Ω _ P _ X _ _ _ _ hvar _
  simp at hvar

/-- Base case `n = 1` with `ρ < 1`: `δ_1(ρ) = 0`. -/
lemma berryEsseenDelta_one_of_lt_one {ρ : ℝ} (hρ : ρ < 1) : berryEsseenDelta 1 ρ = 0 := by
  refine le_antisymm ?_ (berryEsseenDelta_nonneg 1 ρ)
  refine berryEsseenDelta_le_of_forall le_rfl ?_
  intro Ω _ P _ X hm _ _ h3 hvar hρ_le
  simp only [Fin.sum_univ_one] at hvar hρ_le
  have hlyap : (∫ ω, X 0 ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, |X 0 ω| ^ (3 : ℕ) ∂P) ^ 2 :=
    integral_sq_cube_le_integral_abs_cube_sq (hm 0) (h3 0)
  rw [hvar, one_pow] at hlyap
  have hnn : 0 ≤ ∫ ω, |X 0 ω| ^ (3 : ℕ) ∂P :=
    integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
  have hge1 : 1 ≤ ∫ ω, |X 0 ω| ^ (3 : ℕ) ∂P := by nlinarith
  have hpow : ρ ^ 3 < 1 ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) hρ
  linarith

/-- Base case `n = 1` bound: `δ_1(ρ) ≤ ρ^3` for all `ρ ≥ 0`. -/
lemma berryEsseenDelta_one_le {ρ : ℝ} (hρ : 0 ≤ ρ) : berryEsseenDelta 1 ρ ≤ ρ ^ 3 := by
  by_cases h1 : ρ < 1
  · rw [berryEsseenDelta_one_of_lt_one h1]
    exact pow_nonneg hρ 3
  · push Not at h1
    calc berryEsseenDelta 1 ρ ≤ 1 := berryEsseenDelta_le_one 1 ρ
      _ = 1 ^ 3 := by norm_num
      _ ≤ ρ ^ 3 := pow_le_pow_left₀ zero_le_one h1 3

private lemma gaussianReal_Ioc_pos :
    0 < (gaussianReal 0 1).real (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
  have hne_top : gaussianReal 0 1 (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) ≠ ⊤ := measure_ne_top _ _
  have hpos : 0 < gaussianReal 0 1 (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    rw [gaussianReal_apply 0 one_ne_zero, pos_iff_ne_zero]
    intro hzero
    have hae : gaussianPDF 0 1 =ᵐ[volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))] 0 :=
      (lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)).mp hzero
    have hfalse : ∀ᵐ x ∂volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)), False :=
      hae.mono fun x hx ↦ (gaussianPDF_pos 0 one_ne_zero x).ne' hx
    have hvol : volume (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) = 0 := by
      have h1 : volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) {x | ¬False} = 0 :=
        ae_iff.mp hfalse
      simpa using h1
    rw [Real.volume_Ioc] at hvol
    norm_num at hvol
  exact ENNReal.toReal_pos hpos.ne' hne_top

/-- Non-triviality witness: `0 < δ_1(1)`, witnessed by a Rademacher random variable. -/
theorem berryEsseenDelta_rademacher_witness : 0 < berryEsseenDelta 1 1 := by
  let P : Measure Bool :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hsum : P Set.univ = 2 * (2 : ℝ≥0∞)⁻¹ := by
      simp [P, two_mul]
    rw [hsum, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let X : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  have hX_meas : ∀ k, AEMeasurable (X k) P := fun _ ↦ (measurable_of_countable _).aemeasurable
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := by
        ext i
        simp [Fin.eq_zero i, h0]
      simp [hS]
    · have hS : S = ∅ := by
        ext i
        simp [Fin.eq_zero i, h0]
      rw [hS]
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty,
        measure_univ]
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ]; simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ]; simp⟩
  have hint_P : ∀ f : Bool → ℝ, ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    intro f
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  have hX_mean : ∀ k, ∫ b, X k b ∂P = 0 := fun k ↦ by
    rw [hint_P]
    simp [X]
  have hX3 : ∀ k, Integrable (fun b ↦ |X k b| ^ (3 : ℕ)) P := fun _ ↦ Integrable.of_finite
  have hvar : ∑ k, ∫ b, X k b ^ 2 ∂P = 1 := by
    simp only [Fin.sum_univ_one]
    rw [hint_P]
    norm_num [X]
  have hρ : ∑ k, ∫ b, |X k b| ^ (3 : ℕ) ∂P ≤ (1 : ℝ) ^ 3 := by
    simp only [Fin.sum_univ_one]
    rw [hint_P]
    norm_num [X]
  have hks := ksDist_le_berryEsseenDelta hX_meas hX_indep hX_mean hX3 hvar hρ
  have hbdd : BddAbove (Set.range fun a : ℝ ↦
      |P.real {b | (∑ k, X k b) ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact ksDist_pointwise_le_one P (fun b ↦ ∑ k, X k b) a
  have hle_neg : |P.real {b | (∑ k, X k b) ≤ (-1 / 2 : ℝ)} -
      (gaussianReal 0 1).real (Set.Iic (-1 / 2 : ℝ))| ≤ berryEsseenDelta 1 1 :=
    (le_csSup hbdd ⟨(-1 / 2 : ℝ), rfl⟩).trans hks
  have hle_pos : |P.real {b | (∑ k, X k b) ≤ (1 / 2 : ℝ)} -
      (gaussianReal 0 1).real (Set.Iic (1 / 2 : ℝ))| ≤ berryEsseenDelta 1 1 :=
    (le_csSup hbdd ⟨(1 / 2 : ℝ), rfl⟩).trans hks
  have hP_set : ∀ a : ℝ, -1 ≤ a → a < 1 →
      {b : Bool | (∑ k, X k b) ≤ a} = {false} := fun a ha1 ha2 ↦ by
    ext b
    cases b <;> simp [X] <;> linarith
  have hP_false : P.real ({false} : Set Bool) = 1 / 2 := by
    simp [P, Measure.real, ENNReal.toReal_inv]
  have hP_neg : P.real {b | (∑ k, X k b) ≤ (-1 / 2 : ℝ)} = 1 / 2 := by
    rw [hP_set (-1 / 2) (by norm_num) (by norm_num), hP_false]
  have hP_pos : P.real {b | (∑ k, X k b) ≤ (1 / 2 : ℝ)} = 1 / 2 := by
    rw [hP_set (1 / 2) (by norm_num) (by norm_num), hP_false]
  rw [hP_neg] at hle_neg
  rw [hP_pos] at hle_pos
  have hunion : Set.Iic (1 / 2 : ℝ) = Set.Iic (-1 / 2 : ℝ) ∪ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      by_cases h : x ≤ -1 / 2
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_not_ge h, hx⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  have hdisj : Disjoint (Set.Iic (-1 / 2 : ℝ)) (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx1 hx2.1
  have hdiff : (gaussianReal 0 1).real (Set.Iic (1 / 2 : ℝ)) -
      (gaussianReal 0 1).real (Set.Iic (-1 / 2 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    rw [hunion, measureReal_union hdisj measurableSet_Ioc]
    ring
  have hgap : 0 < (gaussianReal 0 1).real (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :=
    gaussianReal_Ioc_pos
  have htri := abs_le.mp hle_neg
  have htri2 := abs_le.mp hle_pos
  linarith

end Papers.arxiv_2602_06234
