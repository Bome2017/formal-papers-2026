module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Li, Shuangzhi Li, Uchechukwu Awada,
   Jiankang Zhang, "Joint Channel Estimation and Dynamics-Aware Grouping for Time-Varying
   RIS-Assisted OTA Federated Learning", arXiv:2607.17169 (v1),
   https://arxiv.org/abs/2607.17169v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17169.SystemModel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Dynamics-Aware User Grouping and SCA Majorization Convergence

Formalization of the dynamic risk grouping formulation, global-optimum existence,
feasible-set-inclusion advantage over single-group aggregation, and SCA/BSUM majorization
convergence analysis from `arXiv:2607.17169v1` ("Joint Channel Estimation and Dynamics-Aware
Grouping for Time-Varying RIS-Assisted OTA Federated Learning") under standard Lean axioms.

## Main declarations

- Dynamic risk proxies and RIS compatibility: `dynamicsProxy`, `proxyFeatureVec`,
  `effectiveSignature`, `risCompatibility`, `nominalRiskScore`, `emaStep`, `uncertaintyRadius`,
  `hardAssignment`, `popAvgProxy`, and `earlyStopCondition`, together with nonnegativity,
  unit-interval, symmetry, and cross-multiplied equivalence lemmas.
- Relaxed grouping optimization problem: `groupingObjective`, `GroupingFeasible`,
  `groupingFeasible_nonempty`, `isClosed_groupingFeasible`, `convex_groupingFeasible`,
  `continuous_groupingObjective`, and `exists_globalMin_groupingObjective`.
- Feasible-set inclusion advantage: `grouping_improves_global_aggregation`.
- SCA/BSUM majorization convergence: `IsSCAMajorizer`, `sca_objective_antitone`,
  `sca_objective_tendsto`, `sca_cluster_point_min_surrogate`,
  `sca_cluster_point_variational_kkt`, and `exists_grouping_sca_witness`.

## Source correspondence

- Section III.D (`sec:Grouping`): `dynamicsProxy`, `proxyFeatureVec`, `effectiveSignature`,
  `risCompatibility`, `nominalRiskScore`, `emaStep`, `uncertaintyRadius`, `groupingObjective`,
  `GroupingFeasible`, `exists_globalMin_groupingObjective`, `hardAssignment`, `popAvgProxy`,
  and `earlyStopCondition`.
- Section IV.C: `IsSCAMajorizer`, `sca_objective_antitone`, `sca_objective_tendsto`,
  `sca_cluster_point_min_surrogate`, `sca_cluster_point_variational_kkt`, and
  `exists_grouping_sca_witness`.
- Section V.D: `grouping_improves_global_aggregation`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2607_17169

public section

private lemma continuous_finset_sum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Dynamic Risk Proxies, RIS Compatibility, and Grouping Objective -/

/-- Short-range temporal dynamics proxy `‖ΔhHat‖ / ‖hHat_t‖` measuring normalized channel
variation across the prediction horizon. -/
@[expose] noncomputable def dynamicsProxy {N : ℕ}
    (ΔhHat hHatT : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖ΔhHat‖ / ‖hHatT‖

/-- Unapplied definitional equation for `dynamicsProxy`. -/
theorem dynamicsProxy_def {N : ℕ}
    (ΔhHat hHatT : EuclideanSpace ℂ (Fin N)) :
    dynamicsProxy ΔhHat hHatT = ‖ΔhHat‖ / ‖hHatT‖ := rfl

/-- The dynamics proxy is always nonnegative. -/
theorem dynamicsProxy_nonneg {N : ℕ}
    (ΔhHat hHatT : EuclideanSpace ℂ (Fin N)) :
    0 ≤ dynamicsProxy ΔhHat hHatT := by
  rw [dynamicsProxy_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Two-dimensional proxy feature vector `[-log βHat, log (1 + δHat)]` decoupling path-loss
scale from short-term temporal variation. -/
@[expose] noncomputable def proxyFeatureVec (βHat δHat : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.log βHat, Real.log (1 + δHat)]

/-- Unapplied definitional equation for `proxyFeatureVec`. -/
theorem proxyFeatureVec_def (βHat δHat : ℝ) :
    proxyFeatureVec βHat δHat =
      WithLp.toLp 2 ![-Real.log βHat, Real.log (1 + δHat)] := rfl

/-- First coordinate of `proxyFeatureVec` equals `-Real.log βHat`. -/
@[simp]
theorem proxyFeatureVec_apply_zero (βHat δHat : ℝ) :
    proxyFeatureVec βHat δHat 0 = -Real.log βHat := rfl

/-- Second coordinate of `proxyFeatureVec` equals `Real.log (1 + δHat)`. -/
@[simp]
theorem proxyFeatureVec_apply_one (βHat δHat : ℝ) :
    proxyFeatureVec βHat δHat 1 = Real.log (1 + δHat) := rfl

/-- Effective RIS channel signature of a user, computed with the conformable cascaded product
`(H_BR f_prev)^* ⊙ hHat_τ` matching `cascadedEffectiveVec`. -/
@[expose] noncomputable def effectiveSignature {N M : ℕ} (HBR : Matrix (Fin N) (Fin M) ℂ)
    (fPrev : EuclideanSpace ℂ (Fin M)) (hHatτ : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  cascadedEffectiveVec HBR fPrev hHatτ

/-- Unapplied definitional equation for `effectiveSignature`. -/
theorem effectiveSignature_def {N M : ℕ} (HBR : Matrix (Fin N) (Fin M) ℂ)
    (fPrev : EuclideanSpace ℂ (Fin M)) (hHatτ : EuclideanSpace ℂ (Fin N)) :
    effectiveSignature HBR fPrev hHatτ = cascadedEffectiveVec HBR fPrev hHatτ := rfl

/-- Coordinate-wise evaluation of `effectiveSignature`. -/
@[simp]
theorem effectiveSignature_apply {N M : ℕ} (HBR : Matrix (Fin N) (Fin M) ℂ)
    (fPrev : EuclideanSpace ℂ (Fin M)) (hHatτ : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    effectiveSignature HBR fPrev hHatτ n = star (HBR.mulVec fPrev n) * hHatτ n := by
  rw [effectiveSignature_def, cascadedEffectiveVec_apply]

/-- Pairwise RIS compatibility score `|⟪aᵢ, aⱼ⟫| / (‖aᵢ‖ ‖aⱼ‖)`, guarded to `0` when either
signature vector vanishes. -/
@[expose] noncomputable def risCompatibility {N : ℕ}
    (aᵢ aⱼ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  if aᵢ = 0 ∨ aⱼ = 0 then 0 else ‖inner ℂ aᵢ aⱼ‖ / (‖aᵢ‖ * ‖aⱼ‖)

/-- Unapplied definitional equation for `risCompatibility`. -/
theorem risCompatibility_def {N : ℕ}
    (aᵢ aⱼ : EuclideanSpace ℂ (Fin N)) :
    risCompatibility aᵢ aⱼ =
      if aᵢ = 0 ∨ aⱼ = 0 then 0 else ‖inner ℂ aᵢ aⱼ‖ / (‖aᵢ‖ * ‖aⱼ‖) := rfl

/-- Pairwise RIS compatibility is always nonnegative. -/
theorem risCompatibility_nonneg {N : ℕ}
    (aᵢ aⱼ : EuclideanSpace ℂ (Fin N)) :
    0 ≤ risCompatibility aᵢ aⱼ := by
  rw [risCompatibility_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Pairwise RIS compatibility never exceeds `1` by Cauchy--Schwarz. -/
theorem risCompatibility_le_one {N : ℕ}
    (aᵢ aⱼ : EuclideanSpace ℂ (Fin N)) :
    risCompatibility aᵢ aⱼ ≤ 1 := by
  rw [risCompatibility_def]
  split_ifs with h
  · norm_num
  · push Not at h
    have hden : 0 < ‖aᵢ‖ * ‖aⱼ‖ :=
      mul_pos (norm_pos_iff.mpr h.1) (norm_pos_iff.mpr h.2)
    exact (div_le_one hden).mpr (norm_inner_le_norm aᵢ aⱼ)

/-- Pairwise RIS compatibility is symmetric in its two signature arguments. -/
theorem risCompatibility_symm {N : ℕ}
    (aᵢ aⱼ : EuclideanSpace ℂ (Fin N)) :
    risCompatibility aᵢ aⱼ = risCompatibility aⱼ aᵢ := by
  rw [risCompatibility_def, risCompatibility_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_comm ‖aᵢ‖ ‖aⱼ‖]
    congr 1
    rw [← inner_conj_symm aⱼ aᵢ, Complex.norm_conj]

/-- A nonzero RIS signature vector has compatibility `1` with itself. -/
theorem risCompatibility_self {N : ℕ}
    {aᵢ : EuclideanSpace ℂ (Fin N)} (ha : aᵢ ≠ 0) :
    risCompatibility aᵢ aᵢ = 1 := by
  rw [risCompatibility_def, ite_eq_right_iff.mpr (fun h ↦ by simp [ha] at h)]
  have hnorm_pos : 0 < ‖aᵢ‖ := norm_pos_iff.mpr ha
  have hinner : ‖inner ℂ aᵢ aᵢ‖ = ‖aᵢ‖ * ‖aᵢ‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), sq]
  rw [hinner, div_self (mul_pos hnorm_pos hnorm_pos).ne']

/-- Nominal user risk score `-log βHat + λ_δ log (1 + δHat)`. -/
@[expose] noncomputable def nominalRiskScore (βHat δHat lamδ : ℝ) : ℝ :=
  -Real.log βHat + lamδ * Real.log (1 + δHat)

/-- Unapplied definitional equation for `nominalRiskScore`. -/
theorem nominalRiskScore_def (βHat δHat lamδ : ℝ) :
    nominalRiskScore βHat δHat lamδ = -Real.log βHat + lamδ * Real.log (1 + δHat) := rfl

/-- Exponential moving average recursion `λ prev + (1 - λ) cur`. -/
@[expose] noncomputable def emaStep (lam prev cur : ℝ) : ℝ :=
  lam * prev + (1 - lam) * cur

/-- Unapplied definitional equation for `emaStep`. -/
theorem emaStep_def (lam prev cur : ℝ) :
    emaStep lam prev cur = lam * prev + (1 - lam) * cur := rfl

/-- Temporal fluctuation uncertainty radius weighting log-proxy deviations against EMA
baselines. -/
@[expose] noncomputable def uncertaintyRadius (γβ γδ βHat βEMA δHat δEMA : ℝ) : ℝ :=
  γβ * |(-Real.log βHat) - (-Real.log βEMA)| +
    γδ * |Real.log (1 + δHat) - Real.log (1 + δEMA)|

/-- Unapplied definitional equation for `uncertaintyRadius`. -/
theorem uncertaintyRadius_def (γβ γδ βHat βEMA δHat δEMA : ℝ) :
    uncertaintyRadius γβ γδ βHat βEMA δHat δEMA =
      γβ * |(-Real.log βHat) - (-Real.log βEMA)| +
        γδ * |Real.log (1 + δHat) - Real.log (1 + δEMA)| := rfl

/-- The uncertainty radius is nonnegative when weights `γβ, γδ ≥ 0`. -/
theorem uncertaintyRadius_nonneg {γβ γδ : ℝ} (hβ : 0 ≤ γβ) (hδ : 0 ≤ γδ)
    (βHat βEMA δHat δEMA : ℝ) :
    0 ≤ uncertaintyRadius γβ γδ βHat βEMA δHat δEMA := by
  rw [uncertaintyRadius_def]
  exact add_nonneg (mul_nonneg hβ (abs_nonneg _)) (mul_nonneg hδ (abs_nonneg _))

/-- Relaxed two-group objective combining robust squared group fitting, inter-group margin
separation, RIS compatibility prior, temporal hysteresis, and binary regularization. -/
@[expose] noncomputable def groupingObjective {K : ℕ} (rBar ε : Fin K → ℝ)
    (ρ : Fin K → Fin K → ℝ) (xPrev : Fin K → ℝ) (ζ₁ ζ₂ ζ₃ ζ₄ : ℝ)
    (x : Fin K → ℝ) (μ₁ μ₂ : ℝ) : ℝ :=
  (∑ k : Fin K, (1 - x k) * (|rBar k - μ₁| + ε k) ^ 2) +
    (∑ k : Fin K, x k * (|rBar k - μ₂| + ε k) ^ 2) -
    ζ₁ * (μ₂ - μ₁) +
    ζ₂ * (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ i < j),
      (1 - |x i - x j|) * (1 - ρ i j)) +
    ζ₃ * (∑ k : Fin K, |x k - xPrev k|) +
    ζ₄ * (∑ k : Fin K, x k * (1 - x k))

/-- Unapplied definitional equation for `groupingObjective`. -/
theorem groupingObjective_def {K : ℕ} (rBar ε : Fin K → ℝ)
    (ρ : Fin K → Fin K → ℝ) (xPrev : Fin K → ℝ) (ζ₁ ζ₂ ζ₃ ζ₄ : ℝ)
    (x : Fin K → ℝ) (μ₁ μ₂ : ℝ) :
    groupingObjective rBar ε ρ xPrev ζ₁ ζ₂ ζ₃ ζ₄ x μ₁ μ₂ =
      (∑ k : Fin K, (1 - x k) * (|rBar k - μ₁| + ε k) ^ 2) +
        (∑ k : Fin K, x k * (|rBar k - μ₂| + ε k) ^ 2) -
        ζ₁ * (μ₂ - μ₁) +
        ζ₂ * (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ i < j),
          (1 - |x i - x j|) * (1 - ρ i j)) +
        ζ₃ * (∑ k : Fin K, |x k - xPrev k|) +
        ζ₄ * (∑ k : Fin K, x k * (1 - x k)) := rfl

/-- Feasible set for the relaxed two-group optimization problem over `(x, μ₁, μ₂)`. -/
@[expose] def GroupingFeasible (K : ℕ) (Kmin : ℝ) : Set ((Fin K → ℝ) × ℝ × ℝ) :=
  { z | (∀ k : Fin K, 0 ≤ z.1 k ∧ z.1 k ≤ 1) ∧
    Kmin ≤ ∑ k : Fin K, z.1 k ∧
    ∑ k : Fin K, z.1 k ≤ (K : ℝ) - Kmin ∧
    z.2.1 ≤ z.2.2 }

/-- Membership characterization of `GroupingFeasible`. -/
@[simp]
theorem mem_groupingFeasible (K : ℕ) (Kmin : ℝ)
    (z : (Fin K → ℝ) × ℝ × ℝ) :
    z ∈ GroupingFeasible K Kmin ↔
      (∀ k : Fin K, 0 ≤ z.1 k ∧ z.1 k ≤ 1) ∧
        Kmin ≤ ∑ k : Fin K, z.1 k ∧
        ∑ k : Fin K, z.1 k ≤ (K : ℝ) - Kmin ∧
        z.2.1 ≤ z.2.2 := Iff.rfl

/-- The relaxed grouping feasible set is nonempty when `0 < K`, `0 ≤ Kmin`, and
`2 * Kmin ≤ K`. -/
theorem groupingFeasible_nonempty {K : ℕ} (hK : 0 < K) {Kmin : ℝ}
    (hKmin : 0 ≤ Kmin) (h2 : 2 * Kmin ≤ (K : ℝ)) :
    (GroupingFeasible K Kmin).Nonempty := by
  refine ⟨(fun _ ↦ Kmin / (K : ℝ), 0, 0), ?_⟩
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsum : ∑ _k : Fin K, Kmin / (K : ℝ) = Kmin := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hKr.ne']
  refine ⟨fun _ ↦ ⟨div_nonneg hKmin hKr.le, ?_⟩, ?_, ?_, le_rfl⟩
  · exact (div_le_one hKr).mpr (by linarith)
  · rw [hsum]
  · rw [hsum]; linarith

/-- The relaxed grouping feasible set is closed in `(Fin K → ℝ) × ℝ × ℝ`. -/
theorem isClosed_groupingFeasible (K : ℕ) (Kmin : ℝ) :
    IsClosed (GroupingFeasible K Kmin) := by
  have h1 : IsClosed { z : (Fin K → ℝ) × ℝ × ℝ | ∀ k : Fin K, 0 ≤ z.1 k ∧ z.1 k ≤ 1 } := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ ?_
    have heq : { z : (Fin K → ℝ) × ℝ × ℝ | 0 ≤ z.1 k ∧ z.1 k ≤ 1 } =
        { z : (Fin K → ℝ) × ℝ × ℝ | 0 ≤ z.1 k } ∩ { z | z.1 k ≤ 1 } := by
      ext z; simp
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const ((continuous_apply k).comp continuous_fst)
    · exact isClosed_le ((continuous_apply k).comp continuous_fst) continuous_const
  have hsumCont : Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦ ∑ k : Fin K, z.1 k) :=
    continuous_finset_sum Finset.univ fun k _ ↦ (continuous_apply k).comp continuous_fst
  have h2 : IsClosed { z : (Fin K → ℝ) × ℝ × ℝ | Kmin ≤ ∑ k : Fin K, z.1 k } :=
    isClosed_le continuous_const hsumCont
  have h3 : IsClosed { z : (Fin K → ℝ) × ℝ × ℝ | ∑ k : Fin K, z.1 k ≤ (K : ℝ) - Kmin } :=
    isClosed_le hsumCont continuous_const
  have h4 : IsClosed { z : (Fin K → ℝ) × ℝ × ℝ | z.2.1 ≤ z.2.2 } :=
    isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  exact h1.inter (h2.inter (h3.inter h4))

/-- The relaxed grouping feasible set is convex over `ℝ`. -/
theorem convex_groupingFeasible (K : ℕ) (Kmin : ℝ) :
    Convex ℝ (GroupingFeasible K Kmin) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_groupingFeasible] at hz₁ hz₂ ⊢
  have hsum : ∑ k : Fin K, (a • z₁ + b • z₂).1 k =
      a * ∑ k : Fin K, z₁.1 k + b * ∑ k : Fin K, z₂.1 k := by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_⟩
  · have hzk : (a • z₁ + b • z₂).1 k = a * z₁.1 k + b * z₂.1 k := rfl
    rw [hzk]
    refine ⟨add_nonneg (mul_nonneg ha (hz₁.1 k).1) (mul_nonneg hb (hz₂.1 k).1), ?_⟩
    nlinarith [(hz₁.1 k).2, (hz₂.1 k).2]
  · rw [hsum]
    nlinarith [hz₁.2.1, hz₂.2.1]
  · rw [hsum]
    nlinarith [hz₁.2.2.1, hz₂.2.2.1]
  · have hμ₁ : (a • z₁ + b • z₂).2.1 = a * z₁.2.1 + b * z₂.2.1 := rfl
    have hμ₂ : (a • z₁ + b • z₂).2.2 = a * z₁.2.2 + b * z₂.2.2 := rfl
    rw [hμ₁, hμ₂]
    nlinarith [hz₁.2.2.2, hz₂.2.2.2]

/-- The relaxed grouping objective is continuous on `(Fin K → ℝ) × ℝ × ℝ`. -/
theorem continuous_groupingObjective {K : ℕ} (rBar ε : Fin K → ℝ)
    (ρ : Fin K → Fin K → ℝ) (xPrev : Fin K → ℝ) (ζ₁ ζ₂ ζ₃ ζ₄ : ℝ) :
    Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦
      groupingObjective rBar ε ρ xPrev ζ₁ ζ₂ ζ₃ ζ₄ z.1 z.2.1 z.2.2) := by
  simp_rw [groupingObjective_def]
  have hx : ∀ k : Fin K, Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦ z.1 k) :=
    fun k ↦ (continuous_apply k).comp continuous_fst
  have hμ₁ : Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦ z.2.1) :=
    continuous_fst.comp continuous_snd
  have hμ₂ : Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦ z.2.2) :=
    continuous_snd.comp continuous_snd
  have ht1 : Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦
      ∑ k : Fin K, (1 - z.1 k) * (|rBar k - z.2.1| + ε k) ^ 2) :=
    continuous_finset_sum Finset.univ fun k _ ↦
      (continuous_const.sub (hx k)).mul
        ((((continuous_const.sub hμ₁).abs).add continuous_const).pow 2)
  have ht2 : Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦
      ∑ k : Fin K, z.1 k * (|rBar k - z.2.2| + ε k) ^ 2) :=
    continuous_finset_sum Finset.univ fun k _ ↦
      (hx k).mul ((((continuous_const.sub hμ₂).abs).add continuous_const).pow 2)
  have ht3 : Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦ ζ₁ * (z.2.2 - z.2.1)) :=
    continuous_const.mul (hμ₂.sub hμ₁)
  have ht4 : Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦
      ζ₂ * ∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ i < j),
        (1 - |z.1 i - z.1 j|) * (1 - ρ i j)) := by
    refine continuous_const.mul (continuous_finset_sum Finset.univ fun i _ ↦ ?_)
    exact continuous_finset_sum _ fun j _ ↦
      (continuous_const.sub ((hx i).sub (hx j)).abs).mul continuous_const
  have ht5 : Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦
      ζ₃ * ∑ k : Fin K, |z.1 k - xPrev k|) :=
    continuous_const.mul
      (continuous_finset_sum Finset.univ fun k _ ↦ ((hx k).sub continuous_const).abs)
  have ht6 : Continuous (fun z : (Fin K → ℝ) × ℝ × ℝ ↦
      ζ₄ * ∑ k : Fin K, z.1 k * (1 - z.1 k)) :=
    continuous_const.mul
      (continuous_finset_sum Finset.univ fun k _ ↦ (hx k).mul (continuous_const.sub (hx k)))
  exact (((ht1.add ht2).sub ht3).add ht4).add ht5 |>.add ht6

/-- Quadratic coercive lower bound for `groupingObjective` on `GroupingFeasible K Kmin` when
`0 < Kmin` and all weights and uncertainties are nonnegative. -/
theorem groupingObjective_coercive_bound {K : ℕ} (rBar ε : Fin K → ℝ)
    (ρ : Fin K → Fin K → ℝ) (xPrev : Fin K → ℝ)
    {ζ₁ ζ₂ ζ₃ ζ₄ Kmin : ℝ} (hKmin : 0 < Kmin)
    (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 ≤ ζ₂) (hζ₃ : 0 ≤ ζ₃) (hζ₄ : 0 ≤ ζ₄)
    (hε : ∀ k : Fin K, 0 ≤ ε k) (hρ : ∀ i j : Fin K, 0 ≤ ρ i j ∧ ρ i j ≤ 1)
    {z : (Fin K → ℝ) × ℝ × ℝ} (hz : z ∈ GroupingFeasible K Kmin) :
    (Kmin / 4) * z.2.1 ^ 2 + (Kmin / 4) * z.2.2 ^ 2 -
        (2 * (∑ k : Fin K, rBar k ^ 2) + 2 * (ζ₁ ^ 2 / Kmin)) ≤
      groupingObjective rBar ε ρ xPrev ζ₁ ζ₂ ζ₃ ζ₄ z.1 z.2.1 z.2.2 := by
  rw [mem_groupingFeasible] at hz
  rcases hz with ⟨hx, hsum_lo, hsum_hi, _⟩
  have ht1_term : ∀ k : Fin K,
      (1 - z.1 k) * ((1 / 2 : ℝ) * z.2.1 ^ 2) - rBar k ^ 2 ≤
        (1 - z.1 k) * (|rBar k - z.2.1| + ε k) ^ 2 := fun k ↦ by
    have h1x : 0 ≤ 1 - z.1 k := sub_nonneg.mpr (hx k).2
    have h1x_le : 1 - z.1 k ≤ 1 := sub_le_self _ (hx k).1
    have hsq1 : (rBar k - z.2.1) ^ 2 ≤ (|rBar k - z.2.1| + ε k) ^ 2 := by
      have hle : |rBar k - z.2.1| ≤ |rBar k - z.2.1| + ε k := le_add_of_nonneg_right (hε k)
      calc
        (rBar k - z.2.1) ^ 2 = |rBar k - z.2.1| ^ 2 := (sq_abs _).symm
        _ ≤ (|rBar k - z.2.1| + ε k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hsq2 : (1 / 2 : ℝ) * z.2.1 ^ 2 - rBar k ^ 2 ≤ (rBar k - z.2.1) ^ 2 := by
      nlinarith [sq_nonneg (2 * rBar k - z.2.1)]
    have hmul : (1 - z.1 k) * ((1 / 2 : ℝ) * z.2.1 ^ 2 - rBar k ^ 2) ≤
        (1 - z.1 k) * (|rBar k - z.2.1| + ε k) ^ 2 :=
      mul_le_mul_of_nonneg_left (hsq2.trans hsq1) h1x
    have hr : (1 - z.1 k) * rBar k ^ 2 ≤ rBar k ^ 2 := by
      nlinarith [sq_nonneg (rBar k), h1x_le]
    linarith
  have ht1 : (Kmin / 2) * z.2.1 ^ 2 - ∑ k : Fin K, rBar k ^ 2 ≤
      ∑ k : Fin K, (1 - z.1 k) * (|rBar k - z.2.1| + ε k) ^ 2 := by
    have hsum1 : ∑ k : Fin K, ((1 - z.1 k) * ((1 / 2 : ℝ) * z.2.1 ^ 2) - rBar k ^ 2) ≤
        ∑ k : Fin K, (1 - z.1 k) * (|rBar k - z.2.1| + ε k) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ ht1_term k
    have h1x_sum : Kmin ≤ ∑ k : Fin K, (1 - z.1 k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_one]
      linarith
    have hfactor : ∑ k : Fin K, ((1 - z.1 k) * ((1 / 2 : ℝ) * z.2.1 ^ 2) - rBar k ^ 2) =
        (∑ k : Fin K, (1 - z.1 k)) * ((1 / 2 : ℝ) * z.2.1 ^ 2) - ∑ k : Fin K, rBar k ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmain : (Kmin / 2) * z.2.1 ^ 2 ≤
        (∑ k : Fin K, (1 - z.1 k)) * ((1 / 2 : ℝ) * z.2.1 ^ 2) := by
      nlinarith [sq_nonneg z.2.1, h1x_sum]
    linarith
  have ht2_term : ∀ k : Fin K,
      z.1 k * ((1 / 2 : ℝ) * z.2.2 ^ 2) - rBar k ^ 2 ≤
        z.1 k * (|rBar k - z.2.2| + ε k) ^ 2 := fun k ↦ by
    have hsq1 : (rBar k - z.2.2) ^ 2 ≤ (|rBar k - z.2.2| + ε k) ^ 2 := by
      have hle : |rBar k - z.2.2| ≤ |rBar k - z.2.2| + ε k := le_add_of_nonneg_right (hε k)
      calc
        (rBar k - z.2.2) ^ 2 = |rBar k - z.2.2| ^ 2 := (sq_abs _).symm
        _ ≤ (|rBar k - z.2.2| + ε k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hsq2 : (1 / 2 : ℝ) * z.2.2 ^ 2 - rBar k ^ 2 ≤ (rBar k - z.2.2) ^ 2 := by
      nlinarith [sq_nonneg (2 * rBar k - z.2.2)]
    have hmul : z.1 k * ((1 / 2 : ℝ) * z.2.2 ^ 2 - rBar k ^ 2) ≤
        z.1 k * (|rBar k - z.2.2| + ε k) ^ 2 :=
      mul_le_mul_of_nonneg_left (hsq2.trans hsq1) (hx k).1
    have hr : z.1 k * rBar k ^ 2 ≤ rBar k ^ 2 := by
      nlinarith [sq_nonneg (rBar k), (hx k).2]
    linarith
  have ht2 : (Kmin / 2) * z.2.2 ^ 2 - ∑ k : Fin K, rBar k ^ 2 ≤
      ∑ k : Fin K, z.1 k * (|rBar k - z.2.2| + ε k) ^ 2 := by
    have hsum2 : ∑ k : Fin K, (z.1 k * ((1 / 2 : ℝ) * z.2.2 ^ 2) - rBar k ^ 2) ≤
        ∑ k : Fin K, z.1 k * (|rBar k - z.2.2| + ε k) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ ht2_term k
    have hfactor : ∑ k : Fin K, (z.1 k * ((1 / 2 : ℝ) * z.2.2 ^ 2) - rBar k ^ 2) =
        (∑ k : Fin K, z.1 k) * ((1 / 2 : ℝ) * z.2.2 ^ 2) - ∑ k : Fin K, rBar k ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmain : (Kmin / 2) * z.2.2 ^ 2 ≤
        (∑ k : Fin K, z.1 k) * ((1 / 2 : ℝ) * z.2.2 ^ 2) := by
      nlinarith [sq_nonneg z.2.2, hsum_lo]
    linarith
  have hcomp₁ : (Kmin / 4) * z.2.1 ^ 2 - ζ₁ ^ 2 / Kmin ≤
      (Kmin / 2) * z.2.1 ^ 2 + ζ₁ * z.2.1 := by
    have hsq : 0 ≤ (Kmin / 2 * z.2.1 + ζ₁) ^ 2 / Kmin :=
      div_nonneg (sq_nonneg _) hKmin.le
    have hid : (Kmin / 2 * z.2.1 + ζ₁) ^ 2 / Kmin =
        (Kmin / 4) * z.2.1 ^ 2 + ζ₁ * z.2.1 + ζ₁ ^ 2 / Kmin := by
      field_simp [hKmin.ne']
      ring
    linarith
  have hcomp₂ : (Kmin / 4) * z.2.2 ^ 2 - ζ₁ ^ 2 / Kmin ≤
      (Kmin / 2) * z.2.2 ^ 2 - ζ₁ * z.2.2 := by
    have hsq : 0 ≤ (Kmin / 2 * z.2.2 - ζ₁) ^ 2 / Kmin :=
      div_nonneg (sq_nonneg _) hKmin.le
    have hid : (Kmin / 2 * z.2.2 - ζ₁) ^ 2 / Kmin =
        (Kmin / 4) * z.2.2 ^ 2 - ζ₁ * z.2.2 + ζ₁ ^ 2 / Kmin := by
      field_simp [hKmin.ne']
      ring
    linarith
  have ht4 : 0 ≤ ζ₂ * ∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ i < j),
      (1 - |z.1 i - z.1 j|) * (1 - ρ i j) := by
    refine mul_nonneg hζ₂ (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    have habs : |z.1 i - z.1 j| ≤ 1 := abs_le.mpr ⟨by linarith [(hx i).1, (hx j).2],
      by linarith [(hx i).2, (hx j).1]⟩
    exact mul_nonneg (sub_nonneg.mpr habs) (sub_nonneg.mpr (hρ i j).2)
  have ht5 : 0 ≤ ζ₃ * ∑ k : Fin K, |z.1 k - xPrev k| :=
    mul_nonneg hζ₃ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have ht6 : 0 ≤ ζ₄ * ∑ k : Fin K, z.1 k * (1 - z.1 k) :=
    mul_nonneg hζ₄ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hx k).1 (sub_nonneg.mpr (hx k).2))
  have _ := hζ₁
  rw [groupingObjective_def]
  linarith

/-- The relaxed grouping objective is bounded below on `GroupingFeasible K Kmin`. -/
theorem groupingObjective_bddBelowOn {K : ℕ} (rBar ε : Fin K → ℝ)
    (ρ : Fin K → Fin K → ℝ) (xPrev : Fin K → ℝ)
    {ζ₁ ζ₂ ζ₃ ζ₄ Kmin : ℝ} (hKmin : 0 < Kmin)
    (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 ≤ ζ₂) (hζ₃ : 0 ≤ ζ₃) (hζ₄ : 0 ≤ ζ₄)
    (hε : ∀ k : Fin K, 0 ≤ ε k) (hρ : ∀ i j : Fin K, 0 ≤ ρ i j ∧ ρ i j ≤ 1) :
    BddBelow ((fun z : (Fin K → ℝ) × ℝ × ℝ ↦
      groupingObjective rBar ε ρ xPrev ζ₁ ζ₂ ζ₃ ζ₄ z.1 z.2.1 z.2.2) ''
        GroupingFeasible K Kmin) := by
  refine ⟨-(2 * (∑ k : Fin K, rBar k ^ 2) + 2 * (ζ₁ ^ 2 / Kmin)), ?_⟩
  rintro y ⟨z, hz, rfl⟩
  have hcoerc := groupingObjective_coercive_bound rBar ε ρ xPrev hKmin hζ₁ hζ₂ hζ₃ hζ₄ hε hρ hz
  have hsq : 0 ≤ (Kmin / 4) * z.2.1 ^ 2 + (Kmin / 4) * z.2.2 ^ 2 := by positivity
  linarith

/-- Existence of a global minimizer of `groupingObjective` over `GroupingFeasible K Kmin` via
compactness of a closed bounded sublevel set. -/
theorem exists_globalMin_groupingObjective {K : ℕ} (rBar ε : Fin K → ℝ)
    (ρ : Fin K → Fin K → ℝ) (xPrev : Fin K → ℝ)
    {ζ₁ ζ₂ ζ₃ ζ₄ Kmin : ℝ} (hKmin : 0 < Kmin) (h2 : 2 * Kmin ≤ (K : ℝ))
    (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 ≤ ζ₂) (hζ₃ : 0 ≤ ζ₃) (hζ₄ : 0 ≤ ζ₄)
    (hε : ∀ k : Fin K, 0 ≤ ε k) (hρ : ∀ i j : Fin K, 0 ≤ ρ i j ∧ ρ i j ≤ 1) :
    ∃ zStar ∈ GroupingFeasible K Kmin,
      IsMinOn (fun z : (Fin K → ℝ) × ℝ × ℝ ↦
        groupingObjective rBar ε ρ xPrev ζ₁ ζ₂ ζ₃ ζ₄ z.1 z.2.1 z.2.2)
        (GroupingFeasible K Kmin) zStar := by
  have hK : 0 < K := by
    by_contra hK0
    have hKeq : K = 0 := Nat.eq_zero_of_not_pos hK0
    rw [hKeq] at h2
    norm_num at h2
    linarith
  obtain ⟨z₀, hz₀⟩ := groupingFeasible_nonempty hK hKmin.le h2
  let J : (Fin K → ℝ) × ℝ × ℝ → ℝ :=
    fun z ↦ groupingObjective rBar ε ρ xPrev ζ₁ ζ₂ ζ₃ ζ₄ z.1 z.2.1 z.2.2
  have hJcont : Continuous J := continuous_groupingObjective rBar ε ρ xPrev ζ₁ ζ₂ ζ₃ ζ₄
  let S : Set ((Fin K → ℝ) × ℝ × ℝ) := GroupingFeasible K Kmin ∩ { z | J z ≤ J z₀ }
  have hS_ne : S.Nonempty := ⟨z₀, ⟨hz₀, (le_rfl : J z₀ ≤ J z₀)⟩⟩
  have hS_closed : IsClosed S :=
    (isClosed_groupingFeasible K Kmin).inter (isClosed_le hJcont continuous_const)
  let C : ℝ := 2 * (∑ k : Fin K, rBar k ^ 2) + 2 * (ζ₁ ^ 2 / Kmin)
  let R : ℝ := Real.sqrt (max 0 ((4 / Kmin) * (J z₀ + C)))
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : (Fin K → ℝ) × ℝ × ℝ))
      (r := max 1 R)).subset fun z hz ↦ ?_
    rcases hz with ⟨hzF, hzSub⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoerc := groupingObjective_coercive_bound rBar ε ρ xPrev hKmin hζ₁ hζ₂ hζ₃ hζ₄ hε hρ hzF
    have hJle : (Kmin / 4) * z.2.1 ^ 2 + (Kmin / 4) * z.2.2 ^ 2 ≤ J z₀ + C := by
      change (Kmin / 4) * z.2.1 ^ 2 + (Kmin / 4) * z.2.2 ^ 2 - C ≤ J z at hcoerc
      have hSub' : J z ≤ J z₀ := hzSub
      linarith
    have hμ₁_sq : z.2.1 ^ 2 ≤ (4 / Kmin) * (J z₀ + C) := by
      have hsub : (Kmin / 4) * z.2.1 ^ 2 ≤ J z₀ + C := by
        nlinarith [sq_nonneg z.2.2, hJle]
      calc
        z.2.1 ^ 2 = (4 / Kmin) * ((Kmin / 4) * z.2.1 ^ 2) := by
          field_simp [hKmin.ne']
        _ ≤ (4 / Kmin) * (J z₀ + C) := mul_le_mul_of_nonneg_left hsub (by positivity)
    have hμ₂_sq : z.2.2 ^ 2 ≤ (4 / Kmin) * (J z₀ + C) := by
      have hsub : (Kmin / 4) * z.2.2 ^ 2 ≤ J z₀ + C := by
        nlinarith [sq_nonneg z.2.1, hJle]
      calc
        z.2.2 ^ 2 = (4 / Kmin) * ((Kmin / 4) * z.2.2 ^ 2) := by
          field_simp [hKmin.ne']
        _ ≤ (4 / Kmin) * (J z₀ + C) := mul_le_mul_of_nonneg_left hsub (by positivity)
    have hμ₁ : ‖z.2.1‖ ≤ R := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hμ₁_sq.trans (le_max_right _ _))
    have hμ₂ : ‖z.2.2‖ ≤ R := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hμ₂_sq.trans (le_max_right _ _))
    have hxnorm : ‖z.1‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
      rw [mem_groupingFeasible] at hzF
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hzF.1 k).1], (hzF.1 k).2⟩
    have hz_norm : ‖z‖ = max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) := rfl
    rw [hz_norm]
    exact max_le (hxnorm.trans (le_max_left _ _))
      (max_le (hμ₁.trans (le_max_right _ _)) (hμ₂.trans (le_max_right _ _)))
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨zStar, hzStarS, hzMinS⟩ := hS_compact.exists_isMinOn hS_ne hJcont.continuousOn
  refine ⟨zStar, hzStarS.1, fun z hzF ↦ ?_⟩
  by_cases hzSub : J z ≤ J z₀
  · exact hzMinS ⟨hzF, hzSub⟩
  · have hlt : J z₀ < J z := lt_of_not_ge hzSub
    have hzStar_le : J zStar ≤ J z₀ := hzStarS.2
    exact hzStar_le.trans hlt.le

/-- Hard binary group assignment `1` if `x_k ≥ 1/2` and `0` otherwise. -/
@[expose] noncomputable def hardAssignment {K : ℕ} (x : Fin K → ℝ) (k : Fin K) : ℝ :=
  if (1 / 2 : ℝ) ≤ x k then 1 else 0

/-- Unapplied definitional equation for `hardAssignment`. -/
theorem hardAssignment_def {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    hardAssignment x k = if (1 / 2 : ℝ) ≤ x k then 1 else 0 := rfl

/-- Characterization of when `hardAssignment` takes value `1`. -/
@[simp]
theorem hardAssignment_eq_one_iff {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    hardAssignment x k = 1 ↔ (1 / 2 : ℝ) ≤ x k := by
  rw [hardAssignment_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact ⟨fun h0 ↦ absurd h0 (by norm_num), fun h1 ↦ absurd h1 h⟩

/-- Characterization of when `hardAssignment` takes value `0`. -/
@[simp]
theorem hardAssignment_eq_zero_iff {K : ℕ} (x : Fin K → ℝ) (k : Fin K) :
    hardAssignment x k = 0 ↔ x k < (1 / 2 : ℝ) := by
  rw [hardAssignment_def]
  split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 (by norm_num), fun hlt ↦ absurd h (not_le_of_gt hlt)⟩
  · exact iff_of_true rfl (lt_of_not_ge h)

/-- Population-average dynamic proxy `(1 / K) ∑_k φ_k[i]` across all users. -/
@[expose] noncomputable def popAvgProxy {K : ℕ}
    (φ : Fin K → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  (∑ k : Fin K, φ k i) / (K : ℝ)

/-- Unapplied definitional equation for `popAvgProxy`. -/
theorem popAvgProxy_def {K : ℕ}
    (φ : Fin K → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    popAvgProxy φ i = (∑ k : Fin K, φ k i) / (K : ℝ) := rfl

/-- Warmup-to-grouping activation criterion checking nonvanishing denominators and relative
EMA stability `|φCur i - φPrev i| / |φPrev i| ≤ ς i` for both components `i : Fin 2`. -/
@[expose] def earlyStopCondition (φCur φPrev ς : Fin 2 → ℝ) : Prop :=
  ∀ i : Fin 2, φPrev i ≠ 0 ∧ |φCur i - φPrev i| / |φPrev i| ≤ ς i

/-- Characterization of `earlyStopCondition`. -/
theorem earlyStopCondition_def (φCur φPrev ς : Fin 2 → ℝ) :
    earlyStopCondition φCur φPrev ς ↔
      ∀ i : Fin 2, φPrev i ≠ 0 ∧ |φCur i - φPrev i| / |φPrev i| ≤ ς i := Iff.rfl

/-- Cross-multiplied equivalence for the warmup-to-grouping activation criterion. -/
theorem earlyStopCondition_iff_mul_le (φCur φPrev ς : Fin 2 → ℝ) :
    earlyStopCondition φCur φPrev ς ↔
      ∀ i : Fin 2, φPrev i ≠ 0 ∧ |φCur i - φPrev i| ≤ ς i * |φPrev i| := by
  rw [earlyStopCondition_def]
  refine forall_congr' fun i ↦ and_congr_right fun hne ↦ ?_
  exact div_le_iff₀ (abs_pos.mpr hne)

/-! ### Feasible-Set Inclusion Advantage Over Single-Group Aggregation -/

/-- Feasible-set inclusion guarantees that the grouped optimization infimum cannot exceed the
single-group aggregation infimum whenever the single-group feasible models embed into the
diagonal of the two-group feasible set with matching objective value. -/
theorem grouping_improves_global_aggregation {K : ℕ} {Θ : Type*}
    (obj : (Fin K → ℝ) × Θ → ℝ)
    (J₂ : (Fin K → ℝ) × Θ × Θ → ℝ)
    (x₀ : Fin K → ℝ) (S₁ : Set Θ) (Z₂ : Set ((Fin K → ℝ) × Θ × Θ))
    (hS₁ : S₁.Nonempty)
    (hEmbed : ∀ θ ∈ S₁, (x₀, θ, θ) ∈ Z₂)
    (hCompat : ∀ θ ∈ S₁, J₂ (x₀, θ, θ) = obj (x₀, θ))
    (hBdd : BddBelow (J₂ '' Z₂)) :
    sInf (J₂ '' Z₂) ≤ sInf ((fun θ ↦ obj (x₀, θ)) '' S₁) := by
  refine le_csInf (hS₁.image _) ?_
  rintro y ⟨θ, hθ, rfl⟩
  dsimp only
  rw [← hCompat θ hθ]
  exact csInf_le hBdd ⟨(x₀, θ, θ), hEmbed θ hθ, rfl⟩

/-! ### SCA/BSUM Majorization Convergence Analysis -/

/-- Abstract SCA/BSUM majorizer specification on a feasible set `Z`: iterates remain feasible,
the surrogate `Jhat (·) u` upper-bounds `J` on `Z`, is tight along the diagonal `u ∈ Z`, and
each iterate `z (m + 1)` minimizes the surrogate built at `z m` over `Z`. -/
structure IsSCAMajorizer {E : Type*} (Z : Set E) (J : E → ℝ)
    (Jhat : E → E → ℝ) (z : ℕ → E) : Prop where
  /-- Every iterate remains in the feasible set `Z`. -/
  mem : ∀ m : ℕ, z m ∈ Z
  /-- The surrogate `Jhat (·) u` majorizes `J` everywhere on `Z` when `u ∈ Z`. -/
  upper : ∀ w ∈ Z, ∀ u ∈ Z, J w ≤ Jhat w u
  /-- The surrogate agrees with `J` along the diagonal `u ∈ Z`. -/
  tight : ∀ u ∈ Z, Jhat u u = J u
  /-- Each iterate `z (m + 1)` minimizes the surrogate centered at `z m` over `Z`. -/
  step_min : ∀ m : ℕ, IsMinOn (fun w ↦ Jhat w (z m)) Z (z (m + 1))

/-- Monotonic nonincrease of the original objective values along an SCA/BSUM iterate
sequence. -/
theorem sca_objective_antitone {E : Type*} {Z : Set E} {J : E → ℝ}
    {Jhat : E → E → ℝ} {z : ℕ → E} (h : IsSCAMajorizer Z J Jhat z) :
    Antitone (fun m ↦ J (z m)) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  calc
    J (z (m + 1)) ≤ Jhat (z (m + 1)) (z m) := h.upper _ (h.mem (m + 1)) _ (h.mem m)
    _ ≤ Jhat (z m) (z m) := h.step_min m (h.mem m)
    _ = J (z m) := h.tight _ (h.mem m)

/-- Convergence of the bounded-below SCA/BSUM objective sequence to a finite limit. -/
theorem sca_objective_tendsto {E : Type*} {Z : Set E} {J : E → ℝ}
    {Jhat : E → E → ℝ} {z : ℕ → E} (h : IsSCAMajorizer Z J Jhat z)
    (hBdd : BddBelow (J '' Z)) :
    ∃ L : ℝ, Filter.Tendsto (fun m ↦ J (z m)) Filter.atTop (nhds L) := by
  have hRangeBdd : BddBelow (Set.range fun m ↦ J (z m)) := by
    rcases hBdd with ⟨L₀, hL₀⟩
    refine ⟨L₀, ?_⟩
    rintro y ⟨m, rfl⟩
    exact hL₀ ⟨z m, h.mem m, rfl⟩
  exact ⟨⨅ m, J (z m), tendsto_atTop_ciInf (sca_objective_antitone h) hRangeBdd⟩

/-- Every cluster point `zStar` of an SCA/BSUM iterate sequence minimizes the frozen surrogate
`w ↦ Jhat w zStar` over the closed feasible set `Z`. -/
theorem sca_cluster_point_min_surrogate {E : Type*} [TopologicalSpace E]
    {Z : Set E} {J : E → ℝ} {Jhat : E → E → ℝ} {z : ℕ → E}
    (h : IsSCAMajorizer Z J Jhat z) (hZ_closed : IsClosed Z)
    (hJ_cont : ContinuousOn J Z)
    (hJhat_cont : ∀ w ∈ Z, ContinuousOn (fun u ↦ Jhat w u) Z)
    (hBdd : BddBelow (J '' Z)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {zStar : E}
    (hLim : Filter.Tendsto (z ∘ φ) Filter.atTop (nhds zStar)) :
    IsMinOn (fun w ↦ Jhat w zStar) Z zStar := by
  have hzStar : zStar ∈ Z :=
    hZ_closed.mem_of_tendsto hLim (Filter.Eventually.of_forall fun k ↦ h.mem (φ k))
  obtain ⟨L, hJL⟩ := sca_objective_tendsto h hBdd
  have hJ_sub : Filter.Tendsto (fun k ↦ J (z (φ k))) Filter.atTop (nhds (J zStar)) :=
    (hJ_cont zStar hzStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hLim
        (Filter.Eventually.of_forall fun k ↦ h.mem (φ k)))
  have hJ_subL : Filter.Tendsto (fun k ↦ J (z (φ k))) Filter.atTop (nhds L) :=
    hJL.comp hφ.tendsto_atTop
  have hL_eq : L = J zStar := tendsto_nhds_unique hJ_subL hJ_sub
  have hJ_shift : Filter.Tendsto (fun k ↦ J (z (φ (k + 1)))) Filter.atTop (nhds (J zStar)) := by
    rw [← hL_eq]
    exact hJL.comp (hφ.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  rw [isMinOn_iff]
  intro w hw
  rw [h.tight zStar hzStar]
  have hMaj : ∀ k : ℕ, J (z (φ (k + 1))) ≤ Jhat w (z (φ k)) := fun k ↦ by
    have hle : φ k + 1 ≤ φ (k + 1) := hφ (Nat.lt_succ_self k)
    calc
      J (z (φ (k + 1))) ≤ J (z (φ k + 1)) := sca_objective_antitone h hle
      _ ≤ Jhat (z (φ k + 1)) (z (φ k)) := h.upper _ (h.mem (φ k + 1)) _ (h.mem (φ k))
      _ ≤ Jhat w (z (φ k)) := h.step_min (φ k) hw
  have hJhat_sub : Filter.Tendsto (fun k ↦ Jhat w (z (φ k))) Filter.atTop (nhds (Jhat w zStar)) :=
    (hJhat_cont w hw zStar hzStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hLim
        (Filter.Eventually.of_forall fun k ↦ h.mem (φ k)))
  exact le_of_tendsto_of_tendsto hJ_shift hJhat_sub (Filter.Eventually.of_forall hMaj)

/-- First-order variational / KKT stationarity at any cluster point `zStar` when `Z` is convex
and `w ↦ Jhat w zStar` admits a gradient `gStar` at `zStar`. -/
theorem sca_cluster_point_variational_kkt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Z : Set E} {J : E → ℝ} {Jhat : E → E → ℝ} {z : ℕ → E}
    (h : IsSCAMajorizer Z J Jhat z) (hZ_closed : IsClosed Z) (hZ_conv : Convex ℝ Z)
    (hJ_cont : ContinuousOn J Z)
    (hJhat_cont : ∀ w ∈ Z, ContinuousOn (fun u ↦ Jhat w u) Z)
    (hBdd : BddBelow (J '' Z)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {zStar gStar : E}
    (hLim : Filter.Tendsto (z ∘ φ) Filter.atTop (nhds zStar))
    (hGrad : HasGradientAt (fun w ↦ Jhat w zStar) gStar zStar) :
    ∀ w ∈ Z, 0 ≤ inner ℝ gStar (w - zStar) := by
  have hzStar : zStar ∈ Z :=
    hZ_closed.mem_of_tendsto hLim (Filter.Eventually.of_forall fun k ↦ h.mem (φ k))
  have hMin : IsMinOn (fun w ↦ Jhat w zStar) Z zStar :=
    sca_cluster_point_min_surrogate h hZ_closed hJ_cont hJhat_cont hBdd hφ hLim
  intro w hw
  have hFDeriv : HasFDerivAt (fun x ↦ Jhat x zStar)
      (InnerProductSpace.toDual ℝ E gStar) (zStar + (0 : ℝ) • (w - zStar)) := by
    simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt.mp hGrad
  have hPath : HasDerivAt (fun t : ℝ ↦ zStar + t • (w - zStar)) (w - zStar) 0 := by
    simpa [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (w - zStar)).const_add zStar
  have hSlope := hasDerivAt_iff_tendsto_slope_zero.mp (hFDeriv.comp_hasDerivAt 0 hPath)
  dsimp only [Function.comp_def] at hSlope
  rw [InnerProductSpace.toDual_apply_apply, zero_smul, add_zero] at hSlope
  have hSlopeGT : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (Jhat (zStar + (0 + t) • (w - zStar)) zStar - Jhat zStar zStar))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (inner ℝ gStar (w - zStar))) :=
    hSlope.mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ))
      (t := ({0} : Set ℝ)ᶜ) fun _ ht ↦ ne_of_gt ht)
  have hNonneg : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ t⁻¹ • (Jhat (zStar + (0 + t) • (w - zStar)) zStar - Jhat zStar zStar) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have hmem : zStar + (0 + t) • (w - zStar) ∈ Z := by
      rw [zero_add]
      have hconv := hZ_conv hzStar hw (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      convert hconv using 1
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hmin_t : Jhat zStar zStar ≤ Jhat (zStar + (0 + t) • (w - zStar)) zStar := hMin hmem
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hmin_t)
  exact ge_of_tendsto hSlopeGT hNonneg

/-- Non-vacuous concrete 2-user witness instantiating `IsSCAMajorizer` and
`sca_cluster_point_variational_kkt` on the `GroupingFeasible 2 (1 / 2)` membership slice of
`groupingObjective` with a proximal quadratic majorizer. -/
theorem exists_grouping_sca_witness :
    ∃ (Z : Set (EuclideanSpace ℝ (Fin 2)))
      (J : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Jhat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (z : ℕ → EuclideanSpace ℝ (Fin 2)) (zStar gStar : EuclideanSpace ℝ (Fin 2)),
      IsClosed Z ∧ Convex ℝ Z ∧ IsSCAMajorizer Z J Jhat z ∧
        J (z 1) < J (z 0) ∧
        Filter.Tendsto z Filter.atTop (nhds zStar) ∧
        HasGradientAt (fun w ↦ Jhat w zStar) gStar zStar ∧
        gStar ≠ 0 ∧
        (∀ w ∈ Z, 0 ≤ inner ℝ gStar (w - zStar)) := by
  let Z : Set (EuclideanSpace ℝ (Fin 2)) :=
    { x | ((fun i : Fin 2 ↦ x i), (0 : ℝ), (1 : ℝ)) ∈ GroupingFeasible 2 (1 / 2 : ℝ) }
  let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    groupingObjective ![0, 1] ![0, 0] (fun _ _ ↦ 1) ![0, 0] 0 0 0 1 (fun i ↦ x i) 0 1
  let Jhat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w u ↦ J w + 2 * ‖w - u‖ ^ 2
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then z₀ else zStar
  let gStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
  have hZ_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ Z ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧
        (1 / 2 : ℝ) ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ (3 / 2 : ℝ) := by
    intro x
    change ((fun i : Fin 2 ↦ x i), (0 : ℝ), (1 : ℝ)) ∈ GroupingFeasible 2 (1 / 2 : ℝ) ↔ _
    rw [mem_groupingFeasible]
    simp only [Fin.forall_fin_two, Fin.sum_univ_two]
    norm_num
    tauto
  have hJ_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      J x = 1 + 2 * x 0 - x 0 ^ 2 - x 1 ^ 2 := by
    intro x
    change groupingObjective ![0, 1] ![0, 0] (fun _ _ ↦ 1) ![0, 0] 0 0 0 1
      (fun i ↦ x i) 0 1 = _
    rw [groupingObjective_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hnorm_sq : ∀ w u : EuclideanSpace ℝ (Fin 2),
      ‖w - u‖ ^ 2 = (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 := by
    intro w u
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hJhat_eq : ∀ w u : EuclideanSpace ℝ (Fin 2),
      Jhat w u = 1 + 2 * w 0 - w 0 ^ 2 - w 1 ^ 2 +
        2 * ((w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2) := fun w u ↦ by
    change J w + 2 * ‖w - u‖ ^ 2 = _
    rw [hJ_eq w, hnorm_sq w u]
  have hz₀_mem : z₀ ∈ Z := by
    rw [hZ_iff]
    norm_num [z₀]
  have hzStar_mem : zStar ∈ Z := by
    rw [hZ_iff]
    norm_num [zStar]
  have hZ_closed : IsClosed Z := by
    have hmap : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((fun i : Fin 2 ↦ x i), (0 : ℝ), (1 : ℝ))) :=
      Continuous.prodMk (continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous)
        continuous_const
    exact (isClosed_groupingFeasible 2 (1 / 2 : ℝ)).preimage hmap
  have hZ_conv : Convex ℝ Z := by
    intro x hx y hy a b ha hb hab
    rw [hZ_iff] at hx hy ⊢
    have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
    have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
    rw [h0, h1]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hMaj : IsSCAMajorizer Z J Jhat z := by
    refine ⟨fun m ↦ ?_, fun w _ u _ ↦ ?_, fun u _ ↦ ?_, fun m ↦ ?_⟩
    · dsimp [z]
      split_ifs
      · exact hz₀_mem
      · exact hzStar_mem
    · change J w ≤ J w + 2 * ‖w - u‖ ^ 2
      linarith [sq_nonneg ‖w - u‖]
    · change J u + 2 * ‖u - u‖ ^ 2 = J u
      simp
    · rw [isMinOn_iff]
      intro w hw
      rw [hZ_iff] at hw
      rw [hJhat_eq, hJhat_eq]
      by_cases hm : m = 0
      · have hzm : z m = z₀ := by simp [z, hm]
        have hzm1 : z (m + 1) = zStar := by simp [z]
        rw [hzm, hzm1]
        have hz00 : z₀ 0 = 1 / 2 := rfl
        have hz01 : z₀ 1 = 1 / 2 := rfl
        have hzs0 : zStar 0 = 0 := rfl
        have hzs1 : zStar 1 = 1 := rfl
        rw [hz00, hz01, hzs0, hzs1]
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1 - 1)]
      · have hzm : z m = zStar := by simp [z, hm]
        have hzm1 : z (m + 1) = zStar := by simp [z]
        rw [hzm, hzm1]
        have hzs0 : zStar 0 = 0 := rfl
        have hzs1 : zStar 1 = 1 := rfl
        rw [hzs0, hzs1]
        nlinarith [hw.1, hw.2.2.2.1]
  have hJ_cont : ContinuousOn J Z := by
    refine Continuous.continuousOn ?_
    have hJ_fn : J = fun x : EuclideanSpace ℝ (Fin 2) ↦
        1 + 2 * x 0 - x 0 ^ 2 - x 1 ^ 2 := funext hJ_eq
    rw [hJ_fn]
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    exact ((continuous_const.add (continuous_const.mul h0)).sub (h0.pow 2)).sub (h1.pow 2)
  have hJhat_cont : ∀ w ∈ Z, ContinuousOn (fun u ↦ Jhat w u) Z := fun w _ ↦ by
    refine Continuous.continuousOn ?_
    exact continuous_const.add
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2))
  have hBdd : BddBelow (J '' Z) := by
    refine ⟨-1, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rw [hZ_iff] at hx
    rw [hJ_eq]
    nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1]
  have hLim : Filter.Tendsto (z ∘ id) Filter.atTop (nhds zStar) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun m hm ↦ ?_
    have hne : m ≠ 0 := by omega
    simp [z, hne]
  have hGrad : HasGradientAt (fun w ↦ Jhat w zStar) gStar zStar := by
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 2]
    have hEq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Jhat w zStar) =
        fun w ↦ ‖w - c‖ ^ 2 - 2 := by
      ext w
      rw [hJhat_eq w zStar, hnorm_sq w c]
      have hzs0 : zStar 0 = 0 := rfl
      have hzs1 : zStar 1 = 1 := rfl
      have hc0 : c 0 = -1 := rfl
      have hc1 : c 1 = 2 := rfl
      rw [hzs0, hzs1, hc0, hc1]
      ring
    have hGradNorm : HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - c‖ ^ 2 - 2)
        ((2 : ℝ) • (zStar - c)) zStar := by
      have hsub := (((hasFDerivAt_id zStar).sub (hasFDerivAt_const c zStar)).norm_sq).sub_const
        (2 : ℝ)
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hsub.congr_fderiv ?_
      ext y
      simp [InnerProductSpace.toDual_apply_apply, two_smul]
    have hGeq : (2 : ℝ) • (zStar - c) = gStar := by
      ext i
      fin_cases i <;> norm_num [zStar, c, gStar]
    rw [hEq, ← hGeq]
    exact hGradNorm
  have hKKT : ∀ w ∈ Z, 0 ≤ inner ℝ gStar (w - zStar) :=
    sca_cluster_point_variational_kkt hMaj hZ_closed hZ_conv hJ_cont hJhat_cont hBdd
      strictMono_id hLim hGrad
  have hDec : J (z 1) < J (z 0) := by
    rw [hJ_eq, hJ_eq]
    have hz1_eq : z 1 = zStar := rfl
    have hz0_eq : z 0 = z₀ := rfl
    rw [hz1_eq, hz0_eq]
    norm_num [zStar, z₀]
  have hgNe : gStar ≠ 0 := by
    intro hg0
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg0
    norm_num [gStar] at h0
  exact ⟨Z, J, Jhat, z, zStar, gStar, hZ_closed, hZ_conv, hMaj, hDec, hLim, hGrad, hgNe, hKKT⟩

end

end Papers.arxiv_2607_17169
