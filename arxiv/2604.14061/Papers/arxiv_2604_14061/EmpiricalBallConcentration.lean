module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "Two-Sided Bounds for Entropic
   Optimal Transport via a Rate-Distortion Integral", arXiv:2604.14061 (v1),
   https://arxiv.org/abs/2604.14061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.14061/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_14061.MajorizingBridge
public import Papers.arxiv_2604_14061.RateDistortion
public import Papers.arxiv_2604_14061.RationalMeasure

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Papers.arxiv_2604_14061.ChernoffBounds
import Papers.arxiv_2604_14061.CycleRounding
import Papers.arxiv_2604_14061.TypeClassBounds

/-!
# Empirical Ball Concentration and Rational Self Rate-Distortion Continuity

This module isolates the rational self rate-distortion convexity/continuity proof and the
double-exponential empirical ball concentration bounds (`ballProb_le`, `le_ballProb_of_approx`,
and `le_liminf_avgEmpiricalBallMin`) used in the proof of Theorem 1 (`\label{thm1}`) of
Jingbo Liu, *Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`).

## Main declarations

* `Papers.«arxiv-2604.14061».empiricalBallMin`
* `Papers.«arxiv-2604.14061».avgEmpiricalBallMin`
* `Papers.«arxiv-2604.14061».avgEmpiricalBallMinPos`
* `Papers.«arxiv-2604.14061».aemeasurable_empiricalBallMin`
* `Papers.«arxiv-2604.14061».measurable_avgEmpiricalBallMinPos`
* `Papers.«arxiv-2604.14061».mem_measureTypeClassFinset_mem_support`
* `Papers.«arxiv-2604.14061».setLIntegral_empiricalBallMin_lt_top_and_le`
* `Papers.«arxiv-2604.14061».le_liminf_avgEmpiricalBallMin`

## Source correspondence

* `ISIT2026.tex`, Section IV-A (lines 558–628).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

universe u

namespace Papers.arxiv_2604_14061

section RationalSelfRateDistortion

private def discreteDistSq {E : Type*} [PseudoMetricSpace E] (S : Finset E)
    (P : S × S → ℝ) : ℝ :=
  ∑ ab : S × S, P ab * dist ab.1.1 ab.2.1 ^ 2

private lemma continuous_discreteDistSq {E : Type*} [PseudoMetricSpace E] (S : Finset E) :
    Continuous (discreteDistSq S) := by
  unfold discreteDistSq
  fun_prop

private lemma discreteDistSq_add_smul {E : Type*} [PseudoMetricSpace E] (S : Finset E)
    (P₁ P₂ : S × S → ℝ) (a b : ℝ) :
    discreteDistSq S (a • P₁ + b • P₂) =
      a * discreteDistSq S P₁ + b * discreteDistSq S P₂ := by
  simp only [discreteDistSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

private def discreteSelfCouplingSet {α : Type*} [Fintype α] (p : α → ℝ) : Set (α × α → ℝ) :=
  {P | MeasureTheory.IsWeightVec P ∧ marginalFst P = p ∧ marginalSnd P = p}

private lemma convex_discreteSelfCouplingSet {α : Type*} [Fintype α] (p : α → ℝ) :
    Convex ℝ (discreteSelfCouplingSet p) := fun _ h₁ _ h₂ a b ha hb hab ↦
  ⟨⟨fun ab ↦ add_nonneg (mul_nonneg ha (h₁.1.nonneg ab)) (mul_nonneg hb (h₂.1.nonneg ab)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h₁.1.sum_eq_one, h₂.1.sum_eq_one, mul_one, hab]⟩,
    funext fun x ↦ by
      simp_rw [marginalFst_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← marginalFst_apply, h₁.2.1, h₂.2.1]
      linear_combination p x * hab,
    funext fun y ↦ by
      simp_rw [marginalSnd_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← marginalSnd_apply, h₁.2.2, h₂.2.2]
      linear_combination p y * hab⟩

private lemma isDiscreteCoupling_curry_self {α : Type*} [Fintype α] {p : α → ℝ}
    {P : α × α → ℝ} (hP : P ∈ discreteSelfCouplingSet p) :
    MeasureTheory.IsDiscreteCoupling p p (Function.curry P) :=
  ⟨fun a b ↦ hP.1.nonneg (a, b), fun a ↦ (marginalFst_apply P a).symm.trans (congrFun hP.2.1 a),
   fun b ↦ (marginalSnd_apply P b).symm.trans (congrFun hP.2.2 b)⟩

private lemma isDiscreteCoupling_iff_uncurry_mem_self {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : MeasureTheory.IsWeightVec p) {W : α → α → ℝ} :
    MeasureTheory.IsDiscreteCoupling p p W ↔ Function.uncurry W ∈ discreteSelfCouplingSet p :=
  ⟨fun hW ↦ ⟨⟨fun ab ↦ hW.nonneg ab.1 ab.2, by
      rw [Fintype.sum_prod_type]; exact hW.sum_sum_eq_one hp⟩,
    funext fun a ↦ (marginalFst_apply _ a).trans (hW.sum_snd a),
    funext fun b ↦ (marginalSnd_apply _ b).trans (hW.sum_fst b)⟩, isDiscreteCoupling_curry_self⟩

private lemma isCompact_discreteSelfCouplingSet {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : MeasureTheory.IsWeightVec p) : IsCompact (discreteSelfCouplingSet p) := by
  rw [show discreteSelfCouplingSet p =
      (fun W : α → α → ℝ ↦ Function.uncurry W) '' {W | MeasureTheory.IsDiscreteCoupling p p W} by
    ext P
    simp only [Set.mem_image, Set.mem_ofPred_eq, isDiscreteCoupling_iff_uncurry_mem_self hp]
    exact ⟨fun hP ↦ ⟨Function.curry P, hP, rfl⟩, fun ⟨_, hW, h⟩ ↦ h ▸ hW⟩]
  exact (MeasureTheory.isCompact_setOf_isDiscreteCoupling p p).image
    (continuous_pi fun ab ↦ (continuous_apply ab.2).comp (continuous_apply ab.1))

private lemma convexOn_discreteMutualInfo_self {α : Type*} [Fintype α] (p : α → ℝ) :
    ConvexOn ℝ (discreteSelfCouplingSet p) (discreteMutualInfo : (α × α → ℝ) → ℝ) :=
  ⟨convex_discreteSelfCouplingSet p, fun P₁ h₁ P₂ h₂ a b ha hb hab ↦ by
    have hcomb := convex_discreteSelfCouplingSet p h₁ h₂ ha hb hab
    simp only [discreteMutualInfo_def, h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2, hcomb.2.1, hcomb.2.2,
      smul_eq_mul]
    have hsum : a * discreteEntropy P₁ + b * discreteEntropy P₂ ≤
        discreteEntropy (a • P₁ + b • P₂) := by
      rw [discreteEntropy_def, discreteEntropy_def, discreteEntropy_def, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ab _ ↦
        Real.concaveOn_negMulLog.2 (h₁.1.nonneg ab) (h₂.1.nonneg ab) ha hb hab
    linear_combination hsum - (discreteEntropy p + discreteEntropy p) * hab⟩

private lemma diagWeight_mem_discreteSelfCouplingSet {E : Type*} [PseudoMetricSpace E]
    {S : Finset E} [DecidableEq S] {p : S → ℝ} (hp : MeasureTheory.IsWeightVec p) :
    let P_diag : S × S → ℝ := fun ab ↦ if ab.1 = ab.2 then p ab.1 else 0
    P_diag ∈ discreteSelfCouplingSet p ∧ discreteDistSq S P_diag = 0 := by
  intro P_diag
  refine ⟨(isDiscreteCoupling_iff_uncurry_mem_self hp).mp
    (MeasureTheory.isDiscreteCoupling_diag hp.nonneg), ?_⟩
  refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
  by_cases h : a = b
  · subst h; simp
  · simp [P_diag, h]

private lemma mutualInfo_finiteProbMeasure_subtype_self {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {S : Finset E} (hS : Nonempty S) {P : S × S → ℝ}
    (hP : MeasureTheory.IsWeightVec P) :
    InformationTheory.mutualInfo
      (MeasureTheory.finiteProbMeasure (Prod.map (Subtype.val : S → E) (Subtype.val : S → E)) P) =
      ENNReal.ofReal (discreteMutualInfo P) := by
  classical
  let a₀ : S := hS.some
  let invS : E → S := fun e ↦ if h : e ∈ S then ⟨e, h⟩ else a₀
  have hinv : Measurable invS := fun U _ ↦ by
    have hpre : invS ⁻¹' U = (Subtype.val '' U) ∪ (if a₀ ∈ U then (S : Set E)ᶜ else ∅) := by
      ext e; constructor
      · intro he; by_cases hes : e ∈ S
        · exact Or.inl ⟨⟨e, hes⟩, by simpa [invS, hes] using he, rfl⟩
        · exact Or.inr (by simp [show a₀ ∈ U by simpa [invS, hes] using he, hes])
      · rintro (⟨x, hxU, rfl⟩ | hc)
        · simpa [invS, x.2] using hxU
        · split_ifs at hc with ha₀
          · have hes : e ∉ S := hc; simpa [invS, hes] using ha₀
          · exact hc.elim
    rw [hpre]
    refine (S.finite_toSet.subset (by rintro _ ⟨x, _, rfl⟩; exact x.2)).measurableSet.union ?_
    split_ifs <;> [exact S.finite_toSet.measurableSet.compl; exact MeasurableSet.empty]
  let g : S × S → E × E := Prod.map Subtype.val Subtype.val
  have hg : Measurable g := measurable_subtype_coe.prodMap measurable_subtype_coe
  let ρ₀ : Measure (S × S) := MeasureTheory.finiteProbMeasure id P
  have _ : IsProbabilityMeasure ρ₀ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure id hP
  have hmap : MeasureTheory.finiteProbMeasure g P = ρ₀.map g :=
    (MeasureTheory.map_finiteProbMeasure id P hg).symm
  have _ : IsProbabilityMeasure (ρ₀.map g) :=
    hmap ▸ MeasureTheory.isProbabilityMeasure_finiteProbMeasure g hP
  have hback : (ρ₀.map g).map (Prod.map invS invS) = ρ₀ := by
    rw [Measure.map_map (hinv.prodMap hinv) hg,
      show Prod.map invS invS ∘ g = id by ext ⟨a, b⟩ <;> simp [g, invS], Measure.map_id]
  have hle₂ : InformationTheory.mutualInfo ρ₀ ≤ InformationTheory.mutualInfo (ρ₀.map g) := by
    nth_rw 1 [← hback]
    exact InformationTheory.mutualInfo_map_prodMap_le (ρ₀.map g) hinv hinv
  rw [hmap, le_antisymm (InformationTheory.mutualInfo_map_prodMap_le ρ₀
    (measurable_subtype_coe : Measurable (Subtype.val : S → E))
    (measurable_subtype_coe : Measurable (Subtype.val : S → E))) hle₂,
    mutualInfo_finiteProbMeasure_eq_ofReal hP]

private def discreteRateDistortion {E : Type*} [PseudoMetricSpace E] (S : Finset E) (p : S → ℝ)
    (v : ℝ) : ℝ :=
  sInf (discreteMutualInfo '' {P ∈ discreteSelfCouplingSet p | discreteDistSq S P ≤ v})

private lemma exists_minimizer_discreteRateDistortion {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {S : Finset E} {p : S → ℝ}
    (hp : MeasureTheory.IsWeightVec p) {v : ℝ} (hv : 0 ≤ v) :
    let μ : Measure E := MeasureTheory.finiteProbMeasure Subtype.val p
    ∃ P_opt ∈ discreteSelfCouplingSet p, discreteDistSq S P_opt ≤ v ∧
      discreteRateDistortion S p v = discreteMutualInfo P_opt ∧
      (∀ P ∈ discreteSelfCouplingSet p, discreteDistSq S P ≤ v →
        discreteRateDistortion S p v ≤ discreteMutualInfo P) ∧
      (∀ σ : ℝ, σ ^ 2 = v → selfRateDistortion μ σ = discreteRateDistortion S p v) := by
  classical
  intro μ
  have _ : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ hp
  let K : Set (S × S → ℝ) := {P ∈ discreteSelfCouplingSet p | discreteDistSq S P ≤ v}
  have hK_cpct : IsCompact K := (isCompact_discreteSelfCouplingSet hp).inter_right
    (isClosed_le (continuous_discreteDistSq S) continuous_const)
  obtain ⟨hdiag_mem, hdiag_dist⟩ := diagWeight_mem_discreteSelfCouplingSet (S := S) hp
  have hK_ne : K.Nonempty := ⟨_, hdiag_mem, hdiag_dist.trans_le hv⟩
  obtain ⟨P_opt, hP_opt_mem, hP_opt_min⟩ :=
    hK_cpct.exists_isMinOn hK_ne continuous_discreteMutualInfo.continuousOn
  have hsInf : discreteRateDistortion S p v = discreteMutualInfo P_opt := by
    rw [discreteRateDistortion]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨P_opt, hP_opt_mem, rfl⟩)
      (le_csInf (hK_ne.image _) ?_)
    · rintro _ ⟨P, hP, rfl⟩; exact discreteMutualInfo_nonneg hP.1.1
    · rintro _ ⟨P, hP, rfl⟩; exact hP_opt_min hP
  refine ⟨P_opt, hP_opt_mem.1, hP_opt_mem.2, hsInf,
    fun P hP hdist ↦ hsInf ▸ hP_opt_min ⟨hP, hdist⟩, fun σ hσ ↦ ?_⟩
  have h_enn : ennrealSelfRateDistortion μ σ = ENNReal.ofReal (discreteMutualInfo P_opt) := by
    refine le_antisymm ?_ ?_
    · let ρ_opt : Measure (E × E) := MeasureTheory.finiteProbMeasure
        (Prod.map (Subtype.val : S → E) (Subtype.val : S → E)) P_opt
      have hρ_coupl : TauCeti.IsCoupling ρ_opt μ μ := by
        rw [show ρ_opt = MeasureTheory.discreteCouplingMeasure
            (Subtype.val : S → E) (Subtype.val : S → E) (Function.curry P_opt) by
          rw [MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure]; rfl]
        exact MeasureTheory.isCoupling_discreteCouplingMeasure Subtype.val Subtype.val
          (isDiscreteCoupling_curry_self hP_opt_mem.1)
      have hint : Integrable (fun q : E × E ↦ dist q.1 q.2 ^ 2) ρ_opt :=
        MeasureTheory.integrable_finiteProbMeasure _ _ _
      have hdist : ∫ q : E × E, dist q.1 q.2 ^ 2 ∂ρ_opt ≤ σ ^ 2 := by
        rw [MeasureTheory.integral_finiteProbMeasure _ hP_opt_mem.1.1.nonneg]
        simpa [discreteDistSq, hσ] using hP_opt_mem.2
      refine (ennrealSelfRateDistortion_le_of_mem
        (mem_selfCouplingsWithin_iff.mpr ⟨hρ_coupl, hint, hdist⟩)).trans_eq ?_
      exact mutualInfo_finiteProbMeasure_subtype_self hp.nonempty hP_opt_mem.1.1
    · rw [ennrealSelfRateDistortion_def]
      refine le_iInf₂ fun ρ hρ ↦ ?_
      rw [mem_selfCouplingsWithin_iff] at hρ
      obtain ⟨W, hW, hW_eq⟩ := MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq
        Subtype.val Subtype.val hp hp hρ.1
      have hP_mem := (isDiscreteCoupling_iff_uncurry_mem_self hp).mp hW
      have hρ_eq : ρ = MeasureTheory.finiteProbMeasure
          (Prod.map (Subtype.val : S → E) (Subtype.val : S → E)) (Function.uncurry W) := by
        rw [← hW_eq, MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure]; rfl
      have hP_dist : discreteDistSq S (Function.uncurry W) ≤ v := by
        have h := hρ.2.2
        rw [hρ_eq, MeasureTheory.integral_finiteProbMeasure _ hP_mem.1.nonneg, hσ] at h
        exact h
      rw [hρ_eq, mutualInfo_finiteProbMeasure_subtype_self hp.nonempty hP_mem.1]
      exact ENNReal.ofReal_le_ofReal (hP_opt_min ⟨hP_mem, hP_dist⟩)
  rw [selfRateDistortion_def, h_enn,
    ENNReal.toReal_ofReal (discreteMutualInfo_nonneg hP_opt_mem.1.1), hsInf]

private lemma continuousOn_selfRateDistortion_of_isRationalMeasure {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsRationalMeasure μ) :
    ContinuousOn (selfRateDistortion μ) (Set.Ioi 0) := by
  classical
  obtain ⟨_, hN⟩ := isRationalMeasure_iff.mp hμ
  let S : Finset E := hN.finite_atoms.toFinset
  have hS : μ (S : Set E)ᶜ = 0 :=
    hN.compl_eq_zero_of_atoms_subset fun z hz ↦ hN.finite_atoms.mem_toFinset.mpr hz
  obtain ⟨hp_int, hμ_eq⟩ := hN.isIntMultiplePMF_of_compl_eq_zero hS
  let p : S → ℝ := fun a ↦ μ.real {a.1}
  have hp : MeasureTheory.IsWeightVec p := hp_int.isWeightVec
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (discreteRateDistortion S p) := by
    refine ⟨convex_Ici 0, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
    obtain ⟨P₁, hP₁_mem, hP₁_dist, hP₁_eq, _⟩ :=
      exists_minimizer_discreteRateDistortion hp (Set.mem_Ici.mp hv₁)
    obtain ⟨P₂, hP₂_mem, hP₂_dist, hP₂_eq, _⟩ :=
      exists_minimizer_discreteRateDistortion hp (Set.mem_Ici.mp hv₂)
    have hcomb_mem := convex_discreteSelfCouplingSet p hP₁_mem hP₂_mem ha hb hab
    have hcomb_dist : discreteDistSq S (a • P₁ + b • P₂) ≤ a * v₁ + b * v₂ := by
      rw [discreteDistSq_add_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left hP₁_dist ha)
        (mul_le_mul_of_nonneg_left hP₂_dist hb)
    have hv_nn : 0 ≤ a * v₁ + b * v₂ := add_nonneg (mul_nonneg ha hv₁) (mul_nonneg hb hv₂)
    obtain ⟨_, _, _, _, hmin, _⟩ := exists_minimizer_discreteRateDistortion hp hv_nn
    have hmi_conv := (convexOn_discreteMutualInfo_self p).2 hP₁_mem hP₂_mem ha hb hab
    simp only [smul_eq_mul] at hmi_conv ⊢
    exact (hmin _ hcomb_mem hcomb_dist).trans (hmi_conv.trans_eq (by rw [hP₁_eq, hP₂_eq]))
  have hcont_Ioi : ContinuousOn (discreteRateDistortion S p) (Set.Ioi (0 : ℝ)) :=
    (hconv.subset Set.Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))).continuousOn isOpen_Ioi
  have hsq_cont : ContinuousOn (fun σ : ℝ ↦ discreteRateDistortion S p (σ ^ 2)) (Set.Ioi 0) :=
    hcont_Ioi.comp (continuous_pow 2).continuousOn fun σ (hσ : 0 < σ) ↦ sq_pos_of_pos hσ
  refine hsq_cont.congr fun σ _ ↦ ?_
  obtain ⟨_, _, _, _, _, hσ_eq⟩ := exists_minimizer_discreteRateDistortion hp (sq_nonneg σ)
  rw [hμ_eq]
  exact hσ_eq σ rfl

end RationalSelfRateDistortion

section EmpiricalBallConcentration

/-- Pointwise empirical-ball min integrand
`\min_{j} \sqrt{\frac{1}{N} \ln(1 / \mu_N(B(\omega_j, \sqrt{N}\sigma)))}` in `ℝ≥0∞`. -/
def empiricalBallMin {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (N L : ℕ) [Nonempty (Fin L)] (ω : Fin L → (Fin N → E)) (σ : ℝ) :
    ℝ≥0∞ :=
  let F := PiLp 2 (fun _ : Fin N ↦ E)
  let μ_N : Measure F := MeasureTheory.uniformProbMeasure (fun j : Fin L ↦ WithLp.toLp 2 (ω j))
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin L ↦
    ENNReal.ofReal (Real.sqrt ((1 / (N : ℝ)) *
      Real.log (1 / (μ_N (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ))).toReal)))

/-- Definitional unfolding of `empiricalBallMin`. -/
theorem empiricalBallMin_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (N L : ℕ) [Nonempty (Fin L)] (ω : Fin L → (Fin N → E)) (σ : ℝ) :
    empiricalBallMin N L ω σ =
      let F := PiLp 2 (fun _ : Fin N ↦ E)
      let μ_N : Measure F := MeasureTheory.uniformProbMeasure (fun j : Fin L ↦ WithLp.toLp 2 (ω j))
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin L ↦
        ENNReal.ofReal (Real.sqrt ((1 / (N : ℝ)) *
          Real.log (1 / (μ_N (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ))).toReal))) := by
  rfl

/-- Expected value of `empiricalBallMin` over `L = ⌊exp(N R)⌋` i.i.d. uniform draws from
`uniformTypeClassMeasure N μ`. -/
def avgEmpiricalBallMin {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (σ : ℝ) : ℝ≥0∞ :=
  let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
  have _ : Nonempty (Fin L) := ⟨⟨0, floor_exp_mul_pos hR⟩⟩
  ∫⁻ ω : Fin L → (Fin N → E), empiricalBallMin N L ω σ
    ∂(Measure.pi fun _ : Fin L ↦ uniformTypeClassMeasure N μ)

/-- Definitional unfolding of `avgEmpiricalBallMin`. -/
theorem avgEmpiricalBallMin_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (σ : ℝ) :
    avgEmpiricalBallMin μ R hR N σ =
      let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
      have _ : Nonempty (Fin L) := ⟨⟨0, floor_exp_mul_pos hR⟩⟩
      ∫⁻ ω : Fin L → (Fin N → E), empiricalBallMin N L ω σ
        ∂(Measure.pi fun _ : Fin L ↦ uniformTypeClassMeasure N μ) := by
  rfl

/-- Extension of `avgEmpiricalBallMin` to `ℝ` taking value `⊤` for `σ ≤ 0` so antitonicity gives
global measurability on `ℝ`. -/
def avgEmpiricalBallMinPos {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (σ : ℝ) : ℝ≥0∞ :=
  if 0 < σ then avgEmpiricalBallMin μ R hR N σ else ⊤

/-- Definitional unfolding of `avgEmpiricalBallMinPos`. -/
theorem avgEmpiricalBallMinPos_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (σ : ℝ) :
    avgEmpiricalBallMinPos μ R hR N σ =
      if 0 < σ then avgEmpiricalBallMin μ R hR N σ else ⊤ := by
  rfl

private lemma uniformProbMeasure_toLp_ball_toReal_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N L : ℕ} (hN : 0 < N) [Nonempty (Fin L)] (ω : Fin L → (Fin N → E)) (j : Fin L)
    {σ : ℝ} (hσ : 0 < σ) :
    0 < (MeasureTheory.uniformProbMeasure (fun k : Fin L ↦ WithLp.toLp 2 (ω k))
      (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ))).toReal := by
  classical
  let μ_N := MeasureTheory.uniformProbMeasure (fun k : Fin L ↦ WithLp.toLp 2 (ω k))
  have _ := MeasureTheory.isProbabilityMeasure_uniformProbMeasure
    (fun k : Fin L ↦ WithLp.toLp 2 (ω k))
  have hsing : μ_N {WithLp.toLp 2 (ω j)} ≠ 0 := by
    dsimp only [μ_N]
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    intro h0
    have hterm := Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
    simp only [Set.indicator_singleton, Pi.single_eq_same, Pi.one_apply, mul_one,
      ENNReal.ofReal_eq_zero, inv_nonpos, Fintype.card_fin] at hterm
    linarith [show (0 : ℝ) < L from Nat.cast_pos.mpr (Fin.pos (Classical.arbitrary (Fin L)))]
  have hm_pos : 0 < μ_N (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ)) :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr hsing) (measure_mono (Set.singleton_subset_iff.mpr
      (Metric.mem_ball_self (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)) hσ))))
  exact ENNReal.toReal_pos hm_pos.ne' (measure_ne_top μ_N _)

private lemma antitoneOn_empiricalBallMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (N L : ℕ) [Nonempty (Fin L)] (ω : Fin L → (Fin N → E)) :
    AntitoneOn (empiricalBallMin N L ω) (Set.Ioi 0) := fun σ₁ hσ₁ σ₂ _ hle ↦ by
  rw [empiricalBallMin_def, empiricalBallMin_def]
  refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
    (Finset.inf'_le _ (Finset.mem_univ j)).trans ?_
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
  · simp
  · let μ_N := MeasureTheory.uniformProbMeasure (fun k : Fin L ↦ WithLp.toLp 2 (ω k))
    have _ := MeasureTheory.isProbabilityMeasure_uniformProbMeasure
      (fun k : Fin L ↦ WithLp.toLp 2 (ω k))
    have hr₁ := uniformProbMeasure_toLp_ball_toReal_pos hN_pos ω j (Set.mem_Ioi.mp hσ₁)
    have hr₁₂ : (μ_N (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ₁))).toReal ≤
        (μ_N (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ₂))).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ_N _) (measure_mono (Metric.ball_subset_ball
        (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg N))))
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Real.log_le_log (one_div_pos.mpr (hr₁.trans_le hr₁₂))
        (one_div_le_one_div_of_le hr₁ hr₁₂)) (by positivity)))

/-- Measurability of `empiricalBallMin N L ω` on `(0, ∞)`. -/
theorem aemeasurable_empiricalBallMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (N L : ℕ) [Nonempty (Fin L)] (ω : Fin L → (Fin N → E)) :
    AEMeasurable (empiricalBallMin N L ω) (volume.restrict (Set.Ioi 0)) := by
  let g : ℝ → ℝ≥0∞ := fun σ ↦ if 0 < σ then empiricalBallMin N L ω σ else ⊤
  have hg_anti : Antitone g := fun σ₁ σ₂ hle ↦ by
    by_cases h1 : 0 < σ₁ <;> by_cases h2 : 0 < σ₂
    · simp only [g, h1, h2, ↓reduceIte]; exact antitoneOn_empiricalBallMin N L ω h1 h2 hle
    · exact False.elim (h2 (lt_of_lt_of_le h1 hle))
    · simp [g, h1, h2]
    · simp [g, h1, h2]
  exact hg_anti.measurable.aemeasurable.congr
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ; simp [g, Set.mem_Ioi.mp hσ])

/-- Measurability of `avgEmpiricalBallMinPos μ R hR N` on `ℝ`. -/
theorem measurable_avgEmpiricalBallMinPos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (R : ℝ) (hR : 0 ≤ R) (N : ℕ) :
    Measurable (avgEmpiricalBallMinPos μ R hR N) := by
  have _ : Nonempty (Fin (Nat.floor (Real.exp ((N : ℝ) * R)))) := ⟨⟨0, floor_exp_mul_pos hR⟩⟩
  refine Antitone.measurable fun σ₁ σ₂ hle ↦ ?_
  by_cases h1 : 0 < σ₁ <;> by_cases h2 : 0 < σ₂
  · simp only [avgEmpiricalBallMinPos_def, h1, h2, ↓reduceIte, avgEmpiricalBallMin_def]
    exact lintegral_mono fun ω ↦ antitoneOn_empiricalBallMin N _ ω h1 h2 hle
  · exact False.elim (h2 (lt_of_lt_of_le h1 hle))
  · simp [avgEmpiricalBallMinPos_def, h1, h2]
  · simp [avgEmpiricalBallMinPos_def, h1, h2]

/-- Every coordinate of a sequence in `measureTypeClassFinset N μ` lies in any full-measure finset
`S`. -/
theorem mem_measureTypeClassFinset_mem_support {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {N : ℕ} {μ : Measure E} (hN : IsIntMultipleMeasure N μ)
    {S : Finset E} (hS : μ (S : Set E)ᶜ = 0) {z : Fin N → E}
    (hz : z ∈ measureTypeClassFinset N μ) (i : Fin N) : z i ∈ S := by
  classical
  by_contra hnot
  have hm0 : MeasureTheory.uniformProbMeasure z {z i} = 0 :=
    ((mem_measureTypeClassFinset_iff hN).mp hz).symm ▸
      measure_mono_null (Set.singleton_subset_iff.mpr hnot) hS
  rw [MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass] at hm0
  have hterm := Finset.sum_eq_zero_iff.mp hm0 i (Finset.mem_univ i)
  simp only [Set.indicator_singleton, Pi.single_eq_same, Pi.one_apply, mul_one,
    ENNReal.ofReal_eq_zero, inv_nonpos, Fintype.card_fin] at hterm
  linarith [show (0 : ℝ) < N from Nat.cast_pos.mpr hN.pos]

private lemma isProbMeasureOnFinset_uniformToLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N L : ℕ} [Nonempty (Fin L)] [DecidableEq (PiLp 2 (fun _ : Fin N ↦ E))]
    (ω : Fin L → (Fin N → E)) :
    IsProbMeasureOnFinset (Finset.univ.image (fun j : Fin L ↦ WithLp.toLp 2 (ω j)))
      (MeasureTheory.uniformProbMeasure (fun j : Fin L ↦ WithLp.toLp 2 (ω j))) := by
  refine (isProbMeasureOnFinset_iff _ _).mpr
    ⟨MeasureTheory.isProbabilityMeasure_uniformProbMeasure _, ?_⟩
  rw [MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Fintype.card_fin]
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin L)), ENNReal.ofReal ((L : ℝ)⁻¹) *
      (Finset.univ.image (fun k : Fin L ↦ WithLp.toLp 2 (ω k)) : Set
        (PiLp 2 (fun _ : Fin N ↦ E))).indicator 1 (WithLp.toLp 2 (ω j)) =
      ENNReal.ofReal ((L : ℝ)⁻¹) := fun j _ ↦ by
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
      Pi.one_apply, mul_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L),
    mul_inv_cancel₀ (Nat.cast_pos.mpr (Fin.pos (Classical.arbitrary (Fin L)))).ne',
    ENNReal.ofReal_one]

/-- Finiteness and `majorizingDelta2 A / N` upper bound for the integral of `empiricalBallMin`. -/
theorem setLIntegral_empiricalBallMin_lt_top_and_le {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N L : ℕ} (hN : 0 < N) [Nonempty (Fin L)] (ω : Fin L → (Fin N → E)) :
    let F := PiLp 2 (fun _ : Fin N ↦ E)
    let A : Finset F := by classical exact Finset.univ.image (fun j : Fin L ↦ WithLp.toLp 2 (ω j))
    (∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L ω σ) ≠ ⊤ ∧
      (∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L ω σ).toReal ≤
        majorizingDelta2 A / (N : ℝ) := by
  classical
  let F := PiLp 2 (fun _ : Fin N ↦ E)
  let A : Finset F := Finset.univ.image (fun j : Fin L ↦ WithLp.toLp 2 (ω j))
  have hA : A.Nonempty := Finset.univ_nonempty.image _
  let μ_N : Measure F := MeasureTheory.uniformProbMeasure (fun j : Fin L ↦ WithLp.toLp 2 (ω j))
  have hμ_N : IsProbMeasureOnFinset A μ_N := isProbMeasureOnFinset_uniformToLp ω
  have heq : ∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L ω σ =
      ∫⁻ σ in Set.Ioi (0 : ℝ), A.inf' hA fun t ↦ ENNReal.ofReal (Real.sqrt ((1 / (N : ℝ)) *
        Real.log (1 / (μ_N (Metric.ball t (Real.sqrt N * σ))).toReal))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ by
      rw [empiricalBallMin_def]
      refine le_antisymm (Finset.le_inf' hA _ fun t ht ↦ ?_) (Finset.le_inf' Finset.univ_nonempty _
        fun j _ ↦ Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.inf'_le _ (Finset.mem_univ j)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hle_delta :
      ENNReal.ofReal (N : ℝ) * (∫⁻ σ in Set.Ioi (0 : ℝ), empiricalBallMin N L ω σ) ≤
        ennrealMajorizingDelta2 A := by
    rw [heq]
    refine le_trans ?_ (lintegral_inf'_le_ennrealMajorizingDelta2 hA hμ_N)
    rw [setLIntegral_inf'_sqrt_log_ball_rescale hA μ_N hN,
      show ENNReal.ofReal (N : ℝ) = ENNReal.ofReal (Real.sqrt N) * ENNReal.ofReal (Real.sqrt N) by
        rw [← ENNReal.ofReal_mul hsqrt_pos.le, Real.mul_self_sqrt hN_pos.le],
      mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun σ ↦ Finset.le_inf' hA _ fun t ht ↦ ?_)
      bot_le
    refine (mul_le_mul_of_nonneg_left (Finset.inf'_le _ ht) bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul hsqrt_pos.le, ← Real.sqrt_mul hN_pos.le, mul_left_comm,
      ← Real.mul_self_sqrt hN_pos.le]
    congr 2; field_simp [hsqrt_pos.ne']
  refine ⟨fun htop ↦ ?_, heq ▸ toReal_setLIntegral_inf'_sqrt_div_log_ball_le_div_majorizingDelta2
    hA hμ_N hN⟩
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hN_pos).ne'] at hle_delta
  exact ennrealMajorizingDelta2_ne_top A (top_le_iff.mp hle_delta)

private lemma sum_comp_eq_sum_empCount_self {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (z : Fin N → α) (f : α → ℝ) :
    ∑ i : Fin N, f (z i) = ∑ a : α, (empCount z a : ℝ) * f a := by
  rw [← Finset.sum_fiberwise Finset.univ z (fun i ↦ f (z i))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
    nsmul_eq_mul, empCount_def]

private lemma discreteDistSq_empWeight_eq {E : Type*} [NormedAddCommGroup E]
    {S : Finset E} [DecidableEq S] {N : ℕ} (hN : 0 < N) (x y : Fin N → S) :
    (N : ℝ) * discreteDistSq S (empWeight (fun i ↦ (x i, y i))) =
      dist (WithLp.toLp 2 fun i : Fin N ↦ (x i).1)
        (WithLp.toLp 2 fun i : Fin N ↦ (y i).1) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [PiLp.dist_sq_eq_of_L2]
  simp only [discreteDistSq, Finset.mul_sum]
  rw [show (∑ i : Fin N, dist (x i).1 (y i).1 ^ 2) =
      ∑ i : Fin N, (fun ab : S × S ↦ dist ab.1.1 ab.2.1 ^ 2) (x i, y i) from rfl,
    sum_comp_eq_sum_empCount_self (fun i ↦ (x i, y i)) (fun ab : S × S ↦ dist ab.1.1 ab.2.1 ^ 2)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [empWeight_def, ← mul_assoc, mul_div_cancel₀ _ hN0]

private def ballSet {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (t : Fin N → E) (σ : ℝ) : Set (Fin N → E) :=
  {z | dist (WithLp.toLp 2 z) (WithLp.toLp 2 t) < Real.sqrt N * σ}

private lemma measurableSet_ballSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (t : Fin N → E) (σ : ℝ) :
    MeasurableSet (ballSet t σ) :=
  (WithLp.measurable_toLp 2 (Fin N → E)) measurableSet_ball

private lemma uniformProbMeasure_toLp_ball_toReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N L : ℕ} (ω : Fin L → (Fin N → E)) (j : Fin L) (σ : ℝ) :
    (MeasureTheory.uniformProbMeasure (fun k : Fin L ↦ WithLp.toLp 2 (ω k))
      (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ))).toReal =
      (L : ℝ)⁻¹ * piHitCount L (ballSet (ω j) σ) ω := by
  classical
  rw [MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply _ _ measurableSet_ball, Fintype.card_fin,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [Set.indicator_apply]; split_ifs <;> simp), piHitCount_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  by_cases hk : ω k ∈ ballSet (ω j) σ
  · simp [Set.indicator_of_mem (show WithLp.toLp 2 (ω k) ∈ Metric.ball _ _ from hk),
      Set.indicator_of_mem hk]
  · simp [Set.indicator_of_notMem (show WithLp.toLp 2 (ω k) ∉ Metric.ball _ _ from hk),
      Set.indicator_of_notMem hk]

private def ballProb {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (N : ℕ) (μ : Measure E) (t : Fin N → E) (σ : ℝ) : ℝ :=
  (uniformTypeClassMeasure N μ).real (ballSet t σ)

private lemma ballProb_eq_card_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} {μ : Measure E} (hN : IsIntMultipleMeasure N μ) (t : Fin N → E) (σ : ℝ)
    [DecidablePred (fun z : Fin N → E ↦ z ∈ ballSet t σ)] :
    ballProb N μ t σ =
      (((measureTypeClassFinset N μ).filter (· ∈ ballSet t σ)).card : ℝ) /
        ((measureTypeClassFinset N μ).card : ℝ) := by
  classical
  have _ := isProbabilityMeasure_uniformTypeClassMeasure hN
  dsimp only [ballProb]
  rw [measureReal_def, uniformTypeClassMeasure_def, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply _ _ (measurableSet_ballSet t σ),
    Finset.sum_coe_sort (measureTypeClassFinset N μ) (fun z ↦
      ENNReal.ofReal ((Fintype.card (measureTypeClassFinset N μ) : ℝ)⁻¹) *
        (ballSet t σ).indicator 1 z), ← Finset.mul_sum, Fintype.card_coe]
  have hsum : (∑ z ∈ measureTypeClassFinset N μ,
      (ballSet t σ).indicator (1 : (Fin N → E) → ℝ≥0∞) z) =
      ENNReal.ofReal (((measureTypeClassFinset N μ).filter (· ∈ ballSet t σ)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z ∈ ballSet t σ <;> simp [hz]
  have hnn : 0 ≤ ((measureTypeClassFinset N μ).card : ℝ)⁻¹ *
      (((measureTypeClassFinset N μ).filter (· ∈ ballSet t σ)).card : ℝ) := by positivity
  rw [hsum, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal hnn, mul_comm,
    div_eq_mul_inv]

private lemma ballProb_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} {μ : Measure E}
    (hN : IsIntMultipleMeasure N μ) {S : Finset E} (hS : μ (S : Set E)ᶜ = 0)
    {t : Fin N → E} (ht : t ∈ measureTypeClassFinset N μ) (σ : ℝ) :
    ballProb N μ t σ ≤
      ((N : ℝ) + 1) ^ ((S.card : ℝ) * (S.card : ℝ) + (S.card : ℝ)) *
        Real.exp (-(N : ℝ) * selfRateDistortion μ σ) := by
  classical
  obtain ⟨hp_int, hμ_eq⟩ := hN.isIntMultiplePMF_of_compl_eq_zero hS
  let p : S → ℝ := fun a ↦ μ.real {a.1}
  have h_eq_map := measureTypeClassFinset_eq_map_of_compl_eq_zero hN hS
  obtain ⟨x, hx, hx_eq⟩ := Finset.mem_map.mp (h_eq_map ▸ ht : t ∈ (seqTypeClass N p).map
    ⟨fun u i ↦ (u i).1, fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)⟩)
  change (fun i ↦ (x i).1) = t at hx_eq
  let T_types : Finset (S × S → ℝ) := (empTypesFinset (α := S × S) N).filter fun Q ↦
    marginalFst Q = p ∧ marginalSnd Q = p ∧ discreteDistSq S Q ≤ σ ^ 2
  let a₀ : S := x ⟨0, hN.pos⟩
  let lift : (Fin N → E) → (Fin N → S) := fun z i ↦ if h : z i ∈ S then ⟨z i, h⟩ else a₀
  have hcard_le :
      (((measureTypeClassFinset N μ).filter (· ∈ ballSet t σ)).card : ℝ) ≤
        ∑ Q ∈ T_types, ((condSeqTypeClass N Q x).card : ℝ) := by
    have hbu : (T_types.biUnion fun Q ↦ condSeqTypeClass N Q x).card ≤
        ∑ Q ∈ T_types, (condSeqTypeClass N Q x).card := Finset.card_biUnion_le
    rw [← Nat.cast_sum]
    refine (Nat.cast_le (α := ℝ)).mpr (le_trans ?_ hbu)
    exact Finset.card_le_card_of_injOn lift
      (fun z hz ↦ by
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have hlift_eq : (fun i ↦ (lift z i).1) = z := funext fun i ↦ by
          simp [lift, mem_measureTypeClassFinset_mem_support hN hS hz1 i]
        obtain ⟨u, hu, hu_eq⟩ := Finset.mem_map.mp (h_eq_map ▸ hz1 : z ∈ (seqTypeClass N p).map
          ⟨fun u i ↦ (u i).1, fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)⟩)
        have hy : lift z ∈ seqTypeClass N p := by
          rwa [show lift z = u from funext fun i ↦ Subtype.ext
            ((congrFun hlift_eq i).trans (congrFun hu_eq.symm i))]
        let Q := empWeight (fun i : Fin N ↦ (x i, lift z i))
        have hQ_dist : discreteDistSq S Q ≤ σ ^ 2 := by
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
          have hsq : dist (WithLp.toLp 2 fun i : Fin N ↦ (x i).1)
              (WithLp.toLp 2 fun i : Fin N ↦ (lift z i).1) ^ 2 < (Real.sqrt N * σ) ^ 2 := by
            rw [dist_comm]
            exact pow_lt_pow_left₀ (by simpa only [ballSet, Set.mem_ofPred_eq, hx_eq, hlift_eq]
              using hz2) dist_nonneg two_ne_zero
          rw [← discreteDistSq_empWeight_eq hN.pos x (lift z), mul_pow, Real.sq_sqrt hN_pos.le]
            at hsq
          exact (lt_of_mul_lt_mul_left hsq hN_pos.le).le
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨Q, Finset.mem_filter.mpr
          ⟨(mem_empTypesFinset_iff hN.pos).mpr (isIntMultiplePMF_empWeight hN.pos _),
            funext fun a ↦
              (marginalFst_empWeight x (lift z) a).trans ((mem_seqTypeClass_iff.mp hx) a),
            funext fun b ↦
              (marginalSnd_empWeight x (lift z) b).trans ((mem_seqTypeClass_iff.mp hy) b),
            hQ_dist⟩, mem_condSeqTypeClass_iff.mpr fun _ ↦ rfl⟩))
      (fun z₁ hz₁ z₂ hz₂ h12 ↦ funext fun i ↦ by
        have h1 := mem_measureTypeClassFinset_mem_support hN hS
          (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).1 i
        have h2 := mem_measureTypeClassFinset_mem_support hN hS
          (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).1 i
        simpa [lift, h1, h2] using congrArg Subtype.val (congrFun h12 i))
  have hseq_pos : (0 : ℝ) < (seqTypeClass N p).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
  have hterm : ∀ Q ∈ T_types,
      ((condSeqTypeClass N Q x).card : ℝ) / ((seqTypeClass N p).card : ℝ) ≤
        ((N : ℝ) + 1) ^ (S.card : ℝ) * Real.exp (-(N : ℝ) * selfRateDistortion μ σ) :=
    fun Q hQ ↦ by
      have hQ' := Finset.mem_filter.mp hQ
      have hQ_int : IsIntMultiplePMF N Q := (mem_empTypesFinset_iff hN.pos).mp hQ'.1
      have hcb := (card_condSeqTypeClass_div_card_seqTypeClass_bounds hQ_int
        (hQ'.2.1.symm ▸ hx : x ∈ seqTypeClass N (marginalFst Q))).2.2
      rw [hQ'.2.2.1] at hcb; simp only [Fintype.card_coe] at hcb
      obtain ⟨_, _, _, _, hmin, hσ_eq⟩ :=
        exists_minimizer_discreteRateDistortion hp_int.isWeightVec (sq_nonneg σ)
      have hrate_le : selfRateDistortion μ σ ≤ discreteMutualInfo Q := by
        rw [hμ_eq, hσ_eq σ rfl]; exact hmin Q ⟨hQ_int.isWeightVec, hQ'.2.1, hQ'.2.2.1⟩ hQ'.2.2.2
      refine hcb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hT_card : (T_types.card : ℝ) ≤ ((N : ℝ) + 1) ^ ((S.card : ℝ) * (S.card : ℝ)) := by
    have h3 : (T_types.card : ℝ) ≤ ((N : ℝ) + 1) ^ (Fintype.card (S × S) : ℕ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_empTypesFinset_le_pow hN.pos)
    exact h3.trans_eq (by rw [← Real.rpow_natCast, Fintype.card_prod, Fintype.card_coe S,
      Nat.cast_mul])
  rw [ballProb_eq_card_div hN t σ,
    show (measureTypeClassFinset N μ).card = (seqTypeClass N p).card by
      rw [h_eq_map, Finset.card_map]]
  calc (((measureTypeClassFinset N μ).filter (· ∈ ballSet t σ)).card : ℝ) /
          ((seqTypeClass N p).card : ℝ)
      ≤ (∑ Q ∈ T_types, ((condSeqTypeClass N Q x).card : ℝ)) / ((seqTypeClass N p).card : ℝ) :=
        div_le_div_of_nonneg_right hcard_le hseq_pos.le
    _ = ∑ Q ∈ T_types, ((condSeqTypeClass N Q x).card : ℝ) / ((seqTypeClass N p).card : ℝ) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _Q ∈ T_types, ((N : ℝ) + 1) ^ (S.card : ℝ) *
          Real.exp (-(N : ℝ) * selfRateDistortion μ σ) := Finset.sum_le_sum hterm
    _ = (T_types.card : ℝ) * (((N : ℝ) + 1) ^ (S.card : ℝ) *
          Real.exp (-(N : ℝ) * selfRateDistortion μ σ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) ^ ((S.card : ℝ) * (S.card : ℝ)) * (((N : ℝ) + 1) ^ (S.card : ℝ) *
          Real.exp (-(N : ℝ) * selfRateDistortion μ σ)) :=
        mul_le_mul_of_nonneg_right hT_card (by positivity)
    _ = ((N : ℝ) + 1) ^ ((S.card : ℝ) * (S.card : ℝ) + (S.card : ℝ)) *
          Real.exp (-(N : ℝ) * selfRateDistortion μ σ) := by
        rw [← mul_assoc, ← Real.rpow_add (by positivity)]

private lemma le_ballProb_of_approx {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} {μ : Measure E}
    (hN : IsIntMultipleMeasure N μ) {S : Finset E} (hS : μ (S : Set E)ᶜ = 0)
    {σ' σ M_rate : ℝ} (hσ : 0 < σ)
    {P_opt : S × S → ℝ} (hP_mem : P_opt ∈ discreteSelfCouplingSet (fun a : S ↦ μ.real {a.1}))
    (hP_dist : discreteDistSq S P_opt ≤ σ' ^ 2)
    (h_gap : ∑ ab : S × S, dist ab.1.1 ab.2.1 ^ 2 < (N : ℝ) * (σ ^ 2 - σ' ^ 2))
    (hmi_le : ∀ Q : S × S → ℝ,
      (∀ ab, |Q ab - P_opt ab| ≤ 1 / (N : ℝ)) → discreteMutualInfo Q ≤ M_rate)
    {t : Fin N → E} (ht : t ∈ measureTypeClassFinset N μ) :
    ((N : ℝ) + 1) ^ (-((S.card : ℝ) * (S.card : ℝ))) * Real.exp (-(N : ℝ) * M_rate) ≤
      ballProb N μ t σ := by
  classical
  obtain ⟨hp_int, _⟩ := hN.isIntMultiplePMF_of_compl_eq_zero hS
  let p : S → ℝ := fun a ↦ μ.real {a.1}
  have h_eq_map := measureTypeClassFinset_eq_map_of_compl_eq_zero hN hS
  obtain ⟨x, hx, hx_eq⟩ := Finset.mem_map.mp (h_eq_map ▸ ht : t ∈ (seqTypeClass N p).map
    ⟨fun u i ↦ (u i).1, fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)⟩)
  change (fun i ↦ (x i).1) = t at hx_eq
  obtain ⟨Q, hQ_int, hQ_fst, hQ_snd, hQ_close⟩ := exists_intMultiplePMF_approx_le
    hP_mem.1 (hP_mem.2.1.symm ▸ hp_int) (hP_mem.2.2.symm ▸ hp_int)
  rw [hP_mem.2.1] at hQ_fst; rw [hP_mem.2.2] at hQ_snd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
  have hQ_dist_lt : discreteDistSq S Q < σ ^ 2 := by
    have hdiff : discreteDistSq S Q - discreteDistSq S P_opt ≤
        (N : ℝ)⁻¹ * ∑ ab : S × S, dist ab.1.1 ab.2.1 ^ 2 := by
      rw [discreteDistSq, discreteDistSq, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun ab _ ↦ ?_
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [one_div] using (abs_le.mp (hQ_close ab)).2) (sq_nonneg _)
    have hstep : (N : ℝ)⁻¹ * ∑ ab : S × S, dist ab.1.1 ab.2.1 ^ 2 < σ ^ 2 - σ' ^ 2 :=
      (inv_mul_lt_iff₀ hN_pos).mpr h_gap
    linarith
  have hcard_le : ((condSeqTypeClass N Q x).card : ℝ) ≤
      (((measureTypeClassFinset N μ).filter (· ∈ ballSet t σ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun (y : Fin N → S) i ↦ (y i).1)
      (fun y hy ↦ by
        have hy_seq : y ∈ seqTypeClass N p := by
          dsimp only [p]; rw [← hQ_snd]
          exact mem_seqTypeClass_of_mem_condSeqTypeClass (Finset.mem_coe.mp hy)
        have hzm : (fun i ↦ (y i).1) ∈ measureTypeClassFinset N μ :=
          h_eq_map ▸ Finset.mem_map.mpr ⟨y, hy_seq, rfl⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hzm, ?_⟩)
        have hdsq : dist (WithLp.toLp 2 fun i : Fin N ↦ (y i).1)
            (WithLp.toLp 2 fun i : Fin N ↦ (x i).1) ^ 2 < (Real.sqrt N * σ) ^ 2 := by
          rw [dist_comm, ← discreteDistSq_empWeight_eq hN.pos x y,
            funext (mem_condSeqTypeClass_iff.mp (Finset.mem_coe.mp hy)), mul_pow,
            Real.sq_sqrt hN_pos.le]
          exact mul_lt_mul_of_pos_left hQ_dist_lt hN_pos
        change dist (WithLp.toLp 2 fun i : Fin N ↦ (y i).1) (WithLp.toLp 2 t) < Real.sqrt N * σ
        rw [← hx_eq]
        by_contra! hge
        exact hdsq.not_ge (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg N) hσ.le) hge 2))
      (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i))
  have hcb := (card_condSeqTypeClass_div_card_seqTypeClass_bounds hQ_int
    (hQ_fst.symm ▸ hx : x ∈ seqTypeClass N (marginalFst Q))).2.1
  rw [hQ_snd] at hcb; simp only [Fintype.card_coe] at hcb
  have hmiQ := hmi_le Q hQ_close
  have hrate : Real.exp (-(N : ℝ) * M_rate) ≤ Real.exp (-(N : ℝ) * discreteMutualInfo Q) :=
    Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  rw [ballProb_eq_card_div hN t σ,
    show (measureTypeClassFinset N μ).card = (seqTypeClass N p).card by
      rw [h_eq_map, Finset.card_map]]
  exact ((mul_le_mul_of_nonneg_left hrate (by positivity)).trans hcb).trans
    (div_le_div_of_nonneg_right hcard_le (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)).le)

private lemma exp_neg_mul_three_fourths_rpow {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) * (Real.exp 1 * x / (2 * x)) ^ (2 * x) ≤ (3 / 4 : ℝ) ^ x := by
  have hratio : Real.exp 1 * x / (2 * x) = Real.exp 1 / 2 := by field_simp [hx.ne']
  rw [hratio, Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog : -x + Real.log (Real.exp 1 / 2) * (2 * x) = x * Real.log (Real.exp 1 / 4) := by
    rw [Real.log_div (Real.exp_ne_zero 1) two_ne_zero, Real.log_exp,
      Real.log_div (Real.exp_ne_zero 1) four_ne_zero, Real.log_exp,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hlog, mul_comm (Real.log (3 / 4)) x]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (by linarith [Real.exp_one_lt_d9])) hx.le

private lemma eventually_linear_le_half_inv_pow_exp (k K : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ N : ℕ in atTop,
      (k : ℝ) * (N : ℝ) ≤
        (1 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-(K : ℝ)) * Real.exp ((N : ℝ) * c₀) := by
  let C : ℝ := ((2 : ℝ) ^ (-(K : ℝ))) * c₀ ^ (K + 2) / (2 * ((K + 2).factorial : ℝ))
  have hC : 0 < C := by positivity
  rw [eventually_atTop]
  refine ⟨Nat.ceil ((k : ℝ) / C) + 1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN_ge : (k : ℝ) / C ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((k : ℝ) / C) ≤ N))
  have hpow_ge : (2 : ℝ) ^ (-(K : ℝ)) * (N : ℝ) ^ (-(K : ℝ)) ≤ ((N : ℝ) + 1) ^ (-(K : ℝ)) := by
    rw [← Real.mul_rpow zero_le_two hN_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (neg_nonpos.mpr (Nat.cast_nonneg K))
  have hpow_id : (N : ℝ) ^ (-(K : ℝ)) * (N : ℝ) ^ (K + 2) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (N : ℝ) (K + 2), ← Real.rpow_add hN_pos]
    push_cast; rw [neg_add_cancel_left, Real.rpow_two]
  calc (k : ℝ) * (N : ℝ) = (C * ((k : ℝ) / C)) * (N : ℝ) := by field_simp [hC.ne']
    _ ≤ C * (N : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hN_ge hC.le, hN_pos]
    _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(K : ℝ)) * (N : ℝ) ^ (-(K : ℝ))) *
          (((N : ℝ) * c₀) ^ (K + 2) / ((K + 2).factorial : ℝ)) := by
        rw [← hpow_id, mul_pow]; dsimp only [C]; ring
    _ ≤ (1 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-(K : ℝ)) * Real.exp ((N : ℝ) * c₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
          (Real.pow_div_factorial_le_exp ((N : ℝ) * c₀) (by positivity) (K + 2))
          (by positivity) (by positivity)

private lemma eventually_div_nat_log_add_one_le (K : ℕ) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∀ᶠ N : ℕ in atTop,
      (Real.log 2 + (K : ℝ) * Real.log ((N : ℝ) + 1)) / (N : ℝ) ≤ η₀ := by
  let M : ℝ := (Real.log 2 + 4 * (K : ℝ)) / η₀
  rw [eventually_atTop]
  refine ⟨(Nat.ceil M) ^ 2 + 1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN1
  have hM_le : M ≤ Real.sqrt N := by
    by_cases hM0 : M ≤ 0
    · exact hM0.trans (zero_le_one.trans hsqrt_ge1)
    · exact (Nat.le_ceil M).trans (Real.le_sqrt_of_sq_le
        (by exact_mod_cast (Nat.le_add_right _ 1).trans hN))
  have hlog_bd : Real.log ((N : ℝ) + 1) ≤ 4 * Real.sqrt N := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow, div_div_eq_mul_div, div_one, mul_comm _ 2] at h1
    have h2 : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt N := by
      refine (Real.sqrt_le_sqrt (by linarith : (N : ℝ) + 1 ≤ 2 * N)).trans ?_
      rw [Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)) hsqrt_pos.le
    linarith
  have hnum : Real.log 2 + (K : ℝ) * Real.log ((N : ℝ) + 1) ≤
      (Real.log 2 + 4 * (K : ℝ)) * Real.sqrt N := by
    have hK_mul := mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg K)
    have hlog2 := le_mul_of_one_le_right (Real.log_nonneg one_le_two) hsqrt_ge1
    nlinarith
  calc (Real.log 2 + (K : ℝ) * Real.log ((N : ℝ) + 1)) / (N : ℝ)
      ≤ ((Real.log 2 + 4 * (K : ℝ)) * Real.sqrt N) / (Real.sqrt N * Real.sqrt N) := by
        rw [Real.mul_self_sqrt hN_pos.le]; exact div_le_div_of_nonneg_right hnum hN_pos.le
    _ = (Real.log 2 + 4 * (K : ℝ)) / Real.sqrt N := by field_simp [hsqrt_pos.ne']
    _ ≤ η₀ := (div_le_iff₀ hsqrt_pos).mpr (((div_le_iff₀ hη₀).mp hM_le).trans_eq (mul_comm _ _))

private lemma eventually_le_avgEmpiricalBallMin_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsRationalMeasure μ) {R : ℝ} (hR : 0 ≤ R) {σ : ℝ} (hσ : 0 < σ)
    (hσ_pos : 0 < selfRateDistortion μ σ) (hσR : selfRateDistortion μ σ < R)
    {η : ℝ} (hη : 0 < η) (hη_lt : η < selfRateDistortion μ σ) :
    ∀ᶠ N : ℕ in atTop, IsIntMultipleMeasure N μ →
      ENNReal.ofReal (Real.sqrt (selfRateDistortion μ σ - η)) ≤
        avgEmpiricalBallMin μ R hR N σ := by
  classical
  obtain ⟨_, hN₀⟩ := isRationalMeasure_iff.mp hμ
  let S : Finset E := hN₀.finite_atoms.toFinset
  have hS : μ (S : Set E)ᶜ = 0 :=
    hN₀.compl_eq_zero_of_atoms_subset fun z hz ↦ hN₀.finite_atoms.mem_toFinset.mpr hz
  obtain ⟨hp_int, hμ_eq⟩ := hN₀.isIntMultiplePMF_of_compl_eq_zero hS
  let p : S → ℝ := fun a ↦ μ.real {a.1}
  have hp : MeasureTheory.IsWeightVec p := hp_int.isWeightVec
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨hp.nonempty.some.1, hp.nonempty.some.2⟩
  let δ : ℝ := (R - selfRateDistortion μ σ) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨r, hr, hcont_r⟩ := Metric.continuousOn_iff.mp
    (continuousOn_selfRateDistortion_of_isRationalMeasure hμ) σ hσ δ hδ
  let σ' : ℝ := σ - min (σ / 2) (r / 2)
  have hσ' : 0 < σ' := by linarith [min_le_left (σ / 2) (r / 2)]
  have hσ'_lt : σ' < σ := by linarith [lt_min (half_pos hσ) (half_pos hr)]
  have hdist_r : dist σ' σ < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hσ'_lt)]; linarith [min_le_right (σ / 2) (r / 2)]
  obtain ⟨P_opt, hP_mem, hP_dist, hP_eq, _, hσ'_eq⟩ :=
    exists_minimizer_discreteRateDistortion hp (sq_nonneg σ')
  have hP_mi : discreteMutualInfo P_opt < selfRateDistortion μ σ + δ := by
    have hd := hcont_r σ' hσ' hdist_r; rw [Real.dist_eq, abs_lt] at hd
    rw [← hP_eq, ← hσ'_eq σ' rfl, ← hμ_eq]; linarith
  obtain ⟨r₁, hr₁, hmi_cont⟩ := Metric.continuous_iff.mp continuous_discreteMutualInfo P_opt δ hδ
  let M_rate : ℝ := selfRateDistortion μ σ + 2 * δ
  have hR_gap : R - M_rate = 2 * δ := by dsimp only [M_rate, δ]; ring
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).eventually
      (gt_mem_nhds (inv_pos.mpr (mul_pos zero_lt_two (Nat.cast_pos.mpr hS_pos)))))
  let k : ℕ := max k₀ 1
  have hk_ge1 : 1 ≤ k := le_max_right _ _
  have hk_le : (S.card : ℝ) * (3 / 4 : ℝ) ^ k ≤ 1 / 2 := by
    have hS0 : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS_pos).ne'
    exact (mul_le_mul_of_nonneg_left (hk₀ k (le_max_left _ _)).le
      (Nat.cast_nonneg _)).trans_eq (by field_simp)
  let ε₀ : ℝ := 1 - Real.sqrt ((selfRateDistortion μ σ - η) / (selfRateDistortion μ σ - η / 2))
  have hη2_pos : 0 < selfRateDistortion μ σ - η / 2 := by linarith
  have hε₀ : 0 < ε₀ := sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).mpr
    (by norm_num; exact (div_lt_one hη2_pos).mpr (by linarith)))
  have hN_inv : ∀ᶠ N : ℕ in atTop, (1 : ℝ) / (N : ℝ) < r₁ :=
    eventually_atTop.mpr ⟨Nat.ceil (r₁⁻¹) + 1, fun N hN ↦ by
      rw [one_div, inv_lt_comm₀ (Nat.cast_pos.mpr (by omega)) hr₁]
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (r₁⁻¹) < N))⟩
  have hN_gap : ∀ᶠ N : ℕ in atTop,
      ∑ ab : S × S, dist ab.1.1 ab.2.1 ^ 2 < (N : ℝ) * (σ ^ 2 - σ' ^ 2) :=
    eventually_atTop.mpr ⟨Nat.ceil ((∑ ab : S × S, dist ab.1.1 ab.2.1 ^ 2) /
        (σ ^ 2 - σ' ^ 2)) + 1, fun N hN ↦ (div_lt_iff₀ (by nlinarith)).mp
      ((Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil _ < N)))⟩
  have hN_exp2 : ∀ᶠ N : ℕ in atTop, 2 ≤ Real.exp ((N : ℝ) * R) :=
    eventually_atTop.mpr ⟨Nat.ceil (Real.log 2 / R) + 1, fun N hN ↦
      (Real.exp_log (by norm_num)).symm.trans_le (Real.exp_le_exp.mpr
        ((div_le_iff₀ (hσ_pos.trans hσR)).mp ((Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : Nat.ceil (Real.log 2 / R) ≤ N)))))⟩
  have hN_half : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ^ N ≤ ε₀ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds hε₀)).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 1, hN_inv, hN_gap, hN_exp2,
    eventually_linear_le_half_inv_pow_exp k (S.card * S.card) (by positivity : 0 < 2 * δ),
    eventually_div_nat_log_add_one_le (S.card * S.card + S.card) (half_pos hη),
    hN_half] with N hN1 hNr₁ hNgap hNexp2 hNlin hNlog hNeps hN_int
  let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
  have hL : 0 < L := floor_exp_mul_pos hR
  have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let Pi_N : Measure (Fin L → (Fin N → E)) := Measure.pi fun _ ↦ uniformTypeClassMeasure N μ
  have _ := isProbabilityMeasure_uniformTypeClassMeasure hN_int
  have hmi_le : ∀ Q : S × S → ℝ,
      (∀ ab, |Q ab - P_opt ab| ≤ 1 / (N : ℝ)) → discreteMutualInfo Q ≤ M_rate := fun Q hQ ↦ by
    have : Nonempty (S × S) := ⟨(hp.nonempty.some, hp.nonempty.some)⟩
    have hd := hmi_cont Q ((dist_pi_lt_iff hr₁).mpr fun ab ↦
      (Real.dist_eq _ _).trans_lt ((hQ ab).trans_lt hNr₁))
    rw [Real.dist_eq, abs_lt] at hd; dsimp only [M_rate]; linarith
  let badSet (t : Fin N → E) : Set (Fin L → (Fin N → E)) :=
    {ω | 2 * ((L : ℝ) * ballProb N μ t σ) ≤ piHitCount L (ballSet t σ) ω}
  have hbad_meas : ∀ t, MeasurableSet (badSet t) := fun t ↦ measurableSet_le measurable_const
    (by rw [show piHitCount L (ballSet t σ) = fun ω ↦
          ∑ j : Fin L, (ballSet t σ).indicator (1 : (Fin N → E) → ℝ) (ω j) from
        funext fun ω ↦ piHitCount_def L (ballSet t σ) ω]
        exact Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_const.indicator (measurableSet_ballSet t σ)).comp (measurable_pi_apply j))
  have hbad_bound : ∀ t ∈ measureTypeClassFinset N μ,
      Pi_N.real (badSet t) ≤ ((3 / 4 : ℝ) ^ k) ^ N := fun t ht ↦ by
    have hL_lb : (1 / 2 : ℝ) * Real.exp ((N : ℝ) * R) ≤ (L : ℝ) := by
      linarith [Nat.sub_one_lt_floor (Real.exp ((N : ℝ) * R))]
    have hLp_ge : (k : ℝ) * (N : ℝ) ≤ (L : ℝ) * ballProb N μ t σ := by
      have hE : Real.exp ((N : ℝ) * (2 * δ)) =
          Real.exp ((N : ℝ) * R) * Real.exp (-(N : ℝ) * M_rate) := by
        rw [← Real.exp_add, ← hR_gap]; congr 1; ring
      refine hNlin.trans (le_trans (le_of_eq (by push_cast; rw [hE]; ring)) (mul_le_mul hL_lb
        (le_ballProb_of_approx hN_int hS hσ hP_mem hP_dist hNgap hmi_le ht)
        (by positivity) (by positivity)))
    have hLp_pos : 0 < (L : ℝ) * ballProb N μ t σ :=
      (mul_pos (Nat.cast_pos.mpr hk_ge1) (Nat.cast_pos.mpr hN_int.pos)).trans_le hLp_ge
    refine (chernoff_pi_hitCount_ge (uniformTypeClassMeasure N μ) (measurableSet_ballSet t σ)
      (by dsimp only [ballProb] at hLp_pos; exact hLp_pos)
      (by dsimp only [ballProb] at hLp_pos ⊢; linarith)).trans
        ((exp_neg_mul_three_fourths_rpow hLp_pos).trans ?_)
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hLp_ge).trans_eq
      (by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast])
  let Bad : Set (Fin L → (Fin N → E)) := ⋃ t ∈ measureTypeClassFinset N μ, badSet t
  have hBad_meas : MeasurableSet Bad := Finset.measurableSet_biUnion _ fun t _ ↦ hbad_meas t
  have hcard_mtc : (measureTypeClassFinset N μ).card ≤ S.card ^ N := by
    rw [measureTypeClassFinset_eq_map_of_compl_eq_zero hN_int hS, Finset.card_map]
    exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fun, Fintype.card_coe S,
      Fintype.card_fin])
  have hBad_real : Pi_N.real Bad ≤ ε₀ := calc
    Pi_N.real Bad ≤ ∑ t ∈ measureTypeClassFinset N μ, Pi_N.real (badSet t) :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ((measureTypeClassFinset N μ).card : ℝ) * ((3 / 4 : ℝ) ^ k) ^ N :=
        (Finset.sum_le_sum hbad_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ((S.card : ℝ) * (3 / 4 : ℝ) ^ k) ^ N :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_mtc) (by positivity)).trans_eq
          (mul_pow _ _ N).symm
    _ ≤ ε₀ := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (by norm_num) _)) hk_le N).trans hNeps
  let H : Set (Fin L → (Fin N → E)) :=
    ⋂ j : Fin L, Function.eval j ⁻¹' (measureTypeClassFinset N μ : Set (Fin N → E))
  have hH_ae : Pi_N Hᶜ = 0 := by
    rw [show Hᶜ = ⋃ j : Fin L, Function.eval j ⁻¹'
        (measureTypeClassFinset N μ : Set (Fin N → E))ᶜ by
          simp only [H, Set.compl_iInter, Set.preimage_compl],
      measure_iUnion_null_iff]
    intro j
    rw [← Measure.map_apply (measurable_pi_apply j) (Finset.finite_toSet _).measurableSet.compl,
      (measurePreserving_eval (fun _ : Fin L ↦ uniformTypeClassMeasure N μ) j).map_eq,
      uniformTypeClassMeasure_def, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    exact Finset.sum_eq_zero fun z _ ↦ by simp
  have hH_meas : MeasurableSet H := MeasurableSet.iInter fun j ↦
    (Finset.finite_toSet _).measurableSet.preimage (measurable_pi_apply j)
  have hgood_ge : ENNReal.ofReal (1 - ε₀) ≤ Pi_N (Badᶜ ∩ H) := by
    have heq : Pi_N (Badᶜ ∩ H) = Pi_N Badᶜ := le_antisymm (measure_mono Set.inter_subset_left)
      (by calc Pi_N Badᶜ ≤ Pi_N (Badᶜ ∩ H) + Pi_N Hᶜ := le_trans (measure_mono fun ω hω ↦ by
            by_cases hh : ω ∈ H <;> [exact Or.inl ⟨hω, hh⟩; exact Or.inr hh]) (measure_union_le _ _)
          _ = Pi_N (Badᶜ ∩ H) := by rw [hH_ae, add_zero])
    rw [heq, MeasureTheory.prob_compl_eq_one_sub hBad_meas, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub 1 hε₀.le]
    exact tsub_le_tsub_left
      ((ofReal_measureReal (μ := Pi_N) (s := Bad) (measure_ne_top _ _)).symm ▸
        ENNReal.ofReal_le_ofReal hBad_real)
      (ENNReal.ofReal 1)
  have hpt : ∀ ω ∈ Badᶜ ∩ H,
      ENNReal.ofReal (Real.sqrt (selfRateDistortion μ σ - η / 2)) ≤
        empiricalBallMin N L ω σ := fun ω ⟨hnbad, hHω⟩ ↦ by
    rw [empiricalBallMin_def]
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have hωj : ω j ∈ measureTypeClassFinset N μ := Set.mem_preimage.mp (Set.mem_iInter.mp hHω j)
    have hnot : piHitCount L (ballSet (ω j) σ) ω < 2 * ((L : ℝ) * ballProb N μ (ω j) σ) :=
      not_le.mp fun h ↦ hnbad (Set.mem_biUnion hωj h)
    let μ_N := MeasureTheory.uniformProbMeasure (fun k : Fin L ↦ WithLp.toLp 2 (ω k))
    have hμN_lt : (μ_N (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ))).toReal <
        2 * ballProb N μ (ω j) σ := by
      rw [uniformProbMeasure_toLp_ball_toReal]
      have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
      exact (mul_lt_mul_of_pos_left hnot (inv_pos.mpr (Nat.cast_pos.mpr hL))).trans_eq
        (by field_simp)
    have hμN_le : (μ_N (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ))).toReal ≤
        2 * (((N : ℝ) + 1) ^ ((S.card : ℝ) * (S.card : ℝ) + (S.card : ℝ)) *
          Real.exp (-(N : ℝ) * selfRateDistortion μ σ)) :=
      hμN_lt.le.trans (mul_le_mul_of_nonneg_left (ballProb_le hN_int hS hωj σ) zero_le_two)
    have hlog_ge : (N : ℝ) * selfRateDistortion μ σ -
        (Real.log 2 + ((S.card * S.card + S.card : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) ≤
        Real.log (1 / (μ_N (Metric.ball (WithLp.toLp 2 (ω j)) (Real.sqrt N * σ))).toReal) := by
      refine le_trans ?_ (Real.log_le_log (one_div_pos.mpr (by positivity))
        (one_div_le_one_div_of_le (uniformProbMeasure_toLp_ball_toReal_pos hN_int.pos ω j hσ)
          hμN_le))
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (by positivity),
        Real.log_mul (by positivity) (Real.exp_ne_zero _),
        Real.log_rpow (by positivity : (0 : ℝ) < (N : ℝ) + 1), Real.log_exp]
      push_cast; ring_nf; exact le_rfl
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_int.pos
    have hdiv := mul_le_mul_of_nonneg_left hlog_ge (one_div_nonneg.mpr hN_pos.le)
    have hEq : 1 / (N : ℝ) * ((N : ℝ) * selfRateDistortion μ σ -
        (Real.log 2 + ((S.card * S.card + S.card : ℕ) : ℝ) * Real.log ((N : ℝ) + 1))) =
        selfRateDistortion μ σ -
          (Real.log 2 + ((S.card * S.card + S.card : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) /
            (N : ℝ) := by field_simp [hN_pos.ne']
    linarith
  calc ENNReal.ofReal (Real.sqrt (selfRateDistortion μ σ - η))
      = ENNReal.ofReal ((1 - ε₀) * Real.sqrt (selfRateDistortion μ σ - η / 2)) := by
        congr 1; dsimp only [ε₀]
        rw [sub_sub_cancel, Real.sqrt_div (by linarith),
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hη2_pos).ne']
    _ = ENNReal.ofReal (Real.sqrt (selfRateDistortion μ σ - η / 2)) *
          ENNReal.ofReal (1 - ε₀) := by rw [mul_comm, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ ≤ ENNReal.ofReal (Real.sqrt (selfRateDistortion μ σ - η / 2)) * Pi_N (Badᶜ ∩ H) :=
        mul_le_mul_of_nonneg_left hgood_ge bot_le
    _ = ∫⁻ _ω in Badᶜ ∩ H, ENNReal.ofReal (Real.sqrt (selfRateDistortion μ σ - η / 2)) ∂Pi_N :=
        (MeasureTheory.setLIntegral_const (Badᶜ ∩ H) _).symm
    _ ≤ ∫⁻ ω in Badᶜ ∩ H, empiricalBallMin N L ω σ ∂Pi_N :=
        MeasureTheory.setLIntegral_mono' (hBad_meas.compl.inter hH_meas) hpt
    _ ≤ avgEmpiricalBallMin μ R hR N σ := by
        rw [avgEmpiricalBallMin_def]; exact MeasureTheory.setLIntegral_le_lintegral _ _

/-- **Asymptotic empirical ball concentration lower bound** (`ISIT2026.tex`, eq. (616)–(626)):
for any rational probability measure `μ`, `R ≥ 0`, and `σ > 0`,
`ENNReal.ofReal √(min R (selfRateDistortion μ σ)) ≤ liminf_{N ∈ I} avgEmpiricalBallMin μ R hR N σ`.
-/
theorem le_liminf_avgEmpiricalBallMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsRationalMeasure μ) {I : Set ℕ}
    (hI : ∀ N ∈ I, IsIntMultipleMeasure N μ) (_hne : (atTop ⊓ 𝓟 I).NeBot)
    {R : ℝ} (hR : 0 ≤ R) {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal (Real.sqrt (min R (selfRateDistortion μ σ))) ≤
      Filter.liminf (fun N ↦ avgEmpiricalBallMin μ R hR N σ) (atTop ⊓ 𝓟 I) := by
  have _ := hμ.isProbabilityMeasure
  by_cases hpos : min R (selfRateDistortion μ σ) ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hpos, ENNReal.ofReal_zero]; exact bot_le
  push Not at hpos
  have hR_pos : 0 < R := (lt_min_iff.mp hpos).1
  have hσ_pos : 0 < selfRateDistortion μ σ := (lt_min_iff.mp hpos).2
  let F : Filter ℕ := atTop ⊓ 𝓟 I
  have hF_le : ∀ᶠ N in F, IsIntMultipleMeasure N μ := by
    rw [eventually_inf_principal]; exact Eventually.of_forall hI
  rcases lt_or_ge (selfRateDistortion μ σ) R with hlt | hge
  · rw [min_eq_right hlt.le]
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.sqrt (selfRateDistortion μ σ -
        selfRateDistortion μ σ / ((n : ℝ) + 2)))) atTop
        (nhds (ENNReal.ofReal (Real.sqrt (selfRateDistortion μ σ)))) := by
      refine (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ selfRateDistortion μ σ / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hev := Filter.Eventually.filter_mono (f₁ := F) inf_le_left
      (eventually_le_avgEmpiricalBallMin_of_lt hμ hR hσ hσ_pos hlt
        (η := selfRateDistortion μ σ / ((n : ℝ) + 2)) (by positivity)
        (div_lt_self hσ_pos (by linarith)))
    exact Filter.le_liminf_of_le (by isBoundedDefault) (hF_le.mp hev)
  · rw [min_eq_left hge]
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.sqrt (R * (1 - 1 / ((n : ℝ) + 2)))))
        atTop (nhds (ENNReal.ofReal (Real.sqrt R))) := by
      refine (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      have hR_eq : nhds R = nhds (R * (1 - 0)) := by congr 1; ring
      rw [hR_eq]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    let R' : ℝ := R * (1 - 1 / (2 * ((n : ℝ) + 2)))
    let η : ℝ := R / (2 * ((n : ℝ) + 2))
    have hR'_pos : 0 < R' := mul_pos hR_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by linarith)))
    have hR'_lt : R' < R := mul_lt_of_lt_one_right hR_pos (sub_lt_self _ (by positivity))
    let b : ℝ := max (σ + 1) (2 * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) + 1)
    have hb0 : selfRateDistortion μ b = 0 := selfRateDistortion_eq_zero_of_ge (hμ.integrable _)
      (by have h := le_max_right (σ + 1) (2 * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) + 1)
          dsimp only [b]; linarith)
    obtain ⟨τ, hτ, hτ_eq⟩ := intermediate_value_Icc' ((by linarith : σ ≤ σ + 1).trans
      (le_max_left _ _)) ((continuousOn_selfRateDistortion_of_isRationalMeasure hμ).mono
        fun _ ht ↦ hσ.trans_le ht.1) ⟨hb0 ▸ hR'_pos.le, hR'_lt.le.trans hge⟩
    have hτ_pos : 0 < τ := hσ.trans_le hτ.1
    have hη_lt : η < selfRateDistortion μ τ := by
      rw [hτ_eq]; dsimp only [R', η]
      have hlt2 : (1 : ℝ) / (2 * ((n : ℝ) + 2)) < 1 / 2 :=
        (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
      calc R / (2 * ((n : ℝ) + 2)) = R * (1 / (2 * ((n : ℝ) + 2))) := by ring
        _ < R * (1 - 1 / (2 * ((n : ℝ) + 2))) := mul_lt_mul_of_pos_left (by linarith) hR_pos
    have hev := Filter.Eventually.filter_mono (f₁ := F) inf_le_left
      (eventually_le_avgEmpiricalBallMin_of_lt hμ hR hτ_pos (hτ_eq ▸ hR'_pos)
        (hτ_eq ▸ hR'_lt) (by positivity) hη_lt)
    have hsub : selfRateDistortion μ τ - η = R * (1 - 1 / ((n : ℝ) + 2)) := by
      rw [hτ_eq]; dsimp only [R', η]; field_simp; ring
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hF_le, hev] with N hN h
    have _ : Nonempty (Fin (Nat.floor (Real.exp ((N : ℝ) * R)))) := ⟨⟨0, floor_exp_mul_pos hR⟩⟩
    refine (hsub ▸ (h hN)).trans ?_
    rw [avgEmpiricalBallMin_def]
    exact lintegral_mono fun ω ↦ antitoneOn_empiricalBallMin N _ ω hσ hτ_pos hτ.1

end EmpiricalBallConcentration

end Papers.arxiv_2604_14061

end
