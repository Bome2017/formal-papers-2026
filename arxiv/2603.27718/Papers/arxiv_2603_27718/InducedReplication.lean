module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2603_27718.Defs
public import TauCeti.Probability.Exchangeability.Family
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Induced Replication: Structural Relations and External Randomization

This module formalizes the structural relationships between Definitions 3.1–3.3 and 7.1
(`defExchInducement`, `defReplInducement`, `defWeakReplInducement`, `defExtReplInducement`,
`inducedRepl20261115.tex`, lines 262–277 and 656–658), concrete proportional-exponential
non-vacuity instantiations for Definitions 3.1–3.3, and an explicit non-vacuous external
randomization construction from H. S. Battey and N. Reid, *Induced replication and the assessment
of models* (`arXiv:2603.27718v3`), under standard Lean axioms:
* `iIndepFun_identDistrib_exchangeableFamily`,
  `IsReplicationInducing.isExchangeabilityInducing`, `IsExchangeabilityInducing.map_perm_eq`,
  `IsInterestReplicationInducing.isReplicationInducing_at`,
  `IsNuisanceFreeReplInducing.toInterestReplicationInducing`, and
  `IsRandomizedReplicationInducing.exchangeable_V`.
* `isNuisanceFreeReplInducing_propExp_ratio`, `isReplicationInducing_propExp_ratio`,
  `isExchangeabilityInducing_propExp_ratio`, and
  `isInterestReplicationInducing_propExpReplicate`: non-vacuous proportional exponential
  matched-pair instantiations of Definitions 3.1–3.3.
* `uniformMeasure_map_fract_add`, `isIndependentExtRandomization_fract_add`, and
  `isRandomizedReplicationInducing_fract_add`: non-vacuous Rasines–Young-style independent
  external randomization on `ℝ × (Fin m → ℝ)` using modular addition `Int.fract (Y + 𝔜 j)`.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### Structural relations between Definitions 3.1–3.3 and 7.1 -/

/-- Mutually independent and identically distributed random variables form an exchangeable
family. -/
theorem iIndepFun_identDistrib_exchangeableFamily {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {V : ι → Ω → α}
    (hIndep : iIndepFun V μ) (hIdent : ∀ j k, IdentDistrib (V j) (V k) μ μ) :
    ExchangeableFamily μ V := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  refine ExchangeableFamily.intro fun d k l hk hl ↦ ?_
  have hm : ∀ i, AEMeasurable (V i) μ := fun i ↦ (hIdent i i).aemeasurable_fst
  have hk_ind : iIndepFun (fun i ω ↦ V (k i) ω) μ := hIndep.precomp hk
  have hl_ind : iIndepFun (fun i ω ↦ V (l i) ω) μ := hIndep.precomp hl
  rw [blockLaw_def, blockLaw_def, hk_ind.map_fun_eq_pi_map (fun i ↦ hm (k i)),
    hl_ind.map_fun_eq_pi_map (fun i ↦ hm (l i))]
  congr 1; funext i; exact (hIdent (k i) (l i)).map_eq

/-- Definition 3.2 implies Definition 3.1: every replication-inducing transformation is
exchangeability-inducing. -/
theorem IsReplicationInducing.isExchangeabilityInducing {Ω Θ 𝔽 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] {M : Θ → Measure Ω} {n m : ℕ}
    {Y : Fin n → Ω → 𝔽} {h₀ : (Fin n → 𝔽) → (Fin m → 𝔽')}
    (H : IsReplicationInducing M Y h₀) :
    IsExchangeabilityInducing M Y h₀ where
  hm_gt := H.hm_gt
  hm_le := H.hm_le
  aemeasurable_Y := H.aemeasurable_Y
  measurable_h₀ := H.measurable_h₀
  indep_Y := H.indep_Y
  exchangeable_V θ := iIndepFun_identDistrib_exchangeableFamily (H.indep_V θ) (H.identDistrib_V θ)

/-- Any permutation `π` of `Fin m` preserves the joint distribution of the induced replicates of
an `IsExchangeabilityInducing` family (`defExchInducement`). -/
theorem IsExchangeabilityInducing.map_perm_eq {Ω Θ 𝔽 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] {M : Θ → Measure Ω} {n m : ℕ}
    {Y : Fin n → Ω → 𝔽} {h₀ : (Fin n → 𝔽) → (Fin m → 𝔽')}
    (H : IsExchangeabilityInducing M Y h₀) (θ : Θ) (π : Equiv.Perm (Fin m)) :
    (M θ).map (fun ω j ↦ h₀ (fun i ↦ Y i ω) j) =
      (M θ).map (fun ω j ↦ h₀ (fun i ↦ Y i ω) (π j)) := by
  have := (H.indep_Y θ).isProbabilityMeasure
  have hmV : ∀ j, AEMeasurable (fun ω ↦ h₀ (fun i ↦ Y i ω) j) (M θ) := fun j ↦
    (measurable_pi_apply j).comp_aemeasurable
      (H.measurable_h₀.comp_aemeasurable (AEMeasurable.of_eval (H.aemeasurable_Y θ)))
  exact (H.exchangeable_V θ).map_eq_of_injective hmV Function.injective_id π.injective

/-- Fixing `ψ_star : Ψ` specializes an `IsInterestReplicationInducing` rule to a parameter-free
`IsReplicationInducing` rule over the nuisance slice `γ ↦ M γ ψ_star`. -/
theorem IsInterestReplicationInducing.isReplicationInducing_at {Ω Γ Ψ 𝔽 𝔽' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] {M : Γ → Ψ → Measure Ω}
    {n m : ℕ} {Y : Fin n → Ω → 𝔽} {h₀ : Ψ → (Fin n → 𝔽) → (Fin m → 𝔽')}
    (H : IsInterestReplicationInducing M Y h₀) (ψ_star : Ψ) :
    IsReplicationInducing (fun γ ↦ M γ ψ_star) Y (h₀ ψ_star) where
  hm_gt := H.hm_gt
  hm_le := H.hm_le
  aemeasurable_Y γ i := H.aemeasurable_Y γ ψ_star i
  measurable_h₀ := H.measurable_h₀ ψ_star
  indep_Y γ := H.indep_Y γ ψ_star
  indep_V γ := H.indep_V γ ψ_star
  identDistrib_V γ j k := by
    obtain ⟨ν, hν⟩ := H.nuisanceFree_V
    exact (hν γ ψ_star j).identDistrib (hν γ ψ_star k)

/-- Every parameter-free nuisance-free replication-inducing rule (`IsNuisanceFreeReplInducing`)
lifts trivially to an `IsInterestReplicationInducing` rule `fun _ ↦ h₀`. -/
theorem IsNuisanceFreeReplInducing.toInterestReplicationInducing {Ω Γ Ψ 𝔽 𝔽' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] {M : Γ → Ψ → Measure Ω}
    {n m : ℕ} {Y : Fin n → Ω → 𝔽} {h₀ : (Fin n → 𝔽) → (Fin m → 𝔽')}
    (H : IsNuisanceFreeReplInducing M Y h₀) :
    IsInterestReplicationInducing M Y (fun _ ↦ h₀) := by
  rw [isNuisanceFreeReplInducing_iff] at H
  rcases H with ⟨H_rep, ν, hν⟩
  exact
    { hm_gt := H_rep.hm_gt
      hm_le := H_rep.hm_le
      aemeasurable_Y := fun γ ψ ↦ H_rep.aemeasurable_Y (γ, ψ)
      measurable_h₀ := fun _ ↦ H_rep.measurable_h₀
      indep_Y := fun γ ψ ↦ H_rep.indep_Y (γ, ψ)
      indep_V := fun γ ψ ↦ H_rep.indep_V (γ, ψ)
      nuisanceFree_V := ⟨ν, hν⟩ }

/-- Every randomization-induced replication family (`IsRandomizedReplicationInducing`) produces an
exchangeable tuple `(V_tilde 1, ..., V_tilde m)` under every `M θ`. -/
theorem IsRandomizedReplicationInducing.exchangeable_V {Ω Θ 𝒴 𝔼 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSpace 𝔼] [MeasurableSpace 𝔽'] {M : Θ → Measure Ω}
    {m : ℕ} {Y : Ω → 𝒴} {𝔜 : Fin m → Ω → 𝔼} {h₀ : 𝒴 → 𝔼 → 𝔽'}
    (H : IsRandomizedReplicationInducing M Y 𝔜 h₀) (θ : Θ) :
    ExchangeableFamily (M θ) (fun j ω ↦ h₀ (Y ω) (𝔜 j ω)) :=
  iIndepFun_identDistrib_exchangeableFamily (H.indep_V θ) (H.identDistrib_V θ)

/-! ### Explicit non-vacuity instantiations for Definitions 3.1–3.3 -/

private theorem isProbabilityMeasure_propExpPairMeasure {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) :
    IsProbabilityMeasure (propExpPairMeasure γ ψ) := by
  rw [propExpPairMeasure_def]
  have _ := isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have _ := isProbabilityMeasure_expMeasure hγ
  infer_instance

private theorem measurable_ratioStat : Measurable ratioStat := by
  rw [ratioStat_def]
  fun_prop

private theorem measurable_propExpReplicate (ψ₀ : ℝ) : Measurable (propExpReplicate ψ₀) := by
  rw [propExpReplicate_def, propExpSuffStat_def]
  fun_prop

private theorem hasLaw_ratioStat_propExpPairMeasure {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) :
    HasLaw ratioStat ((propExpPairMeasure 1 ψ).map ratioStat) (propExpPairMeasure γ ψ) := by
  have _ := isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have _ := isProbabilityMeasure_expMeasure hγ
  refine ⟨measurable_ratioStat.aemeasurable, ?_⟩
  have hcomp : ratioStat = ratioStat ∘ Prod.map (γ * ·) (γ * ·) := by
    ext y
    dsimp [Prod.map]
    rw [ratioStat_apply, ratioStat_apply]
    exact (mul_div_mul_left y.1 y.2 hγ.ne').symm
  have hscale : (propExpPairMeasure γ ψ).map (Prod.map (γ * ·) (γ * ·)) =
      propExpPairMeasure 1 ψ := by
    rw [propExpPairMeasure_def, propExpPairMeasure_def,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      expMeasure_map_const_mul hγ, expMeasure_map_const_mul hγ,
      mul_div_cancel_left₀ ψ hγ.ne', div_self hγ.ne', one_mul]
  nth_rw 1 [hcomp]
  rw [← Measure.map_map measurable_ratioStat (by fun_prop), hscale]

private theorem hasLaw_propExpReplicate_propExpPairMeasure {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) :
    HasLaw (propExpReplicate ψ) (uniformMeasure 0 1) (propExpPairMeasure γ ψ) := by
  have _ := isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have _ := isProbabilityMeasure_expMeasure hγ
  refine ⟨(measurable_propExpReplicate ψ).aemeasurable, ?_⟩
  have hcomp : propExpReplicate ψ =
      (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) ∘ Prod.map (ψ * ·) id := by
    ext y
    dsimp [Prod.map]
    rw [propExpReplicate_apply]
    ring
  have hscale : (propExpPairMeasure γ ψ).map (Prod.map (ψ * ·) id) =
      (gammaMeasure 1 γ).prod (gammaMeasure 1 γ) := by
    rw [propExpPairMeasure_def, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.map_id, expMeasure_map_const_mul hψ, mul_div_cancel_right₀ γ hψ.ne']
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hscale,
    map_div_add_gammaMeasure zero_lt_one zero_lt_one hγ, betaMeasure_one_one]

/-- Non-vacuous `IsNuisanceFreeReplInducing` instantiation using `m > 1` independent proportional
exponential matched pairs and the parameter-free pairwise ratio rule `ratioStat`, whose common
marginal law depends only on the interest parameter `ψ` and not on the pair-specific nuisance
rates `γ`. -/
theorem isNuisanceFreeReplInducing_propExp_ratio {m : ℕ} (hm : 1 < m) :
    IsNuisanceFreeReplInducing
      (Ω := Fin m → ℝ × ℝ) (Γ := Fin m → {c : ℝ // 0 < c}) (Ψ := {c : ℝ // 0 < c})
      (𝔽 := ℝ × ℝ) (𝔽' := ℝ)
      (fun γ ψ ↦ Measure.pi fun j ↦ propExpPairMeasure (γ j).1 ψ.1)
      (fun j ω ↦ ω j) (fun y j ↦ ratioStat (y j)) := by
  have hprob : ∀ (γ : Fin m → {c : ℝ // 0 < c}) (ψ : {c : ℝ // 0 < c}) (j : Fin m),
      IsProbabilityMeasure (propExpPairMeasure (γ j).1 ψ.1) := fun γ ψ j ↦
    isProbabilityMeasure_propExpPairMeasure (γ j).2 ψ.2
  have hindY : ∀ (θ : (Fin m → {c : ℝ // 0 < c}) × {c : ℝ // 0 < c}),
      iIndepFun (fun i (ω : Fin m → ℝ × ℝ) ↦ ω i)
        (Measure.pi fun j ↦ propExpPairMeasure (θ.1 j).1 θ.2.1) := fun θ ↦ by
    have := fun j ↦ hprob θ.1 θ.2 j
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hLaw : ∀ (γ : Fin m → {c : ℝ // 0 < c}) (ψ : {c : ℝ // 0 < c}) (j : Fin m),
      HasLaw (fun ω : Fin m → ℝ × ℝ ↦ ratioStat (ω j))
        ((propExpPairMeasure 1 ψ.1).map ratioStat)
        (Measure.pi fun k ↦ propExpPairMeasure (γ k).1 ψ.1) := fun γ ψ j ↦ by
    have := fun k ↦ hprob γ ψ k
    refine ⟨(measurable_ratioStat.comp (measurable_pi_apply j)).aemeasurable, ?_⟩
    change (Measure.pi fun k ↦ propExpPairMeasure (γ k).1 ψ.1).map
        (ratioStat ∘ Function.eval j) =
      (propExpPairMeasure 1 ψ.1).map ratioStat
    rw [← Measure.map_map measurable_ratioStat (measurable_pi_apply j),
      (measurePreserving_eval _ j).map_eq]
    exact (hasLaw_ratioStat_propExpPairMeasure (γ j).2 ψ.2).map_eq
  rw [isNuisanceFreeReplInducing_iff]
  refine ⟨?_, fun ψ ↦ (propExpPairMeasure 1 ψ.1).map ratioStat, hLaw⟩
  exact
    { hm_gt := hm
      hm_le := le_rfl
      aemeasurable_Y := fun _ i ↦ (measurable_pi_apply i).aemeasurable
      measurable_h₀ := Measurable.of_eval fun j ↦ measurable_ratioStat.comp (measurable_pi_apply j)
      indep_Y := hindY
      indep_V := fun θ ↦ (hindY θ).comp (fun _ ↦ ratioStat) (fun _ ↦ measurable_ratioStat)
      identDistrib_V := fun θ j k ↦ (hLaw θ.1 θ.2 j).identDistrib (hLaw θ.1 θ.2 k) }

/-- Non-vacuous `IsReplicationInducing` instantiation (Definition 3.2) over the nuisance slice
`γ ↦ Measure.pi (fun j ↦ propExpPairMeasure (γ j).1 ψ_star.1)` for any fixed `ψ_star > 0`. -/
theorem isReplicationInducing_propExp_ratio {m : ℕ} (hm : 1 < m) (ψ_star : {c : ℝ // 0 < c}) :
    IsReplicationInducing
      (Ω := Fin m → ℝ × ℝ) (Θ := Fin m → {c : ℝ // 0 < c}) (𝔽 := ℝ × ℝ) (𝔽' := ℝ)
      (fun γ ↦ Measure.pi fun j ↦ propExpPairMeasure (γ j).1 ψ_star.1)
      (fun j ω ↦ ω j) (fun y j ↦ ratioStat (y j)) := by
  have H := (isNuisanceFreeReplInducing_propExp_ratio hm).toInterestReplicationInducing
  exact H.isReplicationInducing_at ψ_star

/-- Non-vacuous `IsExchangeabilityInducing` instantiation (Definition 3.1) over the nuisance
slice `γ ↦ Measure.pi (fun j ↦ propExpPairMeasure (γ j).1 ψ_star.1)` for any fixed `ψ_star > 0`.
-/
theorem isExchangeabilityInducing_propExp_ratio {m : ℕ} (hm : 1 < m) (ψ_star : {c : ℝ // 0 < c}) :
    IsExchangeabilityInducing
      (Ω := Fin m → ℝ × ℝ) (Θ := Fin m → {c : ℝ // 0 < c}) (𝔽 := ℝ × ℝ) (𝔽' := ℝ)
      (fun γ ↦ Measure.pi fun j ↦ propExpPairMeasure (γ j).1 ψ_star.1)
      (fun j ω ↦ ω j) (fun y j ↦ ratioStat (y j)) :=
  (isReplicationInducing_propExp_ratio hm ψ_star).isExchangeabilityInducing

/-- Non-vacuous `IsInterestReplicationInducing` instantiation (Definition 3.3) using the
interest-dependent proportional-exponential replicate `propExpReplicate ψ₀.1` with common
`uniformMeasure 0 1` marginal across all nuisance parameters `γ`. -/
theorem isInterestReplicationInducing_propExpReplicate {m : ℕ} (hm : 1 < m) :
    IsInterestReplicationInducing
      (Ω := Fin m → ℝ × ℝ) (Γ := Fin m → {c : ℝ // 0 < c}) (Ψ := {c : ℝ // 0 < c})
      (𝔽 := ℝ × ℝ) (𝔽' := ℝ)
      (fun γ ψ ↦ Measure.pi fun j ↦ propExpPairMeasure (γ j).1 ψ.1)
      (fun j ω ↦ ω j) (fun ψ₀ y j ↦ propExpReplicate ψ₀.1 (y j)) := by
  have hprob : ∀ (γ : Fin m → {c : ℝ // 0 < c}) (ψ : {c : ℝ // 0 < c}) (j : Fin m),
      IsProbabilityMeasure (propExpPairMeasure (γ j).1 ψ.1) := fun γ ψ j ↦
    isProbabilityMeasure_propExpPairMeasure (γ j).2 ψ.2
  have hindY : ∀ (γ : Fin m → {c : ℝ // 0 < c}) (ψ : {c : ℝ // 0 < c}),
      iIndepFun (fun i (ω : Fin m → ℝ × ℝ) ↦ ω i)
        (Measure.pi fun j ↦ propExpPairMeasure (γ j).1 ψ.1) := fun γ ψ ↦ by
    have := fun j ↦ hprob γ ψ j
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  refine
    { hm_gt := hm
      hm_le := le_rfl
      aemeasurable_Y := fun _ _ i ↦ (measurable_pi_apply i).aemeasurable
      measurable_h₀ := fun ψ₀ ↦
        Measurable.of_eval fun j ↦ (measurable_propExpReplicate ψ₀.1).comp (measurable_pi_apply j)
      indep_Y := hindY
      indep_V := fun γ ψ_star ↦
        (hindY γ ψ_star).comp (fun _ ↦ propExpReplicate ψ_star.1)
          (fun _ ↦ measurable_propExpReplicate ψ_star.1)
      nuisanceFree_V := ⟨fun _ ↦ uniformMeasure 0 1, fun γ ψ_star j ↦ ?_⟩ }
  have := fun k ↦ hprob γ ψ_star k
  refine ⟨((measurable_propExpReplicate ψ_star.1).comp (measurable_pi_apply j)).aemeasurable, ?_⟩
  change (Measure.pi fun k ↦ propExpPairMeasure (γ k).1 ψ_star.1).map
      (propExpReplicate ψ_star.1 ∘ Function.eval j) = uniformMeasure 0 1
  rw [← Measure.map_map (measurable_propExpReplicate ψ_star.1) (measurable_pi_apply j),
    (measurePreserving_eval _ j).map_eq]
  exact (hasLaw_propExpReplicate_propExpPairMeasure (γ j).2 ψ_star.2).map_eq

/-! ### Explicit external-randomization instantiation (`defExtReplInducement`, Def 7.1) -/

/-- Shifting a standard uniform variable by any `y : ℝ` modulo `1` preserves `uniformMeasure 0 1`.
-/
theorem uniformMeasure_map_fract_add (y : ℝ) :
    (uniformMeasure 0 1).map (fun u ↦ Int.fract (y + u)) = uniformMeasure 0 1 := by
  have hm : Measurable (fun u : ℝ ↦ Int.fract (y + u)) :=
    measurable_fract.comp (measurable_const.add measurable_id)
  have : IsProbabilityMeasure ((uniformMeasure 0 1).map (fun u ↦ Int.fract (y + u))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext t
  rw [Measure.cdf_map _ _ hm.aemeasurable, cdf_uniformMeasure zero_lt_one, Measure.real,
    uniformMeasure_apply, show (1 : ℝ) - 0 = 1 by ring, ENNReal.ofReal_one, inv_one, one_mul]
  have hr0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hr1 : Int.fract y < 1 := Int.fract_lt_one y
  have hfract_eq : ∀ u, Int.fract (y + u) = Int.fract (Int.fract y + u) := fun u ↦ by
    nth_rw 1 [← Int.floor_add_fract y]
    rw [add_assoc, Int.fract_intCast_add]
  by_cases ht0 : t ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ht0).elim]
    rcases lt_or_eq_of_le ht0 with ht_neg | rfl
    · have hemp : ((fun u ↦ Int.fract (y + u)) ⁻¹' Iic t) ∩ Ioc 0 1 = ∅ := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false,
          iff_false, not_and]
        exact fun h _ _ ↦ by linarith [Int.fract_nonneg (y + u)]
      rw [hemp, measure_empty, ENNReal.toReal_zero]
    · have hsub : ((fun u ↦ Int.fract (y + u)) ⁻¹' Iic (0 : ℝ)) ∩ Ioc 0 1 ⊆ {1 - Int.fract y} := by
        intro u ⟨hu, hu0, hu1⟩
        simp only [mem_preimage, mem_Iic, mem_singleton_iff] at hu ⊢
        have hu_eq0 : Int.fract (Int.fract y + u) = 0 :=
          le_antisymm (hfract_eq u ▸ hu) (Int.fract_nonneg _)
        rw [Int.fract_eq_zero_iff] at hu_eq0
        obtain ⟨n, hn⟩ := hu_eq0
        have hn_gt0 : (0 : ℝ) < (n : ℝ) := by linarith
        have hn_lt2 : (n : ℝ) < 2 := by linarith
        have hn_int : n = 1 := by
          have h0' : (0 : ℤ) < n := Int.cast_pos.mp hn_gt0
          have h2' : n < 2 := Int.cast_lt.mp hn_lt2
          omega
        subst hn_int; push_cast at hn; linarith
      rw [le_antisymm ((measure_mono hsub).trans (by simp)) (by positivity), ENNReal.toReal_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim]; push Not at ht0
    by_cases ht1 : 1 ≤ t
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht1).elim,
        inter_eq_self_of_subset_right (fun u _ ↦ by
          simp only [mem_preimage, mem_Iic]; exact (Int.fract_lt_one _).le.trans ht1),
        Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (ht1 h).elim]; push Not at ht1
      rw [← Measure.restrict_apply' measurableSet_Ioc,
        Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)).symm,
        Measure.restrict_apply' measurableSet_Ico]
      set r := Int.fract y
      by_cases htr : t < r
      · have hset : ((fun u ↦ Int.fract (y + u)) ⁻¹' Iic t) ∩ Ico 0 1 =
            Icc (1 - r) (1 - r + t) := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ico, mem_Icc]
          constructor
          · rintro ⟨hu, hu0, hu1⟩
            rw [hfract_eq u] at hu
            have hge1 : 1 ≤ r + u := by
              by_contra hlt1; push Not at hlt1
              rw [Int.fract_eq_self.mpr ⟨by linarith, hlt1⟩] at hu; linarith
            have hlt2 : r + u < 2 := by linarith
            have hf : Int.fract (r + u) = r + u - 1 := by
              have hfl : ⌊r + u⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith,
                by norm_num; linarith⟩
              rw [Int.fract, hfl]; norm_num
            rw [hf] at hu; exact ⟨by linarith, by linarith⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, by linarith, by linarith⟩
            rw [hfract_eq u]
            have hfl : ⌊r + u⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith,
              by norm_num; linarith⟩
            rw [Int.fract, hfl]; norm_num; linarith
        rw [hset, Real.volume_Icc, show (1 - r + t) - (1 - r) = t by ring,
          ENNReal.toReal_ofReal ht0.le]
        ring
      · push Not at htr
        have hset : ((fun u ↦ Int.fract (y + u)) ⁻¹' Iic t) ∩ Ico 0 1 =
            Icc 0 (t - r) ∪ Ico (1 - r) 1 := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ico, mem_union, mem_Icc]
          constructor
          · rintro ⟨hu, hu0, hu1⟩
            rw [hfract_eq u] at hu
            by_cases hlt1 : r + u < 1
            · left; rw [Int.fract_eq_self.mpr ⟨by linarith, hlt1⟩] at hu
              exact ⟨hu0, by linarith⟩
            · right; push Not at hlt1; exact ⟨by linarith, hu1⟩
          · rintro (⟨hu0, hu1⟩ | ⟨hu0, hu1⟩)
            · refine ⟨?_, hu0, by linarith⟩
              rw [hfract_eq u, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; linarith
            · refine ⟨?_, by linarith, hu1⟩
              rw [hfract_eq u]
              have hfl : ⌊r + u⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith,
                by norm_num; linarith⟩
              rw [Int.fract, hfl]; norm_num; linarith
        have hdisj : Disjoint (Icc (0 : ℝ) (t - r)) (Ico (1 - r) 1) :=
          disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
        rw [hset, measure_union hdisj measurableSet_Ico, Real.volume_Icc, Real.volume_Ico,
          ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by linarith)]
        ring

/-- Under `M θ = (gaussianReal θ 1).prod (Measure.pi (fun _ : Fin m ↦ uniformMeasure 0 1))`,
the coordinate external draws `𝔜 j ω := ω.2 j` satisfy the Rasines–Young independent
external-randomization condition `IsIndependentExtRandomization` relative to `Y ω := ω.1`. -/
theorem isIndependentExtRandomization_fract_add (m : ℕ) :
    IsIndependentExtRandomization
      (Ω := ℝ × (Fin m → ℝ)) (Θ := ℝ) (𝒴 := ℝ) (𝔼 := ℝ)
      (fun θ ↦ (gaussianReal θ 1).prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1))
      Prod.fst (fun j ω ↦ ω.2 j) := by
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1
  have : IsProbabilityMeasure μU := inferInstance
  rw [isIndependentExtRandomization_iff]
  refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
  · have : IsProbabilityMeasure ((gaussianReal θ 1).prod μU) := inferInstance
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun j ↦ ((measurable_pi_apply j).comp measurable_snd).aemeasurable)).mpr ?_
    have hsnd : ((gaussianReal θ 1).prod μU).map Prod.snd = μU := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    calc ((gaussianReal θ 1).prod μU).map (fun ω i ↦ ((fun f ↦ f i) ∘ Prod.snd) ω)
        = ((gaussianReal θ 1).prod μU).map Prod.snd := rfl
      _ = Measure.pi fun _ ↦ uniformMeasure 0 1 := hsnd
      _ = Measure.pi fun j ↦
            ((gaussianReal θ 1).prod μU).map ((fun f ↦ f j) ∘ Prod.snd) := by
          congr 1; funext j
          rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, hsnd,
            (measurePreserving_eval _ j).map_eq]
  · have : IsProbabilityMeasure ((gaussianReal θ 1).prod μU) := inferInstance
    exact ((indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul,
          one_smul, show (fun ω : ℝ × (Fin m → ℝ) ↦ (ω.1, ω.2)) = id from rfl,
          Measure.map_id])).symm

/-- Non-vacuous `IsRandomizedReplicationInducing` instantiation (`defExtReplInducement`, Def 7.1):
for `Y ~ N(θ, 1)` and independent external `𝔜 j ~ U(0, 1)`, modular addition
`V_tilde j = Int.fract (Y + 𝔜 j)` uses both `Y` and `𝔜 j` non-trivially while yielding
`i.i.d. uniformMeasure 0 1` replicates free of `θ` for all `m > 1`. -/
theorem isRandomizedReplicationInducing_fract_add {m : ℕ} (hm : 1 < m) :
    IsRandomizedReplicationInducing
      (Ω := ℝ × (Fin m → ℝ)) (Θ := ℝ) (𝒴 := ℝ) (𝔼 := ℝ) (𝔽' := ℝ)
      (fun θ ↦ (gaussianReal θ 1).prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1))
      Prod.fst (fun j ω ↦ ω.2 j) (fun y e ↦ Int.fract (y + e)) := by
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1
  have hm_h₀ : Measurable (Function.uncurry fun y e : ℝ ↦ Int.fract (y + e)) :=
    measurable_fract.comp (measurable_fst.add measurable_snd)
  have hm_V : ∀ θ : ℝ, ((gaussianReal θ 1).prod μU).map (fun ω j ↦ Int.fract (ω.1 + ω.2 j)) =
      μU := fun θ ↦ by
    have hm_map : Measurable (fun (p : ℝ × (Fin m → ℝ)) j ↦ Int.fract (p.1 + p.2 j)) :=
      Measurable.of_eval fun j ↦
        measurable_fract.comp (measurable_fst.add ((measurable_pi_apply j).comp measurable_snd))
    ext S hS
    rw [Measure.map_apply hm_map hS, Measure.prod_apply (hm_map hS)]
    have hslice : ∀ y : ℝ, μU ((fun e j ↦ Int.fract (y + e j)) ⁻¹' S) = μU S := fun y ↦ by
      have hm_y : Measurable (fun (e : Fin m → ℝ) j ↦ Int.fract (y + e j)) :=
        Measurable.of_eval fun j ↦
          measurable_fract.comp (measurable_const.add (measurable_pi_apply j))
      have hpi : μU.map (fun (e : Fin m → ℝ) j ↦ Int.fract (y + e j)) = μU := by
        calc μU.map (fun (e : Fin m → ℝ) j ↦ Int.fract (y + e j))
            = Measure.pi (fun _ : Fin m ↦ (uniformMeasure 0 1).map (fun u ↦ Int.fract (y + u))) :=
              Measure.pi_map_pi fun _ ↦
                (measurable_fract.comp (measurable_const.add measurable_id)).aemeasurable
          _ = μU := by simp_rw [uniformMeasure_map_fract_add y]; rfl
      rw [← Measure.map_apply hm_y hS, hpi]
    simp_rw [show ∀ y : ℝ, Prod.mk y ⁻¹'
        ((fun p : ℝ × (Fin m → ℝ) ↦ fun j ↦ Int.fract (p.1 + p.2 j)) ⁻¹' S) =
        (fun (e : Fin m → ℝ) j ↦ Int.fract (y + e j)) ⁻¹' S from fun _ ↦ rfl, hslice,
      lintegral_const, measure_univ, mul_one]
  have hLaw_V : ∀ θ j, HasLaw (fun ω : ℝ × (Fin m → ℝ) ↦ Int.fract (ω.1 + ω.2 j))
      (uniformMeasure 0 1) ((gaussianReal θ 1).prod μU) := fun θ j ↦ by
    have hm_j : Measurable (fun ω : ℝ × (Fin m → ℝ) ↦ Int.fract (ω.1 + ω.2 j)) :=
      measurable_fract.comp (measurable_fst.add ((measurable_pi_apply j).comp measurable_snd))
    refine ⟨hm_j.aemeasurable, ?_⟩
    have hm_map : Measurable (fun (p : ℝ × (Fin m → ℝ)) j ↦ Int.fract (p.1 + p.2 j)) :=
      Measurable.of_eval fun k ↦
        measurable_fract.comp (measurable_fst.add ((measurable_pi_apply k).comp measurable_snd))
    calc ((gaussianReal θ 1).prod μU).map (fun ω ↦ Int.fract (ω.1 + ω.2 j))
        = (((gaussianReal θ 1).prod μU).map (fun ω k ↦ Int.fract (ω.1 + ω.2 k))).map
            (Function.eval j) := by
          rw [Measure.map_map (measurable_pi_apply j) hm_map]; rfl
      _ = μU.map (Function.eval j) := by rw [hm_V θ]
      _ = uniformMeasure 0 1 := (measurePreserving_eval _ j).map_eq
  refine
    { hm_gt := hm
      aemeasurable_Y := fun _ ↦ measurable_fst.aemeasurable
      aemeasurable_ext := fun _ j ↦ ((measurable_pi_apply j).comp measurable_snd).aemeasurable
      measurable_h₀ := hm_h₀
      indep_V := fun θ ↦ ?_
      identDistrib_V := fun θ j k ↦ (hLaw_V θ j).identDistrib (hLaw_V θ k) }
  exact (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hLaw_V θ j).aemeasurable)).mpr
    (by rw [hm_V θ]; dsimp only [μU]; congr 1; funext j; exact (hLaw_V θ j).map_eq.symm)

end Papers.arxiv_2603_27718
