module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, "Minimax Quantile
Lower Bounds for Interactive Statistical Decision Making with Privacy", arXiv:2606.23096 (v1),
https://arxiv.org/abs/2606.23096. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2606_23096/README.md. -/

public import Papers.arxiv_2606_23096.BanditModel
public import Papers.arxiv_2606_23096.GaussianPrivatization

/-!
# Two-Armed Gaussian Bandits Under Coordinatewise Gaussian MI Privacy

This module formalizes Section VI.E (`\label{sec:private-bandit}`, Theorem 10), the Section VI.F
bandit privacy-budget comparison, and the Appendix proof of Theorem 10 of Raghav Bongole,
Amirreza
Zamani, Tobias J. Oechtering, and Mikael Skoglund, *"Minimax Quantile Lower Bounds for Interactive
Statistical Decision Making with Privacy"* (`arXiv:2606.23096v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_23096.GPrivateBanditRule`, `Papers.arxiv_2606_23096.gmiBanditJointSY`,
  `Papers.arxiv_2606_23096.snd_gmiBanditJointSY`: online coordinatewise Gaussian MI-private
  bandit policies, joint raw/privatized transcript law, and variance-inflated released marginal.
- `Papers.arxiv_2606_23096.nsmul_scalarGaussianChannelMI_le_mutualInfo_gmiBanditJointSY`,
  `Papers.arxiv_2606_23096.mutualInfo_gmiBanditJointSY_constArm`: inductive mutual-information
  chain-rule lower bound across adaptive horizon `T` and exact attainment on constant-arm models.
- `Papers.arxiv_2606_23096.hasGaussianNoiseFloor_gmiTwoArmBandit`,
  `Papers.arxiv_2606_23096.hasGaussianTwoPointHardness_gmiTwoArmBandit`: verification of
  Assumptions 1–2 for bounded-mean two-armed Gaussian bandits under online Gaussian MI privacy.
- `Papers.arxiv_2606_23096.private_two_armed_gaussian_bandit_minimax_quantile`,
  `Papers.arxiv_2606_23096.private_two_armed_gaussian_bandit_minimax_quantile_of_le`: minimax
  quantile lower bound for MI-private two-armed Gaussian bandits.
- `Papers.arxiv_2606_23096.antitoneOn_private_bandit_lower_bound`,
  `Papers.arxiv_2606_23096.tendsto_private_bandit_lower_bound_atTop`: privacy-budget comparisons
  and infinite-budget recovery.

## Source correspondence

- `\label{sec:private-bandit}` (Section VI.E) → `Papers.arxiv_2606_23096.GPrivateBanditRule`,
  `Papers.arxiv_2606_23096.gmiBanditJointSY`, `Papers.arxiv_2606_23096.snd_gmiBanditJointSY`,
  `Papers.arxiv_2606_23096.nsmul_scalarGaussianChannelMI_le_mutualInfo_gmiBanditJointSY`,
  `Papers.arxiv_2606_23096.fst_gmiBanditJointSY_constArm`,
  `Papers.arxiv_2606_23096.mutualInfo_gmiBanditJointSY_constArm`,
  `Papers.arxiv_2606_23096.nonempty_miPrivateClass_gmiBandit`,
  `Papers.arxiv_2606_23096.gmiTwoArmBanditJointSY`,
  `Papers.arxiv_2606_23096.hasGaussianNoiseFloor_gmiTwoArmBandit`,
  `Papers.arxiv_2606_23096.hasGaussianTwoPointHardness_gmiTwoArmBandit`
- `\label{thm:private-bandit}` (Theorem 10) →
  `Papers.arxiv_2606_23096.private_two_armed_gaussian_bandit_minimax_quantile`,
  `Papers.arxiv_2606_23096.private_two_armed_gaussian_bandit_minimax_quantile_of_le`,
  `Papers.arxiv_2606_23096.private_two_armed_gaussian_bandit_minimax_quantile_of_ge`,
  `Papers.arxiv_2606_23096.private_two_armed_gaussian_bandit_nonvacuous`
- `\label{sec:comparison}` (Section VI.F) →
  `Papers.arxiv_2606_23096.antitoneOn_private_bandit_lower_bound`,
  `Papers.arxiv_2606_23096.tendsto_private_bandit_lower_bound_atTop`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23096

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

attribute [local instance] BanditPolicy.isMarkov
/-! ### Measure-theoretic product and conditional-channel helpers -/

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable)
    (by simpa [MeasurableEquiv.map_symm_map] using
      klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable)

private lemma fst_map_prodCongr {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ρ : Measure (α × β)) (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    (ρ.map (e₁.prodCongr e₂)).fst = ρ.fst.map e₁ := by
  rw [Measure.fst, Measure.map_map measurable_fst (e₁.prodCongr e₂).measurable,
    show Prod.fst ∘ ⇑(e₁.prodCongr e₂) = ⇑e₁ ∘ Prod.fst from rfl,
    ← Measure.map_map e₁.measurable measurable_fst, ← Measure.fst]

private lemma snd_map_prodCongr {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ρ : Measure (α × β)) (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    (ρ.map (e₁.prodCongr e₂)).snd = ρ.snd.map e₂ := by
  rw [Measure.snd, Measure.map_map measurable_snd (e₁.prodCongr e₂).measurable,
    show Prod.snd ∘ ⇑(e₁.prodCongr e₂) = ⇑e₂ ∘ Prod.snd from rfl,
    ← Measure.map_map e₂.measurable measurable_snd, ← Measure.snd]

private lemma mutualInfo_map_prodCongr {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    InformationTheory.mutualInfo (ρ.map (e₁.prodCongr e₂)) = InformationTheory.mutualInfo ρ := by
  have heq : ⇑(e₁.prodCongr e₂) = Prod.map ⇑e₁ ⇑e₂ := rfl
  refine le_antisymm (by rw [heq]; exact mutualInfo_map_prodMap_le ρ e₁.measurable e₂.measurable) ?_
  have hsymm : (ρ.map (e₁.prodCongr e₂)).map (Prod.map ⇑e₁.symm ⇑e₂.symm) = ρ :=
    MeasurableEquiv.map_symm_map (e₁.prodCongr e₂)
  simpa [hsymm] using
    mutualInfo_map_prodMap_le (ρ.map (e₁.prodCongr e₂)) e₁.symm.measurable e₂.symm.measurable

private lemma eq_of_subsingleton_prob {X : Type*} [MeasurableSpace X] [Subsingleton X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _; rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]

private def prodCrossEquiv (α β γ δ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] : ((α × γ) × (β × δ)) ≃ᵐ ((α × β) × (γ × δ)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma map_prodCrossEquiv_compProd_parallelComp {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (μ₁ : Measure α) (μ₂ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (κ₁ : Kernel α β) (κ₂ : Kernel γ δ)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    (((μ₁.prod μ₂) ⊗ₘ (κ₁ ∥ₖ κ₂)).map (prodCrossEquiv α β γ δ)) =
      (μ₁ ⊗ₘ κ₁).prod (μ₂ ⊗ₘ κ₂) := by
  let e := prodCrossEquiv α β γ δ
  refine (Measure.prod_eq fun u v hu hv ↦ ?_).symm
  rw [MeasurableEquiv.map_apply, Measure.compProd_apply (e.measurable (hu.prod hv))]
  have hslice : ∀ p : α × γ, (κ₁ ∥ₖ κ₂) p (Prod.mk p ⁻¹' (e ⁻¹' (u ×ˢ v))) =
      κ₁ p.1 (Prod.mk p.1 ⁻¹' u) * κ₂ p.2 (Prod.mk p.2 ⁻¹' v) := fun p ↦ by
    have hpre : Prod.mk p ⁻¹' (e ⁻¹' (u ×ˢ v)) = (Prod.mk p.1 ⁻¹' u) ×ˢ (Prod.mk p.2 ⁻¹' v) := by
      ext ⟨b, d⟩; simp [e, prodCrossEquiv]
    rw [hpre, Kernel.parallelComp_apply_prod]
  simp_rw [hslice]
  rw [lintegral_prod_mul (Kernel.measurable_kernel_prodMk_left hu).aemeasurable
    (Kernel.measurable_kernel_prodMk_left hv).aemeasurable,
    ← Measure.compProd_apply hu, ← Measure.compProd_apply hv]

private lemma fst_fst_map_prodCrossEquiv {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (ρ : Measure (α × γ))
    [IsProbabilityMeasure ρ] (κ : Kernel (α × γ) (β × δ)) [IsMarkovKernel κ] :
    (((ρ ⊗ₘ κ).map (prodCrossEquiv α β γ δ)).fst).fst = ρ.fst := by
  let e := prodCrossEquiv α β γ δ
  rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_fst,
    Measure.map_map (measurable_fst.comp measurable_fst) e.measurable,
    show (Prod.fst ∘ Prod.fst) ∘ ⇑e = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst, ← Measure.fst, ← Measure.fst,
    Measure.fst_compProd]

private lemma snd_map_prodCrossEquiv_eq_compProd {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (ρ : Measure (α × γ))
    [IsProbabilityMeasure ρ] (κ : Kernel (α × γ) (β × δ)) [IsMarkovKernel κ] (η : Kernel γ δ)
    [IsMarkovKernel η] (hκ_snd : ∀ p : α × γ, (κ p).snd = η p.2) :
    ((ρ ⊗ₘ κ).map (prodCrossEquiv α β γ δ)).snd = ρ.snd ⊗ₘ η := by
  ext s hs
  let e := prodCrossEquiv α β γ δ
  rw [Measure.snd_apply hs, Measure.map_apply e.measurable (measurable_snd hs),
    Measure.compProd_apply (e.measurable (measurable_snd hs)), Measure.compProd_apply hs,
    Measure.snd, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
  refine lintegral_congr fun ⟨a, c⟩ ↦ ?_
  have hpre : Prod.mk (a, c) ⁻¹' (⇑e ⁻¹' (Prod.snd ⁻¹' s)) = Prod.snd ⁻¹' (Prod.mk c ⁻¹' s) := rfl
  rw [hpre, ← Measure.snd_apply (measurable_prodMk_left hs), hκ_snd (a, c)]

private lemma mutualInfo_map_prodCrossEquiv_eq {α γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] (ρ : Measure (α × γ)) [IsProbabilityMeasure ρ]
    (κ : Kernel (α × γ) (ℝ × ℝ)) [IsMarkovKernel κ] (ξ : Kernel α ℝ) [IsMarkovKernel ξ]
    (η : Kernel γ ℝ) [IsMarkovKernel η]
    (hξ : ρ.fst ⊗ₘ ξ = ((ρ ⊗ₘ κ).map (prodCrossEquiv α ℝ γ ℝ)).fst)
    (hκ_snd : ∀ p : α × γ, (κ p).snd = η p.2) :
    InformationTheory.mutualInfo ((ρ ⊗ₘ κ).map (prodCrossEquiv α ℝ γ ℝ)) =
      InformationTheory.mutualInfo ρ +
        ∫⁻ p, (InformationTheory.mutualInfo (κ p) + klDiv (κ p).fst (ξ p.1)) ∂ρ := by
  let e := prodCrossEquiv α ℝ γ ℝ
  have hprod : ((ρ ⊗ₘ κ).map e).fst.prod ((ρ ⊗ₘ κ).map e).snd =
      ((ρ.fst.prod ρ.snd) ⊗ₘ (ξ ∥ₖ η)).map e := by
    rw [← hξ, snd_map_prodCrossEquiv_eq_compProd ρ κ η hκ_snd,
      map_prodCrossEquiv_compProd_parallelComp]
  rw [mutualInfo_def, hprod, klDiv_map_measurableEquiv _ _ e,
    TauCeti.klDiv_compProd_eq_add_lintegral, ← mutualInfo_def]
  exact congrArg _ (lintegral_congr fun p ↦ by
    rw [Kernel.parallelComp_apply, klDiv_prod_eq_mutualInfo_add, hκ_snd p, klDiv_self, add_zero])

private lemma fst_map_prodCrossEquiv_prod {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (P₁ : Measure (α × γ)) (P₂ : Measure (β × δ)) [IsProbabilityMeasure P₂] :
    ((P₁.prod P₂).map (prodCrossEquiv α β γ δ)).fst = P₁.fst.prod P₂.fst := by
  let e := prodCrossEquiv α β γ δ
  rw [Measure.fst, Measure.map_map measurable_fst e.measurable,
    show Prod.fst ∘ ⇑e = Prod.map Prod.fst Prod.fst from rfl,
    ← Measure.map_prod_map P₁ P₂ measurable_fst measurable_fst, ← Measure.fst, ← Measure.fst]

private lemma mutualInfo_map_prodCrossEquiv_prod {α γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] (P₁ : Measure (α × γ)) (P₂ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    InformationTheory.mutualInfo ((P₁.prod P₂).map (prodCrossEquiv α ℝ γ ℝ)) =
      InformationTheory.mutualInfo P₁ + InformationTheory.mutualInfo P₂ := by
  have hξ : P₁.fst ⊗ₘ Kernel.const α P₂.fst =
      ((P₁ ⊗ₘ Kernel.const (α × γ) P₂).map (prodCrossEquiv α ℝ γ ℝ)).fst := by
    rw [Measure.compProd_const, Measure.compProd_const, fst_map_prodCrossEquiv_prod]
  have h := mutualInfo_map_prodCrossEquiv_eq P₁ (Kernel.const (α × γ) P₂)
    (Kernel.const α P₂.fst) (Kernel.const γ P₂.snd) hξ (fun _ ↦ rfl)
  rw [Measure.compProd_const] at h
  simpa [Kernel.const_apply] using h

/-! ### Coordinatewise Gaussian MI-private adaptive bandit model -/

/-- Coordinatewise Gaussian MI-private $K$-armed bandit decision rule over horizon `T`, pairing a
per-round additive Gaussian privatization variance `σSq : ℝ≥0` with an adaptive bandit policy
`policy : BanditPolicy K T` acting solely on privatized transcripts. -/
structure GPrivateBanditRule (K T : ℕ) where
  /-- Per-round additive Gaussian privatization noise variance `\sigma^2 \ge 0`. -/
  σSq : ℝ≥0
  /-- Adaptive action-selection policy acting solely on privatized histories. -/
  policy : BanditPolicy K T

instance instNonemptyGPrivateBanditRule {K T : ℕ} [NeZero K] :
    Nonempty (GPrivateBanditRule K T) := ⟨⟨0, BanditPolicy.constArm T 0⟩⟩

/-- Constant-arm coordinatewise Gaussian MI-private bandit rule selecting arm `a₀` at every round
with per-round Gaussian noise variance `v`. -/
noncomputable def GPrivateBanditRule.constArm {K : ℕ} (T : ℕ) (v : ℝ≥0) (a₀ : Fin K) :
    GPrivateBanditRule K T :=
  ⟨v, ⟨fun _ ↦ Kernel.const _ (Measure.dirac a₀), fun _ ↦ inferInstance⟩⟩

@[simp, grind =]
theorem GPrivateBanditRule.constArm_σSq {K : ℕ} (T : ℕ) (v : ℝ≥0) (a₀ : Fin K) :
    (GPrivateBanditRule.constArm T v a₀).σSq = v := by rfl

@[simp, grind =]
theorem GPrivateBanditRule.constArm_actKernel {K : ℕ} (T : ℕ) (v : ℝ≥0) (a₀ : Fin K) (s : Fin T) :
    (GPrivateBanditRule.constArm T v a₀).policy.actKernel s = Kernel.const _ (Measure.dirac a₀) :=
  by rfl

/-- Measurable equivalence appending a final raw reward `ℝ` to `Fin t → ℝ`. -/
def rewardSnocEquiv (t : ℕ) : ((Fin t → ℝ) × ℝ) ≃ᵐ (Fin (t + 1) → ℝ) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ ℝ) (Fin.last t)).symm

/-- Single-round raw-and-privatized Gaussian reward kernel
`a ↦ gaussianReal (μ a) 1 ⊗ₘ scalarGaussianChannel v` on `Fin K`. -/
noncomputable def gmiRewardPairKernel {K : ℕ} (μ : Fin K → ℝ) (v : ℝ≥0) :
    Kernel (Fin K) (ℝ × ℝ) :=
  Kernel.ofFunOfCountable fun a ↦ gaussianReal (μ a) 1 ⊗ₘ scalarGaussianChannel v

@[simp, grind =]
theorem gmiRewardPairKernel_apply {K : ℕ} (μ : Fin K → ℝ) (v : ℝ≥0) (a : Fin K) :
    gmiRewardPairKernel μ v a = gaussianReal (μ a) 1 ⊗ₘ scalarGaussianChannel v := by rfl

instance instIsMarkovKernelGmiRewardPairKernel {K : ℕ} (μ : Fin K → ℝ) (v : ℝ≥0) :
    IsMarkovKernel (gmiRewardPairKernel μ v) :=
  ⟨fun a ↦ by rw [gmiRewardPairKernel_apply]; infer_instance⟩

private noncomputable def gmiActionJoint {K t : ℕ}
    (ρ : Measure ((Fin t → ℝ) × BanditTranscript K t))
    (π_t : Kernel (BanditTranscript K t) (Fin K)) :
    Measure ((Fin t → ℝ) × (BanditTranscript K t × Fin K)) :=
  (ρ ⊗ₘ π_t.prodMkLeft (Fin t → ℝ)).map MeasurableEquiv.prodAssoc

private instance instIsProbabilityMeasureGmiActionJoint {K t : ℕ}
    (ρ : Measure ((Fin t → ℝ) × BanditTranscript K t)) [IsProbabilityMeasure ρ]
    (π_t : Kernel (BanditTranscript K t) (Fin K)) [IsMarkovKernel π_t] :
    IsProbabilityMeasure (gmiActionJoint ρ π_t) := by dsimp [gmiActionJoint]; infer_instance

private lemma fst_gmiActionJoint {K t : ℕ}
    (ρ : Measure ((Fin t → ℝ) × BanditTranscript K t)) [IsProbabilityMeasure ρ]
    (π_t : Kernel (BanditTranscript K t) (Fin K)) [IsMarkovKernel π_t] :
    (gmiActionJoint ρ π_t).fst = ρ.fst := by
  rw [gmiActionJoint, Measure.fst,
    Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.measurable,
    show Prod.fst ∘ ⇑MeasurableEquiv.prodAssoc = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst, ← Measure.fst, ← Measure.fst,
    Measure.fst_compProd]

private lemma snd_gmiActionJoint {K t : ℕ}
    (ρ : Measure ((Fin t → ℝ) × BanditTranscript K t)) [IsProbabilityMeasure ρ]
    (π_t : Kernel (BanditTranscript K t) (Fin K)) [IsMarkovKernel π_t] :
    (gmiActionJoint ρ π_t).snd = ρ.snd ⊗ₘ π_t := by
  ext s hs
  rw [gmiActionJoint, Measure.snd_apply hs,
    Measure.map_apply MeasurableEquiv.prodAssoc.measurable (measurable_snd hs),
    Measure.compProd_apply (MeasurableEquiv.prodAssoc.measurable (measurable_snd hs)),
    Measure.compProd_apply hs, Measure.snd,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
  rfl

private lemma mutualInfo_gmiActionJoint {K t : ℕ}
    (ρ : Measure ((Fin t → ℝ) × BanditTranscript K t)) [IsProbabilityMeasure ρ]
    (π_t : Kernel (BanditTranscript K t) (Fin K)) [IsMarkovKernel π_t] :
    InformationTheory.mutualInfo (gmiActionJoint ρ π_t) = InformationTheory.mutualInfo ρ := by
  rw [gmiActionJoint, show ⇑(MeasurableEquiv.prodAssoc :
      (((Fin t → ℝ) × BanditTranscript K t) × Fin K) ≃ᵐ _) = fun p ↦ (p.1.1, (p.1.2, p.2)) from rfl,
    mutualInfo_compProd_prodMkLeft_eq]

private noncomputable def gmiRoundPairKernel {K t : ℕ} (μ : Fin K → ℝ) (v : ℝ≥0) :
    Kernel ((Fin t → ℝ) × (BanditTranscript K t × Fin K)) (ℝ × ℝ) :=
  Kernel.comap (gmiRewardPairKernel μ v) (fun p ↦ p.2.2) (measurable_snd.comp measurable_snd)

private instance instIsMarkovKernelGmiRoundPairKernel {K t : ℕ} (μ : Fin K → ℝ) (v : ℝ≥0) :
    IsMarkovKernel (gmiRoundPairKernel (t := t) μ v) := by
  dsimp [gmiRoundPairKernel]; infer_instance

private lemma snd_gmiRoundPairKernel {K t : ℕ} (μ : Fin K → ℝ) (v : ℝ≥0)
    (p : (Fin t → ℝ) × (BanditTranscript K t × Fin K)) :
    (gmiRoundPairKernel μ v p).snd =
      ((banditRewardKernel fun a ↦ gaussianReal (μ a) (1 + v)).prodMkLeft
        (BanditTranscript K t)) p.2 := by
  change (gaussianReal (μ p.2.2) 1 ⊗ₘ scalarGaussianChannel v).snd = _
  rw [Measure.snd_compProd, scalarGaussianChannel_comp_gaussianReal,
    Kernel.prodMkLeft_apply, banditRewardKernel_apply]

private noncomputable def gmiRoundPreSnoc {K t : ℕ}
    (ρ : Measure ((Fin t → ℝ) × BanditTranscript K t))
    (π_t : Kernel (BanditTranscript K t) (Fin K)) (μ : Fin K → ℝ) (v : ℝ≥0) :
    Measure (((Fin t → ℝ) × ℝ) × ((BanditTranscript K t × Fin K) × ℝ)) :=
  (gmiActionJoint ρ π_t ⊗ₘ gmiRoundPairKernel μ v).map
    (prodCrossEquiv (Fin t → ℝ) ℝ (BanditTranscript K t × Fin K) ℝ)

private instance instIsProbabilityMeasureGmiRoundPreSnoc {K t : ℕ}
    (ρ : Measure ((Fin t → ℝ) × BanditTranscript K t)) [IsProbabilityMeasure ρ]
    (π_t : Kernel (BanditTranscript K t) (Fin K)) [IsMarkovKernel π_t]
    (μ : Fin K → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (gmiRoundPreSnoc ρ π_t μ v) := by
  dsimp [gmiRoundPreSnoc]; infer_instance

/-- Recursive joint `(S, Y)` law on `(Fin T → ℝ) × BanditTranscript K T` for a coordinatewise
Gaussian MI-private $K$-armed bandit rule `rule` under arm means `μ : Fin K → ℝ`. -/
noncomputable def gmiBanditJointSY {K : ℕ} :
    {T : ℕ} → (μ : Fin K → ℝ) → (rule : GPrivateBanditRule K T) →
      Measure ((Fin T → ℝ) × BanditTranscript K T)
  | 0, _, _ => Measure.dirac (Fin.elim0, Fin.elim0)
  | t + 1, μ, rule =>
      (gmiRoundPreSnoc (gmiBanditJointSY μ ⟨rule.σSq, rule.policy.init⟩)
        (rule.policy.actKernel (Fin.last t)) μ rule.σSq).map
        ((rewardSnocEquiv t).prodCongr (MeasurableEquiv.prodAssoc.trans (banditSnocEquiv K t)))

@[simp, grind =]
theorem gmiBanditJointSY_zero {K : ℕ} (μ : Fin K → ℝ) (rule : GPrivateBanditRule K 0) :
    gmiBanditJointSY μ rule = Measure.dirac (Fin.elim0, Fin.elim0) := by rfl

private lemma gmiBanditJointSY_succ {K t : ℕ} (μ : Fin K → ℝ)
    (rule : GPrivateBanditRule K (t + 1)) :
    gmiBanditJointSY μ rule =
      (gmiRoundPreSnoc (gmiBanditJointSY μ ⟨rule.σSq, rule.policy.init⟩)
        (rule.policy.actKernel (Fin.last t)) μ rule.σSq).map
        ((rewardSnocEquiv t).prodCongr (MeasurableEquiv.prodAssoc.trans (banditSnocEquiv K t))) :=
  rfl

instance instIsProbabilityMeasureGmiBanditJointSY {K T : ℕ} (μ : Fin K → ℝ)
    (rule : GPrivateBanditRule K T) : IsProbabilityMeasure (gmiBanditJointSY μ rule) := by
  induction T with
  | zero => rw [gmiBanditJointSY_zero]; infer_instance
  | succ t ih =>
      rw [gmiBanditJointSY_succ]
      have : IsProbabilityMeasure (gmiBanditJointSY μ ⟨rule.σSq, rule.policy.init⟩) :=
        ih ⟨rule.σSq, rule.policy.init⟩
      infer_instance

/-- Exact released-transcript marginal law of a coordinatewise Gaussian MI-private bandit rule:
the privatized transcript `Y` has distribution `gaussianBanditLaw rule.policy μ (1 + rule.σSq)`. -/
@[simp, grind =]
theorem snd_gmiBanditJointSY {K T : ℕ} (μ : Fin K → ℝ) (rule : GPrivateBanditRule K T) :
    (gmiBanditJointSY μ rule).snd = gaussianBanditLaw rule.policy μ (1 + rule.σSq) := by
  induction T with
  | zero =>
      rw [gmiBanditJointSY_zero, gaussianBanditLaw_def, banditTranscriptLaw_zero]
      exact eq_of_subsingleton_prob _ _
  | succ t ih =>
      set ρ₀ := gmiBanditJointSY μ ⟨rule.σSq, rule.policy.init⟩
      let π_t : Kernel (BanditTranscript K t) (Fin K) := rule.policy.actKernel (Fin.last t)
      let ν' : Fin K → Measure ℝ := fun a ↦ gaussianReal (μ a) (1 + rule.σSq)
      let η := (banditRewardKernel ν').prodMkLeft (BanditTranscript K t)
      have hstep : π_t ⊗ₖ η = banditStepKernel π_t ν' := by
        ext h : 1
        rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft,
          banditStepKernel_apply]
      have hQ_snd : (gmiRoundPreSnoc ρ₀ π_t μ rule.σSq).snd = (ρ₀.snd ⊗ₘ π_t) ⊗ₘ η := by
        rw [gmiRoundPreSnoc, snd_map_prodCrossEquiv_eq_compProd _ _ η
          (snd_gmiRoundPairKernel μ rule.σSq), snd_gmiActionJoint]
      rw [gmiBanditJointSY_succ, snd_map_prodCongr, hQ_snd, MeasurableEquiv.coe_trans,
        ← Measure.map_map (banditSnocEquiv K t).measurable MeasurableEquiv.prodAssoc.measurable,
        Measure.compProd_assoc', hstep, ih ⟨rule.σSq, rule.policy.init⟩, gaussianBanditLaw_def,
        gaussianBanditLaw_def, banditTranscriptLaw_succ]

/-! ### Mutual-information chain-rule lower bound and constant-arm attainment -/

/-- Inductive mutual-information chain-rule lower bound: for any mean vector `μ : Fin K → ℝ` and
any adaptive coordinatewise Gaussian MI-private bandit rule `rule : GPrivateBanditRule K T`,
`T • scalarGaussianChannelMI rule.σSq ≤ mutualInfo (gmiBanditJointSY μ rule)`. -/
theorem nsmul_scalarGaussianChannelMI_le_mutualInfo_gmiBanditJointSY {K T : ℕ}
    (μ : Fin K → ℝ) (rule : GPrivateBanditRule K T) :
    T • scalarGaussianChannelMI rule.σSq ≤
      InformationTheory.mutualInfo (gmiBanditJointSY μ rule) := by
  induction T with
  | zero => simp
  | succ t ih =>
      set ρ₀ := gmiBanditJointSY μ ⟨rule.σSq, rule.policy.init⟩
      let π_t : Kernel (BanditTranscript K t) (Fin K) := rule.policy.actKernel (Fin.last t)
      set ρ_UHA := gmiActionJoint ρ₀ π_t
      set Q := gmiRoundPreSnoc ρ₀ π_t μ rule.σSq
      let η := (banditRewardKernel fun a ↦ gaussianReal (μ a) (1 + rule.σSq)).prodMkLeft
        (BanditTranscript K t)
      have hdis : ρ_UHA.fst ⊗ₘ Q.fst.condKernel = Q.fst := by
        rw [← fst_fst_map_prodCrossEquiv ρ_UHA (gmiRoundPairKernel μ rule.σSq)]
        exact Q.fst.disintegrate Q.fst.condKernel
      have hmi_Q : InformationTheory.mutualInfo Q =
          InformationTheory.mutualInfo ρ₀ +
            ∫⁻ p, (InformationTheory.mutualInfo (gmiRoundPairKernel μ rule.σSq p) +
              klDiv (gmiRoundPairKernel μ rule.σSq p).fst (Q.fst.condKernel p.1)) ∂ρ_UHA := by
        rw [← mutualInfo_gmiActionJoint ρ₀ π_t]
        exact mutualInfo_map_prodCrossEquiv_eq ρ_UHA (gmiRoundPairKernel μ rule.σSq)
          Q.fst.condKernel η hdis (snd_gmiRoundPairKernel μ rule.σSq)
      have hint_ge : scalarGaussianChannelMI rule.σSq ≤
          ∫⁻ p, (InformationTheory.mutualInfo (gmiRoundPairKernel μ rule.σSq p) +
            klDiv (gmiRoundPairKernel μ rule.σSq p).fst (Q.fst.condKernel p.1)) ∂ρ_UHA := by
        calc
          scalarGaussianChannelMI rule.σSq =
              ∫⁻ _ : (Fin t → ℝ) × (BanditTranscript K t × Fin K),
                scalarGaussianChannelMI rule.σSq ∂ρ_UHA := by simp
          _ ≤ _ := lintegral_mono fun p ↦ by
              change _ ≤ InformationTheory.mutualInfo
                (gaussianReal (μ p.2.2) 1 ⊗ₘ scalarGaussianChannel rule.σSq) + _
              rw [mutualInfo_gaussianReal_scalarGaussianChannel]; exact le_self_add
      rw [gmiBanditJointSY_succ, mutualInfo_map_prodCongr, hmi_Q, succ_nsmul]
      exact add_le_add (ih ⟨rule.σSq, rule.policy.init⟩) hint_ge

private lemma gmiRoundPreSnoc_eq_prod_of_const {K t : ℕ}
    (ρ : Measure ((Fin t → ℝ) × BanditTranscript K t)) [IsProbabilityMeasure ρ]
    (μ : Fin K → ℝ) (v : ℝ≥0) (a₀ : Fin K) :
    gmiRoundPreSnoc ρ (Kernel.const (BanditTranscript K t) (Measure.dirac a₀)) μ v =
      ((gmiActionJoint ρ (Kernel.const (BanditTranscript K t) (Measure.dirac a₀))).prod
        (gaussianReal (μ a₀) 1 ⊗ₘ scalarGaussianChannel v)).map
        (prodCrossEquiv (Fin t → ℝ) ℝ (BanditTranscript K t × Fin K) ℝ) := by
  let π_t : Kernel (BanditTranscript K t) (Fin K) := Kernel.const _ (Measure.dirac a₀)
  have hae : gmiRoundPairKernel μ v =ᵐ[gmiActionJoint ρ π_t]
      Kernel.const _ (gaussianReal (μ a₀) 1 ⊗ₘ scalarGaussianChannel v) := by
    have hm : MeasurableSet ({p : (Fin t → ℝ) × (BanditTranscript K t × Fin K) | p.2.2 ≠ a₀}) :=
      (measurable_snd.comp measurable_snd) (measurableSet_singleton a₀).compl
    have hnull : gmiActionJoint ρ π_t {p | p.2.2 ≠ a₀} = 0 := by
      rw [gmiActionJoint, Measure.map_apply MeasurableEquiv.prodAssoc.measurable hm,
        Measure.compProd_apply (MeasurableEquiv.prodAssoc.measurable hm)]
      refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
      have hpre : Prod.mk x ⁻¹' (⇑MeasurableEquiv.prodAssoc ⁻¹' {p | p.2.2 ≠ a₀}) = {a₀}ᶜ := by
        ext a; simp [MeasurableEquiv.prodAssoc]
      rw [hpre, Kernel.prodMkLeft_apply, Kernel.const_apply]; simp
    filter_upwards [ae_iff.mpr hnull] with p hp
    change gaussianReal (μ p.2.2) 1 ⊗ₘ scalarGaussianChannel v = _
    rw [hp, Kernel.const_apply]
  rw [gmiRoundPreSnoc, Measure.compProd_congr hae, Measure.compProd_const]

private lemma fst_and_mutualInfo_of_actKernel_const {K : ℕ} (μ : Fin K → ℝ) (a₀ : Fin K) :
    ∀ {T : ℕ} (rule : GPrivateBanditRule K T),
      (∀ s : Fin T, rule.policy.actKernel s = Kernel.const _ (Measure.dirac a₀)) →
      (gmiBanditJointSY μ rule).fst = (Measure.pi fun _ : Fin T ↦ gaussianReal (μ a₀) 1) ∧
        InformationTheory.mutualInfo (gmiBanditJointSY μ rule) =
          T • scalarGaussianChannelMI rule.σSq
  | 0, rule, _ =>
      ⟨eq_of_subsingleton_prob _ _, by
        rw [gmiBanditJointSY_zero, zero_smul, ← Measure.dirac_prod_dirac, mutualInfo_prod]⟩
  | t + 1, rule, hpol => by
      have hlast : (rule.policy.actKernel (Fin.last t) : Kernel (BanditTranscript K t) (Fin K)) =
          Kernel.const (BanditTranscript K t) (Measure.dirac a₀) := hpol (Fin.last t)
      obtain ⟨ih_fst, ih_mi⟩ := fst_and_mutualInfo_of_actKernel_const μ a₀
        ⟨rule.σSq, rule.policy.init⟩ fun s ↦ by
          rw [BanditPolicy.init_actKernel]; exact hpol s.castSucc
      refine ⟨?_, ?_⟩
      · have hswap : ((Measure.pi fun _ : Fin t ↦ gaussianReal (μ a₀) 1).prod
            (gaussianReal (μ a₀) 1)).map MeasurableEquiv.prodComm =
            (gaussianReal (μ a₀) 1).prod (Measure.pi fun _ : Fin t ↦ gaussianReal (μ a₀) 1) :=
          Measure.prod_swap
        rw [gmiBanditJointSY_succ, fst_map_prodCongr, hlast, gmiRoundPreSnoc_eq_prod_of_const,
          fst_map_prodCrossEquiv_prod, fst_gmiActionJoint, Measure.fst_compProd, ih_fst,
          rewardSnocEquiv, MeasurableEquiv.coe_trans,
          ← Measure.map_map (MeasurableEquiv.measurable _) MeasurableEquiv.prodComm.measurable,
          hswap]
        exact (measurePreserving_piFinSuccAbove
          (fun _ : Fin (t + 1) ↦ gaussianReal (μ a₀) 1) (Fin.last t)).symm.map_eq
      · rw [gmiBanditJointSY_succ, mutualInfo_map_prodCongr, hlast,
          gmiRoundPreSnoc_eq_prod_of_const, mutualInfo_map_prodCrossEquiv_prod,
          mutualInfo_gmiActionJoint, ih_mi, mutualInfo_gaussianReal_scalarGaussianChannel,
          succ_nsmul]

/-- Under `GPrivateBanditRule.constArm T v a₀`, the raw-reward marginal is
`Measure.pi (fun _ : Fin T ↦ gaussianReal (μ a₀) 1)`. -/
theorem fst_gmiBanditJointSY_constArm {K T : ℕ} (μ : Fin K → ℝ) (v : ℝ≥0) (a₀ : Fin K) :
    (gmiBanditJointSY μ (GPrivateBanditRule.constArm T v a₀)).fst =
      Measure.pi fun _ : Fin T ↦ gaussianReal (μ a₀) 1 :=
  (fst_and_mutualInfo_of_actKernel_const μ a₀ _ fun _ ↦ rfl).1

/-- Exact mutual-information attainment for `GPrivateBanditRule.constArm T v a₀`:
`mutualInfo (gmiBanditJointSY μ (constArm T v a₀)) = T • scalarGaussianChannelMI v`. -/
theorem mutualInfo_gmiBanditJointSY_constArm {K T : ℕ} (μ : Fin K → ℝ) (v : ℝ≥0) (a₀ : Fin K) :
    InformationTheory.mutualInfo (gmiBanditJointSY μ (GPrivateBanditRule.constArm T v a₀)) =
      T • scalarGaussianChannelMI v :=
  (fst_and_mutualInfo_of_actKernel_const μ a₀ _ fun _ ↦ rfl).2

/-- Pairing `GPrivateBanditRule.constArm` with `Real.toNNReal (gaussianNoiseFloor ε T)` satisfies
uniform `ε`-MI privacy whenever `0 < T` and `0 < ε`. -/
theorem isMIPrivateRule_constArm_noiseFloor {K T : ℕ} {ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (a₀ : Fin K) :
    IsMIPrivateRule
      (fun (M : BoundedBanditMeans K) (rule : GPrivateBanditRule K T) ↦ gmiBanditJointSY M.1 rule)
      ε (GPrivateBanditRule.constArm T (Real.toNNReal (gaussianNoiseFloor ε T)) a₀) := by
  rw [isMIPrivateRule_iff]; intro M
  rw [mutualInfo_gmiBanditJointSY_constArm, nsmul_scalarGaussianChannelMI_noiseFloor_eq hT hε]

/-- For `[NeZero K]`, `0 < T`, and `0 < ε`, the `ε`-MI-private admissible class `MIPrivateClass`
for coordinatewise Gaussian bandit rules is nonempty. -/
theorem nonempty_miPrivateClass_gmiBandit {K T : ℕ} [NeZero K] {ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    Nonempty (MIPrivateClass
      (fun (M : BoundedBanditMeans K) (rule : GPrivateBanditRule K T) ↦ gmiBanditJointSY M.1 rule)
      ε) :=
  ⟨⟨GPrivateBanditRule.constArm T (Real.toNNReal (gaussianNoiseFloor ε T)) 0,
    isMIPrivateRule_constArm_noiseFloor hT hε 0⟩⟩

/-- Every `ε`-MI-private coordinatewise Gaussian $K$-armed bandit rule over horizon `0 < T` with
`0 < ε` has strictly positive noise variance bounded below by `gaussianNoiseFloor ε T`. -/
theorem le_gaussianNoiseFloor_of_isMIPrivateRule_gmiBandit {K T : ℕ} {ε : ℝ}
    {rule : GPrivateBanditRule K T} (hT : 0 < T) (hε : 0 < ε)
    (hpriv : IsMIPrivateRule
      (fun (M : BoundedBanditMeans K) (r : GPrivateBanditRule K T) ↦ gmiBanditJointSY M.1 r)
      ε rule) :
    rule.σSq ≠ 0 ∧ gaussianNoiseFloor ε T ≤ (rule.σSq : ℝ) := by
  let M₀ : BoundedBanditMeans K := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  exact le_gaussianNoiseFloor_of_nsmul_scalarGaussianChannelMI_le hT hε
    ((nsmul_scalarGaussianChannelMI_le_mutualInfo_gmiBanditJointSY M₀.1 rule).trans
      (isMIPrivateRule_iff.mp hpriv M₀))

/-! ### Two-armed Gaussian bandits under coordinatewise Gaussian MI privacy -/

/-- Joint `(S, Y)` law for the unit-variance bounded-mean two-armed Gaussian bandit under
coordinatewise Gaussian MI privatization over horizon `T`. -/
noncomputable def gmiTwoArmBanditJointSY (T : ℕ) (M : BoundedBanditMeans 2)
    (rule : GPrivateBanditRule 2 T) : Measure ((Fin T → ℝ) × BanditTranscript 2 T) :=
  gmiBanditJointSY M.1 rule

theorem gmiTwoArmBanditJointSY_def (T : ℕ) (M : BoundedBanditMeans 2)
    (rule : GPrivateBanditRule 2 T) :
    gmiTwoArmBanditJointSY T M rule = gmiBanditJointSY M.1 rule := by rfl

instance instIsProbabilityMeasureGmiTwoArmBanditJointSY (T : ℕ) (M : BoundedBanditMeans 2)
    (rule : GPrivateBanditRule 2 T) : IsProbabilityMeasure (gmiTwoArmBanditJointSY T M rule) := by
  rw [gmiTwoArmBanditJointSY_def]; infer_instance

@[simp, grind =]
theorem snd_gmiTwoArmBanditJointSY (T : ℕ) (M : BoundedBanditMeans 2)
    (rule : GPrivateBanditRule 2 T) :
    (gmiTwoArmBanditJointSY T M rule).snd = gaussianBanditLaw rule.policy M.1 (1 + rule.σSq) :=
  snd_gmiBanditJointSY M.1 rule

@[simp, grind =]
theorem privateOutputLaw_gmiTwoArmBanditJointSY {T : ℕ} {ε : ℝ} (M : BoundedBanditMeans 2)
    (alg : MIPrivateClass (gmiTwoArmBanditJointSY T) ε) :
    privateOutputLaw (gmiTwoArmBanditJointSY T) M alg =
      gaussianBanditLaw alg.1.policy M.1 (1 + alg.1.σSq) := by
  rw [privateOutputLaw_def, snd_gmiTwoArmBanditJointSY]

/-- Exact transcript KL divergence `g^2 T / (2 (1 + σ^2))` on `twoArmSymmetricPair` for any
admissible coordinatewise Gaussian MI-private two-armed bandit rule. -/
theorem klDiv_privateOutputLaw_twoArmSymmetricPair {T : ℕ} {ε : ℝ}
    (alg : MIPrivateClass (gmiTwoArmBanditJointSY T) ε) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    klDiv (privateOutputLaw (gmiTwoArmBanditJointSY T) (twoArmSymmetricPair hg0 hg1).1 alg)
        (privateOutputLaw (gmiTwoArmBanditJointSY T) (twoArmSymmetricPair hg0 hg1).2 alg) =
      ENNReal.ofReal (g ^ 2 * (T : ℝ) / (2 * (1 + (alg.1.σSq : ℝ)))) := by
  have hv : (1 + alg.1.σSq : ℝ≥0) ≠ 0 := by positivity
  rw [privateOutputLaw_gmiTwoArmBanditJointSY, privateOutputLaw_gmiTwoArmBanditJointSY,
    klDiv_gaussianBanditLaw_twoArmSymmetricPair alg.1.policy hg0 hg1 hv, NNReal.coe_add,
    NNReal.coe_one]

/-- Privacy-induced variance floor `HasGaussianNoiseFloor` for two-armed Gaussian bandits under
coordinatewise Gaussian MI privatization (`0 < T`, `0 < ε`). -/
theorem hasGaussianNoiseFloor_gmiTwoArmBandit {T : ℕ} {ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    HasGaussianNoiseFloor (gmiTwoArmBanditJointSY T) GPrivateBanditRule.σSq ε
      (gaussianNoiseFloor ε T) := by
  rw [hasGaussianNoiseFloor_def]
  exact fun alg ↦ (le_gaussianNoiseFloor_of_isMIPrivateRule_gmiBandit hT hε alg.2).2

/-- Symmetric two-point pseudo-regret separation and KL-scaling condition
`HasGaussianTwoPointHardness` for two-armed Gaussian bandits under coordinatewise Gaussian MI
privatization over horizon `0 < T`. -/
theorem hasGaussianTwoPointHardness_gmiTwoArmBandit {T : ℕ} (hT : 0 < T) (ε : ℝ) :
    HasGaussianTwoPointHardness (gmiTwoArmBanditJointSY T) boundedBanditLoss
      GPrivateBanditRule.σSq ε ((T : ℝ) / 2) (fun u ↦ ((T : ℝ) / 2) * min 1 u) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [hasGaussianTwoPointHardness_def]
  refine ⟨by positivity, fun u hu ↦ mul_nonneg (by positivity) (le_min zero_le_one hu),
    fun u₁ _ u₂ _ h12 ↦ mul_le_mul_of_nonneg_left (min_le_min_left 1 h12) (by positivity),
    fun u _ ↦ ((continuous_const.mul (continuous_const.min continuous_id)).continuousAt
      (x := u)).continuousWithinAt,
    fun u hu ↦ ?_⟩
  set g : ℝ := min 1 u
  have hg0 : 0 ≤ g := le_min zero_le_one hu.le
  have hg1 : g ≤ 1 := min_le_left 1 u
  refine ⟨(twoArmSymmetricPair hg0 hg1).1, (twoArmSymmetricPair hg0 hg1).2, fun y ↦ ?_,
    fun alg ↦ ?_⟩
  · rw [boundedBanditLoss_add_twoArmSymmetricPair hg0 hg1 y]
    exact ENNReal.ofReal_le_ofReal (by dsimp [g]; linarith)
  · rw [klDiv_privateOutputLaw_twoArmSymmetricPair alg hg0 hg1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hg_sq : g ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hg0 (min_le_right 1 u) 2
    have hden : 0 < 1 + (alg.1.σSq : ℝ) := by positivity
    calc
      g ^ 2 * (T : ℝ) / (2 * (1 + (alg.1.σSq : ℝ)))
          ≤ u ^ 2 * (T : ℝ) / (2 * (1 + (alg.1.σSq : ℝ))) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg_sq hT_pos.le) (by positivity)
      _ = (T : ℝ) / 2 * u ^ 2 / (1 + (alg.1.σSq : ℝ)) := by field_simp [hden.ne']

/-- Minimax quantile lower bound for bounded-mean two-armed Gaussian bandits under coordinatewise
Gaussian MI privacy: for `0 < T`, `0 < ε`, and `\delta \in (0, 1 / 2)`, both
`\mathfrak{M}_{-}^{\mathrm{GMI}}(\delta; \varepsilon)` and
`\mathfrak{M}^{\mathrm{GMI}}(\delta; \varepsilon)` are at least
`(T / 2) \min(1, \sqrt{2 (1 + \sigma_{\min}^2(\varepsilon, T)) \Lambda_\delta / T})`. -/
theorem private_two_armed_gaussian_bandit_minimax_quantile {T : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (((T : ℝ) / 2) *
        min 1 √(2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ))) ≤
      privateLowerMinimaxQuantile (gmiTwoArmBanditJointSY T) boundedBanditLoss δ ε ∧
    ENNReal.ofReal (((T : ℝ) / 2) *
        min 1 √(2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ))) ≤
      privateStrictMinimaxQuantile (gmiTwoArmBanditJointSY T) boundedBanditLoss δ ε := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmeta := gaussian_private_minimax_quantile (gmiTwoArmBanditJointSY T)
    measurable_boundedBanditLoss (hasGaussianNoiseFloor_gmiTwoArmBandit hT hε)
    (hasGaussianTwoPointHardness_gmiTwoArmBandit hT ε) hδ
  have hrad : (1 + gaussianNoiseFloor ε T) / ((T : ℝ) / 2) * lecamLogBound δ =
      2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ) := by
    field_simp [hT_pos.ne']
  rwa [hrad] at hmeta

/-- Moderate-confidence / moderate-privacy regime
`(1 + \sigma_{\min}^2(\varepsilon, T)) \Lambda_\delta \le T / 2`: both
`privateLowerMinimaxQuantile` and `privateStrictMinimaxQuantile` are at least
`\sqrt{((1 + \sigma_{\min}^2(\varepsilon, T)) T / 2) \Lambda_\delta}`. -/
theorem private_two_armed_gaussian_bandit_minimax_quantile_of_le {T : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hle : (1 + gaussianNoiseFloor ε T) * lecamLogBound δ ≤ (T : ℝ) / 2) :
    ENNReal.ofReal √(((1 + gaussianNoiseFloor ε T) * (T : ℝ) / 2) * lecamLogBound δ) ≤
      privateLowerMinimaxQuantile (gmiTwoArmBanditJointSY T) boundedBanditLoss δ ε ∧
    ENNReal.ofReal √(((1 + gaussianNoiseFloor ε T) * (T : ℝ) / 2) * lecamLogBound δ) ≤
      privateStrictMinimaxQuantile (gmiTwoArmBanditJointSY T) boundedBanditLoss δ ε := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmin : min 1 √(2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ)) =
      √(2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ)) :=
    min_eq_right (Real.sqrt_le_one.mpr ((div_le_one hT_pos).mpr (by linarith)))
  have hprod : ((T : ℝ) / 2) * √(2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ)) =
      √(((1 + gaussianNoiseFloor ε T) * (T : ℝ) / 2) * lecamLogBound δ) := by
    have hsq : (((T : ℝ) / 2) ^ 2) *
        (2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ)) =
        ((1 + gaussianNoiseFloor ε T) * (T : ℝ) / 2) * lecamLogBound δ := by
      field_simp [hT_pos.ne']
    conv_lhs =>
      rw [← Real.sqrt_sq (show 0 ≤ (T : ℝ) / 2 by positivity), ← Real.sqrt_mul (sq_nonneg _), hsq]
  have h := private_two_armed_gaussian_bandit_minimax_quantile hT hε hδ
  rwa [hmin, hprod] at h

/-- High-confidence / strong-privacy saturation regime
`T / 2 \le (1 + \sigma_{\min}^2(\varepsilon, T)) \Lambda_\delta`: the minimax quantile lower bound
saturates at the bounded-mean horizon ceiling `T / 2`. -/
theorem private_two_armed_gaussian_bandit_minimax_quantile_of_ge {T : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hge : (T : ℝ) / 2 ≤ (1 + gaussianNoiseFloor ε T) * lecamLogBound δ) :
    ENNReal.ofReal ((T : ℝ) / 2) ≤
      privateLowerMinimaxQuantile (gmiTwoArmBanditJointSY T) boundedBanditLoss δ ε ∧
    ENNReal.ofReal ((T : ℝ) / 2) ≤
      privateStrictMinimaxQuantile (gmiTwoArmBanditJointSY T) boundedBanditLoss δ ε := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmin : min 1 √(2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ)) = 1 :=
    min_eq_left (Real.one_le_sqrt.mpr ((one_le_div hT_pos).mpr (by linarith)))
  have h := private_two_armed_gaussian_bandit_minimax_quantile hT hε hδ
  rwa [hmin, mul_one] at h

/-! ### Budget monotonicity, infinite-budget recovery, and intended-domain non-vacuity -/

/-- As the privacy budget `ε` decreases on `(0, ∞)`, the analytical private two-armed bandit lower
bound increases (is antitone on `Ioi 0`) for every `0 < T` and `\delta \in (0, 1 / 2)`. -/
theorem antitoneOn_private_bandit_lower_bound {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    AntitoneOn
      (fun ε ↦ ((T : ℝ) / 2) *
        min 1 √(2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ)))
      (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ h12
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hΛ_pos : 0 < lecamLogBound δ := lecamLogBound_pos hδ
  have hfloor_le : gaussianNoiseFloor ε₂ T ≤ gaussianNoiseFloor ε₁ T :=
    antitoneOn_gaussianNoiseFloor hT hε₁ hε₂ h12
  refine mul_le_mul_of_nonneg_left (min_le_min_left 1 (Real.sqrt_le_sqrt ?_)) (by positivity)
  exact div_le_div_of_nonneg_right (by nlinarith) hT_pos.le

/-- Infinite-budget recovery (`ε → ∞`): for `0 < T` and any `δ : ℝ`, as `ε → ∞` the coordinatewise
Gaussian MI-private two-armed bandit lower bound converges to the non-private two-armed bandit
lower bound `(T / 2) \min(1, \sqrt{2 \Lambda_\delta / T})`. -/
theorem tendsto_private_bandit_lower_bound_atTop {T : ℕ} (hT : 0 < T) (δ : ℝ) :
    Tendsto
      (fun ε ↦ ((T : ℝ) / 2) *
        min 1 √(2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ)))
      atTop
      (𝓝 (((T : ℝ) / 2) * min 1 √(2 * lecamLogBound δ / (T : ℝ)))) := by
  let g : ℝ → ℝ := fun x ↦ ((T : ℝ) / 2) * min 1 √(2 * (1 + x) * lecamLogBound δ / (T : ℝ))
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = ((T : ℝ) / 2) * min 1 √(2 * lecamLogBound δ / (T : ℝ)) := by simp [g]
  rw [← hg0]
  exact ((hg_cont.continuousAt (x := 0)).tendsto.comp
    (tendsto_gaussianNoiseFloor_atTop hT)).congr fun _ ↦ rfl

/-- Intended-domain non-vacuity and finiteness check for coordinatewise Gaussian MI-private
two-armed bandits: for `0 < T`, `0 < ε`, and `\delta \in (0, 1 / 2)`,
`0 < privateLowerMinimaxQuantile` and `privateStrictMinimaxQuantile ≤ T`. -/
theorem private_two_armed_gaussian_bandit_nonvacuous {T : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < privateLowerMinimaxQuantile (gmiTwoArmBanditJointSY T) boundedBanditLoss δ ε ∧
      privateStrictMinimaxQuantile (gmiTwoArmBanditJointSY T) boundedBanditLoss δ ε ≤
        ENNReal.ofReal (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hΛ_pos : 0 < lecamLogBound δ := lecamLogBound_pos hδ
  have hfloor_pos : 0 < gaussianNoiseFloor ε T := gaussianNoiseFloor_pos hε hT
  have hpos : 0 < ENNReal.ofReal (((T : ℝ) / 2) *
      min 1 √(2 * (1 + gaussianNoiseFloor ε T) * lecamLogBound δ / (T : ℝ))) :=
    ENNReal.ofReal_pos.mpr
      (mul_pos (by positivity) (lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))))
  refine ⟨hpos.trans_le (private_two_armed_gaussian_bandit_minimax_quantile hT hε hδ).1, ?_⟩
  let alg₀ : MIPrivateClass (gmiTwoArmBanditJointSY T) ε :=
    ⟨GPrivateBanditRule.constArm T (Real.toNNReal (gaussianNoiseFloor ε T)) 0,
      isMIPrivateRule_constArm_noiseFloor hT hε 0⟩
  rw [privateStrictMinimaxQuantile_def]
  refine (strictMinimaxQuantile_le_iSup _ boundedBanditLoss δ alg₀).trans (iSup_le fun M ↦ ?_)
  refine lossQuantile_le_of_measure_le (r := ENNReal.ofReal (T : ℝ)) ?_
  have hempty : {h : BanditTranscript 2 T | ENNReal.ofReal (T : ℝ) < boundedBanditLoss M h} = ∅ :=
    eq_empty_of_forall_notMem fun h hh ↦ hh.not_ge (boundedBanditLoss_le_horizon M h)
  rw [hempty]; simp

end Papers.arxiv_2606_23096
