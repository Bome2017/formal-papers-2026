module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano G. Sabiu, "Exact topology of
   conservative multiplicative cascades: An ultrametric transfer-operator genus",
   arXiv:2608.24897 (v1), https://arxiv.org/abs/2608.24897. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24897.GridUltrametric
public import Papers.arxiv_2608_24897.Model
public import Papers.arxiv_2608_24897.TransferOperator

import PaperLib.Probability.BranchingProcess.MultiplicativeCascade
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Finite Prefix Projection and Exact Cascade Tree Expectations

Formalizes the finite-prefix projection method and exact 1-cell, 2-cell LCA, 2D adjacent-pair,
and dyadic `2 × 2` plaquette cascade expectations for Section III.B ( and
) of `arXiv:2608.24897v1` under standard Lean axioms:

1. Finite prefix projection `prefixProj j : (List β → Perm β) → (PrefixIdx β j → Perm β)`
   and universal measurability/integrability (`integral_prefixProj`).
2. Exact 1-cell expectation (`integral_cascadeDensity_comp`) and 2-cell LCA expectation
   (`integral_cascadeDensity_pair_lca`).
3. Exact 2D horizontal/vertical adjacent-pair averages and dyadic `2 × 2` plaquette average
   (`avg_grid2D_horiz_cascadeDensity_pair`, `avg_grid2D_vert_cascadeDensity_pair`,
   `avg_grid2D_plaquette_cascadeDensity`).

## Source correspondence

- `paper1_letter.tex`:
  - Sec. III.B & Result 1: `integral_cascadeDensity_comp`,
    `integral_cascadeDensity_pair_lca`, `avg_grid2D_horiz_cascadeDensity_pair`,
    `avg_grid2D_vert_cascadeDensity_pair`, `avg_grid2D_plaquette_cascadeDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24897

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

section PrefixProjection

/-- Finite index type for all tree nodes at depth strictly less than `j`. -/
abbrev PrefixIdx (β : Type*) (j : ℕ) : Type _ := Σ r : Fin j, (Fin r.1 → β)

/-- Projection of `ω : List β → Equiv.Perm β` onto nodes of depth `< j`. -/
def prefixProj {β : Type*} (j : ℕ) (ω : List β → Equiv.Perm β) : PrefixIdx β j → Equiv.Perm β :=
  fun idx ↦ ω (List.ofFn idx.2)

lemma prefixProj_def {β : Type*} (j : ℕ) (ω : List β → Equiv.Perm β) :
    prefixProj j ω = fun idx ↦ ω (List.ofFn idx.2) := by unfold prefixProj; rfl

@[simp]
lemma prefixProj_apply {β : Type*} (j : ℕ) (ω : List β → Equiv.Perm β) (idx : PrefixIdx β j) :
    prefixProj j ω idx = ω (List.ofFn idx.2) := by unfold prefixProj; rfl

/-- `idx ↦ List.ofFn idx.2` is injective on `PrefixIdx β j`. -/
theorem prefixIdxList_injective {β : Type*} (j : ℕ) :
    Function.Injective (fun idx : PrefixIdx β j ↦ List.ofFn idx.2) := by
  rintro ⟨r₁, g₁⟩ ⟨r₂, g₂⟩ h
  have hr : r₁ = r₂ := Fin.ext (by simpa [List.length_ofFn] using congrArg List.length h)
  subst hr; exact congrArg (Sigma.mk r₁) (List.ofFn_injective h)

@[fun_prop]
theorem measurable_prefixProj {β : Type*} (j : ℕ) [MeasurableSpace (Equiv.Perm β)] :
    Measurable (prefixProj (β := β) j) :=
  measurable_pi_iff.mpr fun idx ↦ measurable_pi_apply (List.ofFn idx.2)

private lemma instMeasurableSingletonClassPrefixPi {β : Type*} [Finite β] (j : ℕ)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    MeasurableSingletonClass (PrefixIdx β j → Equiv.Perm β) :=
  ⟨fun _ ↦ by rw [← Set.univ_pi_singleton]; exact MeasurableSet.univ_pi fun _ ↦ .singleton _⟩

/-- `prefixProj j` pushes `cascadePermMeasure β` onto `Measure.pi (fun _ ↦ uniformPermMeasure β)`.
-/
theorem map_prefixProj_cascadePermMeasure {β : Type*} [Fintype β] (j : ℕ)
    [MeasurableSpace (Equiv.Perm β)] :
    (cascadePermMeasure β).map (prefixProj j) =
      Measure.pi (fun _ : PrefixIdx β j ↦ uniformPermMeasure β) := by
  rw [cascadePermMeasure_def, PaperLib.ProbabilityTheory.treeProductMeasure_def,
    show prefixProj (β := β) j = fun ω idx ↦ ω (List.ofFn idx.2) from funext (prefixProj_def j),
    Measure.map_infinitePi_infinitePi_of_inj (prefixIdxList_injective j),
    Measure.infinitePi_eq_pi]

private lemma uniformPermMeasure_singleton {β : Type*} [Fintype β] [DecidableEq β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)]
    (σ : Equiv.Perm β) :
    uniformPermMeasure β {σ} = (Fintype.card (Equiv.Perm β) : ℝ≥0∞)⁻¹ := by
  rw [uniformPermMeasure_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton', one_div]
  exact measurableSet_singleton σ

/-- Exact uniform expectation over `PrefixIdx β j → Equiv.Perm β` for EVERY `F`. -/
theorem integral_prefixProj {β : Type*} [Fintype β] [DecidableEq β] (j : ℕ)
    (F : (PrefixIdx β j → Equiv.Perm β) → ℝ)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    ∫ ω, F (prefixProj j ω) ∂(cascadePermMeasure β) =
      (Fintype.card (PrefixIdx β j → Equiv.Perm β) : ℝ)⁻¹ *
        ∑ τ : PrefixIdx β j → Equiv.Perm β, F τ := by
  have := instMeasurableSingletonClassPrefixPi (β := β) j
  rw [← integral_map (measurable_prefixProj j).aemeasurable
      (measurable_of_finite F).aestronglyMeasurable,
    map_prefixProj_cascadePermMeasure, integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsing : (Measure.pi (fun _ : PrefixIdx β j ↦ uniformPermMeasure β)) {τ} =
      (Fintype.card (PrefixIdx β j → Equiv.Perm β) : ℝ≥0∞)⁻¹ := by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp_rw [uniformPermMeasure_singleton, Finset.prod_const, Finset.card_univ,
      ← ENNReal.inv_pow, ← Nat.cast_pow, Fintype.card_fun]
  rw [Measure.real_def, hsing, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

lemma measurable_comp_prefixProj {β : Type*} [Finite β] (j : ℕ)
    (G : (PrefixIdx β j → Equiv.Perm β) → ℝ)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    Measurable (fun ω ↦ G (prefixProj j ω)) :=
  have := instMeasurableSingletonClassPrefixPi (β := β) j
  (measurable_of_finite G).comp (measurable_prefixProj j)

lemma integrable_comp_prefixProj {β : Type*} [Finite β] (j : ℕ)
    (G : (PrefixIdx β j → Equiv.Perm β) → ℝ)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    Integrable (fun ω ↦ G (prefixProj j ω)) (cascadePermMeasure β) :=
  have : Fintype β := Fintype.ofFinite β
  have := instMeasurableSingletonClassPrefixPi (β := β) j
  (integrable_map_measure (Integrable.of_finite : Integrable G
    ((cascadePermMeasure β).map (prefixProj j))).aestronglyMeasurable
    (measurable_prefixProj j).aemeasurable).mp .of_finite

/-- Normalized density evaluated on a finite prefix table `τ : PrefixIdx β j → Equiv.Perm β`. -/
def prefixDensity {β : Type*} [Fintype β] (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    (τ : PrefixIdx β j → Equiv.Perm β) : ℝ :=
  (Fintype.card β : ℝ) ^ j *
    ∏ r : Fin j, cascadePermWeight p (u r) (τ ⟨r, fun l ↦ u ⟨l.1, l.2.trans r.2⟩⟩)

lemma prefixDensity_def {β : Type*} [Fintype β] (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    (τ : PrefixIdx β j → Equiv.Perm β) :
    prefixDensity p j u τ = (Fintype.card β : ℝ) ^ j *
      ∏ r : Fin j, cascadePermWeight p (u r) (τ ⟨r, fun l ↦ u ⟨l.1, l.2.trans r.2⟩⟩) := by
  unfold prefixDensity; rfl

lemma cascadeDensity_eq_prefixDensity {β : Type*} [Fintype β] (p : β → ℝ) (j : ℕ)
    (u : Fin j → β) (ω : List β → Equiv.Perm β) :
    cascadeDensity p j u ω = prefixDensity p j u (prefixProj j ω) := by
  rw [cascadeDensity_def, PaperLib.ProbabilityTheory.cascadeWordWeight_def, prefixDensity_def]
  simp only [prefixProj_apply]

/-- `ω ↦ ϕ (cascadeDensity p j u ω)` is measurable for EVERY `ϕ : ℝ → ℝ`. -/
theorem measurable_comp_cascadeDensity {β : Type*} [Fintype β]
    (p : β → ℝ) (j : ℕ) (u : Fin j → β) (ϕ : ℝ → ℝ)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    Measurable (fun ω ↦ ϕ (cascadeDensity p j u ω)) := by
  simp_rw [cascadeDensity_eq_prefixDensity]
  exact measurable_comp_prefixProj j (fun τ ↦ ϕ (prefixDensity p j u τ))

/-- `ω ↦ ϕ (cascadeDensity p j u ω)` is integrable under `cascadePermMeasure β` for EVERY `ϕ`. -/
theorem integrable_comp_cascadeDensity {β : Type*} [Fintype β]
    (p : β → ℝ) (j : ℕ) (u : Fin j → β) (ϕ : ℝ → ℝ)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    Integrable (fun ω ↦ ϕ (cascadeDensity p j u ω)) (cascadePermMeasure β) := by
  simp_rw [cascadeDensity_eq_prefixDensity]
  exact integrable_comp_prefixProj j (fun τ ↦ ϕ (prefixDensity p j u τ))

end PrefixProjection

section TreeExpectations

@[simp]
lemma densityTailSmooth_mul_left {β : Type*} [Fintype β] [Nonempty β] (m : β → ℝ) (r : ℕ)
    (ϕ : ℝ → ℝ) (a x : ℝ) :
    densityTailSmooth m r (fun y ↦ ϕ (a * y)) x = densityTailSmooth m r ϕ (a * x) := by
  change pairAvg (densityLaw m r) (fun b ↦ ϕ (a * (x * b))) =
    pairAvg (densityLaw m r) (fun b ↦ ϕ (a * x * b))
  simp_rw [mul_assoc]

@[simp]
lemma densityPsi2_mul_left {β : Type*} [Fintype β] (m : β → ℝ) (g : ℝ → ℝ) (a x : ℝ) :
    densityPsi2 m (fun y ↦ g (a * y)) x = densityPsi2 m g (a * x) := by
  change ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ *
      ((∑ i : β, ∑ i' : β, g (a * (x * m i)) * g (a * (x * m i'))) -
        ∑ i : β, g (a * (x * m i)) * g (a * (x * m i))) =
    ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ *
      ((∑ i : β, ∑ i' : β, g (a * x * m i) * g (a * x * m i')) -
        ∑ i : β, g (a * x * m i) * g (a * x * m i))
  simp_rw [mul_assoc]

private lemma integral_uniformPermMeasure_eq_avg {β : Type*} [Fintype β] [DecidableEq β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)]
    (F : Equiv.Perm β → ℝ) :
    ∫ σ : Equiv.Perm β, F σ ∂(uniformPermMeasure β) =
      (Fintype.card (Equiv.Perm β) : ℝ)⁻¹ * ∑ σ : Equiv.Perm β, F σ := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Measure.real_def, uniformPermMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

private lemma pairAvg_densityLaw_succ {β : Type*} [Fintype β] [Nonempty β] (m : β → ℝ) (j : ℕ)
    (ϕ : ℝ → ℝ) :
    pairAvg (densityLaw m (j + 1)) ϕ =
      (Fintype.card β : ℝ)⁻¹ * ∑ i : β, pairAvg (densityLaw m j) (fun y ↦ ϕ (m i * y)) := by
  rw [pairAvg_densityLaw_eq_avg]
  let e : β × (Fin j → β) ≃ (Fin (j + 1) → β) := Fin.consEquiv (fun _ ↦ β)
  have hsum : (∑ u : Fin (j + 1) → β, ϕ (∏ r : Fin (j + 1), m (u r))) =
      ∑ i : β, ∑ v : Fin j → β, ϕ (m i * ∏ r : Fin j, m (v r)) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [show ∏ r : Fin (j + 1), m (e (i, v) r) = m i * ∏ r : Fin j, m (v r) by
      rw [Fin.prod_univ_succ]; simp [e]]
  rw [hsum, pow_succ', mul_inv, mul_assoc]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (pairAvg_densityLaw_eq_avg m j (fun y ↦ ϕ (m i * y))).symm

private lemma avg_pi_prod_of_inj {γ κ A : Type*} [Fintype γ] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Nonempty A] (u : γ → κ) (hu : Function.Injective u) (F : γ → A → ℝ) :
    (Fintype.card (κ → A) : ℝ)⁻¹ * ∑ τ : κ → A, ∏ δ : γ, F δ (τ (u δ)) =
      ∏ δ : γ, ((Fintype.card A : ℝ)⁻¹ * ∑ σ : A, F δ σ) := by
  classical
  let eSum : γ ⊕ {v : κ // v ∉ Set.range u} ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective u hu) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range u))
  let eFun : (κ → A) ≃ (γ → A) × ({v : κ // v ∉ Set.range u} → A) :=
    (Equiv.arrowCongr eSum (Equiv.refl A)).symm.trans (Equiv.sumArrowEquivProdArrow γ _ A)
  have heFun (f : γ → A) (g : {v : κ // v ∉ Set.range u} → A) (δ : γ) :
      eFun.symm (f, g) (u δ) = f δ := by
    have hp : (Equiv.Set.sumCompl (Set.range u)).symm (u δ) = Sum.inl ⟨u δ, δ, rfl⟩ :=
      (Equiv.Set.sumCompl (Set.range u)).injective (by simp)
    simp [eFun, eSum, hp]
  have hsum : ∑ τ : κ → A, ∏ δ : γ, F δ (τ (u δ)) =
      (Fintype.card ({v : κ // v ∉ Set.range u} → A) : ℝ) * ∏ δ : γ, ∑ σ : A, F δ σ := by
    rw [← eFun.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [heFun, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      ← Fintype.prod_sum]
  have hcard : (Fintype.card (κ → A) : ℝ) = (Fintype.card A : ℝ) ^ (Fintype.card γ) *
      (Fintype.card ({v : κ // v ∉ Set.range u} → A) : ℝ) := by
    have h1 := Fintype.card_congr eFun
    rw [Fintype.card_prod, show Fintype.card (γ → A) = Fintype.card A ^ Fintype.card γ from
      Fintype.card_fun] at h1
    exact_mod_cast h1
  rw [hsum, hcard, mul_inv, mul_assoc,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ← inv_pow, ← Finset.card_univ (α := γ), ← Finset.prod_const, ← Finset.prod_mul_distrib]

private def prefixIdxConsEquiv (β : Type*) (k : ℕ) :
    PrefixIdx β (k + 1) ≃ Unit ⊕ (β × PrefixIdx β k) where
  toFun
    | ⟨⟨0, _⟩, _⟩ => Sum.inl ()
    | ⟨⟨r + 1, hr⟩, g⟩ => Sum.inr (g 0, ⟨⟨r, Nat.lt_of_succ_lt_succ hr⟩, fun l ↦ g l.succ⟩)
  invFun
    | Sum.inl () => ⟨0, Fin.elim0⟩
    | Sum.inr (b, ⟨r, g⟩) => ⟨r.succ, Fin.cons b g⟩
  left_inv
    | ⟨⟨0, _⟩, _⟩ => Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.elim0 i))
    | ⟨⟨_ + 1, _⟩, g⟩ => Sigma.ext rfl (heq_of_eq (Fin.cons_self_tail g))
  right_inv | Sum.inl () => rfl | Sum.inr (_, ⟨_, _⟩) => rfl

private def splitConsEquiv (β : Type*) (k : ℕ) :
    (PrefixIdx β (k + 1) → Equiv.Perm β) ≃ Equiv.Perm β × (β → PrefixIdx β k → Equiv.Perm β) :=
  (Equiv.arrowCongr (prefixIdxConsEquiv β k) (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.funUnique Unit _) (Equiv.curry β (PrefixIdx β k) _)))

private lemma prefixDensity_cons {β : Type*} [Fintype β] (p : β → ℝ) (k : ℕ)
    (u : Fin (k + 1) → β) (σ : Equiv.Perm β) (τ' : β → PrefixIdx β k → Equiv.Perm β) :
    prefixDensity p (k + 1) u ((splitConsEquiv β k).symm (σ, τ')) =
      ((Fintype.card β : ℝ) * cascadePermWeight p (u 0) σ) *
        prefixDensity p k (fun r ↦ u r.succ) (τ' (u 0)) := by
  have h0 : (splitConsEquiv β k).symm (σ, τ')
      ⟨0, fun l : Fin (0 : Fin (k + 1)).1 ↦ u ⟨l.1, l.2.trans (0 : Fin (k + 1)).2⟩⟩ = σ := rfl
  have hsucc (r : Fin k) : (splitConsEquiv β k).symm (σ, τ')
      ⟨r.succ, fun l : Fin r.succ.1 ↦ u ⟨l.1, l.2.trans r.succ.2⟩⟩ =
      τ' (u 0) ⟨r, fun l ↦ u ⟨l.1.succ, Nat.succ_lt_succ (l.2.trans r.2)⟩⟩ := by
    change τ' _ _ = _; rfl
  rw [prefixDensity_def, Fin.prod_univ_succ, prefixDensity_def, pow_succ', h0]
  have hprod : (∏ r : Fin k, cascadePermWeight p (u r.succ)
      ((splitConsEquiv β k).symm (σ, τ') ⟨r.succ, fun l ↦ u ⟨l.1, l.2.trans r.succ.2⟩⟩)) =
      ∏ r : Fin k, cascadePermWeight p (u r.succ)
        (τ' (u 0) ⟨r, fun l ↦ u (Fin.succ ⟨l.1, l.2.trans r.2⟩)⟩) :=
    Finset.prod_congr rfl fun r _ ↦ by rw [hsucc r]; rfl
  rw [hprod]; ring

private lemma avg_prefixProj_splitCons {β : Type*} [Fintype β] [DecidableEq β] (k : ℕ)
    (F : Equiv.Perm β → (β → PrefixIdx β k → Equiv.Perm β) → ℝ) :
    (Fintype.card (PrefixIdx β (k + 1) → Equiv.Perm β) : ℝ)⁻¹ *
        ∑ τ : PrefixIdx β (k + 1) → Equiv.Perm β,
          F (splitConsEquiv β k τ).1 (splitConsEquiv β k τ).2 =
      (Fintype.card (Equiv.Perm β) : ℝ)⁻¹ * ∑ σ : Equiv.Perm β,
        (Fintype.card (β → PrefixIdx β k → Equiv.Perm β) : ℝ)⁻¹ *
          ∑ τ' : β → PrefixIdx β k → Equiv.Perm β, F σ τ' := by
  rw [← (splitConsEquiv β k).symm.sum_comp, Fintype.sum_prod_type]
  have hcard : (Fintype.card (PrefixIdx β (k + 1) → Equiv.Perm β) : ℝ) =
      (Fintype.card (Equiv.Perm β) : ℝ) *
        (Fintype.card (β → PrefixIdx β k → Equiv.Perm β) : ℝ) := by
    have h1 := Fintype.card_congr (splitConsEquiv β k); rw [Fintype.card_prod] at h1
    exact_mod_cast h1
  rw [hcard, mul_inv, mul_assoc, Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ ↦ congrArg (_ * ·)
    (Finset.sum_congr rfl fun τ' _ ↦ by rw [(splitConsEquiv β k).apply_symm_apply]))

/-- Exact 1-cell general-observable expectation under `cascadePermMeasure β`. -/
theorem integral_cascadeDensity_comp {β : Type*} [Fintype β]
    (p : β → ℝ) (j : ℕ) (u : Fin j → β) (ϕ : ℝ → ℝ) [Nonempty β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    ∫ ω, ϕ (cascadeDensity p j u ω) ∂(cascadePermMeasure β) =
      pairAvg (densityLaw (fun i ↦ (Fintype.card β : ℝ) * p i) j) ϕ := by
  classical
  let m : β → ℝ := fun i ↦ (Fintype.card β : ℝ) * p i
  induction j generalizing ϕ with
  | zero => simp [cascadeDensity_zero, densityLaw_zero]
  | succ j ih =>
    let u' : Fin j → β := fun r ↦ u r.succ
    simp_rw [cascadeDensity_eq_prefixDensity]
    rw [integral_prefixProj (j + 1) (fun τ ↦ ϕ (prefixDensity p (j + 1) u τ))]
    have hrew (τ) : ϕ (prefixDensity p (j + 1) u τ) =
        ϕ (m ((splitConsEquiv β j τ).1 (u 0)) *
          prefixDensity p j u' ((splitConsEquiv β j τ).2 (u 0))) := by
      conv_lhs => rw [← (splitConsEquiv β j).symm_apply_apply τ, prefixDensity_cons]
      rfl
    simp_rw [hrew, avg_prefixProj_splitCons
      (F := fun σ τ' ↦ ϕ (m (σ (u 0)) * prefixDensity p j u' (τ' (u 0))))]
    have hinner (σ : Equiv.Perm β) :
        (Fintype.card (β → PrefixIdx β j → Equiv.Perm β) : ℝ)⁻¹ *
          ∑ τ' : β → PrefixIdx β j → Equiv.Perm β,
            ϕ (m (σ (u 0)) * prefixDensity p j u' (τ' (u 0))) =
          pairAvg (densityLaw m j) (fun y ↦ ϕ (m (σ (u 0)) * y)) := by
      have hs := avg_pi_prod_of_inj (γ := Unit) (fun _ ↦ u 0) (fun _ _ _ ↦ rfl)
        (fun _ τ₀ ↦ ϕ (m (σ (u 0)) * prefixDensity p j u' τ₀))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_unique, pow_one] at hs
      rw [hs, ← integral_prefixProj j]; simp_rw [← cascadeDensity_eq_prefixDensity]
      exact ih u' (fun y ↦ ϕ (m (σ (u 0)) * y))
    simp_rw [hinner, ← integral_uniformPermMeasure_eq_avg,
      integral_uniformPermMeasure_eval (u 0)
        (fun i ↦ pairAvg (densityLaw m j) (fun y ↦ ϕ (m i * y))),
      ← pairAvg_densityLaw_succ m j ϕ]; rfl

/-- Exact 2-cell LCA general-observable expectation under `cascadePermMeasure β`. -/
theorem integral_cascadeDensity_pair_lca {β : Type*} [Fintype β]
    (p : β → ℝ) {j : ℕ} {u v : Fin j → β} (huv : u ≠ v) (ϕ : ℝ → ℝ) [Nonempty β]
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    ∫ ω, ϕ (cascadeDensity p j u ω) * ϕ (cascadeDensity p j v ω) ∂(cascadePermMeasure β) =
      pairAvg (densityLaw (fun i ↦ (Fintype.card β : ℝ) * p i) (lcaDepth u v))
        (densityPsi2 (fun i ↦ (Fintype.card β : ℝ) * p i)
          (densityTailSmooth (fun i ↦ (Fintype.card β : ℝ) * p i)
            (j - 1 - lcaDepth u v) ϕ)) := by
  classical
  let m : β → ℝ := fun i ↦ (Fintype.card β : ℝ) * p i
  induction j generalizing ϕ with
  | zero => exact absurd (Subsingleton.elim u v) huv
  | succ j ih =>
    let u' : Fin j → β := fun r ↦ u r.succ
    let v' : Fin j → β := fun r ↦ v r.succ
    simp_rw [cascadeDensity_eq_prefixDensity]
    rw [integral_prefixProj (j + 1)
      (fun τ ↦ ϕ (prefixDensity p (j + 1) u τ) * ϕ (prefixDensity p (j + 1) v τ))]
    have hrew (τ) : ϕ (prefixDensity p (j + 1) u τ) * ϕ (prefixDensity p (j + 1) v τ) =
        ϕ (m ((splitConsEquiv β j τ).1 (u 0)) *
          prefixDensity p j u' ((splitConsEquiv β j τ).2 (u 0))) *
        ϕ (m ((splitConsEquiv β j τ).1 (v 0)) *
          prefixDensity p j v' ((splitConsEquiv β j τ).2 (v 0))) := by
      conv_lhs =>
        rw [← (splitConsEquiv β j).symm_apply_apply τ, prefixDensity_cons, prefixDensity_cons]
      rfl
    simp_rw [hrew, avg_prefixProj_splitCons (F := fun σ τ' ↦
      ϕ (m (σ (u 0)) * prefixDensity p j u' (τ' (u 0))) *
        ϕ (m (σ (v 0)) * prefixDensity p j v' (τ' (v 0))))]
    by_cases h0 : u 0 = v 0
    · have huv' : u' ≠ v' := fun heq ↦ huv (funext (Fin.cases h0 (congrFun heq)))
      have hlca : lcaDepth u v = lcaDepth u' v' + 1 := lcaDepth_succ_of_eq h0
      have hrem : j - 1 - lcaDepth u' v' = j + 1 - 1 - (lcaDepth u' v' + 1) := by omega
      have hinner (σ : Equiv.Perm β) :
          (Fintype.card (β → PrefixIdx β j → Equiv.Perm β) : ℝ)⁻¹ *
            ∑ τ' : β → PrefixIdx β j → Equiv.Perm β,
              ϕ (m (σ (u 0)) * prefixDensity p j u' (τ' (u 0))) *
                ϕ (m (σ (v 0)) * prefixDensity p j v' (τ' (v 0))) =
            pairAvg (densityLaw m (lcaDepth u' v')) (fun x ↦
              densityPsi2 m (densityTailSmooth m (j - 1 - lcaDepth u' v') ϕ)
                (m (σ (u 0)) * x)) := by
        simp_rw [h0]
        have hs := avg_pi_prod_of_inj (γ := Unit) (fun _ ↦ v 0) (fun _ _ _ ↦ rfl)
          (fun _ τ₀ ↦ ϕ (m (σ (v 0)) * prefixDensity p j u' τ₀) *
            ϕ (m (σ (v 0)) * prefixDensity p j v' τ₀))
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_unique, pow_one] at hs
        rw [hs, ← integral_prefixProj j]
        simp_rw [← cascadeDensity_eq_prefixDensity]
        rw [ih huv' (fun y ↦ ϕ (m (σ (v 0)) * y))]
        congr 1; ext x
        change densityPsi2 m (densityTailSmooth m _ (fun y ↦ ϕ (m (σ (v 0)) * y))) x = _
        rw [show densityTailSmooth m (j - 1 - lcaDepth u' v') (fun y ↦ ϕ (m (σ (v 0)) * y)) =
            fun z ↦ densityTailSmooth m (j - 1 - lcaDepth u' v') ϕ (m (σ (v 0)) * z) from
          funext fun z ↦ densityTailSmooth_mul_left m _ ϕ (m (σ (v 0))) z, densityPsi2_mul_left]
      simp_rw [hinner, ← integral_uniformPermMeasure_eq_avg,
        integral_uniformPermMeasure_eval (u 0) (fun i ↦ pairAvg (densityLaw m (lcaDepth u' v'))
          (fun x ↦ densityPsi2 m (densityTailSmooth m (j - 1 - lcaDepth u' v') ϕ) (m i * x))),
        ← pairAvg_densityLaw_succ m (lcaDepth u' v'), hlca, hrem]; rfl
    · have hinner (σ : Equiv.Perm β) :
          (Fintype.card (β → PrefixIdx β j → Equiv.Perm β) : ℝ)⁻¹ *
            ∑ τ' : β → PrefixIdx β j → Equiv.Perm β,
              ϕ (m (σ (u 0)) * prefixDensity p j u' (τ' (u 0))) *
                ϕ (m (σ (v 0)) * prefixDensity p j v' (τ' (v 0))) =
            densityTailSmooth m j ϕ (m (σ (u 0))) * densityTailSmooth m j ϕ (m (σ (v 0))) := by
        let U : Fin 2 → β := ![u 0, v 0]
        have hU : Function.Injective U := fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;>
            first | rfl | exact absurd hab h0 | exact absurd hab.symm h0
        have hp := avg_pi_prod_of_inj U hU (fun a τ₀ ↦ match a with
          | 0 => ϕ (m (σ (u 0)) * prefixDensity p j u' τ₀)
          | 1 => ϕ (m (σ (v 0)) * prefixDensity p j v' τ₀))
        simp only [U, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
        rw [hp, ← integral_prefixProj j, ← integral_prefixProj j]
        simp_rw [← cascadeDensity_eq_prefixDensity]
        rw [integral_cascadeDensity_comp p j u' (fun y ↦ ϕ (m (σ (u 0)) * y)),
          integral_cascadeDensity_comp p j v' (fun y ↦ ϕ (m (σ (v 0)) * y))]; rfl
      simp_rw [hinner, ← integral_uniformPermMeasure_eq_avg,
        integral_uniformPermMeasure_pair h0
          (fun i₁ i₂ ↦ densityTailSmooth m j ϕ (m i₁) * densityTailSmooth m j ϕ (m i₂)),
        lcaDepth_succ_of_ne h0, densityLaw_zero, pairAvg_pure,
        show j + 1 - 1 - 0 = j by omega]
      change _ = densityPsi2 m (densityTailSmooth m j ϕ) 1
      change ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ * _ =
        ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ * _
      simp_rw [one_mul]

private lemma avg_grid2D_pair_of_lca {b j : ℕ} [NeZero b] (hb : 2 ≤ b)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (ϕ : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (u v : ι → Fin j → Fin b × Fin b) (hne : ∀ e, u e ≠ v e)
    (hcard_ι : (Fintype.card ι : ℝ) = (((b ^ j - 1) * b ^ j : ℕ) : ℝ))
    (hfib : ∀ k < j, (Finset.univ.filter fun e : ι ↦ lcaDepth (u e) (v e) = k).card =
      b ^ k * (b - 1) * b ^ j) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ e : ι, ∫ ω, ϕ (cascadeDensity p j (u e) ω) *
        ϕ (cascadeDensity p j (v e) ω) ∂(cascadePermMeasure (Fin b × Fin b)) =
      densityPairFunctional b (fun i ↦ (Fintype.card (Fin b × Fin b) : ℝ) * p i) j ϕ := by
  let m : Fin b × Fin b → ℝ := fun i ↦ (Fintype.card (Fin b × Fin b) : ℝ) * p i
  let g : ℕ → ℝ := fun k ↦
    pairAvg (densityLaw m k) (densityPsi2 m (densityTailSmooth m (j - 1 - k) ϕ))
  simp_rw [fun e ↦ integral_cascadeDensity_pair_lca p (hne e) ϕ]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range j)
      (g := fun e ↦ lcaDepth (u e) (v e))
      (fun e _ ↦ Finset.mem_range.mpr (lcaDepth_lt_of_ne (hne e)))
      (fun e ↦ g (lcaDepth (u e) (v e))),
    Finset.mul_sum]
  change _ = ∑ k ∈ Finset.range j, ancestralWeight b j k * g k
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hfib k (Finset.mem_range.mp hk), hcard_ι]
  have hb1 : 1 ≤ b := by omega
  have hpow1 : 1 ≤ b ^ j := Nat.one_le_pow j b hb1
  have hpow_ne : (b : ℝ) ^ j ≠ 0 := pow_ne_zero j (by positivity)
  congr 1; rw [ancestralWeight_def]
  push_cast [Nat.cast_sub hb1, Nat.cast_sub hpow1]; field_simp [hpow_ne]

/-- Exact 2D horizontal adjacent-pair average over `Fin (b ^ j - 1) × Fin (b ^ j)`. -/
theorem avg_grid2D_horiz_cascadeDensity_pair {b j : ℕ} [NeZero b] (hb : 2 ≤ b)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (ϕ : ℝ → ℝ) :
    (((b ^ j - 1) * b ^ j : ℕ) : ℝ)⁻¹ *
      ∑ e : Fin (b ^ j - 1) × Fin (b ^ j),
        ∫ ω, ϕ (cascadeDensity p j (grid2DWordEquiv b j (adjLeft b j e.1, e.2)) ω) *
          ϕ (cascadeDensity p j (grid2DWordEquiv b j (adjRight b j e.1, e.2)) ω)
          ∂(cascadePermMeasure (Fin b × Fin b)) =
      densityPairFunctional b (fun i ↦ (Fintype.card (Fin b × Fin b) : ℝ) * p i) j ϕ := by
  simpa [Fintype.card_prod] using avg_grid2D_pair_of_lca hb p ϕ
    (fun e : Fin (b ^ j - 1) × Fin (b ^ j) ↦ grid2DWordEquiv b j (adjLeft b j e.1, e.2))
    (fun e ↦ grid2DWordEquiv b j (adjRight b j e.1, e.2))
    (fun e heq ↦ adjLeft_ne_adjRight b j e.1
      (congrArg Prod.fst ((grid2DWordEquiv b j).injective heq)))
    (by simp [Fintype.card_prod]) (fun k hk ↦ card_grid2D_horiz_lcaDepth_eq hb hk)

/-- Exact 2D vertical adjacent-pair average over `Fin (b ^ j) × Fin (b ^ j - 1)`. -/
theorem avg_grid2D_vert_cascadeDensity_pair {b j : ℕ} [NeZero b] (hb : 2 ≤ b)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (ϕ : ℝ → ℝ) :
    ((b ^ j * (b ^ j - 1) : ℕ) : ℝ)⁻¹ *
      ∑ e : Fin (b ^ j) × Fin (b ^ j - 1),
        ∫ ω, ϕ (cascadeDensity p j (grid2DWordEquiv b j (e.1, adjLeft b j e.2)) ω) *
          ϕ (cascadeDensity p j (grid2DWordEquiv b j (e.1, adjRight b j e.2)) ω)
          ∂(cascadePermMeasure (Fin b × Fin b)) =
      densityPairFunctional b (fun i ↦ (Fintype.card (Fin b × Fin b) : ℝ) * p i) j ϕ := by
  simpa [Fintype.card_prod, Nat.mul_comm] using avg_grid2D_pair_of_lca hb p ϕ
    (fun e : Fin (b ^ j) × Fin (b ^ j - 1) ↦ grid2DWordEquiv b j (e.1, adjLeft b j e.2))
    (fun e ↦ grid2DWordEquiv b j (e.1, adjRight b j e.2))
    (fun e heq ↦ adjLeft_ne_adjRight b j e.2
      (congrArg Prod.snd ((grid2DWordEquiv b j).injective heq)))
    (by simp [Fintype.card_prod, Nat.mul_comm])
    (fun k hk ↦ by rw [card_grid2D_vert_lcaDepth_eq hb hk, mul_comm (b ^ j)])

private def prefixIdxSuccEquiv (β : Type*) (k : ℕ) :
    PrefixIdx β (k + 1) ≃ PrefixIdx β k ⊕ (Fin k → β) where
  toFun p :=
    if h : p.1.1 < k then Sum.inl ⟨⟨p.1.1, h⟩, p.2⟩
    else Sum.inr (fun i ↦ p.2 ⟨i.1, by have := p.1.2; omega⟩)
  invFun
    | Sum.inl ⟨r, g⟩ => ⟨r.castSucc, g⟩
    | Sum.inr g => ⟨Fin.last k, g⟩
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, g⟩; dsimp; split_ifs with h
    · rfl
    · have hik : i = k := by omega
      subst hik; rfl
  right_inv | Sum.inl ⟨r, _⟩ => by simp [r.2] | Sum.inr _ => by simp

private def splitPrefixEquiv (β : Type*) (k : ℕ) :
    (PrefixIdx β (k + 1) → Equiv.Perm β) ≃
      (PrefixIdx β k → Equiv.Perm β) × ((Fin k → β) → Equiv.Perm β) :=
  (Equiv.arrowCongr (prefixIdxSuccEquiv β k) (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private lemma prefixDensity_snoc {β : Type*} [Fintype β] (p : β → ℝ) (k : ℕ)
    (w₀ : Fin k → β) (d : β)
    (τ₁ : PrefixIdx β k → Equiv.Perm β) (τ₂ : (Fin k → β) → Equiv.Perm β) :
    prefixDensity p (k + 1) (Fin.snoc w₀ d) ((splitPrefixEquiv β k).symm (τ₁, τ₂)) =
      prefixDensity p k w₀ τ₁ * ((Fintype.card β : ℝ) * cascadePermWeight p d (τ₂ w₀)) := by
  have hcast (r : Fin k) (g : Fin r.1 → β) :
      (splitPrefixEquiv β k).symm (τ₁, τ₂) ⟨r.castSucc, g⟩ = τ₁ ⟨r, g⟩ := by
    dsimp [splitPrefixEquiv, prefixIdxSuccEquiv]; simp [r.2]
  have hlast (g : Fin k → β) :
      (splitPrefixEquiv β k).symm (τ₁, τ₂) ⟨Fin.last k, g⟩ = τ₂ g := by
    dsimp [splitPrefixEquiv, prefixIdxSuccEquiv]; simp
  rw [prefixDensity_def, Fin.prod_univ_castSucc, prefixDensity_def, pow_succ]
  have hhead : (∏ r : Fin k, cascadePermWeight p ((Fin.snoc w₀ d : Fin (k + 1) → β) r.castSucc)
      ((splitPrefixEquiv β k).symm (τ₁, τ₂) ⟨r.castSucc,
        fun l : Fin r.castSucc.1 ↦ (Fin.snoc w₀ d : Fin (k + 1) → β)
          ⟨l.1, l.2.trans r.castSucc.2⟩⟩)) =
      ∏ r : Fin k, cascadePermWeight p (w₀ r) (τ₁ ⟨r, fun l ↦ w₀ ⟨l.1, l.2.trans r.2⟩⟩) :=
    Finset.prod_congr rfl fun r _ ↦ by
      rw [Fin.snoc_castSucc, show (fun l : Fin r.castSucc.1 ↦
          (Fin.snoc w₀ d : Fin (k + 1) → β) ⟨l.1, l.2.trans r.castSucc.2⟩) =
          fun l : Fin r.1 ↦ w₀ ⟨l.1, l.2.trans r.2⟩ from
        funext fun l ↦ Fin.snoc_castSucc (α := fun _ ↦ β) d w₀ ⟨l.1, l.2.trans r.2⟩, hcast]
  have htail : cascadePermWeight p ((Fin.snoc w₀ d : Fin (k + 1) → β) (Fin.last k))
      ((splitPrefixEquiv β k).symm (τ₁, τ₂) ⟨Fin.last k,
        fun l : Fin (Fin.last k).1 ↦ (Fin.snoc w₀ d : Fin (k + 1) → β)
          ⟨l.1, l.2.trans (Fin.last k).2⟩⟩) = cascadePermWeight p d (τ₂ w₀) := by
    rw [Fin.snoc_last, show (fun l : Fin (Fin.last k).1 ↦
        (Fin.snoc w₀ d : Fin (k + 1) → β) ⟨l.1, l.2.trans (Fin.last k).2⟩) = w₀ from
      funext fun l ↦ Fin.snoc_castSucc (α := fun _ ↦ β) d w₀ ⟨l.1, l.2⟩, hlast]
  rw [hhead, htail]; ring

/-- Scoped discrete measurable space on `Equiv.Perm (Fin 2 × Fin 2)`. -/
scoped instance instMeasurableSpacePermFin2Prod :
    MeasurableSpace (Equiv.Perm (Fin 2 × Fin 2)) := ⊤

/-- Scoped discrete measurable singleton class on `Equiv.Perm (Fin 2 × Fin 2)`. -/
scoped instance instDiscreteMeasurableSpacePermFin2Prod :
    DiscreteMeasurableSpace (Equiv.Perm (Fin 2 × Fin 2)) := ⟨fun _ ↦ trivial⟩

private lemma integral_plaquette_split_eval {k : ℕ} (p : Fin 2 × Fin 2 → ℝ) (ϕ : ℝ → ℝ)
    (c : Fin (2 ^ (k + 2) - 1) × Fin (2 ^ (k + 2) - 1))
    (G : (PrefixIdx (Fin 2 × Fin 2) (k + 1) → Equiv.Perm (Fin 2 × Fin 2)) → ℝ)
    (hinner : ∀ τ₁,
      (Fintype.card ((Fin (k + 1) → Fin 2 × Fin 2) → Equiv.Perm (Fin 2 × Fin 2)) : ℝ)⁻¹ *
        ∑ τ₂, ∏ δ : Fin 2 × Fin 2, ϕ (prefixDensity p (k + 2)
          (grid2DWordEquiv 2 (k + 2) (plaquetteCell 2 (k + 2) c δ))
          ((splitPrefixEquiv (Fin 2 × Fin 2) (k + 1)).symm (τ₁, τ₂))) = G τ₁) :
    ∫ ω, (∏ δ : Fin 2 × Fin 2, ϕ (cascadeDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
        (plaquetteCell 2 (k + 2) c δ)) ω)) ∂(cascadePermMeasure (Fin 2 × Fin 2)) =
      ∫ ω, G (prefixProj (k + 1) ω) ∂(cascadePermMeasure (Fin 2 × Fin 2)) := by
  simp_rw [cascadeDensity_eq_prefixDensity]
  rw [integral_prefixProj (k + 2) (fun τ ↦ ∏ δ : Fin 2 × Fin 2, ϕ (prefixDensity p (k + 2)
      (grid2DWordEquiv 2 (k + 2) (plaquetteCell 2 (k + 2) c δ)) τ)),
    ← (splitPrefixEquiv (Fin 2 × Fin 2) (k + 1)).symm.sum_comp, Fintype.sum_prod_type]
  have hcard : (Fintype.card (PrefixIdx (Fin 2 × Fin 2) (k + 2) →
        Equiv.Perm (Fin 2 × Fin 2)) : ℝ) =
      (Fintype.card (PrefixIdx (Fin 2 × Fin 2) (k + 1) → Equiv.Perm (Fin 2 × Fin 2)) : ℝ) *
        (Fintype.card ((Fin (k + 1) → Fin 2 × Fin 2) → Equiv.Perm (Fin 2 × Fin 2)) : ℝ) := by
    have h1 := Fintype.card_congr (splitPrefixEquiv (Fin 2 × Fin 2) (k + 1))
    rw [Fintype.card_prod] at h1; exact_mod_cast h1
  rw [hcard, mul_inv, mul_assoc, Finset.mul_sum]
  simp_rw [hinner, ← integral_prefixProj (k + 1) G]

private lemma integral_plaquette_evenEven_cell {k : ℕ} (p : Fin 2 × Fin 2 → ℝ) (ϕ : ℝ → ℝ)
    (c : Fin (2 ^ (k + 2) - 1) × Fin (2 ^ (k + 2) - 1)) (hc : c ∈ evenEvenPlaquettes (k + 2)) :
    ∫ ω, (∏ δ, ϕ (cascadeDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
        (plaquetteCell 2 (k + 2) c δ)) ω)) ∂(cascadePermMeasure (Fin 2 × Fin 2)) =
      pairAvg (densityLaw (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) (k + 1))
        (densityPhiAll (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) ϕ) := by
  let m : Fin 2 × Fin 2 → ℝ := fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i
  rcases mem_evenEvenPlaquettes.mp hc with ⟨hc1, hc2⟩
  let u₀ := grid2DWordEquiv 2 (k + 1)
    (evenCornerEquiv (k + 1) ⟨c.1, hc1⟩, evenCornerEquiv (k + 1) ⟨c.2, hc2⟩)
  let G : (PrefixIdx (Fin 2 × Fin 2) (k + 1) → Equiv.Perm (Fin 2 × Fin 2)) → ℝ :=
    fun τ₁ ↦ densityPhiAll m ϕ (prefixDensity p (k + 1) u₀ τ₁)
  rw [integral_plaquette_split_eval p ϕ c G fun τ₁ ↦ by
    have hprod (τ₂) : (∏ δ : Fin 2 × Fin 2, ϕ (prefixDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
          (plaquetteCell 2 (k + 2) c δ))
          ((splitPrefixEquiv (Fin 2 × Fin 2) (k + 1)).symm (τ₁, τ₂)))) = G τ₁ := by
      have hword (δ) : prefixDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
          (plaquetteCell 2 (k + 2) c δ))
          ((splitPrefixEquiv (Fin 2 × Fin 2) (k + 1)).symm (τ₁, τ₂)) =
          prefixDensity p (k + 1) u₀ τ₁ * m (τ₂ u₀ δ) := by
        rw [plaquette_evenEven_word (k + 1) c hc1 hc2 δ, prefixDensity_snoc,
          cascadePermWeight_apply]
      simp_rw [hword]
      exact Equiv.prod_comp (τ₂ u₀) (fun i ↦ ϕ (prefixDensity p (k + 1) u₀ τ₁ * m i))
    simp_rw [hprod]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]]
  simp only [G, ← cascadeDensity_eq_prefixDensity]
  exact integral_cascadeDensity_comp p (k + 1) u₀ (densityPhiAll m ϕ)

private lemma integral_plaquette_mixed_cell {k : ℕ} (p : Fin 2 × Fin 2 → ℝ) (ϕ : ℝ → ℝ)
    (c : Fin (2 ^ (k + 2) - 1) × Fin (2 ^ (k + 2) - 1))
    (u₀ u₁ : Fin (k + 1) → Fin 2 × Fin 2) (hu01 : u₀ ≠ u₁)
    {δ₀₀ δ₀₁ δ₁₀ δ₁₁ a₀ a₁ b₀ b₁ : Fin 2 × Fin 2} (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (hprod_eq : ∀ f : Fin 2 × Fin 2 → ℝ,
      (∏ δ : Fin 2 × Fin 2, f δ) = f δ₀₀ * f δ₀₁ * (f δ₁₀ * f δ₁₁))
    (h00 : grid2DWordEquiv 2 (k + 2) (plaquetteCell 2 (k + 2) c δ₀₀) = Fin.snoc u₀ a₀)
    (h01 : grid2DWordEquiv 2 (k + 2) (plaquetteCell 2 (k + 2) c δ₀₁) = Fin.snoc u₀ a₁)
    (h10 : grid2DWordEquiv 2 (k + 2) (plaquetteCell 2 (k + 2) c δ₁₀) = Fin.snoc u₁ b₀)
    (h11 : grid2DWordEquiv 2 (k + 2) (plaquetteCell 2 (k + 2) c δ₁₁) = Fin.snoc u₁ b₁) :
    ∫ ω, (∏ δ, ϕ (cascadeDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
        (plaquetteCell 2 (k + 2) c δ)) ω)) ∂(cascadePermMeasure (Fin 2 × Fin 2)) =
      ∫ ω, densityPsi2 (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) ϕ
          (cascadeDensity p (k + 1) u₀ ω) *
        densityPsi2 (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) ϕ
          (cascadeDensity p (k + 1) u₁ ω) ∂(cascadePermMeasure (Fin 2 × Fin 2)) := by
  let m : Fin 2 × Fin 2 → ℝ := fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i
  let U : Fin 2 → (Fin (k + 1) → Fin 2 × Fin 2) := ![u₀, u₁]
  have hUinj : Function.Injective U := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hu01 | exact absurd hab.symm hu01
  let G : (PrefixIdx (Fin 2 × Fin 2) (k + 1) → Equiv.Perm (Fin 2 × Fin 2)) → ℝ := fun τ₁ ↦
    densityPsi2 m ϕ (prefixDensity p (k + 1) u₀ τ₁) *
      densityPsi2 m ϕ (prefixDensity p (k + 1) u₁ τ₁)
  rw [integral_plaquette_split_eval p ϕ c G fun τ₁ ↦ by
    let F : Fin 2 → Equiv.Perm (Fin 2 × Fin 2) → ℝ
      | 0 => fun σ ↦ ϕ (prefixDensity p (k + 1) u₀ τ₁ * m (σ a₀)) *
          ϕ (prefixDensity p (k + 1) u₀ τ₁ * m (σ a₁))
      | 1 => fun σ ↦ ϕ (prefixDensity p (k + 1) u₁ τ₁ * m (σ b₀)) *
          ϕ (prefixDensity p (k + 1) u₁ τ₁ * m (σ b₁))
    have hprod (τ₂) : (∏ δ : Fin 2 × Fin 2, ϕ (prefixDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
          (plaquetteCell 2 (k + 2) c δ))
          ((splitPrefixEquiv (Fin 2 × Fin 2) (k + 1)).symm (τ₁, τ₂)))) =
        ∏ a : Fin 2, F a (τ₂ (U a)) := by
      rw [hprod_eq, h00, h01, h10, h11, prefixDensity_snoc, prefixDensity_snoc,
        prefixDensity_snoc, prefixDensity_snoc, Fin.prod_univ_two]; rfl
    simp_rw [hprod]; rw [avg_pi_prod_of_inj U hUinj F, Fin.prod_univ_two]
    have havg {u_a a' a''} (ha' : a' ≠ a'') :
        (Fintype.card (Equiv.Perm (Fin 2 × Fin 2)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin 2 × Fin 2), ϕ (prefixDensity p (k + 1) u_a τ₁ * m (σ a')) *
            ϕ (prefixDensity p (k + 1) u_a τ₁ * m (σ a'')) =
          densityPsi2 m ϕ (prefixDensity p (k + 1) u_a τ₁) := by
      rw [← integral_uniformPermMeasure_eq_avg, integral_uniformPermMeasure_pair ha' (fun i₁ i₂ ↦
        ϕ (prefixDensity p (k + 1) u_a τ₁ * m i₁) * ϕ (prefixDensity p (k + 1) u_a τ₁ * m i₂))]
      rfl
    rw [show F 0 = _ from rfl, havg ha, show F 1 = _ from rfl, havg hb]]
  simp only [G, ← cascadeDensity_eq_prefixDensity]; rfl

private lemma integral_plaquette_oddOdd_cell {k : ℕ} (p : Fin 2 × Fin 2 → ℝ) (ϕ : ℝ → ℝ)
    (c : Fin (2 ^ (k + 2) - 1) × Fin (2 ^ (k + 2) - 1)) (hc : c ∈ oddOddPlaquettes (k + 2)) :
    ∫ ω, (∏ δ, ϕ (cascadeDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
        (plaquetteCell 2 (k + 2) c δ)) ω)) ∂(cascadePermMeasure (Fin 2 × Fin 2)) =
      ∫ ω, (∏ δ, densityPsi1 (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) ϕ
          (cascadeDensity p (k + 1) (grid2DWordEquiv 2 (k + 1) (plaquetteCell 2 (k + 1)
            (oddCornerEquiv (k + 1) ⟨c.1, (mem_oddOddPlaquettes.mp hc).1⟩,
              oddCornerEquiv (k + 1) ⟨c.2, (mem_oddOddPlaquettes.mp hc).2⟩) δ)) ω))
        ∂(cascadePermMeasure (Fin 2 × Fin 2)) := by
  let m : Fin 2 × Fin 2 → ℝ := fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i
  rcases mem_oddOddPlaquettes.mp hc with ⟨hc1, hc2⟩
  let c' := (oddCornerEquiv (k + 1) ⟨c.1, hc1⟩, oddCornerEquiv (k + 1) ⟨c.2, hc2⟩)
  let U : Fin 2 × Fin 2 → (Fin (k + 1) → Fin 2 × Fin 2) := fun δ ↦
    grid2DWordEquiv 2 (k + 1) (plaquetteCell 2 (k + 1) c' δ)
  have hUinj : Function.Injective U := fun δ₁ δ₂ heq ↦ by
    have hp := (grid2DWordEquiv 2 (k + 1)).injective heq
    have h1' : c'.1.1 + δ₁.1.1 = c'.1.1 + δ₂.1.1 := congrArg (fun q ↦ q.1.1) hp
    have h2' : c'.2.1 + δ₁.2.1 = c'.2.1 + δ₂.2.1 := congrArg (fun q ↦ q.2.1) hp
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let G : (PrefixIdx (Fin 2 × Fin 2) (k + 1) → Equiv.Perm (Fin 2 × Fin 2)) → ℝ := fun τ₁ ↦
    ∏ δ : Fin 2 × Fin 2, densityPsi1 m ϕ (prefixDensity p (k + 1) (U δ) τ₁)
  rw [integral_plaquette_split_eval p ϕ c G fun τ₁ ↦ by
    let F : Fin 2 × Fin 2 → Equiv.Perm (Fin 2 × Fin 2) → ℝ := fun δ σ ↦
      ϕ (prefixDensity p (k + 1) (U δ) τ₁ * m (σ (⟨1 - δ.1.1, by omega⟩, ⟨1 - δ.2.1, by omega⟩)))
    have hprod (τ₂) : (∏ δ : Fin 2 × Fin 2, ϕ (prefixDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
          (plaquetteCell 2 (k + 2) c δ))
          ((splitPrefixEquiv (Fin 2 × Fin 2) (k + 1)).symm (τ₁, τ₂)))) =
        ∏ δ : Fin 2 × Fin 2, F δ (τ₂ (U δ)) := Finset.prod_congr rfl fun δ _ ↦ by
      rw [plaquette_oddOdd_word (k + 1) c hc1 hc2 δ, prefixDensity_snoc, cascadePermWeight_apply]
    simp_rw [hprod]; rw [avg_pi_prod_of_inj U hUinj F]
    refine Finset.prod_congr rfl fun δ _ ↦ ?_
    rw [← integral_uniformPermMeasure_eq_avg,
      integral_uniformPermMeasure_eval (⟨1 - δ.1.1, by omega⟩, ⟨1 - δ.2.1, by omega⟩)
        (fun i ↦ ϕ (prefixDensity p (k + 1) (U δ) τ₁ * m i))]; rfl]
  simp only [G, ← cascadeDensity_eq_prefixDensity]; rfl

private lemma sum_plaquette_prod_bij {M N₁ N₂ : ℕ}
    (s : Finset (Fin M × Fin M)) (p₁ p₂ : ℕ → Prop) (hs : ∀ c, c ∈ s ↔ p₁ c.1.1 ∧ p₂ c.2.1)
    (e₁ : {x : Fin M // p₁ x.1} ≃ Fin N₁) (e₂ : {y : Fin M // p₂ y.1} ≃ Fin N₂)
    (f : Fin M × Fin M → ℝ) (g : Fin N₁ × Fin N₂ → ℝ)
    (hfg : ∀ c (hc : c ∈ s), f c = g (e₁ ⟨c.1, (hs c).mp hc |>.1⟩,
      e₂ ⟨c.2, (hs c).mp hc |>.2⟩)) :
    ∑ c ∈ s, f c = ∑ e : Fin N₁ × Fin N₂, g e :=
  Finset.sum_bij (fun c hc ↦ (e₁ ⟨c.1, (hs c).mp hc |>.1⟩, e₂ ⟨c.2, (hs c).mp hc |>.2⟩))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Subtype.val (e₁.injective (Prod.mk.inj h).1))
      (congrArg Subtype.val (e₂.injective (Prod.mk.inj h).2)))
    (fun ⟨x, y⟩ _ ↦ ⟨((e₁.symm x).1, (e₂.symm y).1),
      (hs _).mpr ⟨(e₁.symm x).2, (e₂.symm y).2⟩, by simp⟩) hfg

/-- Exact 2D dyadic `2 × 2` plaquette average (`b = 2`, `1 ≤ j`) for an arbitrary `ϕ : ℝ → ℝ`. -/
theorem avg_grid2D_plaquette_cascadeDensity {j : ℕ} (hj : 1 ≤ j)
    (p : Fin 2 × Fin 2 → ℝ) (ϕ : ℝ → ℝ) :
    (((2 ^ j - 1) * (2 ^ j - 1) : ℕ) : ℝ)⁻¹ *
      ∑ c : Fin (2 ^ j - 1) × Fin (2 ^ j - 1),
        ∫ ω, (∏ δ : Fin 2 × Fin 2,
          ϕ (cascadeDensity p j (grid2DWordEquiv 2 j (plaquetteCell 2 j c δ)) ω))
          ∂(cascadePermMeasure (Fin 2 × Fin 2)) =
      densityPlaquetteFunctional (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) j ϕ := by
  let m : Fin 2 × Fin 2 → ℝ := fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  induction k generalizing ϕ with
  | zero =>
    have hc : 0 < 2 ^ (0 + 1) - 1 := by decide
    have hsum1 (f : Fin (2 ^ (0 + 1) - 1) × Fin (2 ^ (0 + 1) - 1) → ℝ) :
        (∑ c, f c) = f (⟨0, hc⟩, ⟨0, hc⟩) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, hc⟩ : Fin (2 ^ (0 + 1) - 1))
        (fun x _ hx ↦ absurd (Fin.ext (by omega)) hx) (by simp)]
      exact Finset.sum_eq_single (⟨0, hc⟩ : Fin (2 ^ (0 + 1) - 1))
        (fun y _ hy ↦ absurd (Fin.ext (by omega)) hy) (by simp)
    rw [hsum1, show (((2 ^ (0 + 1) - 1) * (2 ^ (0 + 1) - 1) : ℕ) : ℝ) = 1 by norm_num,
      inv_one, one_mul]
    have hrew : (fun ω : List (Fin 2 × Fin 2) → Equiv.Perm (Fin 2 × Fin 2) ↦ ∏ δ,
        ϕ (cascadeDensity p 1 (grid2DWordEquiv 2 1 (plaquetteCell 2 1 (⟨0, hc⟩, ⟨0, hc⟩) δ)) ω)) =
        fun _ ↦ ∏ i : Fin 2 × Fin 2, ϕ (m i) := by
      ext ω
      have hcell (δ : Fin 2 × Fin 2) : cascadeDensity p 1 (grid2DWordEquiv 2 1
          (plaquetteCell 2 1 (⟨0, hc⟩, ⟨0, hc⟩) δ)) ω = m (ω [] δ) := by
        have hL : gridWordEquiv 2 1 (adjLeft 2 1 ⟨0, hc⟩) 0 = 0 := by
          ext; rw [gridWordEquiv_succ_apply_zero (b := 2) (j := 0)]; simp
        have hR : gridWordEquiv 2 1 (adjRight 2 1 ⟨0, hc⟩) 0 = 1 := by
          ext; rw [gridWordEquiv_succ_apply_zero (b := 2) (j := 0)]; simp
        have h0 : grid2DWordEquiv 2 1 (plaquetteCell 2 1 (⟨0, hc⟩, ⟨0, hc⟩) δ) 0 = δ := by
          rcases δ with ⟨a, b⟩; fin_cases a <;> fin_cases b
          · change (gridWordEquiv 2 1 (plaquetteCell 2 1 _ (0, 0)).1 0,
              gridWordEquiv 2 1 (plaquetteCell 2 1 _ (0, 0)).2 0) = (0, 0)
            rw [plaquetteCell_zero_zero]; simp only [hL]
          · change (gridWordEquiv 2 1 (plaquetteCell 2 1 _ (0, 1)).1 0,
              gridWordEquiv 2 1 (plaquetteCell 2 1 _ (0, 1)).2 0) = (0, 1)
            rw [plaquetteCell_zero_one]; simp only [hL, hR]
          · change (gridWordEquiv 2 1 (plaquetteCell 2 1 _ (1, 0)).1 0,
              gridWordEquiv 2 1 (plaquetteCell 2 1 _ (1, 0)).2 0) = (1, 0)
            rw [plaquetteCell_one_zero]; simp only [hL, hR]
          · change (gridWordEquiv 2 1 (plaquetteCell 2 1 _ (1, 1)).1 0,
              gridWordEquiv 2 1 (plaquetteCell 2 1 _ (1, 1)).2 0) = (1, 1)
            rw [plaquetteCell_one_one]; simp only [hR]
        rw [cascadeDensity_succ, cascadeDensity_zero, mul_one, cascadePermWeight_apply, h0]
      simp_rw [hcell]; exact Equiv.prod_comp (ω []) (fun i ↦ ϕ (m i))
    rw [hrew, integral_const, probReal_univ, one_smul]
    change _ = pairAvg (densityLaw m 0) (densityPhiAll m ϕ)
    rw [densityLaw_zero, pairAvg_pure]
    change _ = ∏ i : Fin 2 × Fin 2, ϕ (1 * m i); simp_rw [one_mul]
  | succ k ih =>
    have hEE : ∑ c ∈ evenEvenPlaquettes (k + 2),
        ∫ ω, (∏ δ, ϕ (cascadeDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
          (plaquetteCell 2 (k + 2) c δ)) ω)) ∂(cascadePermMeasure (Fin 2 × Fin 2)) =
        ((evenEvenPlaquettes (k + 2)).card : ℝ) *
          pairAvg (densityLaw m (k + 1)) (densityPhiAll m ϕ) := by
      rw [Finset.sum_congr rfl (integral_plaquette_evenEven_cell p ϕ),
        Finset.sum_const, nsmul_eq_mul]
    have h1 : 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega
    have hEO : ∑ c ∈ evenOddPlaquettes (k + 2),
        ∫ ω, (∏ δ, ϕ (cascadeDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
          (plaquetteCell 2 (k + 2) c δ)) ω)) ∂(cascadePermMeasure (Fin 2 × Fin 2)) =
        (2 ^ (k + 1) * (2 ^ (k + 1) - 1) : ℕ) *
          densityPairFunctional 2 m (k + 1) (densityPsi2 m ϕ) := by
      have hbij := sum_plaquette_prod_bij (evenOddPlaquettes (k + 2)) (· % 2 = 0) (· % 2 = 1)
        (fun _ ↦ mem_evenOddPlaquettes) (evenCornerEquiv (k + 1)) (oddCornerEquiv (k + 1)) _
        (fun e : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1) - 1) ↦ ∫ ω, densityPsi2 m ϕ
          (cascadeDensity p (k + 1) (grid2DWordEquiv 2 (k + 1) (e.1, adjLeft 2 (k + 1) e.2)) ω) *
          densityPsi2 m ϕ (cascadeDensity p (k + 1)
            (grid2DWordEquiv 2 (k + 1) (e.1, adjRight 2 (k + 1) e.2)) ω)
          ∂(cascadePermMeasure (Fin 2 × Fin 2))) fun c hc ↦ by
        rcases mem_evenOddPlaquettes.mp hc with ⟨hc1, hc2⟩
        exact integral_plaquette_mixed_cell p ϕ c _ _
          (fun heq ↦ adjLeft_ne_adjRight 2 (k + 1) _
            (congrArg Prod.snd ((grid2DWordEquiv 2 (k + 1)).injective heq)))
          (by decide) (by decide) (fun f ↦ by
            rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
            ring)
          (plaquette_evenOdd_word_zero (k + 1) c hc1 hc2 0)
          (plaquette_evenOdd_word_zero (k + 1) c hc1 hc2 1)
          (plaquette_evenOdd_word_one (k + 1) c hc1 hc2 0)
          (plaquette_evenOdd_word_one (k + 1) c hc1 hc2 1)
      have hvert := avg_grid2D_vert_cascadeDensity_pair (b := 2) (j := k + 1)
        (by norm_num) p (densityPsi2 m ϕ)
      rw [inv_mul_eq_iff_eq_mul₀ (by positivity)] at hvert; exact hbij.trans hvert
    have hOE : ∑ c ∈ oddEvenPlaquettes (k + 2),
        ∫ ω, (∏ δ, ϕ (cascadeDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
          (plaquetteCell 2 (k + 2) c δ)) ω)) ∂(cascadePermMeasure (Fin 2 × Fin 2)) =
        ((2 ^ (k + 1) - 1) * 2 ^ (k + 1) : ℕ) *
          densityPairFunctional 2 m (k + 1) (densityPsi2 m ϕ) := by
      have hbij := sum_plaquette_prod_bij (oddEvenPlaquettes (k + 2)) (· % 2 = 1) (· % 2 = 0)
        (fun _ ↦ mem_oddEvenPlaquettes) (oddCornerEquiv (k + 1)) (evenCornerEquiv (k + 1)) _
        (fun e : Fin (2 ^ (k + 1) - 1) × Fin (2 ^ (k + 1)) ↦ ∫ ω, densityPsi2 m ϕ
          (cascadeDensity p (k + 1) (grid2DWordEquiv 2 (k + 1) (adjLeft 2 (k + 1) e.1, e.2)) ω) *
          densityPsi2 m ϕ (cascadeDensity p (k + 1)
            (grid2DWordEquiv 2 (k + 1) (adjRight 2 (k + 1) e.1, e.2)) ω)
          ∂(cascadePermMeasure (Fin 2 × Fin 2))) fun c hc ↦ by
        rcases mem_oddEvenPlaquettes.mp hc with ⟨hc1, hc2⟩
        exact integral_plaquette_mixed_cell p ϕ c _ _
          (fun heq ↦ adjLeft_ne_adjRight 2 (k + 1) _
            (congrArg Prod.fst ((grid2DWordEquiv 2 (k + 1)).injective heq)))
          (by decide) (by decide) (fun f ↦ by
            rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two])
          (plaquette_oddEven_word_zero (k + 1) c hc1 hc2 0)
          (plaquette_oddEven_word_zero (k + 1) c hc1 hc2 1)
          (plaquette_oddEven_word_one (k + 1) c hc1 hc2 0)
          (plaquette_oddEven_word_one (k + 1) c hc1 hc2 1)
      have hhoriz := avg_grid2D_horiz_cascadeDensity_pair (b := 2) (j := k + 1)
        (by norm_num) p (densityPsi2 m ϕ)
      rw [inv_mul_eq_iff_eq_mul₀ (by positivity)] at hhoriz; exact hbij.trans hhoriz
    have hOO : ∑ c ∈ oddOddPlaquettes (k + 2),
        ∫ ω, (∏ δ, ϕ (cascadeDensity p (k + 2) (grid2DWordEquiv 2 (k + 2)
          (plaquetteCell 2 (k + 2) c δ)) ω)) ∂(cascadePermMeasure (Fin 2 × Fin 2)) =
        ((oddOddPlaquettes (k + 2)).card : ℝ) *
          densityPlaquetteFunctional m (k + 1) (densityPsi1 m ϕ) := by
      have hbij := sum_plaquette_prod_bij (oddOddPlaquettes (k + 2)) (· % 2 = 1) (· % 2 = 1)
        (fun _ ↦ mem_oddOddPlaquettes) (oddCornerEquiv (k + 1)) (oddCornerEquiv (k + 1)) _
        (fun c' : Fin (2 ^ (k + 1) - 1) × Fin (2 ^ (k + 1) - 1) ↦ ∫ ω, (∏ δ, densityPsi1 m ϕ
          (cascadeDensity p (k + 1) (grid2DWordEquiv 2 (k + 1) (plaquetteCell 2 (k + 1) c' δ)) ω))
          ∂(cascadePermMeasure (Fin 2 × Fin 2))) (integral_plaquette_oddOdd_cell p ϕ)
      have hih := ih (densityPsi1 m ϕ) (by omega)
      rw [inv_mul_eq_iff_eq_mul₀ (by positivity), show (k + 1) = k + 2 - 1 by omega,
        ← card_oddOddPlaquettes (j := k + 2) (by omega)] at hih
      exact hbij.trans hih
    change (((2 ^ (k + 2) - 1) * (2 ^ (k + 2) - 1) : ℕ) : ℝ)⁻¹ * _ = _
    rw [sum_plaquette_alignment_split (k + 2), hEE, hEO, hOE, hOO]
    change _ = evenCornerProb (k + 2) ^ 2 * pairAvg (densityLaw m (k + 1)) (densityPhiAll m ϕ) +
      2 * evenCornerProb (k + 2) * oddCornerProb (k + 2) *
        densityPairFunctional 2 m (k + 1) (densityPsi2 m ϕ) +
      oddCornerProb (k + 2) ^ 2 * densityPlaquetteFunctional m (k + 1) (densityPsi1 m ϕ)
    have hee_div := card_evenEvenPlaquettes_div (j := k + 2) (by omega)
    have hoo_div := card_oddOddPlaquettes_div (j := k + 2) (by omega)
    have hpow1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
    have hpow2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow (k + 2) 2 (by norm_num)
    have heo_mul : (((2 ^ (k + 2) - 1) * (2 ^ (k + 2) - 1) : ℕ) : ℝ)⁻¹ *
        ((2 ^ (k + 1) * (2 ^ (k + 1) - 1) : ℕ) : ℝ) =
        evenCornerProb (k + 2) * oddCornerProb (k + 2) := by
      rw [← div_eq_inv_mul, evenCornerProb_def, oddCornerProb_def,
        show k + 2 - 1 = k + 1 by omega]
      push_cast [Nat.cast_sub hpow1, Nat.cast_sub hpow2]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [show ((2 ^ (k + 1) - 1) * 2 ^ (k + 1) : ℕ) = 2 ^ (k + 1) * (2 ^ (k + 1) - 1) from
        mul_comm _ _, mul_add, mul_add, mul_add, ← mul_assoc, ← div_eq_inv_mul, hee_div,
      ← mul_assoc _ ((oddOddPlaquettes (k + 2)).card : ℝ),
      ← div_eq_inv_mul ((oddOddPlaquettes (k + 2)).card : ℝ), hoo_div,
      ← mul_assoc _ ((2 ^ (k + 1) * (2 ^ (k + 1) - 1) : ℕ) : ℝ), heo_mul]
    ring

end TreeExpectations

end

end Papers.arxiv_2608_24897

end
