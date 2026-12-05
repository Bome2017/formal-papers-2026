module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Enrique Lincovil Curivil, Alexandre
   Galvão Patriota, "Birnbaum's principles in Venn diagrams: Extended version with Lean
   verification", arXiv:2609.26776, https://arxiv.org/abs/2609.26776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26776.Models
public import Papers.arxiv_2609_26776.Relations

import Mathlib.Tactic.FieldSimp

/-!
# Statistical Relations and Finite Equivalence Closures

Formalizes Evans' likelihood (`L`), sufficiency (`S`), and conditionality (`C`) relations on the
universe `ℐ = InferenceBase.{u, w} Θ` of finite effective coded statistical models, together with
the closure identities `\overline{C} = L`, `\overline{C ∪ S} = L`, and `\overline{S} = S`
(`arXiv:2609.26776`, Section 2.1 and Appendix A).

## Main declarations

- `Papers.arxiv_2609_26776.relL`, `Papers.arxiv_2609_26776.equivalence_relL`: the likelihood
  relation `L`.
- `Papers.arxiv_2609_26776.relS`, `Papers.arxiv_2609_26776.relS_iff_likClass`,
  `Papers.arxiv_2609_26776.equivalence_relS`, `Papers.arxiv_2609_26776.relS_subset_relL`:
  the sufficiency relation `S`.
- `Papers.arxiv_2609_26776.CondStep`, `Papers.arxiv_2609_26776.relC`,
  `Papers.arxiv_2609_26776.relC_refl`, `Papers.arxiv_2609_26776.relC_symm`,
  `Papers.arxiv_2609_26776.relC_subset_relL`: the symmetrized finite conditionality relation `C`.
- `Papers.arxiv_2609_26776.eqvGen_relC_eq_relL`,
  `Papers.arxiv_2609_26776.eqvGen_relC_or_relS_eq_relL`: the finite closure theorem
  `\overline{C} = L` and `\overline{C ∪ S} = L`.

## Source correspondence

- Section 2.1 (`\label{statistical_relations}`): `relL`, `relS`, `CondStep`, `relC`,
  `relS_subset_relL`, `relC_subset_relL`.
- Section 2.1 & Appendix A (`\label{finite-closure-proof}`): `eqvGen_relC_eq_relL`,
  `eqvGen_relC_or_relS_eq_relL`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_26776

universe u v w

section LikelihoodAndSufficiency

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

private lemma inducedMass_comp_equiv {E : StatisticalModel.{u, w} Θ} {Y₁ Y₂ : Type*}
    {T₁ : E.X → Y₁} {T₂ : E.X → Y₂} (e : Y₁ ≃ Y₂) (he : ∀ x, T₂ x = e (T₁ x))
    (θ : Θ) (y : Y₁) :
    inducedMass E T₂ θ (e y) = inducedMass E T₁ θ y := by
  classical
  rw [inducedMass_def, inducedMass_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [he x, e.apply_eq_iff_eq]

/-- The likelihood relation `L` on `InferenceBase.{u, w} Θ`: `(I₁, I₂) ∈ L` iff there exists
`k > 0` such that `f_{E₁, θ}(x₁) = k * f_{E₂, θ}(x₂)` for all `θ ∈ Θ`. -/
def relL (I₁ I₂ : InferenceBase.{u, w} Θ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ θ : Θ, I₁.model.mass θ I₁.obs = k * I₂.model.mass θ I₂.obs

/-- Definitional unfolding of `relL`. -/
lemma relL_def (I₁ I₂ : InferenceBase.{u, w} Θ) :
    relL I₁ I₂ =
      ∃ k : ℝ, 0 < k ∧ ∀ θ : Θ, I₁.model.mass θ I₁.obs = k * I₂.model.mass θ I₂.obs := rfl

/-- Characterization of `relL`. -/
@[simp, grind =]
lemma relL_iff (I₁ I₂ : InferenceBase.{u, w} Θ) :
    relL I₁ I₂ ↔
      ∃ k : ℝ, 0 < k ∧ ∀ θ : Θ, I₁.model.mass θ I₁.obs = k * I₂.model.mass θ I₂.obs := Iff.rfl

/-- `relL` is an equivalence relation on `InferenceBase.{u, w} Θ`. -/
theorem equivalence_relL : Equivalence (relL.{u, w} (Θ := Θ)) where
  refl _ := ⟨1, zero_lt_one, fun _ ↦ (one_mul _).symm⟩
  symm := by
    rintro I₁ I₂ ⟨k, hk, h⟩
    refine ⟨k⁻¹, inv_pos.mpr hk, fun θ ↦ ?_⟩
    rw [h θ, inv_mul_cancel_left₀ hk.ne']
  trans := by
    rintro I₁ I₂ I₃ ⟨k₁, hk₁, h₁₂⟩ ⟨k₂, hk₂, h₂₃⟩
    refine ⟨k₁ * k₂, mul_pos hk₁ hk₂, fun θ ↦ ?_⟩
    rw [h₁₂ θ, h₂₃ θ, mul_assoc]

/-- `relL` equals the whole relation when `|Θ| = 1`. -/
theorem relL_top_of_subsingleton [Subsingleton Θ] (I₁ I₂ : InferenceBase.{u, w} Θ) :
    relL I₁ I₂ := by
  obtain ⟨θ₁, h₁⟩ := I₁.model.effective_mass I₁.obs
  obtain ⟨θ₂, h₂⟩ := I₂.model.effective_mass I₂.obs
  have h₁' : 0 < I₁.model.mass θ₂ I₁.obs := by
    simpa only [Subsingleton.elim θ₂ θ₁] using h₁
  refine ⟨I₁.model.mass θ₂ I₁.obs / I₂.model.mass θ₂ I₂.obs, div_pos h₁' h₂, fun θ ↦ ?_⟩
  have hθ : θ = θ₂ := Subsingleton.elim θ θ₂
  subst hθ
  field_simp [h₂.ne']

/-- The sufficiency relation `S` on `InferenceBase.{u, w} Θ`: `(I₁, I₂) ∈ S` iff there exist
surjective minimal sufficient statistics `Tᵢ : X_{Eᵢ} ↠ Yᵢ` into coded finite models `E_{Tᵢ}`
and a bijection `h : Y₂ ≃ Y₁` matching induced models and observed values `T₁(x₁) = h(T₂(x₂))`. -/
def relS (I₁ I₂ : InferenceBase.{u, w} Θ) : Prop :=
  ∃ (Y₁ Y₂ : Type u) (inst₁ : Fintype Y₁) (inst₂ : Fintype Y₂)
    (T₁ : I₁.model.X → Y₁) (hT₁ : Function.Surjective T₁)
    (code₁ : Y₁ → ℕ) (hcode₁ : Function.Injective code₁)
    (T₂ : I₂.model.X → Y₂) (hT₂ : Function.Surjective T₂)
    (code₂ : Y₂ → ℕ) (hcode₂ : Function.Injective code₂),
    IsMinimalSufficient I₁.model T₁ ∧
    IsMinimalSufficient I₂.model T₂ ∧
    ∃ h : Y₂ ≃ Y₁,
      (∀ (θ : Θ) (t : Y₂),
        (@inducedModel Θ _ _ I₁.model Y₁ inst₁ T₁ hT₁ code₁ hcode₁).mass θ (h t) =
          (@inducedModel Θ _ _ I₂.model Y₂ inst₂ T₂ hT₂ code₂ hcode₂).mass θ t) ∧
      T₁ I₁.obs = h (T₂ I₂.obs)

/-- Definitional unfolding of `relS`. -/
lemma relS_def (I₁ I₂ : InferenceBase.{u, w} Θ) :
    relS I₁ I₂ =
      ∃ (Y₁ Y₂ : Type u) (inst₁ : Fintype Y₁) (inst₂ : Fintype Y₂)
        (T₁ : I₁.model.X → Y₁) (hT₁ : Function.Surjective T₁)
        (code₁ : Y₁ → ℕ) (hcode₁ : Function.Injective code₁)
        (T₂ : I₂.model.X → Y₂) (hT₂ : Function.Surjective T₂)
        (code₂ : Y₂ → ℕ) (hcode₂ : Function.Injective code₂),
        IsMinimalSufficient I₁.model T₁ ∧
        IsMinimalSufficient I₂.model T₂ ∧
        ∃ h : Y₂ ≃ Y₁,
          (∀ (θ : Θ) (t : Y₂),
            (@inducedModel Θ _ _ I₁.model Y₁ inst₁ T₁ hT₁ code₁ hcode₁).mass θ (h t) =
              (@inducedModel Θ _ _ I₂.model Y₂ inst₂ T₂ hT₂ code₂ hcode₂).mass θ t) ∧
          T₁ I₁.obs = h (T₂ I₂.obs) := rfl

/-- Canonical characterization of `relS` in terms of `likClassStat`: `(I₁, I₂) ∈ S` iff there
is a bijection between the likelihood-class quotients preserving induced masses and observed
classes. -/
theorem relS_iff_likClass (I₁ I₂ : InferenceBase.{u, w} Θ) :
    relS I₁ I₂ ↔
      ∃ e : Quotient (likPropSetoid I₂.model) ≃ Quotient (likPropSetoid I₁.model),
        (∀ (θ : Θ) (q : Quotient (likPropSetoid I₂.model)),
          inducedMass I₁.model (likClassStat I₁.model) θ (e q) =
            inducedMass I₂.model (likClassStat I₂.model) θ q) ∧
        likClassStat I₁.model I₁.obs = e (likClassStat I₂.model I₂.obs) := by
  constructor
  · rintro ⟨Y₁, Y₂, inst₁, inst₂, T₁, hT₁, code₁, hcode₁, T₂, hT₂, code₂, hcode₂,
      hm₁, hm₂, h, hmass, hobs⟩
    obtain ⟨e₁, he₁⟩ := (isMinimalSufficient_iff_exists_equiv I₁.model T₁ hT₁).mp hm₁
    obtain ⟨e₂, he₂⟩ := (isMinimalSufficient_iff_exists_equiv I₂.model T₂ hT₂).mp hm₂
    let e : Quotient (likPropSetoid I₂.model) ≃ Quotient (likPropSetoid I₁.model) :=
      e₂.trans (h.trans e₁.symm)
    refine ⟨e, fun θ q ↦ ?_, ?_⟩
    · have hm₁' : inducedMass I₁.model T₁ θ (h (e₂ q)) = inducedMass I₂.model T₂ θ (e₂ q) := by
        simpa only [@inducedModel_mass Θ _ _ I₁.model Y₁ inst₁ T₁ hT₁ code₁ hcode₁,
          @inducedModel_mass Θ _ _ I₂.model Y₂ inst₂ T₂ hT₂ code₂ hcode₂] using hmass θ (e₂ q)
      have hl₁ : inducedMass I₁.model T₁ θ (e₁ (e q)) =
          inducedMass I₁.model (likClassStat I₁.model) θ (e q) :=
        inducedMass_comp_equiv e₁ he₁ θ (e q)
      have hl₂ : inducedMass I₂.model T₂ θ (e₂ q) =
          inducedMass I₂.model (likClassStat I₂.model) θ q :=
        inducedMass_comp_equiv e₂ he₂ θ q
      have hsq : e₁ (e q) = h (e₂ q) := by simp [e]
      rw [← hl₁, ← hl₂, hsq, hm₁']
    · have hobs' : e₁ (likClassStat I₁.model I₁.obs) = h (e₂ (likClassStat I₂.model I₂.obs)) := by
        simpa only [← he₁, ← he₂] using hobs
      exact e₁.injective (by simpa [e] using hobs')
  · rintro ⟨e, hmass, hobs⟩
    have hf₁ : Finite (Quotient (likPropSetoid I₁.model)) :=
      Finite.of_surjective _ (likClassStat_surjective I₁.model)
    have hf₂ : Finite (Quotient (likPropSetoid I₂.model)) :=
      Finite.of_surjective _ (likClassStat_surjective I₂.model)
    let inst₁ : Fintype (Quotient (likPropSetoid I₁.model)) := by
      classical exact Fintype.ofFinite _
    let inst₂ : Fintype (Quotient (likPropSetoid I₂.model)) := by
      classical exact Fintype.ofFinite _
    refine ⟨Quotient (likPropSetoid I₁.model), Quotient (likPropSetoid I₂.model),
      inst₁, inst₂,
      likClassStat I₁.model, likClassStat_surjective I₁.model,
      canonicalCode I₁.model (likClassStat I₁.model) (likClassStat_surjective I₁.model),
      canonicalCode_injective I₁.model _ _,
      likClassStat I₂.model, likClassStat_surjective I₂.model,
      canonicalCode I₂.model (likClassStat I₂.model) (likClassStat_surjective I₂.model),
      canonicalCode_injective I₂.model _ _,
      isMinimalSufficient_likClassStat I₁.model, isMinimalSufficient_likClassStat I₂.model,
      e, fun θ q ↦ ?_, hobs⟩
    simpa only [@inducedModel_mass Θ _ _ I₁.model _ inst₁,
      @inducedModel_mass Θ _ _ I₂.model _ inst₂] using hmass θ q

/-- `relS` holds whenever minimal sufficient statistics exist in arbitrary universes `Type v₁`
and `Type v₂` whose induced masses and observed values match under a bijection. -/
theorem relS_of_any_universe {I₁ I₂ : InferenceBase.{u, w} Θ} {Z₁ : Type*} {Z₂ : Type*}
    (T₁ : I₁.model.X → Z₁) (hT₁ : Function.Surjective T₁)
    (T₂ : I₂.model.X → Z₂) (hT₂ : Function.Surjective T₂)
    (hm₁ : IsMinimalSufficient I₁.model T₁) (hm₂ : IsMinimalSufficient I₂.model T₂)
    (h : Z₂ ≃ Z₁)
    (hmass : ∀ (θ : Θ) (t : Z₂), inducedMass I₁.model T₁ θ (h t) = inducedMass I₂.model T₂ θ t)
    (hobs : T₁ I₁.obs = h (T₂ I₂.obs)) :
    relS I₁ I₂ := by
  rw [relS_iff_likClass]
  obtain ⟨e₁, he₁⟩ := (isMinimalSufficient_iff_exists_equiv I₁.model T₁ hT₁).mp hm₁
  obtain ⟨e₂, he₂⟩ := (isMinimalSufficient_iff_exists_equiv I₂.model T₂ hT₂).mp hm₂
  let e : Quotient (likPropSetoid I₂.model) ≃ Quotient (likPropSetoid I₁.model) :=
    e₂.trans (h.trans e₁.symm)
  refine ⟨e, fun θ q ↦ ?_, ?_⟩
  · have hl₁ : inducedMass I₁.model T₁ θ (e₁ (e q)) =
        inducedMass I₁.model (likClassStat I₁.model) θ (e q) :=
      inducedMass_comp_equiv e₁ he₁ θ (e q)
    have hl₂ : inducedMass I₂.model T₂ θ (e₂ q) =
        inducedMass I₂.model (likClassStat I₂.model) θ q :=
      inducedMass_comp_equiv e₂ he₂ θ q
    have hsq : e₁ (e q) = h (e₂ q) := by simp [e]
    rw [← hl₁, ← hl₂, hsq, hmass θ (e₂ q)]
  · have hobs' : e₁ (likClassStat I₁.model I₁.obs) = h (e₂ (likClassStat I₂.model I₂.obs)) := by
      simpa only [← he₁, ← he₂] using hobs
    exact e₁.injective (by simpa [e] using hobs')

/-- `relS` is an equivalence relation on `InferenceBase.{u, w} Θ`. -/
theorem equivalence_relS : Equivalence (relS.{u, w} (Θ := Θ)) where
  refl I := (relS_iff_likClass I I).mpr ⟨Equiv.refl _, fun _ _ ↦ rfl, rfl⟩
  symm := by
    intro I₁ I₂ h
    rcases (relS_iff_likClass I₁ I₂).mp h with ⟨e, hmass, hobs⟩
    refine (relS_iff_likClass I₂ I₁).mpr ⟨e.symm, fun θ q ↦ ?_, ?_⟩
    · simpa using (hmass θ (e.symm q)).symm
    · exact (e.symm_apply_eq.mpr hobs).symm
  trans := by
    intro I₁ I₂ I₃ h₁₂ h₂₃
    rcases (relS_iff_likClass I₁ I₂).mp h₁₂ with ⟨e₁₂, hm₁₂, ho₁₂⟩
    rcases (relS_iff_likClass I₂ I₃).mp h₂₃ with ⟨e₂₃, hm₂₃, ho₂₃⟩
    refine (relS_iff_likClass I₁ I₃).mpr ⟨e₂₃.trans e₁₂, fun θ q ↦ ?_, ?_⟩
    · exact (hm₁₂ θ (e₂₃ q)).trans (hm₂₃ θ q)
    · simp only [Equiv.trans_apply, ← ho₂₃, ho₁₂]

/-- Since `relS` is an equivalence relation, its equivalence closure equals itself. -/
@[simp, grind =]
theorem eqvGen_relS_eq_relS : Relation.EqvGen (relS.{u, w} (Θ := Θ)) = relS := by
  ext I₁ I₂
  constructor
  · intro h
    induction h with
    | rel _ _ hrel => exact hrel
    | refl _ => exact equivalence_relS.refl _
    | symm _ _ _ ih => exact equivalence_relS.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact equivalence_relS.trans ih₁ ih₂
  · exact Relation.EqvGen.rel _ _

/-- Every sufficiency-related pair is likelihood-related: `S ⊆ L`. -/
theorem relS_subset_relL {I₁ I₂ : InferenceBase.{u, w} Θ} (h : relS I₁ I₂) : relL I₁ I₂ := by
  rcases (relS_iff_likClass I₁ I₂).mp h with ⟨e, hmass, hobs⟩
  obtain ⟨c₁, hc₁pos, hf₁⟩ :=
    isSufficient_factor_pos I₁.model (isSufficient_likClassStat I₁.model) I₁.obs
  obtain ⟨c₂, hc₂pos, hf₂⟩ :=
    isSufficient_factor_pos I₂.model (isSufficient_likClassStat I₂.model) I₂.obs
  refine ⟨c₁ / c₂, div_pos hc₁pos hc₂pos, fun θ ↦ ?_⟩
  have hind : inducedMass I₁.model (likClassStat I₁.model) θ (likClassStat I₁.model I₁.obs) =
      inducedMass I₂.model (likClassStat I₂.model) θ (likClassStat I₂.model I₂.obs) := by
    rw [hobs]
    exact hmass θ (likClassStat I₂.model I₂.obs)
  rw [hf₁ θ, hf₂ θ, hind]
  field_simp [hc₂pos.ne']

/-- When `|Θ| = 1`, `relS` coincides with `relL` (both equal the total relation). -/
theorem relS_eq_relL_of_subsingleton [Subsingleton Θ] :
    (relS.{u, w} (Θ := Θ)) = relL := by
  ext I₁ I₂
  refine ⟨relS_subset_relL, fun _ ↦ ?_⟩
  let T₁ : I₁.model.X → PUnit.{u + 1} := fun _ ↦ PUnit.unit
  let T₂ : I₂.model.X → PUnit.{u + 1} := fun _ ↦ PUnit.unit
  have hT₁ : Function.Surjective T₁ := fun ⟨⟩ ↦ let ⟨x⟩ := I₁.model.nonemptyX; ⟨x, rfl⟩
  have hT₂ : Function.Surjective T₂ := fun ⟨⟩ ↦ let ⟨x⟩ := I₂.model.nonemptyX; ⟨x, rfl⟩
  have hm₁ : IsMinimalSufficient I₁.model T₁ := by
    rw [isMinimalSufficient_iff_likProp]
    intro x y
    simp only [T₁, true_iff]
    obtain ⟨θx, hθx⟩ := I₁.model.effective_mass x
    obtain ⟨θy, hθy⟩ := I₁.model.effective_mass y
    have hθy' : 0 < I₁.model.mass θx y := by
      simpa only [Subsingleton.elim θx θy] using hθy
    refine ⟨I₁.model.mass θx x / I₁.model.mass θx y, div_pos hθx hθy', fun θ ↦ ?_⟩
    have hθ : θ = θx := Subsingleton.elim θ θx
    subst hθ
    field_simp [hθy'.ne']
  have hm₂ : IsMinimalSufficient I₂.model T₂ := by
    rw [isMinimalSufficient_iff_likProp]
    intro x y
    simp only [T₂, true_iff]
    obtain ⟨θx, hθx⟩ := I₂.model.effective_mass x
    obtain ⟨θy, hθy⟩ := I₂.model.effective_mass y
    have hθy' : 0 < I₂.model.mass θx y := by
      simpa only [Subsingleton.elim θx θy] using hθy
    refine ⟨I₂.model.mass θx x / I₂.model.mass θx y, div_pos hθx hθy', fun θ ↦ ?_⟩
    have hθ : θ = θx := Subsingleton.elim θ θx
    subst hθ
    field_simp [hθy'.ne']
  refine relS_of_any_universe T₁ hT₁ T₂ hT₂ hm₁ hm₂ (Equiv.refl _) (fun θ ⟨⟩ ↦ ?_) rfl
  classical
  simp only [inducedMass_def, T₁, T₂, ↓reduceIte, I₁.model.sum_mass_eq_one θ,
    I₂.model.sum_mass_eq_one θ]

end LikelihoodAndSufficiency

section Conditionality

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

/-- One-way conditioning step from `I₁ = (E₁, x₁)` to `I₂ = (E₂, x₂)`: there exists an ancillary
statistic `A : E₁.X → A₀` with `ℙ_{E₁, θ}(A = A x₁) > 0` for all `θ` and an injection
`ι : E₂.X → E₁.X` onto `{x | A x = A x₁}` satisfying `ι x₂ = x₁`, the conditional mass law
`f_{E₂, θ}(y) = f_{E₁, θ}(ι y) / ℙ_{E₁, θ}(A = A x₁)`, and either code preservation (ordinary
branch) or surjectivity of `A` onto a nontrivial `A₀` (mixed-experiment branch). -/
def CondStep (I₁ I₂ : InferenceBase.{u, w} Θ) : Prop :=
  ∃ (A₀ : Type u) (A : I₁.model.X → A₀),
    IsAncillary I₁.model A ∧
    (∀ θ : Θ, 0 < inducedMass I₁.model A θ (A I₁.obs)) ∧
    ∃ ι : I₂.model.X → I₁.model.X,
      Function.Injective ι ∧
      Set.range ι = {x : I₁.model.X | A x = A I₁.obs} ∧
      ι I₂.obs = I₁.obs ∧
      (∀ (θ : Θ) (y : I₂.model.X),
        I₂.model.mass θ y =
          I₁.model.mass θ (ι y) / inducedMass I₁.model A θ (A I₁.obs)) ∧
      ((∀ y : I₂.model.X, I₁.model.code (ι y) = I₂.model.code y) ∨
        (Function.Surjective A ∧ Nontrivial A₀))

/-- Definitional unfolding of `CondStep`. -/
lemma condStep_def (I₁ I₂ : InferenceBase.{u, w} Θ) :
    CondStep I₁ I₂ =
      ∃ (A₀ : Type u) (A : I₁.model.X → A₀),
        IsAncillary I₁.model A ∧
        (∀ θ : Θ, 0 < inducedMass I₁.model A θ (A I₁.obs)) ∧
        ∃ ι : I₂.model.X → I₁.model.X,
          Function.Injective ι ∧
          Set.range ι = {x : I₁.model.X | A x = A I₁.obs} ∧
          ι I₂.obs = I₁.obs ∧
          (∀ (θ : Θ) (y : I₂.model.X),
            I₂.model.mass θ y =
              I₁.model.mass θ (ι y) / inducedMass I₁.model A θ (A I₁.obs)) ∧
          ((∀ y : I₂.model.X, I₁.model.code (ι y) = I₂.model.code y) ∨
            (Function.Surjective A ∧ Nontrivial A₀)) := rfl

/-- `CondStep` is independent of the universe level of the ancillary codomain `A₀`. -/
theorem condStep_of_any_universe {I₁ I₂ : InferenceBase.{u, w} Θ} {A₀ : Type v}
    (A : I₁.model.X → A₀) (hA : IsAncillary I₁.model A)
    (hpos : ∀ θ : Θ, 0 < inducedMass I₁.model A θ (A I₁.obs))
    (ι : I₂.model.X → I₁.model.X) (hιinj : Function.Injective ι)
    (hιrange : Set.range ι = {x : I₁.model.X | A x = A I₁.obs})
    (hιobs : ι I₂.obs = I₁.obs)
    (hmass : ∀ (θ : Θ) (y : I₂.model.X),
      I₂.model.mass θ y = I₁.model.mass θ (ι y) / inducedMass I₁.model A θ (A I₁.obs))
    (hbranch : (∀ y : I₂.model.X, I₁.model.code (ι y) = I₂.model.code y) ∨
      (Function.Surjective A ∧ Nontrivial A₀)) :
    CondStep I₁ I₂ := by
  let S : Setoid I₁.model.X := Setoid.ker A
  let q : I₁.model.X → Quotient S := Quotient.mk S
  have hq_fiber : ∀ x z : I₁.model.X, (q x = q z ↔ A x = A z) := fun x z ↦
    Quotient.eq (r := S)
  have hq_mass : ∀ (θ : Θ) (z : I₁.model.X),
      inducedMass I₁.model q θ (q z) = inducedMass I₁.model A θ (A z) := by
    classical
    intro θ z
    rw [inducedMass_def, inducedMass_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hq_fiber x z]
  refine ⟨Quotient S, q, ?_, fun θ ↦ ?_, ι, hιinj, ?_, hιobs, fun θ y ↦ ?_, ?_⟩
  · intro b θ₁ θ₂
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
    rw [hq_mass θ₁ z, hq_mass θ₂ z]
    exact hA (A z) θ₁ θ₂
  · rw [hq_mass θ I₁.obs]
    exact hpos θ
  · rw [hιrange]
    ext x
    simp only [Set.mem_ofPred_eq, hq_fiber x I₁.obs]
  · rw [hq_mass θ I₁.obs]
    exact hmass θ y
  · rcases hbranch with hcode | ⟨hsurj, hnt⟩
    · exact Or.inl hcode
    · refine Or.inr ⟨Quotient.mk_surjective, ?_⟩
      obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A₀
      obtain ⟨x₁, rfl⟩ := hsurj a₁
      obtain ⟨x₂, rfl⟩ := hsurj a₂
      exact ⟨⟨q x₁, q x₂, fun heq ↦ hne ((hq_fiber x₁ x₂).mp heq)⟩⟩

/-- The symmetrized conditionality relation `C` on `InferenceBase.{u, w} Θ`. -/
def relC (I₁ I₂ : InferenceBase.{u, w} Θ) : Prop :=
  CondStep I₁ I₂ ∨ CondStep I₂ I₁

/-- Definitional unfolding of `relC`. -/
lemma relC_def (I₁ I₂ : InferenceBase.{u, w} Θ) :
    relC I₁ I₂ = (CondStep I₁ I₂ ∨ CondStep I₂ I₁) := rfl

/-- Characterization of `relC`. -/
@[simp, grind =]
lemma relC_iff (I₁ I₂ : InferenceBase.{u, w} Θ) :
    relC I₁ I₂ ↔ CondStep I₁ I₂ ∨ CondStep I₂ I₁ := Iff.rfl

/-- `relC` is reflexive. -/
theorem relC_refl (I : InferenceBase.{u, w} Θ) : relC I I := by
  refine Or.inl ?_
  refine condStep_of_any_universe (fun _ : I.model.X ↦ Unit.unit)
    (isAncillary_const I.model Unit.unit)
    (fun θ ↦ ?_) id Function.injective_id ?_ rfl (fun θ y ↦ ?_) (Or.inl fun _ ↦ rfl)
  · classical
    simp only [inducedMass_def, ↓reduceIte, I.model.sum_mass_eq_one θ, zero_lt_one]
  · ext x
    simp
  · classical
    simp only [inducedMass_def, ↓reduceIte, I.model.sum_mass_eq_one θ, id_eq, div_one]

/-- `relC` is symmetric. -/
theorem relC_symm {I₁ I₂ : InferenceBase.{u, w} Θ} (h : relC I₁ I₂) : relC I₂ I₁ :=
  h.symm

/-- Every conditionality-related pair is likelihood-related: `C ⊆ L`. -/
theorem relC_subset_relL {I₁ I₂ : InferenceBase.{u, w} Θ} (h : relC I₁ I₂) : relL I₁ I₂ := by
  have hstep : ∀ {J₁ J₂ : InferenceBase.{u, w} Θ}, CondStep J₁ J₂ → relL J₁ J₂ := by
    intro J₁ J₂ ⟨A₀, A, hA, hpos, ι, _, _, hιobs, hmass, _⟩
    let θ₀ : Θ := Classical.arbitrary Θ
    let k : ℝ := inducedMass J₁.model A θ₀ (A J₁.obs)
    have hk : 0 < k := hpos θ₀
    refine ⟨k, hk, fun θ ↦ ?_⟩
    have hconst : inducedMass J₁.model A θ (A J₁.obs) = k := hA (A J₁.obs) θ θ₀
    have hm := hmass θ J₂.obs
    rw [hιobs, hconst] at hm
    rw [hm]
    field_simp [hk.ne']
  rcases h with h12 | h21
  · exact hstep h12
  · exact equivalence_relL.symm (hstep h21)

end Conditionality

section FiniteClosure

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

private def auxCode (E : StatisticalModel.{u, w} Θ) : E.X ⊕ ULift.{u} Bool → ℕ
  | Sum.inl y => E.code y + 2
  | Sum.inr (ULift.up false) => 0
  | Sum.inr (ULift.up true) => 1

private lemma auxCode_injective (E : StatisticalModel.{u, w} Θ) :
    Function.Injective (auxCode E) := by
  rintro (y₁ | ⟨⟨_ | _⟩⟩) (y₂ | ⟨⟨_ | _⟩⟩) h <;> simp only [auxCode] at h
  · exact congrArg Sum.inl (E.code_injective (by omega))
  all_goals first | omega | rfl

private noncomputable def auxMixtureFun (E : StatisticalModel.{u, w} Θ) (x₀ : E.X)
    (r : ℝ) (θ : Θ) : E.X ⊕ ULift.{u} Bool → ℝ
  | Sum.inl y => (r / 2) * E.mass θ y
  | Sum.inr (ULift.up false) => (1 - r * E.mass θ x₀) / 2
  | Sum.inr (ULift.up true) => (1 - r + r * E.mass θ x₀) / 2

private noncomputable def auxMixture (E : StatisticalModel.{u, w} Θ) (x₀ : E.X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : StatisticalModel.{u, w} Θ where
  X := E.X ⊕ ULift.{u} Bool
  fintypeX := inferInstance
  nonemptyX := ⟨Sum.inl x₀⟩
  pmf θ := pmfOfReal (auxMixtureFun E x₀ r θ)
    (fun z ↦ by
      rcases z with y | ⟨⟨_ | _⟩⟩
      · exact mul_nonneg (div_nonneg hr0.le (by norm_num)) (E.mass_nonneg θ y)
      · have hle : r * E.mass θ x₀ ≤ r := mul_le_of_le_one_right hr0.le (E.mass_le_one θ x₀)
        dsimp only [auxMixtureFun]; linarith
      · have hnn : 0 ≤ r * E.mass θ x₀ := mul_nonneg hr0.le (E.mass_nonneg θ x₀)
        dsimp only [auxMixtureFun]; linarith)
    (by
      rw [Fintype.sum_sum_type]
      have hinl : (∑ y : E.X, auxMixtureFun E x₀ r θ (Sum.inl y)) = r / 2 := by
        simp only [auxMixtureFun, ← Finset.mul_sum, E.sum_mass_eq_one θ, mul_one]
      have hbool : (∑ b : ULift.{u} Bool, auxMixtureFun E x₀ r θ (Sum.inr b)) =
          (1 - r * E.mass θ x₀) / 2 + (1 - r + r * E.mass θ x₀) / 2 := by
        rw [Fintype.sum_equiv Equiv.ulift
          (fun b : ULift.{u} Bool ↦ auxMixtureFun E x₀ r θ (Sum.inr b))
          (fun b : Bool ↦ auxMixtureFun E x₀ r θ (Sum.inr (ULift.up b))) (fun _ ↦ rfl)]
        simp [auxMixtureFun, add_comm]
      rw [hinl, hbool]
      ring)
  effective z := by
    rcases z with y | ⟨⟨_ | _⟩⟩
    · obtain ⟨θ, hθ⟩ := E.effective_mass y
      refine ⟨θ, ?_⟩
      rw [pmfOfReal_apply, ENNReal.ofReal_pos]
      exact mul_pos (div_pos hr0 (by norm_num)) hθ
    · let θ₀ : Θ := Classical.arbitrary Θ
      refine ⟨θ₀, ?_⟩
      rw [pmfOfReal_apply, ENNReal.ofReal_pos]
      have hle : r * E.mass θ₀ x₀ ≤ r := mul_le_of_le_one_right hr0.le (E.mass_le_one θ₀ x₀)
      dsimp only [auxMixtureFun]; linarith
    · let θ₀ : Θ := Classical.arbitrary Θ
      refine ⟨θ₀, ?_⟩
      rw [pmfOfReal_apply, ENNReal.ofReal_pos]
      have hnn : 0 ≤ r * E.mass θ₀ x₀ := mul_nonneg hr0.le (E.mass_nonneg θ₀ x₀)
      dsimp only [auxMixtureFun]; linarith
  code := auxCode E
  code_injective := auxCode_injective E

private lemma auxMixture_mass_inl (E : StatisticalModel.{u, w} Θ) (x₀ : E.X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : Θ) (y : E.X) :
    (auxMixture E x₀ hr0 hr1).mass θ (Sum.inl y) = (r / 2) * E.mass θ y := by
  let z : (auxMixture E x₀ hr0 hr1).X := Sum.inl y
  change (auxMixture E x₀ hr0 hr1).mass θ z = _
  rw [StatisticalModel.mass_def]
  dsimp only [auxMixture, z]
  exact pmfOfReal_toReal _ _ _ (Sum.inl y)

private lemma auxMixture_mass_false (E : StatisticalModel.{u, w} Θ) (x₀ : E.X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : Θ) :
    (auxMixture E x₀ hr0 hr1).mass θ (Sum.inr (ULift.up false)) =
      (1 - r * E.mass θ x₀) / 2 := by
  let z : (auxMixture E x₀ hr0 hr1).X := Sum.inr (ULift.up false)
  change (auxMixture E x₀ hr0 hr1).mass θ z = _
  rw [StatisticalModel.mass_def]
  dsimp only [auxMixture, z]
  exact pmfOfReal_toReal _ _ _ (Sum.inr (ULift.up false))

private noncomputable def auxTwoPoint (E : StatisticalModel.{u, w} Θ) (x₀ : E.X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : StatisticalModel.{u, w} Θ where
  X := ULift.{u} Bool
  fintypeX := inferInstance
  nonemptyX := ⟨ULift.up false⟩
  pmf θ := pmfOfReal
    (fun b ↦ if b.down then 1 - r * E.mass θ x₀ else r * E.mass θ x₀)
    (fun b ↦ by
      cases b with
      | up b =>
        cases b
        · exact mul_nonneg hr0.le (E.mass_nonneg θ x₀)
        · have hle : r * E.mass θ x₀ ≤ r := mul_le_of_le_one_right hr0.le (E.mass_le_one θ x₀)
          simp only [↓reduceIte]
          linarith)
    (by
      rw [Fintype.sum_equiv Equiv.ulift
        (fun b : ULift.{u} Bool ↦ if b.down then 1 - r * E.mass θ x₀ else r * E.mass θ x₀)
        (fun b : Bool ↦ if b then 1 - r * E.mass θ x₀ else r * E.mass θ x₀) (fun _ ↦ rfl)]
      simp)
  effective b := by
    cases b with
    | up b =>
      cases b
      · obtain ⟨θ, hθ⟩ := E.effective_mass x₀
        refine ⟨θ, ?_⟩
        rw [pmfOfReal_apply, ENNReal.ofReal_pos]
        simpa using mul_pos hr0 hθ
      · let θ₀ : Θ := Classical.arbitrary Θ
        refine ⟨θ₀, ?_⟩
        rw [pmfOfReal_apply, ENNReal.ofReal_pos]
        have hle : r * E.mass θ₀ x₀ ≤ r := mul_le_of_le_one_right hr0.le (E.mass_le_one θ₀ x₀)
        simp only [↓reduceIte]
        linarith
  code b := if b.down then 1 else 0
  code_injective := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h <;> simp at h ⊢

private lemma auxTwoPoint_mass_false (E : StatisticalModel.{u, w} Θ) (x₀ : E.X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : Θ) :
    (auxTwoPoint E x₀ hr0 hr1).mass θ (ULift.up false) = r * E.mass θ x₀ := by
  let z : (auxTwoPoint E x₀ hr0 hr1).X := ULift.up false
  change (auxTwoPoint E x₀ hr0 hr1).mass θ z = _
  rw [StatisticalModel.mass_def]
  dsimp only [auxTwoPoint, z]
  exact (pmfOfReal_toReal _ _ _ (ULift.up false)).trans (by simp)

private lemma auxTwoPoint_mass_true (E : StatisticalModel.{u, w} Θ) (x₀ : E.X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : Θ) :
    (auxTwoPoint E x₀ hr0 hr1).mass θ (ULift.up true) = 1 - r * E.mass θ x₀ := by
  let z : (auxTwoPoint E x₀ hr0 hr1).X := ULift.up true
  change (auxTwoPoint E x₀ hr0 hr1).mass θ z = _
  rw [StatisticalModel.mass_def]
  dsimp only [auxTwoPoint, z]
  exact (pmfOfReal_toReal _ _ _ (ULift.up true)).trans (by simp)

private lemma condStep_auxMixture_self (E : StatisticalModel.{u, w} Θ) (x₀ : E.X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    CondStep ⟨auxMixture E x₀ hr0 hr1, Sum.inl x₀⟩ ⟨E, x₀⟩ := by
  let M := auxMixture E x₀ hr0 hr1
  let A : M.X → ULift.{u} Bool :=
    fun z ↦ Sum.elim (fun _ ↦ ULift.up true) (fun _ ↦ ULift.up false) (z : E.X ⊕ ULift.{u} Bool)
  have hAt : ∀ θ : Θ, inducedMass M A θ (ULift.up true) = r / 2 := by
    classical
    intro θ
    rw [inducedMass_def]
    change (∑ x : E.X ⊕ ULift.{u} Bool,
      if A x = ULift.up true then M.mass θ x else 0) = r / 2
    rw [Fintype.sum_sum_type]
    have h1 : (∑ y : E.X, if A (Sum.inl y) = ULift.up true then M.mass θ (Sum.inl y) else 0) =
        r / 2 := by
      simp [A, M, auxMixture_mass_inl, ← Finset.mul_sum, E.sum_mass_eq_one θ]
    have h2 : (∑ b : ULift.{u} Bool,
        if A (Sum.inr b) = ULift.up true then M.mass θ (Sum.inr b) else 0) = 0 := by
      simp [A]
    rw [h1, h2, add_zero]
  have hAf : ∀ θ : Θ, inducedMass M A θ (ULift.up false) = 1 - r / 2 := by
    intro θ
    have hsum := sum_inducedMass_eq_one M A θ
    rw [Fintype.sum_equiv Equiv.ulift (fun b : ULift.{u} Bool ↦ inducedMass M A θ b)
      (fun b : Bool ↦ inducedMass M A θ (ULift.up b)) (fun _ ↦ rfl),
      Fintype.sum_bool, hAt θ] at hsum
    linarith
  let ι : E.X → M.X := Sum.inl
  refine condStep_of_any_universe A ?_ ?_ ι Sum.inl_injective ?_ rfl ?_ (Or.inr ⟨?_, inferInstance⟩)
  · rintro ⟨_ | _⟩ θ₁ θ₂
    · rw [hAf θ₁, hAf θ₂]
    · rw [hAt θ₁, hAt θ₂]
  · intro θ
    have hAx : A (Sum.inl x₀) = ULift.up true := rfl
    change 0 < inducedMass M A θ (A (Sum.inl x₀))
    rw [hAx, hAt θ]
    exact div_pos hr0 (by norm_num)
  · ext z
    dsimp only [M, auxMixture] at z
    rcases z with y | b
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨y, rfl⟩⟩
    · refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ?_⟩
      · change (Sum.inl y : E.X ⊕ ULift.{u} Bool) = Sum.inr b at hy
        exact absurd hy (by simp)
      · change A (Sum.inr b) = A (Sum.inl x₀) at h
        simp only [A, Sum.elim_inr, Sum.elim_inl] at h
        exact absurd h (by simp)
  · intro θ y
    have hAx : A (Sum.inl x₀) = ULift.up true := rfl
    change E.mass θ y = M.mass θ (Sum.inl y) / inducedMass M A θ (A (Sum.inl x₀))
    rw [hAx, auxMixture_mass_inl, hAt θ]
    field_simp [hr0.ne']
  · rintro ⟨_ | _⟩
    · exact ⟨Sum.inr (ULift.up false), rfl⟩
    · exact ⟨Sum.inl x₀, rfl⟩

private lemma condStep_auxMixture_twoPoint (E₁ : StatisticalModel.{u, w} Θ) (x₁ : E₁.X)
    {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (E₂ : StatisticalModel.{u, w} Θ) (x₂ : E₂.X)
    {r₂ : ℝ} (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (heq : ∀ θ : Θ, r₁ * E₁.mass θ x₁ = r₂ * E₂.mass θ x₂) :
    CondStep ⟨auxMixture E₁ x₁ hr₁0 hr₁1, Sum.inl x₁⟩
      ⟨auxTwoPoint E₂ x₂ hr₂0 hr₂1, ULift.up false⟩ := by
  classical
  let M := auxMixture E₁ x₁ hr₁0 hr₁1
  let H := auxTwoPoint E₂ x₂ hr₂0 hr₂1
  let B : M.X → ULift.{u} Bool := fun z ↦
    Sum.elim (fun y ↦ if y = x₁ then ULift.up true else ULift.up false)
      (fun b ↦ ULift.up (!b.down)) (z : E₁.X ⊕ ULift.{u} Bool)
  have hBt : ∀ θ : Θ, inducedMass M B θ (ULift.up true) = 1 / 2 := by
    intro θ
    rw [inducedMass_def]
    change (∑ z : E₁.X ⊕ ULift.{u} Bool,
      if B z = ULift.up true then M.mass θ z else 0) = 1 / 2
    rw [Fintype.sum_sum_type]
    have h1 : (∑ y : E₁.X, if B (Sum.inl y) = ULift.up true then M.mass θ (Sum.inl y) else 0) =
        (r₁ / 2) * E₁.mass θ x₁ := by
      have hterm : ∀ y : E₁.X,
          (if B (Sum.inl y) = ULift.up true then M.mass θ (Sum.inl y) else 0) =
          if y = x₁ then (r₁ / 2) * E₁.mass θ x₁ else 0 := by
        intro y
        by_cases hy : y = x₁
        · subst hy; simp [B, M, auxMixture_mass_inl]
        · simp [B, hy]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_eq']
      simp
    have h2 : (∑ b : ULift.{u} Bool,
        if B (Sum.inr b) = ULift.up true then M.mass θ (Sum.inr b) else 0) =
        (1 - r₁ * E₁.mass θ x₁) / 2 := by
      rw [Fintype.sum_equiv Equiv.ulift
        (fun b : ULift.{u} Bool ↦ if B (Sum.inr b) = ULift.up true
          then M.mass θ (Sum.inr b) else 0)
        (fun b : Bool ↦ if B (Sum.inr (ULift.up b)) = ULift.up true
          then M.mass θ (Sum.inr (ULift.up b)) else 0) (fun _ ↦ rfl)]
      simp [B, M, auxMixture_mass_false]
    rw [h1, h2]
    ring
  have hBf : ∀ θ : Θ, inducedMass M B θ (ULift.up false) = 1 / 2 := by
    intro θ
    have hsum := sum_inducedMass_eq_one M B θ
    rw [Fintype.sum_equiv Equiv.ulift (fun b : ULift.{u} Bool ↦ inducedMass M B θ b)
      (fun b : Bool ↦ inducedMass M B θ (ULift.up b)) (fun _ ↦ rfl),
      Fintype.sum_bool, hBt θ] at hsum
    linarith
  let ι : H.X → M.X := fun b ↦
    if (b : ULift.{u} Bool).down then Sum.inr (ULift.up false) else Sum.inl x₁
  have hιinj : Function.Injective ι := by
    intro b₁ b₂ h
    dsimp only [H, auxTwoPoint] at b₁ b₂
    rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
    · rfl
    · change (Sum.inl x₁ : E₁.X ⊕ ULift.{u} Bool) = Sum.inr (ULift.up false) at h
      exact absurd h (by simp)
    · change (Sum.inr (ULift.up false) : E₁.X ⊕ ULift.{u} Bool) = Sum.inl x₁ at h
      exact absurd h (by simp)
    · rfl
  refine condStep_of_any_universe B ?_ ?_ ι hιinj ?_ rfl ?_ (Or.inr ⟨?_, inferInstance⟩)
  · rintro ⟨_ | _⟩ θ₁ θ₂
    · rw [hBf θ₁, hBf θ₂]
    · rw [hBt θ₁, hBt θ₂]
  · intro θ
    have hBx : B (Sum.inl x₁) = ULift.up true := by simp [B]
    change 0 < inducedMass M B θ (B (Sum.inl x₁))
    rw [hBx, hBt θ]
    norm_num
  · ext z
    change z ∈ Set.range ι ↔ B z = B (Sum.inl x₁)
    have hBx : B (Sum.inl x₁) = ULift.up true := by simp [B]
    rw [hBx]
    constructor
    · rintro ⟨y, rfl⟩
      rcases (y : ULift.{u} Bool) with ⟨_ | _⟩ <;> simp [ι, B]
    · intro hz
      rcases (z : E₁.X ⊕ ULift.{u} Bool) with y | ⟨⟨_ | _⟩⟩
      · have hy : y = x₁ := by
          by_contra hne
          simp [B, hne] at hz
        subst hy
        exact ⟨(ULift.up false : H.X), rfl⟩
      · exact ⟨(ULift.up true : H.X), rfl⟩
      · simp [B] at hz
  · intro θ y
    have hBx : B (Sum.inl x₁) = ULift.up true := by simp [B]
    change H.mass θ y = M.mass θ (ι y) / inducedMass M B θ (B (Sum.inl x₁))
    rw [hBx, hBt θ]
    rcases (y : ULift.{u} Bool) with ⟨_ | _⟩
    · change H.mass θ (ULift.up false) = M.mass θ (Sum.inl x₁) / (1 / 2)
      rw [auxTwoPoint_mass_false, ← heq θ, auxMixture_mass_inl]
      ring
    · change H.mass θ (ULift.up true) = M.mass θ (Sum.inr (ULift.up false)) / (1 / 2)
      rw [auxTwoPoint_mass_true, ← heq θ, auxMixture_mass_false]
      ring
  · rintro ⟨_ | _⟩
    · exact ⟨Sum.inr (ULift.up true), by simp [B]⟩
    · exact ⟨Sum.inl x₁, by simp [B]⟩

/-- Finite closure theorem for `C`: `\overline{C} = L` for every nonempty finite `Θ`. -/
theorem eqvGen_relC_eq_relL : Relation.EqvGen (relC.{u, w} (Θ := Θ)) = relL := by
  ext I₁ I₂
  constructor
  · intro h
    induction h with
    | rel _ _ hrel => exact relC_subset_relL hrel
    | refl _ => exact equivalence_relL.refl _
    | symm _ _ _ ih => exact equivalence_relL.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact equivalence_relL.trans ih₁ ih₂
  · rintro ⟨k, hk, hlik⟩
    let r₁ : ℝ := 1 / (1 + k)
    let r₂ : ℝ := k / (1 + k)
    have hr1_pos : 0 < r₁ := div_pos zero_lt_one (by linarith)
    have hr1_lt : r₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hr2_pos : 0 < r₂ := div_pos hk (by linarith)
    have hr2_lt : r₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let M₁ := auxMixture I₁.model I₁.obs hr1_pos hr1_lt
    let M₂ := auxMixture I₂.model I₂.obs hr2_pos hr2_lt
    let H := auxTwoPoint I₁.model I₁.obs hr1_pos hr1_lt
    let MI₁ : InferenceBase.{u, w} Θ := ⟨M₁, Sum.inl I₁.obs⟩
    let MI₂ : InferenceBase.{u, w} Θ := ⟨M₂, Sum.inl I₂.obs⟩
    let HI : InferenceBase.{u, w} Θ := ⟨H, ULift.up false⟩
    have hc1 : relC I₁ MI₁ :=
      relC_symm (Or.inl (condStep_auxMixture_self I₁.model I₁.obs hr1_pos hr1_lt))
    have hc2 : relC MI₁ HI :=
      Or.inl (condStep_auxMixture_twoPoint I₁.model I₁.obs hr1_pos hr1_lt
        I₁.model I₁.obs hr1_pos hr1_lt (fun _ ↦ rfl))
    have heq_r : ∀ θ : Θ, r₂ * I₂.model.mass θ I₂.obs = r₁ * I₁.model.mass θ I₁.obs := by
      intro θ
      rw [hlik θ]
      dsimp only [r₁, r₂]
      ring
    have hc3 : relC HI MI₂ :=
      relC_symm (Or.inl (condStep_auxMixture_twoPoint I₂.model I₂.obs hr2_pos hr2_lt
        I₁.model I₁.obs hr1_pos hr1_lt heq_r))
    have hc4 : relC MI₂ I₂ :=
      Or.inl (condStep_auxMixture_self I₂.model I₂.obs hr2_pos hr2_lt)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hc1)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hc2)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hc3)
          (Relation.EqvGen.rel _ _ hc4)))

/-- Joint equivalence closure identity `\overline{C ∪ S} = L` for every nonempty finite `Θ`. -/
theorem eqvGen_relC_or_relS_eq_relL :
    Relation.EqvGen (fun I₁ I₂ : InferenceBase.{u, w} Θ ↦ relC I₁ I₂ ∨ relS I₁ I₂) = relL := by
  ext I₁ I₂
  constructor
  · intro h
    induction h with
    | rel _ _ hrel =>
      rcases hrel with hc | hs
      · exact relC_subset_relL hc
      · exact relS_subset_relL hs
    | refl _ => exact equivalence_relL.refl _
    | symm _ _ _ ih => exact equivalence_relL.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact equivalence_relL.trans ih₁ ih₂
  · intro hL
    have hc : Relation.EqvGen (relC.{u, w} (Θ := Θ)) I₁ I₂ := by
      rw [eqvGen_relC_eq_relL]
      exact hL
    clear hL
    induction hc with
    | rel _ _ hrel => exact Relation.EqvGen.rel _ _ (Or.inl hrel)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end FiniteClosure

end Papers.arxiv_2609_26776
