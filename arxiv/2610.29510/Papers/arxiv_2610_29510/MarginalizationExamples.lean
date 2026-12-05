module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.RatioMatchingExamples
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Density

/-!
# Marginalization Operator and Besag's Pseudolikelihood

Formalizes the coordinate marginalization operator on product measure spaces, its formal adjoint,
Besag's pseudolikelihood scoring rule, the induced Glauber-dynamics Stein operator, statistical
divergence, conditional-covariance Dirichlet form, relation to the coordinate-flip operator on
`{±1}^p`, `D`-kernel property, and strictly-increasing ratio Stein-pair contraction criterion from
Section 5.3 and Appendix C.3 of Nagai and Yano (2026), "A unified approach for estimation of
unnormalized models via Stein operators" (`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.marginalDomL`, `Papers.arxiv_2610_29510.marginalDomLStar`,
  `Papers.arxiv_2610_29510.marginalL`, `Papers.arxiv_2610_29510.marginalLStar`,
  `Papers.arxiv_2610_29510.marginal_isLinearOp`, `Papers.arxiv_2610_29510.marginal_isAEEqCongr`,
  `Papers.arxiv_2610_29510.marginalLStar_isLinearOp`,
  `Papers.arxiv_2610_29510.marginalLStar_isAEEqCongr`,
  `Papers.arxiv_2610_29510.marginal_isAdjointPair`: coordinate marginalization operator and its
  adjoint on `(Π j : Fin p, X j, Measure.pi μ)`.
- `Papers.arxiv_2610_29510.pseudoLikH`, `Papers.arxiv_2610_29510.pseudoLikCondDensity`,
  `Papers.arxiv_2610_29510.pseudoLikCondExpect`, `Papers.arxiv_2610_29510.pseudoLikCondCov`,
  `Papers.arxiv_2610_29510.pseudoLik_scoringRule_eq`,
  `Papers.arxiv_2610_29510.pseudoLik_steinOp_eq`,
  `Papers.arxiv_2610_29510.pseudoLik_steinOp_fisherScore_eq`,
  `Papers.arxiv_2610_29510.pseudoLik_scoringDivergence_eq`,
  `Papers.arxiv_2610_29510.pseudoLik_dirichletForm_eq`: Besag's pseudolikelihood generator and
  closed-form scoring rule, Stein operator, Fisher-score estimating equation, divergence, and
  Dirichlet form identities.
- `Papers.arxiv_2610_29510.marginalL_bool_eq_flipL_add`,
  `Papers.arxiv_2610_29510.steinDiff_marginalL_bool_eq_flipL`: relation between `marginalL` and
  `flipL` on `{±1}^p`.
- `Papers.arxiv_2610_29510.hasDKernel_marginal`,
  `Papers.arxiv_2610_29510.isSteinPair_marginal_of_strictMono`,
  `Papers.arxiv_2610_29510.isSteinPair_marginal_of_strictMono_bounded`: `D`-kernel property and
  Stein-pair contraction criterion for Besag's pseudolikelihood.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`):
  - Section 5.3: `\eqref{eq:MarginalizationOperator}`,
    `\eqref{eq:MarginalizationOperatorAdjoint}`, pseudolikelihood identities, relation to `flipL`
    on `{±1}^p`, Remark on Fischer et al. (2025) (`pseudoLik_steinOp_fisherScore_eq`), and
    `\label{prp:SteinFormContractionPseudoLikelihood}` (`isSteinPair_marginal_of_strictMono`).
  - Appendix C.3:
    `\label{prp:DKernelMarginalOperator}` (`hasDKernel_marginal`) and proof of
    `\label{prp:SteinFormContractionPseudoLikelihood}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2610_29510

/-! ### Product-Measure Splitting Helpers -/

section ProductHelpers

private lemma integrable_finset_sum_pt {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero _ _ _
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    (∫ x, (∑ i ∈ s, f i x) ∂ν) = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_pt t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_add_pt {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) : Integrable (fun x ↦ f x + g x) ν := hf.add hg
private lemma integrable_sub_pt {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) : Integrable (fun x ↦ f x - g x) ν := hf.sub hg
private lemma integrable_of_pos_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℝ} (hpos : 0 < ∫ z, g z ∂ν) : Integrable g ν := by
  by_contra hnot; rw [integral_undef hnot] at hpos; exact lt_irrefl 0 hpos
private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℝ} (h1 : ∫ z, g z ∂ν = 1) : Integrable g ν :=
  integrable_of_pos_integral (h1 ▸ zero_lt_one)
private lemma update_update_same {p : ℕ} {X : Fin p → Type*} (x : ∀ k : Fin p, X k)
    (j : Fin p) (w z : X j) :
    Function.update (Function.update x j w) j z = Function.update x j z := by
  ext k; by_cases hkj : k = j <;> simp [hkj]

variable {p : ℕ} {X : Fin p → Type*} [∀ k, MeasurableSpace (X k)]

private def piSplitMeasurableEquiv (X : Fin p → Type*) [∀ k, MeasurableSpace (X k)] (j : Fin p) :
    (∀ k : Fin p, X k) ≃ᵐ X j × (∀ i : {k : Fin p // k ≠ j}, X i.1) :=
  let _ : Unique {k : Fin p // k = j} := ⟨⟨⟨j, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
  (MeasurableEquiv.piEquivPiSubtypeProd X (· = j)).trans
    ((MeasurableEquiv.piUnique fun i : {k : Fin p // k = j} ↦ X i.1).prodCongr
      (MeasurableEquiv.refl _))

private lemma coe_piSplitMeasurableEquiv (X : Fin p → Type*) [∀ k, MeasurableSpace (X k)]
    (j : Fin p) : (piSplitMeasurableEquiv X j : (∀ k : Fin p, X k) →
      X j × (∀ i : {k : Fin p // k ≠ j}, X i.1)) = Equiv.piSplitAt j X := by
  funext x; simp only [piSplitMeasurableEquiv, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.coe_mk,
    Equiv.piEquivPiSubtypeProd_apply, MeasurableEquiv.prodCongr, Equiv.prodCongr_apply,
    Prod.map_apply, MeasurableEquiv.piUnique, Equiv.piUnique_apply, Equiv.piSplitAt_apply]; rfl

private lemma piSplitMeasurableEquiv_fst (j : Fin p) (x : ∀ k : Fin p, X k) :
    (piSplitMeasurableEquiv X j x).1 = x j := by
  rw [funext_iff.mp (coe_piSplitMeasurableEquiv X j) x, Equiv.piSplitAt_apply]

private lemma piSplitMeasurableEquiv_snd (j : Fin p) (x : ∀ k : Fin p, X k)
    (i : {k : Fin p // k ≠ j}) : (piSplitMeasurableEquiv X j x).2 i = x i.1 := by
  rw [funext_iff.mp (coe_piSplitMeasurableEquiv X j) x, Equiv.piSplitAt_apply]

private lemma piSplitMeasurableEquiv_symm_apply_self (j : Fin p) (z : X j)
    (y : ∀ i : {k : Fin p // k ≠ j}, X i.1) : (piSplitMeasurableEquiv X j).symm (z, y) j = z := by
  have h := piSplitMeasurableEquiv_fst j ((piSplitMeasurableEquiv X j).symm (z, y))
  rw [MeasurableEquiv.apply_symm_apply] at h; exact h.symm

private lemma piSplitMeasurableEquiv_symm_apply_ne (j : Fin p) (z : X j)
    (y : ∀ i : {k : Fin p // k ≠ j}, X i.1) (i : {k : Fin p // k ≠ j}) :
    (piSplitMeasurableEquiv X j).symm (z, y) i.1 = y i := by
  have h := piSplitMeasurableEquiv_snd j ((piSplitMeasurableEquiv X j).symm (z, y)) i
  rw [MeasurableEquiv.apply_symm_apply] at h; exact h.symm

private lemma piSplitMeasurableEquiv_symm_snd (j : Fin p) (x : ∀ k : Fin p, X k) (z : X j) :
    (piSplitMeasurableEquiv X j).symm (z, (piSplitMeasurableEquiv X j x).2) =
      Function.update x j z := by
  apply (piSplitMeasurableEquiv X j).injective; rw [MeasurableEquiv.apply_symm_apply]; ext
  · rw [piSplitMeasurableEquiv_fst, Function.update_self]
  · rename_i i
    rw [piSplitMeasurableEquiv_snd, piSplitMeasurableEquiv_snd, Function.update_of_ne i.2]

private lemma update_piSplitMeasurableEquiv_symm (j : Fin p) (z₀ z : X j)
    (y : ∀ i : {k : Fin p // k ≠ j}, X i.1) :
    Function.update ((piSplitMeasurableEquiv X j).symm (z₀, y)) j z =
      (piSplitMeasurableEquiv X j).symm (z, y) := by
  have h1 := piSplitMeasurableEquiv_symm_snd j ((piSplitMeasurableEquiv X j).symm (z₀, y)) z
  rw [MeasurableEquiv.apply_symm_apply] at h1; exact h1.symm

private lemma measurePreserving_piSplit (μ : (k : Fin p) → Measure (X k)) [∀ k, SigmaFinite (μ k)]
    (j : Fin p) : MeasurePreserving (piSplitMeasurableEquiv X j) (Measure.pi μ)
      ((μ j).prod (Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1)) := by
  rw [show (piSplitMeasurableEquiv X j : (∀ k, X k) → _) = Equiv.piSplitAt j X from
    coe_piSplitMeasurableEquiv X j]
  exact TauCeti.measurePreserving_piSplitAt μ j

private lemma measurePreserving_piSplit_symm (μ : (k : Fin p) → Measure (X k))
    [∀ k, SigmaFinite (μ k)] (j : Fin p) : MeasurePreserving (piSplitMeasurableEquiv X j).symm
      ((μ j).prod (Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1)) (Measure.pi μ) :=
  (measurePreserving_piSplit μ j).symm (piSplitMeasurableEquiv X j)

private lemma quasiMeasurePreserving_piRest (μ : (k : Fin p) → Measure (X k))
    [∀ k, SigmaFinite (μ k)] (j : Fin p) :
    QuasiMeasurePreserving (fun x : ∀ k, X k ↦ (piSplitMeasurableEquiv X j x).2)
      (Measure.pi μ) (Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1) :=
  Measure.quasiMeasurePreserving_snd.comp (measurePreserving_piSplit μ j).quasiMeasurePreserving

private lemma measurable_integral_piSplit (μ : (k : Fin p) → Measure (X k))
    [∀ k, SigmaFinite (μ k)] (j : Fin p) {g : (∀ k : Fin p, X k) → ℝ} (hg : Measurable g) :
    Measurable (fun y : (∀ i : {k : Fin p // k ≠ j}, X i.1) ↦
      ∫ z, g ((piSplitMeasurableEquiv X j).symm (z, y)) ∂(μ j)) := by
  have h : Measurable (Function.uncurry fun z y ↦ g ((piSplitMeasurableEquiv X j).symm (z, y))) :=
    hg.comp (piSplitMeasurableEquiv X j).symm.measurable
  exact h.stronglyMeasurable.integral_prod_left.measurable

private lemma ae_update_ae_eq_of_ae_eq_pi {α : Type*} (μ : (k : Fin p) → Measure (X k))
    [∀ k, SigmaFinite (μ k)] (j : Fin p) {f g : (∀ k : Fin p, X k) → α}
    (hfg : f =ᵐ[Measure.pi μ] g) : ∀ᵐ x ∂(Measure.pi μ),
      (fun z ↦ f (Function.update x j z)) =ᵐ[μ j] (fun z ↦ g (Function.update x j z)) := by
  let e := piSplitMeasurableEquiv X j; let μRest := Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1
  have hprod : (fun q : X j × _ ↦ f (e.symm q)) =ᵐ[(μ j).prod μRest] (fun q ↦ g (e.symm q)) :=
    (measurePreserving_piSplit_symm μ j).quasiMeasurePreserving.ae_eq_comp hfg
  have hae_rest : ∀ᵐ y ∂μRest, (fun z ↦ f (e.symm (z, y))) =ᵐ[μ j] (fun z ↦ g (e.symm (z, y))) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hprod)
  filter_upwards [(quasiMeasurePreserving_piRest μ j).tendsto_ae.eventually hae_rest] with x hx
  have hx' : (fun z ↦ f (e.symm (z, (e x).2))) =ᵐ[μ j] (fun z ↦ g (e.symm (z, (e x).2))) := hx
  exact hx'.mono fun z hz ↦ by simpa only [e, piSplitMeasurableEquiv_symm_snd] using hz

private lemma ae_eq_const_of_forall_coord_indep (μ : (k : Fin p) → Measure (X k))
    [∀ k, SigmaFinite (μ k)] {f : (∀ k : Fin p, X k) → ℝ}
    (hindep : ∀ j : Fin p, ∃ g : (∀ i : {k : Fin p // k ≠ j}, X i.1) → ℝ,
      f =ᵐ[Measure.pi μ] fun x ↦ g (fun i ↦ x i.1)) :
    ∃ c : ℝ, f =ᵐ[Measure.pi μ] fun _ ↦ c := by
  by_cases hμ0 : Measure.pi μ = 0
  · exact ⟨0, by rw [EventuallyEq, hμ0, ae_zero]; exact eventually_bot⟩
  have hμj_ne : ∀ j : Fin p, μ j ≠ 0 := fun j hj0 ↦ hμ0 <| by
    rw [← (measurePreserving_piSplit_symm μ j).map_eq, hj0, Measure.zero_prod, Measure.map_zero]
  have hind : ∀ S : Finset (Fin p), ∃ hS : (∀ i : {k : Fin p // k ∉ S}, X i.1) → ℝ,
      f =ᵐ[Measure.pi μ] fun x ↦ hS (fun i ↦ x i.1) := by
    intro S; induction S using Finset.induction_on with
    | empty => exact ⟨fun w ↦ f (fun k ↦ w ⟨k, Finset.notMem_empty k⟩), EventuallyEq.rfl⟩
    | insert j S _ ih =>
      obtain ⟨hS, hhS⟩ := ih; obtain ⟨gj, hgj⟩ := hindep j
      let e := piSplitMeasurableEquiv X j
      let μRest := Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1
      have hprod : (fun q : X j × _ ↦ gj (fun i ↦ e.symm q i.1)) =ᵐ[(μ j).prod μRest]
          (fun q ↦ hS (fun i ↦ e.symm q i.1)) :=
        (measurePreserving_piSplit_symm μ j).quasiMeasurePreserving.ae_eq_comp (hgj.symm.trans hhS)
      have : NeBot (ae (μ j)) := ae_neBot.mpr (hμj_ne j)
      obtain ⟨z₀, hz₀⟩ := (Measure.ae_ae_of_ae_prod hprod).exists
      let lift : (∀ i : {k : Fin p // k ∉ insert j S}, X i.1) →
          (∀ i : {k : Fin p // k ∉ S}, X i.1) :=
        fun w i ↦ if h : i.1 = j then h ▸ z₀ else w ⟨i.1, by simp [Finset.mem_insert, h, i.2]⟩
      refine ⟨fun w ↦ hS (lift w), ?_⟩
      have hrest_eq : ∀ᵐ y ∂μRest,
          gj y = hS (lift fun i ↦ y ⟨i.1, fun h ↦ i.2 (Finset.mem_insert.mpr (.inl h))⟩) := by
        filter_upwards [hz₀] with y hy
        have h1 : (fun i : {k : Fin p // k ≠ j} ↦ e.symm (z₀, y) i.1) = y :=
          funext (piSplitMeasurableEquiv_symm_apply_ne j z₀ y)
        have h2 : (fun i : {k : Fin p // k ∉ S} ↦ e.symm (z₀, y) i.1) =
            lift (fun i ↦ y ⟨i.1, fun h ↦ i.2 (Finset.mem_insert.mpr (.inl h))⟩) := by
          ext ⟨k, hkS⟩; dsimp only [lift]
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceDIte]; exact piSplitMeasurableEquiv_symm_apply_self k z₀ y
          · simp only [hkj, ↓reduceDIte]; exact piSplitMeasurableEquiv_symm_apply_ne j z₀ y ⟨k, hkj⟩
        change gj (fun i ↦ e.symm (z₀, y) i.1) = hS (fun i ↦ e.symm (z₀, y) i.1) at hy
        rwa [h1, h2] at hy
      filter_upwards [hgj, (quasiMeasurePreserving_piRest μ j).tendsto_ae.eventually hrest_eq]
        with x hx1 hx2
      have hx2' : gj (e x).2 =
          hS (lift fun i ↦ (e x).2 ⟨i.1, fun h ↦ i.2 (Finset.mem_insert.mpr (.inl h))⟩) := hx2
      have hsnd : (e x).2 = fun i : {k : Fin p // k ≠ j} ↦ x i.1 :=
        funext (piSplitMeasurableEquiv_snd j x)
      change f x = gj (fun i ↦ x i.1) at hx1; change f x = hS (lift fun i ↦ x i.1)
      rw [hx1, ← hsnd, hx2', hsnd]
  obtain ⟨hU, hhU⟩ := hind Finset.univ
  refine ⟨hU (fun i ↦ absurd (Finset.mem_univ i.1) i.2), hhU.mono fun x hx ↦ ?_⟩
  change f x = hU (fun i ↦ x i.1) at hx; change f x = hU (fun i ↦ absurd (Finset.mem_univ i.1) i.2)
  rw [hx]; congr 1; funext i; exact absurd (Finset.mem_univ i.1) i.2

private lemma integrable_mul_coordIndep_of_slice_eq (μ : (k : Fin p) → Measure (X k))
    [∀ k, SigmaFinite (μ k)] {q : (∀ k : Fin p, X k) → ℝ} (hq_meas : Measurable q)
    (hq_pos : ∀ z, 0 < q z)
    (hmarg : ∀ (j : Fin p) (z : ∀ k : Fin p, X k), 0 < ∫ w, q (Function.update z j w) ∂(μ j))
    (j : Fin p) {g K : (∀ k : Fin p, X k) → ℝ} (hg_int : Integrable g (Measure.pi μ))
    (hK_upd : ∀ (x : ∀ k : Fin p, X k) (w : X j), K (Function.update x j w) = K x)
    (hslice : ∀ z₀ : X j, ∀ᵐ y ∂(Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1),
      (∫ z, g ((piSplitMeasurableEquiv X j).symm (z, y)) ∂(μ j)) =
        (∫ z, q ((piSplitMeasurableEquiv X j).symm (z, y)) ∂(μ j)) *
          K ((piSplitMeasurableEquiv X j).symm (z₀, y))) :
    Integrable (fun x ↦ q x * K x) (Measure.pi μ) ∧
      (∫ x, q x * K x ∂(Measure.pi μ)) = ∫ x, g x ∂(Measure.pi μ) := by
  by_cases hne : Nonempty (X j)
  · obtain ⟨z₀⟩ := hne; let e := piSplitMeasurableEquiv X j
    let μRest := Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1
    have hg_prod : Integrable (fun r : X j × _ ↦ g (e.symm r)) ((μ j).prod μRest) :=
      ((measurePreserving_piSplit_symm μ j).integrable_comp_emb
        e.symm.measurableEmbedding).mpr hg_int
    let M : (∀ i : {k : Fin p // k ≠ j}, X i.1) → ℝ := fun y ↦ ∫ z, q (e.symm (z, y)) ∂(μ j)
    let Ig : (∀ i : {k : Fin p // k ≠ j}, X i.1) → ℝ := fun y ↦ ∫ z, g (e.symm (z, y)) ∂(μ j)
    let C : (∀ i : {k : Fin p // k ≠ j}, X i.1) → ℝ := fun y ↦ K (e.symm (z₀, y))
    have hM_pos : ∀ y, 0 < M y := fun y ↦ by
      have heq : (fun z ↦ q (e.symm (z, y))) =
          fun z ↦ q (Function.update (e.symm (z₀, y)) j z) := by
        ext z; exact congrArg q (update_piSplitMeasurableEquiv_symm j z₀ z y).symm
      dsimp only [M]; rw [heq]; exact hmarg j (e.symm (z₀, y))
    have hM_meas : Measurable M := measurable_integral_piSplit μ j hq_meas
    have hIg_int : Integrable Ig μRest := hg_prod.integral_prod_right
    have hIg_eq : ∀ᵐ y ∂μRest, Ig y = M y * C y := hslice z₀
    have hC_meas : AEStronglyMeasurable C μRest :=
      (hM_meas.inv.aestronglyMeasurable.mul hIg_int.aestronglyMeasurable).congr <| by
        filter_upwards [hIg_eq] with y hy
        dsimp only [Pi.mul_apply, Pi.inv_apply]; rw [hy]; field_simp [(hM_pos y).ne']
    have hK_symm : ∀ z y, K (e.symm (z, y)) = C y := fun z y ↦ by
      dsimp only [C]; rw [← update_piSplitMeasurableEquiv_symm j z₀ z y, hK_upd]
    have hprodK_meas : AEStronglyMeasurable
        (fun r : X j × _ ↦ q (e.symm r) * C r.2) ((μ j).prod μRest) :=
      (hq_meas.comp e.symm.measurable).aestronglyMeasurable.mul
        (hC_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hprodK_int : Integrable (fun r : X j × _ ↦ q (e.symm r) * C r.2) ((μ j).prod μRest) := by
      rw [integrable_prod_iff' hprodK_meas]
      refine ⟨Eventually.of_forall fun y ↦
        (integrable_of_pos_integral (hM_pos y)).mul_const (C y), hIg_int.norm.congr ?_⟩
      filter_upwards [hIg_eq] with y hy
      have hpt : (fun z ↦ ‖q (e.symm (z, y)) * C y‖) = fun z ↦ q (e.symm (z, y)) * ‖C y‖ := by
        ext z; rw [norm_mul, Real.norm_of_nonneg (hq_pos _).le]
      rw [hy, norm_mul, Real.norm_of_nonneg (hM_pos y).le, hpt, integral_mul_const]
    have hprodK_int' : Integrable (fun r : X j × _ ↦ q (e.symm r) * K (e.symm r))
        ((μ j).prod μRest) :=
      hprodK_int.congr (Eventually.of_forall fun r ↦ by
        change q (e.symm r) * C r.2 = _; rw [← hK_symm r.1 r.2])
    have hIntK : Integrable (fun x ↦ q x * K x) (Measure.pi μ) :=
      (((measurePreserving_piSplit μ j).integrable_comp_emb e.measurableEmbedding).mpr
        hprodK_int').congr (Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply, e]; rw [MeasurableEquiv.symm_apply_apply])
    refine ⟨hIntK, ?_⟩
    rw [← (measurePreserving_piSplit_symm μ j).integral_comp e.symm.measurableEmbedding,
      ← (measurePreserving_piSplit_symm μ j).integral_comp e.symm.measurableEmbedding,
      integral_prod_symm _ hprodK_int', integral_prod_symm _ hg_prod]
    refine integral_congr_ae (hIg_eq.mono fun y hy ↦ ?_)
    simp_rw [hK_symm _ y, integral_mul_const]; exact hy.symm
  · have : IsEmpty (X j) := not_nonempty_iff.mp hne
    have : IsEmpty (∀ k : Fin p, X k) := ⟨fun x ↦ IsEmpty.false (x j)⟩
    exact ⟨Integrable.of_finite, by simp [show Measure.pi μ = 0 from Subsingleton.elim _ _]⟩

end ProductHelpers

/-! ### Marginalization Operator, Formal Adjoint, and Operator Properties -/

section MarginalOperators

variable {p : ℕ} {X : Fin p → Type*} [∀ j, MeasurableSpace (X j)]

/-- Natural domain of `marginalL μ`: functions in `L¹(Measure.pi μ)` whose every coordinate slice
is `μ j`-integrable. -/
def marginalDomL (μ : (j : Fin p) → Measure (X j)) : Set ((∀ j : Fin p, X j) → ℝ) :=
  {f | Integrable f (Measure.pi μ) ∧
    ∀ (j : Fin p) (x : ∀ k : Fin p, X k), Integrable (fun z ↦ f (Function.update x j z)) (μ j)}

@[simp] theorem mem_marginalDomL (μ : (j : Fin p) → Measure (X j)) (f : (∀ j : Fin p, X j) → ℝ) :
    f ∈ marginalDomL μ ↔ Integrable f (Measure.pi μ) ∧
      ∀ (j : Fin p) (x : ∀ k : Fin p, X k),
        Integrable (fun z ↦ f (Function.update x j z)) (μ j) := by rfl

/-- Natural domain of `marginalLStar μ`: measurable vector fields whose coordinate slices are
`μ j`-integrable with uniformly bounded slice `L¹` norm. -/
def marginalDomLStar (μ : (j : Fin p) → Measure (X j)) :
    Set ((∀ j : Fin p, X j) → EuclideanSpace ℝ (Fin p)) :=
  {V | (∀ j : Fin p, AEStronglyMeasurable (fun x ↦ V x j) (Measure.pi μ)) ∧
    (∀ (j : Fin p) (x : ∀ k : Fin p, X k),
      Integrable (fun z ↦ V (Function.update x j z) j) (μ j)) ∧
    ∃ C : ℝ, ∀ (j : Fin p) (x : ∀ k : Fin p, X k), ∫ z, ‖V (Function.update x j z) j‖ ∂(μ j) ≤ C}

@[simp] theorem mem_marginalDomLStar (μ : (j : Fin p) → Measure (X j))
    (V : (∀ j : Fin p, X j) → EuclideanSpace ℝ (Fin p)) : V ∈ marginalDomLStar μ ↔
      (∀ j : Fin p, AEStronglyMeasurable (fun x ↦ V x j) (Measure.pi μ)) ∧
      (∀ (j : Fin p) (x : ∀ k : Fin p, X k),
        Integrable (fun z ↦ V (Function.update x j z) j) (μ j)) ∧
      ∃ C : ℝ, ∀ (j : Fin p) (x : ∀ k : Fin p, X k),
        ∫ z, ‖V (Function.update x j z) j‖ ∂(μ j) ≤ C := by rfl

/-- Coordinate marginalization operator
`L f(x) = (∫ f(x) dμ_1(x_1), ..., ∫ f(x) dμ_p(x_p))ᵀ` (`\eqref{eq:MarginalizationOperator}`). -/
def marginalL (μ : (j : Fin p) → Measure (X j)) (f : (∀ j : Fin p, X j) → ℝ)
    (x : ∀ j : Fin p, X j) : EuclideanSpace ℝ (Fin p) :=
  (WithLp.equiv 2 (Fin p → ℝ)).symm fun j ↦ ∫ z, f (Function.update x j z) ∂(μ j)

theorem marginalL_def (μ : (j : Fin p) → Measure (X j)) (f : (∀ j : Fin p, X j) → ℝ)
    (x : ∀ j : Fin p, X j) : marginalL μ f x =
      (WithLp.equiv 2 (Fin p → ℝ)).symm fun j ↦ ∫ z, f (Function.update x j z) ∂(μ j) := by rfl

@[simp] theorem marginalL_apply (μ : (j : Fin p) → Measure (X j)) (f : (∀ j : Fin p, X j) → ℝ)
    (x : ∀ j : Fin p, X j) (j : Fin p) :
    marginalL μ f x j = ∫ z, f (Function.update x j z) ∂(μ j) := by rfl

/-- Formal adjoint marginalization operator `L* V(x) = ∑_{j=1}^p ∫ V_j(x) dμ_j(x_j)`
(`\eqref{eq:MarginalizationOperatorAdjoint}`). -/
def marginalLStar (μ : (j : Fin p) → Measure (X j))
    (V : (∀ j : Fin p, X j) → EuclideanSpace ℝ (Fin p)) (x : ∀ j : Fin p, X j) : ℝ :=
  ∑ j : Fin p, ∫ z, V (Function.update x j z) j ∂(μ j)

theorem marginalLStar_def (μ : (j : Fin p) → Measure (X j))
    (V : (∀ j : Fin p, X j) → EuclideanSpace ℝ (Fin p)) (x : ∀ j : Fin p, X j) :
    marginalLStar μ V x = ∑ j : Fin p, ∫ z, V (Function.update x j z) j ∂(μ j) := by rfl

@[simp] theorem marginalLStar_apply (μ : (j : Fin p) → Measure (X j))
    (V : (∀ j : Fin p, X j) → EuclideanSpace ℝ (Fin p)) (x : ∀ j : Fin p, X j) :
    marginalLStar μ V x = ∑ j : Fin p, ∫ z, V (Function.update x j z) j ∂(μ j) := by rfl

/-- Subspace linearity of `marginalL μ` on `marginalDomL μ`. -/
theorem marginal_isLinearOp (μ : (j : Fin p) → Measure (X j)) :
    IsLinearOp (marginalDomL μ) (marginalL μ) := by
  refine ⟨⟨integrable_zero _ _ _, fun _ _ ↦ integrable_zero _ _ _⟩,
    fun {f g} hf hg ↦ ⟨hf.1.add hg.1, fun j x ↦ (hf.2 j x).add (hg.2 j x)⟩,
    fun c {f} hf ↦ ⟨hf.1.smul c, fun j x ↦ (hf.2 j x).const_mul c⟩,
    fun {f g} hf hg ↦ ?_, fun c {f} _ ↦ ?_⟩
  · ext x j; simp only [Pi.add_apply, PiLp.add_apply, marginalL_apply]
    exact integral_add (hf.2 j x) (hg.2 j x)
  · ext x j; simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, marginalL_apply,
      integral_const_mul]

/-- Subspace linearity of `marginalLStar μ` on `marginalDomLStar μ`. -/
theorem marginalLStar_isLinearOp (μ : (j : Fin p) → Measure (X j)) :
    IsLinearOp (marginalDomLStar μ) (marginalLStar μ) := by
  refine ⟨⟨fun _ ↦ aestronglyMeasurable_zero, fun _ _ ↦ integrable_zero _ _ _, 0,
      fun _ _ ↦ by simp⟩,
    fun {V₁ V₂} hV₁ hV₂ ↦ ?_, fun c {V} hV ↦ ?_, fun {V₁ V₂} hV₁ hV₂ ↦ ?_, fun c {V} _ ↦ ?_⟩
  · obtain ⟨C₁, hC₁⟩ := hV₁.2.2; obtain ⟨C₂, hC₂⟩ := hV₂.2.2
    refine ⟨fun j ↦ (hV₁.1 j).add (hV₂.1 j), fun j x ↦ (hV₁.2.1 j x).add (hV₂.2.1 j x),
      C₁ + C₂, fun j x ↦ ?_⟩
    calc ∫ z, ‖(V₁ + V₂) (Function.update x j z) j‖ ∂(μ j)
        ≤ ∫ z, (‖V₁ (Function.update x j z) j‖ + ‖V₂ (Function.update x j z) j‖) ∂(μ j) :=
          integral_mono ((hV₁.2.1 j x).add (hV₂.2.1 j x)).norm
            ((hV₁.2.1 j x).norm.add (hV₂.2.1 j x).norm) fun _ ↦ norm_add_le _ _
      _ = (∫ z, ‖V₁ (Function.update x j z) j‖ ∂(μ j)) +
          ∫ z, ‖V₂ (Function.update x j z) j‖ ∂(μ j) :=
          integral_add (hV₁.2.1 j x).norm (hV₂.2.1 j x).norm
      _ ≤ C₁ + C₂ := add_le_add (hC₁ j x) (hC₂ j x)
  · obtain ⟨C, hC⟩ := hV.2.2
    refine ⟨fun j ↦ (hV.1 j).const_smul c, fun j x ↦ (hV.2.1 j x).const_mul c,
      |c| * max C 0, fun j x ↦ ?_⟩
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hC j x).trans (le_max_left C 0)) (abs_nonneg c)
  · ext x; simp only [Pi.add_apply, marginalLStar_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ integral_add (hV₁.2.1 j x) (hV₂.2.1 j x)
  · ext x; simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, marginalLStar_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul c _

/-- Almost-everywhere congruence of `marginalL μ` under `Measure.pi μ`. -/
theorem marginal_isAEEqCongr (μ : (j : Fin p) → Measure (X j)) [∀ j, SigmaFinite (μ j)] :
    IsAEEqCongr (Measure.pi μ) (marginalDomL μ) (marginalL μ) := by
  intro f g _ _ hfg
  filter_upwards [eventually_all.mpr fun j ↦ ae_update_ae_eq_of_ae_eq_pi μ j hfg] with x hx
  ext j; simp only [marginalL_apply]; exact integral_congr_ae (hx j)

/-- Almost-everywhere congruence of `marginalLStar μ` under `Measure.pi μ`. -/
theorem marginalLStar_isAEEqCongr (μ : (j : Fin p) → Measure (X j)) [∀ j, SigmaFinite (μ j)] :
    IsAEEqCongr (Measure.pi μ) (marginalDomLStar μ) (marginalLStar μ) := by
  intro V₁ V₂ _ _ hV
  have hall : ∀ᵐ x ∂(Measure.pi μ), ∀ j : Fin p,
      (fun z ↦ V₁ (Function.update x j z) j) =ᵐ[μ j] (fun z ↦ V₂ (Function.update x j z) j) :=
    eventually_all.mpr fun j ↦
      ae_update_ae_eq_of_ae_eq_pi μ j (hV.mono fun _ hx ↦ congrArg (fun v ↦ v j) hx)
  filter_upwards [hall] with x hx
  simp only [marginalLStar_apply]; exact Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (hx j)

private lemma marginal_coord_adjoint (μ : (k : Fin p) → Measure (X k)) [∀ k, SigmaFinite (μ k)]
    {f : (∀ k : Fin p, X k) → ℝ} (hf : f ∈ marginalDomL μ)
    {V : (∀ k : Fin p, X k) → EuclideanSpace ℝ (Fin p)} (hV : V ∈ marginalDomLStar μ) (j : Fin p) :
    Integrable (fun x ↦ f x * ∫ z, V (Function.update x j z) j ∂(μ j)) (Measure.pi μ) ∧
      Integrable (fun x ↦ V x j * marginalL μ f x j) (Measure.pi μ) ∧
      (∫ x, f x * (∫ z, V (Function.update x j z) j ∂(μ j)) ∂(Measure.pi μ)) =
        ∫ x, V x j * marginalL μ f x j ∂(Measure.pi μ) := by
  by_cases hne : Nonempty (X j)
  · obtain ⟨z₀⟩ := hne; rw [mem_marginalDomL] at hf; rw [mem_marginalDomLStar] at hV
    obtain ⟨C, hC⟩ := hV.2.2; let M : ℝ := max C 0; let e := piSplitMeasurableEquiv X j
    let μRest := Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1
    have hf_prod : Integrable (fun q : X j × _ ↦ f (e.symm q)) ((μ j).prod μRest) :=
      ((measurePreserving_piSplit_symm μ j).integrable_comp_emb e.symm.measurableEmbedding).mpr hf.1
    have hVj_meas : AEStronglyMeasurable (fun q : X j × _ ↦ V (e.symm q) j) ((μ j).prod μRest) :=
      (hV.1 j).comp_quasiMeasurePreserving
        (measurePreserving_piSplit_symm μ j).quasiMeasurePreserving
    have hBv_meas : AEStronglyMeasurable (fun x ↦ ∫ z, V (Function.update x j z) j ∂(μ j))
        (Measure.pi μ) :=
      (hVj_meas.prod_swap.integral_prod_right'.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_piRest μ j)).congr (Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply, Prod.swap, e]
          congr 1; funext z; rw [piSplitMeasurableEquiv_symm_snd])
    have hAf_meas : AEStronglyMeasurable (fun x ↦ marginalL μ f x j) (Measure.pi μ) :=
      (hf_prod.aestronglyMeasurable.prod_swap.integral_prod_right'.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_piRest μ j)).congr (Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply, Prod.swap, marginalL_apply, e]
          congr 1; funext z; rw [piSplitMeasurableEquiv_symm_snd])
    have hInt1 : Integrable (fun x ↦ f x * ∫ z, V (Function.update x j z) j ∂(μ j))
        (Measure.pi μ) :=
      (hf.1.norm.mul_const M).mono' (hf.1.aestronglyMeasurable.mul hBv_meas)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left
            ((norm_integral_le_integral_norm _).trans ((hC j x).trans (le_max_left C 0)))
            (norm_nonneg (f x)))
    have hAf_y : ∀ z y, marginalL μ f (e.symm (z, y)) j = ∫ w, f (e.symm (w, y)) ∂(μ j) :=
      fun z y ↦ by
        simp only [marginalL_apply]; congr 1; funext w
        exact congrArg f (update_piSplitMeasurableEquiv_symm j z w y)
    have hInt2_prod : Integrable (fun q : X j × _ ↦ V (e.symm q) j * marginalL μ f (e.symm q) j)
        ((μ j).prod μRest) := by
      have hmeas : AEStronglyMeasurable
          (fun q : X j × _ ↦ V (e.symm q) j * marginalL μ f (e.symm q) j) ((μ j).prod μRest) :=
        hVj_meas.mul (hAf_meas.comp_quasiMeasurePreserving
          (measurePreserving_piSplit_symm μ j).quasiMeasurePreserving)
      rw [integrable_prod_iff' hmeas]
      refine ⟨Eventually.of_forall fun y ↦ ?_,
        (hf_prod.integral_norm_prod_right.const_mul M).mono'
          hmeas.norm.prod_swap.integral_prod_right' (Eventually.of_forall fun y ↦ ?_)⟩
      · have heq : (fun z ↦ V (e.symm (z, y)) j * marginalL μ f (e.symm (z, y)) j) =
            fun z ↦ V (Function.update (e.symm (z₀, y)) j z) j * ∫ w, f (e.symm (w, y)) ∂(μ j) := by
          ext z; rw [hAf_y, update_piSplitMeasurableEquiv_symm j z₀ z y]
        rw [heq]; exact (hV.2.1 j (e.symm (z₀, y))).mul_const _
      · have hpt : ∀ z, ‖V (e.symm (z, y)) j * marginalL μ f (e.symm (z, y)) j‖ =
            ‖V (Function.update (e.symm (z₀, y)) j z) j‖ * ‖∫ w, f (e.symm (w, y)) ∂(μ j)‖ :=
          fun z ↦ by rw [norm_mul, hAf_y, update_piSplitMeasurableEquiv_symm j z₀ z y]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        simp_rw [hpt, integral_mul_const]
        exact mul_le_mul ((hC j (e.symm (z₀, y))).trans (le_max_left C 0))
          (norm_integral_le_integral_norm _) (norm_nonneg _) (le_max_right C 0)
    have hInt2 : Integrable (fun x ↦ V x j * marginalL μ f x j) (Measure.pi μ) :=
      (((measurePreserving_piSplit μ j).integrable_comp_emb e.measurableEmbedding).mpr
        hInt2_prod).congr (Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply, e]; rw [MeasurableEquiv.symm_apply_apply])
    have hInt1_prod : Integrable
        (fun q : X j × _ ↦ f (e.symm q) * ∫ z, V (Function.update (e.symm q) j z) j ∂(μ j))
        ((μ j).prod μRest) :=
      ((measurePreserving_piSplit_symm μ j).integrable_comp_emb e.symm.measurableEmbedding).mpr
        hInt1
    refine ⟨hInt1, hInt2, ?_⟩
    rw [← (measurePreserving_piSplit_symm μ j).integral_comp e.symm.measurableEmbedding,
      ← (measurePreserving_piSplit_symm μ j).integral_comp e.symm.measurableEmbedding,
      integral_prod_symm _ hInt1_prod, integral_prod_symm _ hInt2_prod]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    have h1 : (fun z ↦ f (e.symm (z, y)) * ∫ w, V (Function.update (e.symm (z, y)) j w) j ∂(μ j)) =
        fun z ↦ f (e.symm (z, y)) * ∫ w, V (e.symm (w, y)) j ∂(μ j) := by
      ext z; congr 2; funext w
      exact congrArg (fun u ↦ V u j) (update_piSplitMeasurableEquiv_symm j z w y)
    have h2 : (fun z ↦ V (e.symm (z, y)) j * marginalL μ f (e.symm (z, y)) j) =
        fun z ↦ V (e.symm (z, y)) j * ∫ w, f (e.symm (w, y)) ∂(μ j) := by ext z; rw [hAf_y]
    rw [h1, h2, integral_mul_const, integral_mul_const, mul_comm]
  · have : IsEmpty (X j) := not_nonempty_iff.mp hne
    have : IsEmpty (∀ k : Fin p, X k) := ⟨fun x ↦ IsEmpty.false (x j)⟩
    exact ⟨Integrable.of_finite, Integrable.of_finite,
      by simp [show Measure.pi μ = 0 from Subsingleton.elim _ _]⟩

/-- Adjointness (`IsAdjointPair`) of `marginalL μ` and `marginalLStar μ` with respect to
`Measure.pi μ` (`\eqref{eq:MarginalizationOperator}`, `\eqref{eq:MarginalizationOperatorAdjoint}`).
-/
theorem marginal_isAdjointPair (μ : (j : Fin p) → Measure (X j)) [∀ j, SigmaFinite (μ j)] :
    IsAdjointPair (Measure.pi μ) (marginalDomL μ) (marginalL μ)
      (marginalDomLStar μ) (marginalLStar μ) := by
  intro f hf V hV _ _
  have hcoord := fun j ↦ marginal_coord_adjoint μ hf hV j
  have hL : (fun x ↦ f x * marginalLStar μ V x) =
      fun x ↦ ∑ j : Fin p, f x * ∫ z, V (Function.update x j z) j ∂(μ j) := by
    ext x; simp [marginalLStar_apply, Finset.mul_sum]
  have hR : (fun x ↦ ⟪V x, marginalL μ f x⟫_ℝ) =
      fun x ↦ ∑ j : Fin p, V x j * marginalL μ f x j := by
    ext x; rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hL, hR, integral_finset_sum' Finset.univ (fun j _ ↦ (hcoord j).1),
    integral_finset_sum' Finset.univ (fun j _ ↦ (hcoord j).2.1)]
  exact Finset.sum_congr rfl fun j _ ↦ (hcoord j).2.2

end MarginalOperators

/-! ### Besag's Pseudolikelihood Generator and Closed-Form Identities -/

section PseudoLikelihoodGenerator

/-- Besag's pseudolikelihood concave generator `h(x, y) = ∑_{j=1}^p log y_j` on `(0, ∞)^p`
(Section 5.3). -/
def pseudoLikH {X : Type*} {p : ℕ} (x : X) (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sumCoordH Real.log x y

theorem pseudoLikH_def {X : Type*} {p : ℕ} (x : X) (y : EuclideanSpace ℝ (Fin p)) :
    pseudoLikH x y = ∑ j : Fin p, Real.log (y j) := by rfl

@[simp] theorem pseudoLikH_apply {X : Type*} {p : ℕ} (x : X) (y : EuclideanSpace ℝ (Fin p)) :
    pseudoLikH x y = ∑ j : Fin p, Real.log (y j) := by rfl

theorem differentiableAt_pseudoLikH {X : Type*} {p : ℕ} (x : X)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ posOrthant p) :
    DifferentiableAt ℝ (pseudoLikH x) y :=
  differentiableAt_of_sumCoord pseudoLikH (fun _ _ _ ↦ rfl)
    (fun _ ht ↦ Real.hasDerivAt_log ht.ne') x hy

@[simp] theorem yGrad_pseudoLikH_apply {X : Type*} {p : ℕ} (x : X)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ posOrthant p) (j : Fin p) :
    yGrad pseudoLikH x y j = (y j)⁻¹ := by
  rw [yGrad_of_sumCoord pseudoLikH (fun _ _ _ ↦ rfl) (fun _ ht ↦ Real.hasDerivAt_log ht.ne') x hy]
  rfl

@[simp] theorem yHess_pseudoLikH_apply {X : Type*} {p : ℕ} (x : X)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ posOrthant p)
    (v : EuclideanSpace ℝ (Fin p)) (j : Fin p) : yHess pseudoLikH x y v j = -(y j ^ 2)⁻¹ * v j :=
  yHess_apply_of_sumCoord pseudoLikH (fun _ _ _ ↦ rfl)
    (fun _ ht ↦ Real.hasDerivAt_log ht.ne') (fun _ ht ↦ hasDerivAt_inv ht.ne') x hy v j

theorem pseudoLikH_isDiagHess (X : Type*) (p : ℕ) :
    IsDiagHess (pseudoLikH (X := X) (p := p)) (posOrthant p) :=
  isDiagHess_of_sumCoord pseudoLikH (fun _ _ _ ↦ rfl)
    (fun _ ht ↦ Real.hasDerivAt_log ht.ne') (fun _ ht ↦ hasDerivAt_inv ht.ne')

theorem pseudoLikH_isNegDef (X : Type*) (p : ℕ) :
    IsNegDef (pseudoLikH (X := X) (p := p)) (posOrthant p) :=
  isNegDef_of_sumCoord pseudoLikH (fun _ _ _ ↦ rfl)
    (fun _ ht ↦ Real.hasDerivAt_log ht.ne') (fun _ ht ↦ hasDerivAt_inv ht.ne')
    fun _ ht ↦ neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos ht))

theorem pseudoLikH_concaveOn {X : Type*} {p : ℕ} (x : X) :
    ConcaveOn ℝ (posOrthant p) (pseudoLikH x) :=
  concaveOn_of_sumCoord pseudoLikH (fun _ _ _ ↦ rfl)
    (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht)
    (fun _ ht ↦ Real.hasDerivAt_log ht.ne') (fun _ ht ↦ hasDerivAt_inv ht.ne')
    (fun t _ ↦ neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg t))) x

end PseudoLikelihoodGenerator

section PseudoLikelihood

variable {p d : ℕ} {X : Fin p → Type*} [∀ j, MeasurableSpace (X j)]

/-- Full conditional density `q(x_j | x_{-j}) = q(x) / ∫_{X_j} q(x) dμ_j(x_j)` (Section 5.3). -/
def pseudoLikCondDensity (μ : (j : Fin p) → Measure (X j)) (q : (∀ j : Fin p, X j) → ℝ)
    (j : Fin p) (x : ∀ k : Fin p, X k) : ℝ := q x / ∫ z, q (Function.update x j z) ∂(μ j)

theorem pseudoLikCondDensity_def (μ : (j : Fin p) → Measure (X j)) (q : (∀ j : Fin p, X j) → ℝ)
    (j : Fin p) (x : ∀ k : Fin p, X k) :
    pseudoLikCondDensity μ q j x = q x / ∫ z, q (Function.update x j z) ∂(μ j) := by rfl

theorem pseudoLikCondDensity_update (μ : (j : Fin p) → Measure (X j)) (q : (∀ j : Fin p, X j) → ℝ)
    (j : Fin p) (x : ∀ k : Fin p, X k) (w : X j) :
    pseudoLikCondDensity μ q j (Function.update x j w) =
      q (Function.update x j w) / ∫ z, q (Function.update x j z) ∂(μ j) := by
  simp only [pseudoLikCondDensity_def, update_update_same]

theorem pseudoLikCondDensity_pos {μ : (j : Fin p) → Measure (X j)} {q : (∀ j : Fin p, X j) → ℝ}
    (hq : ∀ z, 0 < q z) {j : Fin p} {x : ∀ k : Fin p, X k}
    (hmarg : 0 < ∫ z, q (Function.update x j z) ∂(μ j)) :
    0 < pseudoLikCondDensity μ q j x := div_pos (hq x) hmarg

theorem integral_pseudoLikCondDensity_update {μ : (j : Fin p) → Measure (X j)}
    {q : (∀ j : Fin p, X j) → ℝ} {j : Fin p} {x : ∀ k : Fin p, X k}
    (hmarg : 0 < ∫ z, q (Function.update x j z) ∂(μ j)) :
    ∫ w, pseudoLikCondDensity μ q j (Function.update x j w) ∂(μ j) = 1 := by
  simp_rw [pseudoLikCondDensity_update, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ hmarg.ne'

private lemma integrable_pseudoLikCondDensity_update {μ : (j : Fin p) → Measure (X j)}
    {q : (∀ j : Fin p, X j) → ℝ} {j : Fin p} {x : ∀ k : Fin p, X k}
    (hmarg : 0 < ∫ z, q (Function.update x j z) ∂(μ j)) :
    Integrable (fun w ↦ pseudoLikCondDensity μ q j (Function.update x j w)) (μ j) := by
  simp_rw [pseudoLikCondDensity_update, div_eq_mul_inv]
  exact (integrable_of_pos_integral hmarg).mul_const _

private lemma integrable_pseudoLikCondDensity_mul_update {μ : (j : Fin p) → Measure (X j)}
    {q f : (∀ j : Fin p, X j) → ℝ} {j : Fin p} {x : ∀ k : Fin p, X k}
    (hf : Integrable (fun w ↦ f (Function.update x j w) * q (Function.update x j w)) (μ j)) :
    Integrable (fun w ↦ pseudoLikCondDensity μ q j (Function.update x j w) *
      f (Function.update x j w)) (μ j) := by
  have heq : (fun w ↦ pseudoLikCondDensity μ q j (Function.update x j w) *
      f (Function.update x j w)) = fun w ↦ (∫ z, q (Function.update x j z) ∂(μ j))⁻¹ *
        (f (Function.update x j w) * q (Function.update x j w)) := by
    ext w; rw [pseudoLikCondDensity_update]; ring
  rw [heq]; exact hf.const_mul _

/-- Conditional expectation `E_q[f(X) | X_{-j} = x_{-j}]` under `pseudoLikCondDensity`
(Section 5.3). -/
def pseudoLikCondExpect (μ : (j : Fin p) → Measure (X j)) (q : (∀ j : Fin p, X j) → ℝ)
    (j : Fin p) (f : (∀ k : Fin p, X k) → ℝ) (x : ∀ k : Fin p, X k) : ℝ :=
  ∫ z, pseudoLikCondDensity μ q j (Function.update x j z) * f (Function.update x j z) ∂(μ j)

theorem pseudoLikCondExpect_def (μ : (j : Fin p) → Measure (X j)) (q : (∀ j : Fin p, X j) → ℝ)
    (j : Fin p) (f : (∀ k : Fin p, X k) → ℝ) (x : ∀ k : Fin p, X k) :
    pseudoLikCondExpect μ q j f x = ∫ z, pseudoLikCondDensity μ q j (Function.update x j z) *
      f (Function.update x j z) ∂(μ j) := by rfl

@[simp] theorem pseudoLikCondExpect_update (μ : (j : Fin p) → Measure (X j))
    (q : (∀ j : Fin p, X j) → ℝ) (j : Fin p) (f : (∀ k : Fin p, X k) → ℝ)
    (x : ∀ k : Fin p, X k) (w : X j) :
    pseudoLikCondExpect μ q j f (Function.update x j w) = pseudoLikCondExpect μ q j f x := by
  simp only [pseudoLikCondExpect_def, update_update_same]

/-- Conditional covariance `Cov_q(f(X), g(X) | X_{-j} = x_{-j})` under `pseudoLikCondDensity`
(Section 5.3). -/
def pseudoLikCondCov (μ : (j : Fin p) → Measure (X j)) (q : (∀ j : Fin p, X j) → ℝ)
    (j : Fin p) (f g : (∀ k : Fin p, X k) → ℝ) (x : ∀ k : Fin p, X k) : ℝ :=
  ∫ z, pseudoLikCondDensity μ q j (Function.update x j z) *
    (f (Function.update x j z) - pseudoLikCondExpect μ q j f x) *
    (g (Function.update x j z) - pseudoLikCondExpect μ q j g x) ∂(μ j)

theorem pseudoLikCondCov_def (μ : (j : Fin p) → Measure (X j)) (q : (∀ j : Fin p, X j) → ℝ)
    (j : Fin p) (f g : (∀ k : Fin p, X k) → ℝ) (x : ∀ k : Fin p, X k) :
    pseudoLikCondCov μ q j f g x = ∫ z, pseudoLikCondDensity μ q j (Function.update x j z) *
        (f (Function.update x j z) - pseudoLikCondExpect μ q j f x) *
        (g (Function.update x j z) - pseudoLikCondExpect μ q j g x) ∂(μ j) := by rfl

@[simp] theorem pseudoLikCondCov_update (μ : (j : Fin p) → Measure (X j))
    (q : (∀ j : Fin p, X j) → ℝ) (j : Fin p) (f g : (∀ k : Fin p, X k) → ℝ)
    (x : ∀ k : Fin p, X k) (w : X j) :
    pseudoLikCondCov μ q j f g (Function.update x j w) = pseudoLikCondCov μ q j f g x := by
  simp only [pseudoLikCondCov_def, update_update_same, pseudoLikCondExpect_update]

/-- Difference operator identity for `marginalL μ` (Appendix C.3):
`D_θ f(x)_j = ((∫ p_θ(x) dμ_j(x_j)) / p_θ(x)) * (E_θ[f(X) | X_{-j} = x_{-j}] - f(x))`. -/
theorem steinDiff_marginalL_apply (μ : (j : Fin p) → Measure (X j))
    (q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (f : (∀ j : Fin p, X j) → ℝ) (x : ∀ j : Fin p, X j) (j : Fin p)
    (hmarg : 0 < ∫ z, q θ (Function.update x j z) ∂(μ j)) :
    steinDiff (marginalL μ) q θ f x j =
      ((∫ z, q θ (Function.update x j z) ∂(μ j)) / q θ x) *
        (pseudoLikCondExpect μ (q θ) j f x - f x) := by
  set M : ℝ := ∫ z, q θ (Function.update x j z) ∂(μ j)
  have hcond : M * pseudoLikCondExpect μ (q θ) j f x =
      ∫ z, f (Function.update x j z) * q θ (Function.update x j z) ∂(μ j) := by
    have hpt : (fun z ↦ pseudoLikCondDensity μ (q θ) j (Function.update x j z) *
        f (Function.update x j z)) =
        fun z ↦ M⁻¹ * (f (Function.update x j z) * q θ (Function.update x j z)) := by
      ext z; rw [pseudoLikCondDensity_update]; dsimp only [M]; ring
    rw [pseudoLikCondExpect_def, hpt, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hmarg.ne',
      one_mul]
  rw [steinDiff_def, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    marginalL_apply, marginalL_apply, ← hcond]
  dsimp only [M]; ring

/-- **Scoring rule formula for Besag's pseudolikelihood (Section 5.3).**
`S(x, q) = -∑_{j=1}^p log q(x_j | x_{-j})`. -/
theorem pseudoLik_scoringRule_eq (μ : (j : Fin p) → Measure (X j)) {q : (∀ j : Fin p, X j) → ℝ}
    (hq : ∀ z, 0 < q z)
    (hmarg : ∀ (j : Fin p) (z : ∀ k : Fin p, X k), 0 < ∫ w, q (Function.update z j w) ∂(μ j))
    (x : ∀ j : Fin p, X j) : unifiedScoringRule (marginalL μ) (marginalLStar μ) pseudoLikH x q =
      -∑ j : Fin p, Real.log (pseudoLikCondDensity μ q j x) := by
  let u : (∀ k : Fin p, X k) → EuclideanSpace ℝ (Fin p) := fun z ↦ (q z)⁻¹ • marginalL μ q z
  have hu_pos : ∀ z, u z ∈ posOrthant p := fun z j ↦ mul_pos (inv_pos.mpr (hq z)) (hmarg j z)
  have hu_inv : ∀ z j, (u z j)⁻¹ = pseudoLikCondDensity μ q j z := fun z j ↦ by
    simp only [u, PiLp.smul_apply, smul_eq_mul, marginalL_apply, pseudoLikCondDensity_def]
    rw [mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]
  have hLStar : marginalLStar μ (fun z ↦ yGrad pseudoLikH z (u z)) x = (p : ℝ) := by
    rw [marginalLStar_apply]
    have h1 : ∀ j : Fin p,
        ∫ w, yGrad pseudoLikH (Function.update x j w) (u (Function.update x j w)) j ∂(μ j) = 1 :=
      fun j ↦ by
        simp_rw [yGrad_pseudoLikH_apply _ (hu_pos _), hu_inv]
        exact integral_pseudoLikCondDensity_update (hmarg j x)
    simp [h1]
  have hInner : ⟪yGrad pseudoLikH x (u x), u x⟫_ℝ = (p : ℝ) := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have h1 : ∀ j : Fin p, (yGrad pseudoLikH x (u x) j) * u x j = 1 := fun j ↦ by
      rw [yGrad_pseudoLikH_apply x (hu_pos x) j, inv_mul_cancel₀ (hu_pos x j).ne']
    simp [star_trivial, h1]
  rw [unifiedScoringRule_def]
  change pseudoLikH x (u x) + marginalLStar μ (fun z ↦ yGrad pseudoLikH z (u z)) x -
    ⟪yGrad pseudoLikH x (u x), u x⟫_ℝ = _
  rw [hLStar, hInner, add_sub_cancel_right, pseudoLikH_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← hu_inv x j, Real.log_inv, neg_neg]

/-- **Stein operator formula for Besag's pseudolikelihood (Section 5.3).**
`A_θ f(x) = ∑_{j=1}^p (E_θ[f(X) | X_{-j} = x_{-j}] - f(x))`. -/
theorem pseudoLik_steinOp_eq (μ : (j : Fin p) → Measure (X j))
    {q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hq : ∀ z, 0 < q θ z)
    (hmarg : ∀ (j : Fin p) (z : ∀ k : Fin p, X k), 0 < ∫ w, q θ (Function.update z j w) ∂(μ j))
    {f : (∀ j : Fin p, X j) → ℝ} {x : ∀ j : Fin p, X j}
    (hf : ∀ j : Fin p, Integrable
      (fun w ↦ f (Function.update x j w) * q θ (Function.update x j w)) (μ j)) :
    steinOp (marginalL μ) (marginalLStar μ) pseudoLikH q θ f x =
      ∑ j : Fin p, (pseudoLikCondExpect μ (q θ) j f x - f x) := by
  let u : (∀ k : Fin p, X k) → EuclideanSpace ℝ (Fin p) := fun z ↦ (q θ z)⁻¹ • marginalL μ (q θ) z
  have hu_pos : ∀ z, u z ∈ posOrthant p := fun z j ↦ mul_pos (inv_pos.mpr (hq z)) (hmarg j z)
  let V : (∀ k : Fin p, X k) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ yHess pseudoLikH z (u z) (steinDiff (marginalL μ) q θ f z)
  have hVj : ∀ z j, V z j =
      -pseudoLikCondDensity μ (q θ) j z * (pseudoLikCondExpect μ (q θ) j f z - f z) := fun z j ↦ by
    rw [yHess_pseudoLikH_apply z (hu_pos z) _ j, steinDiff_marginalL_apply μ q θ f z j (hmarg j z)]
    simp only [u, PiLp.smul_apply, smul_eq_mul, marginalL_apply, pseudoLikCondDensity_def]
    field_simp [(hq z).ne', (hmarg j z).ne']
  have hLStar0 : marginalLStar μ V x = 0 := by
    rw [marginalLStar_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpt : (fun w ↦ V (Function.update x j w) j) = fun w ↦
        pseudoLikCondDensity μ (q θ) j (Function.update x j w) * f (Function.update x j w) -
          pseudoLikCondExpect μ (q θ) j f x *
            pseudoLikCondDensity μ (q θ) j (Function.update x j w) := by
      ext w; rw [hVj (Function.update x j w) j, pseudoLikCondExpect_update]; ring
    rw [hpt, integral_sub (integrable_pseudoLikCondDensity_mul_update (hf j))
        ((integrable_pseudoLikCondDensity_update (hmarg j x)).const_mul _),
      integral_const_mul, integral_pseudoLikCondDensity_update (hmarg j x), mul_one,
      ← pseudoLikCondExpect_def, sub_self]
  rw [steinOp_def]; change marginalLStar μ V x - ⟪V x, u x⟫_ℝ = _
  rw [hLStar0, zero_sub, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_trivial, hVj x j]
  simp only [u, PiLp.smul_apply, smul_eq_mul, marginalL_apply, pseudoLikCondDensity_def]
  field_simp [(hq x).ne', (hmarg j x).ne']

/-- **Remark (Comparison with Fischer et al., 2025, Section 5.3).**
Evaluating the pseudolikelihood Stein operator `A_θ` on the `k`-th Fisher score function
`∂_{θ_k} log p_θ` recovers the `k`-th pseudolikelihood score `-∑_j ∂_{θ_k} log p_θ(x_j | x_{-j})`.
-/
theorem pseudoLik_steinOp_fisherScore_eq (μ : (j : Fin p) → Measure (X j))
    {q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hq : ∀ z, 0 < q θ z)
    (hmarg : ∀ (j : Fin p) (z : ∀ k : Fin p, X k), 0 < ∫ w, q θ (Function.update z j w) ∂(μ j))
    (k : Fin d) {x : ∀ j : Fin p, X j} (hq_diff : ∀ z, DifferentiableAt ℝ (fun ϑ ↦ q ϑ z) θ)
    (hmarg_diff : ∀ j : Fin p, DifferentiableAt ℝ
      (fun ϑ ↦ ∫ w, q ϑ (Function.update x j w) ∂(μ j)) θ)
    (hcomm : ∀ j : Fin p,
      partialDeriv k (fun ϑ ↦ ∫ w, q ϑ (Function.update x j w) ∂(μ j)) θ =
        ∫ w, partialDeriv k (fun ϑ ↦ q ϑ (Function.update x j w)) θ ∂(μ j))
    (hf_int : ∀ j : Fin p, Integrable
      (fun w ↦ partialDeriv k (fun ϑ ↦ q ϑ (Function.update x j w)) θ) (μ j)) :
    steinOp (marginalL μ) (marginalLStar μ) pseudoLikH q θ
        (fun z ↦ partialDeriv k (fun ϑ ↦ Real.log (q ϑ z)) θ) x =
      -∑ j : Fin p, partialDeriv k (fun ϑ ↦ Real.log (pseudoLikCondDensity μ (q ϑ) j x)) θ := by
  have hlog_mul : ∀ z, partialDeriv k (fun ϑ ↦ Real.log (q ϑ z)) θ * q θ z =
      partialDeriv k (fun ϑ ↦ q ϑ z) θ := fun z ↦ by
    have hqz : q θ z ≠ 0 := (hq z).ne'
    rw [partialDeriv_def, ((hq_diff z).hasFDerivAt.log hqz).fderiv, smul_apply, smul_eq_mul,
      ← partialDeriv_def]; field_simp [hqz]
  rw [pseudoLik_steinOp_eq μ hq hmarg (fun j ↦ by simpa only [hlog_mul] using hf_int j),
    ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcond_log : (fun ϑ ↦ Real.log (pseudoLikCondDensity μ (q ϑ) j x)) =ᶠ[𝓝 θ]
      fun ϑ ↦ Real.log (q ϑ x) - Real.log (∫ w, q ϑ (Function.update x j w) ∂(μ j)) := by
    filter_upwards [(hq_diff x).continuousAt.eventually (isOpen_Ioi.mem_nhds (hq x)),
      (hmarg_diff j).continuousAt.eventually (isOpen_Ioi.mem_nhds (hmarg j x))] with ϑ hϑ1 hϑ2
    rw [pseudoLikCondDensity_def]; exact Real.log_div hϑ1.ne' hϑ2.ne'
  have hp_cond : partialDeriv k (fun ϑ ↦ Real.log (pseudoLikCondDensity μ (q ϑ) j x)) θ =
      partialDeriv k (fun ϑ ↦ Real.log (q ϑ x)) θ -
        partialDeriv k (fun ϑ ↦ Real.log (∫ w, q ϑ (Function.update x j w) ∂(μ j))) θ := by
    rw [partialDeriv_def, hcond_log.fderiv_eq, ← partialDeriv_def,
      partialDeriv_sub ((hq_diff x).log (hq x).ne') ((hmarg_diff j).log (hmarg j x).ne')]
  have hlog_marg : partialDeriv k (fun ϑ ↦ Real.log (∫ w, q ϑ (Function.update x j w) ∂(μ j))) θ =
      pseudoLikCondExpect μ (q θ) j (fun z ↦ partialDeriv k (fun ϑ ↦ Real.log (q ϑ z)) θ) x := by
    have hmz : (∫ w, q θ (Function.update x j w) ∂(μ j)) ≠ 0 := (hmarg j x).ne'
    rw [partialDeriv_def, ((hmarg_diff j).hasFDerivAt.log hmz).fderiv, smul_apply, smul_eq_mul,
      ← partialDeriv_def, hcomm j, pseudoLikCondExpect_def]
    have hpt : (fun w ↦ pseudoLikCondDensity μ (q θ) j (Function.update x j w) *
        partialDeriv k (fun ϑ ↦ Real.log (q ϑ (Function.update x j w))) θ) =
        fun w ↦ (∫ z, q θ (Function.update x j z) ∂(μ j))⁻¹ *
          partialDeriv k (fun ϑ ↦ q ϑ (Function.update x j w)) θ := by
      ext w; rw [pseudoLikCondDensity_update, div_eq_inv_mul, mul_assoc,
        mul_comm (q θ _) (partialDeriv k _ θ), hlog_mul]
    rw [hpt, integral_const_mul]
  rw [hp_cond, hlog_marg]; ring

/-- **Statistical divergence formula for Besag's pseudolikelihood (Section 5.3).**
`D(p_{θ*} ‖ p_θ) = ∑_{j=1}^p E_{θ*}[log(p_{θ*}(X_j | X_{-j}) / p_θ(X_j | X_{-j}))]`. -/
theorem pseudoLik_scoringDivergence_eq (μ : (j : Fin p) → Measure (X j))
    {q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ} {θStar θ : EuclideanSpace ℝ (Fin d)}
    (hqStar : ∀ z, 0 < q θStar z) (hq : ∀ z, 0 < q θ z)
    (hmargStar : ∀ (j : Fin p) (z : ∀ k : Fin p, X k),
      0 < ∫ w, q θStar (Function.update z j w) ∂(μ j))
    (hmarg : ∀ (j : Fin p) (z : ∀ k : Fin p, X k), 0 < ∫ w, q θ (Function.update z j w) ∂(μ j))
    (hintStar : ∀ j : Fin p, Integrable
      (fun x ↦ q θStar x * Real.log (pseudoLikCondDensity μ (q θStar) j x)) (Measure.pi μ))
    (hint : ∀ j : Fin p, Integrable
      (fun x ↦ q θStar x * Real.log (pseudoLikCondDensity μ (q θ) j x)) (Measure.pi μ)) :
    scoringDivergence (Measure.pi μ)
        (unifiedScoringRule (marginalL μ) (marginalLStar μ) pseudoLikH) (q θStar) (q θ) =
      ∑ j : Fin p, densityExpect (Measure.pi μ) (q θStar) fun x ↦
        Real.log (pseudoLikCondDensity μ (q θStar) j x / pseudoLikCondDensity μ (q θ) j x) := by
  have hE : ∀ ϑ, (∀ z, 0 < q ϑ z) →
      (∀ (j : Fin p) (z : ∀ k : Fin p, X k), 0 < ∫ w, q ϑ (Function.update z j w) ∂(μ j)) →
      (∀ j : Fin p, Integrable
        (fun x ↦ q θStar x * Real.log (pseudoLikCondDensity μ (q ϑ) j x)) (Measure.pi μ)) →
      densityExpect (Measure.pi μ) (q θStar)
        (fun x ↦ unifiedScoringRule (marginalL μ) (marginalLStar μ) pseudoLikH x (q ϑ)) =
        -∑ j : Fin p, densityExpect (Measure.pi μ) (q θStar)
          (fun x ↦ Real.log (pseudoLikCondDensity μ (q ϑ) j x)) := fun ϑ hqϑ hmϑ hiϑ ↦ by
    have hpt : (fun x ↦ q θStar x *
        unifiedScoringRule (marginalL μ) (marginalLStar μ) pseudoLikH x (q ϑ)) =
        fun x ↦ -(∑ j : Fin p, q θStar x * Real.log (pseudoLikCondDensity μ (q ϑ) j x)) := by
      ext x; rw [pseudoLik_scoringRule_eq μ hqϑ hmϑ x, mul_neg, Finset.mul_sum]
    rw [densityExpect_def, hpt, integral_neg,
      integral_finset_sum' Finset.univ (fun j _ ↦ hiϑ j)]; simp only [densityExpect_def]
  rw [scoringDivergence_def, hE θ hq hmarg hint, hE θStar hqStar hmargStar hintStar,
    sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← densityExpect_sub (Measure.pi μ) (hintStar j) (hint j)]
  exact congrArg (densityExpect (Measure.pi μ) (q θStar)) (funext fun x ↦ (Real.log_div
    (pseudoLikCondDensity_pos hqStar (hmargStar j x)).ne'
    (pseudoLikCondDensity_pos hq (hmarg j x)).ne').symm)

private lemma densityExpect_pseudoLikCondExpect_eq (μ : (k : Fin p) → Measure (X k))
    [∀ k, SigmaFinite (μ k)] {q : (∀ k : Fin p, X k) → ℝ} (hq_meas : Measurable q)
    (hq_pos : ∀ z, 0 < q z) (hmarg : ∀ j z, 0 < ∫ w, q (Function.update z j w) ∂(μ j))
    (j : Fin p) {H : (∀ k : Fin p, X k) → ℝ}
    (hInt : Integrable (fun x ↦ q x * H x) (Measure.pi μ)) :
    Integrable (fun x ↦ q x * pseudoLikCondExpect μ q j H x) (Measure.pi μ) ∧
      densityExpect (Measure.pi μ) q (pseudoLikCondExpect μ q j H) =
        densityExpect (Measure.pi μ) q H := by
  simp only [densityExpect_def]; refine integrable_mul_coordIndep_of_slice_eq μ hq_meas hq_pos
    hmarg j hInt (pseudoLikCondExpect_update μ q j H) fun z₀ ↦ Eventually.of_forall fun y ↦ ?_
  let e := piSplitMeasurableEquiv X j; let x₀ := e.symm (z₀, y)
  have hM : (∫ z, q (Function.update x₀ j z) ∂(μ j)) = ∫ z, q (e.symm (z, y)) ∂(μ j) := by
    congr 1; funext z; exact congrArg q (update_piSplitMeasurableEquiv_symm j z₀ z y)
  have hM_ne : (∫ z, q (e.symm (z, y)) ∂(μ j)) ≠ 0 := (hM ▸ hmarg j x₀).ne'
  have hpt : (fun z ↦ pseudoLikCondDensity μ q j (Function.update x₀ j z) *
      H (Function.update x₀ j z)) =
      fun z ↦ (∫ w, q (e.symm (w, y)) ∂(μ j))⁻¹ * (q (e.symm (z, y)) * H (e.symm (z, y))) := by
    ext z; rw [pseudoLikCondDensity_update, hM]
    rw [show Function.update x₀ j z = e.symm (z, y) from
      update_piSplitMeasurableEquiv_symm j z₀ z y]; ring
  change (∫ z, q (e.symm (z, y)) * H (e.symm (z, y)) ∂(μ j)) =
    (∫ z, q (e.symm (z, y)) ∂(μ j)) * pseudoLikCondExpect μ q j H x₀
  rw [pseudoLikCondExpect_def, hpt, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hM_ne,
    one_mul]

/-- **Dirichlet form formula for Besag's pseudolikelihood (Section 5.3).**
`E_θ(f, g) = ∑_{j=1}^p E_θ[Cov_θ(f(X), g(X) | X_{-j})]`. -/
theorem pseudoLik_dirichletForm_eq (μ : (j : Fin p) → Measure (X j)) [∀ j, SigmaFinite (μ j)]
    {q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hq_meas : Measurable (q θ)) (hq_pos : ∀ z, 0 < q θ z)
    (hmarg : ∀ (j : Fin p) (z : ∀ k : Fin p, X k), 0 < ∫ w, q θ (Function.update z j w) ∂(μ j))
    {f g : (∀ j : Fin p, X j) → ℝ}
    (hInt : ∀ j : Fin p, Integrable (fun x ↦ q θ x *
      ((f x - pseudoLikCondExpect μ (q θ) j f x) *
        (g x - pseudoLikCondExpect μ (q θ) j g x))) (Measure.pi μ)) :
    dirichletForm (Measure.pi μ) (marginalL μ) pseudoLikH q θ f g =
      ∑ j : Fin p, densityExpect (Measure.pi μ) (q θ) (pseudoLikCondCov μ (q θ) j f g) := by
  let u : (∀ k : Fin p, X k) → EuclideanSpace ℝ (Fin p) := fun z ↦ (q θ z)⁻¹ • marginalL μ (q θ) z
  have hu_pos : ∀ z, u z ∈ posOrthant p := fun z j ↦ mul_pos (inv_pos.mpr (hq_pos z)) (hmarg j z)
  have hpt : (fun x ↦ -(q θ x *
      ⟪yHess pseudoLikH x (u x) (steinDiff (marginalL μ) q θ f x),
        steinDiff (marginalL μ) q θ g x⟫_ℝ)) =
      fun x ↦ ∑ j : Fin p, q θ x *
        ((f x - pseudoLikCondExpect μ (q θ) j f x) *
          (g x - pseudoLikCondExpect μ (q θ) j g x)) := by
    ext x; rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_trivial, yHess_pseudoLikH_apply x (hu_pos x) _ j,
      steinDiff_marginalL_apply μ q θ f x j (hmarg j x),
      steinDiff_marginalL_apply μ q θ g x j (hmarg j x)]
    simp only [u, PiLp.smul_apply, smul_eq_mul, marginalL_apply]
    field_simp [(hq_pos x).ne', (hmarg j x).ne']; ring
  rw [dirichletForm_def, densityExpect_def, ← integral_neg, hpt,
    integral_finset_sum' Finset.univ (fun j _ ↦ hInt j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcov_eq : pseudoLikCondCov μ (q θ) j f g =
      pseudoLikCondExpect μ (q θ) j (fun y ↦
        (f y - pseudoLikCondExpect μ (q θ) j f y) *
          (g y - pseudoLikCondExpect μ (q θ) j g y)) := by
    ext x; rw [pseudoLikCondCov_def, pseudoLikCondExpect_def μ (q θ) j (fun y ↦
      (f y - pseudoLikCondExpect μ (q θ) j f y) * (g y - pseudoLikCondExpect μ (q θ) j g y)) x]
    congr 1; funext z; rw [pseudoLikCondExpect_update, pseudoLikCondExpect_update, mul_assoc]
  rw [hcov_eq, (densityExpect_pseudoLikCondExpect_eq μ hq_meas hq_pos hmarg j (hInt j)).2,
    densityExpect_def]

end PseudoLikelihood

/-! ### Relation to Coordinate-Flip Operator on `{±1}^p` -/

section BoolFlipRelation

/-- On `(Fin p → Bool)` equipped with counting measures, coordinate marginalization satisfies
`L^marg f(x)_j = L^flip f(x)_j + f(x)` (Section 5.3). -/
theorem marginalL_bool_eq_flipL_add {p : ℕ} (f : (Fin p → Bool) → ℝ)
    (x : Fin p → Bool) (j : Fin p) :
    marginalL (fun _ : Fin p ↦ Measure.count) f x j = flipL f x j + f x := by
  rw [marginalL_apply, integral_fintype Integrable.of_finite]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    Fintype.sum_bool, flipL_apply, flipCoord_def]
  cases h : x j
  · rw [show Function.update x j false = x by rw [← h, Function.update_eq_self]]; simp
  · rw [show Function.update x j true = x by rw [← h, Function.update_eq_self], add_comm]; simp

/-- On `(Fin p → Bool)` equipped with counting measures, `marginalL` and `flipL` induce the exact
same difference operator `D_θ` (Section 5.3). -/
theorem steinDiff_marginalL_bool_eq_flipL {p d : ℕ}
    (q : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (f : (Fin p → Bool) → ℝ) (x : Fin p → Bool) :
    steinDiff (marginalL (fun _ : Fin p ↦ Measure.count)) q θ f x = steinDiff flipL q θ f x := by
  ext j; simp only [steinDiff_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    marginalL_bool_eq_flipL_add]; ring

end BoolFlipRelation

/-! ### `D`-Kernel and Stein-Pair Contraction Propositions (Appendix C.3) -/

section KernelAndSteinPair

variable {p d : ℕ} {X : Fin p → Type*} [∀ j, MeasurableSpace (X j)]

private lemma coord_measure_ne_zero (μ : (j : Fin p) → Measure (X j)) [∀ j, SigmaFinite (μ j)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ}
    (hq : IsParametricDensityModel (Measure.pi μ) Θ q)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (j : Fin p) : μ j ≠ 0 := fun hj0 ↦ by
  have hpi0 : Measure.pi μ = 0 := by
    rw [← (measurePreserving_piSplit_symm μ j).map_eq, hj0, Measure.zero_prod, Measure.map_zero]
  have h1 := hq.integral_eq_one hθ; rw [hpi0, integral_zero_measure] at h1; norm_num at h1

/-- **Proposition (`\label{prp:DKernelMarginalOperator}`, Appendix C.3).**
The marginalization operator `marginalL μ` satisfies `HasDKernel` on `(Π j : Fin p, X j,
Measure.pi μ)`. -/
theorem hasDKernel_marginal (μ : (j : Fin p) → Measure (X j)) [∀ j, SigmaFinite (μ j)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ}
    (hq : IsParametricDensityModel (Measure.pi μ) Θ q)
    (domL : Set ((∀ j : Fin p, X j) → ℝ)) :
    HasDKernel (Measure.pi μ) Θ q domL (marginalL μ) := by
  intro θ hθ f _ _; refine ⟨fun hDf ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hq_int := integrable_of_integral_eq_one (hq.integral_eq_one hθ)
    refine ae_eq_const_of_forall_coord_indep μ fun j ↦ ?_
    let e := piSplitMeasurableEquiv X j
    let μRest := Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1
    have hμj_ne := coord_measure_ne_zero μ hq hθ j; have : NeBot (ae (μ j)) := ae_neBot.mpr hμj_ne
    obtain ⟨z₀⟩ : Nonempty (X j) := Filter.nonempty_of_neBot (ae (μ j))
    have hq_prod : Integrable (fun r : X j × _ ↦ q θ (e.symm r)) ((μ j).prod μRest) :=
      ((measurePreserving_piSplit_symm μ j).integrable_comp_emb
        e.symm.measurableEmbedding).mpr hq_int
    have hmarg_ae_rest : ∀ᵐ y ∂μRest, 0 < ∫ z, q θ (e.symm (z, y)) ∂(μ j) := by
      filter_upwards [hq_prod.prod_left_ae] with y hy
      rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ (hq.pos hθ _).le) hy,
        show Function.support (fun z ↦ q θ (e.symm (z, y))) = Set.univ from by
          ext z; simp [(hq.pos hθ _).ne']]
      exact Measure.measure_univ_pos.mpr hμj_ne
    have hmarg_ae : ∀ᵐ x ∂(Measure.pi μ), 0 < ∫ z, q θ (Function.update x j z) ∂(μ j) := by
      filter_upwards [(quasiMeasurePreserving_piRest μ j).tendsto_ae.eventually hmarg_ae_rest]
        with x hx
      have hx' : 0 < ∫ z, q θ (e.symm (z, (e x).2)) ∂(μ j) := hx
      simpa only [e, piSplitMeasurableEquiv_symm_snd] using hx'
    refine ⟨fun y ↦ pseudoLikCondExpect μ (q θ) j f (e.symm (z₀, y)), ?_⟩
    filter_upwards [hDf, hmarg_ae] with x hx0 hxm
    have hx_coord : steinDiff (marginalL μ) q θ f x j = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) hx0
    rw [steinDiff_marginalL_apply μ q θ f x j hxm] at hx_coord
    have hfeq : f x = pseudoLikCondExpect μ (q θ) j f x :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hx_coord).resolve_left
        (div_ne_zero hxm.ne' (hq.pos hθ x).ne'))).symm
    have hupd : Function.update (e.symm (z₀, fun i ↦ x i.1)) j (x j) = x := by
      have hsnd : (fun i : {k : Fin p // k ≠ j} ↦ x i.1) = (e x).2 :=
        (funext (piSplitMeasurableEquiv_snd j x)).symm
      rw [hsnd, update_piSplitMeasurableEquiv_symm j z₀ (x j) (e x).2]
      apply e.injective; rw [MeasurableEquiv.apply_symm_apply]; ext
      · exact (piSplitMeasurableEquiv_fst j x).symm
      · rfl
    rw [hfeq, ← pseudoLikCondExpect_update μ (q θ) j f (e.symm (z₀, fun i ↦ x i.1)) (x j), hupd]
  · have hmul_ae : (fun z ↦ f z * q θ z) =ᵐ[Measure.pi μ] fun z ↦ c * q θ z :=
      hc.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz]
    have hall : ∀ᵐ x ∂(Measure.pi μ), ∀ j : Fin p,
        (fun z ↦ f (Function.update x j z) * q θ (Function.update x j z)) =ᵐ[μ j]
          (fun z ↦ c * q θ (Function.update x j z)) :=
      eventually_all.mpr fun j ↦ ae_update_ae_eq_of_ae_eq_pi μ j hmul_ae
    filter_upwards [hc, hall] with x hxc hxj; ext j
    simp only [steinDiff_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, marginalL_apply,
      Pi.zero_apply, PiLp.zero_apply]
    rw [integral_congr_ae (hxj j), integral_const_mul, show f x = c from hxc, sub_self, mul_zero]

private lemma integrable_and_densityExpect_condCov (μ : (k : Fin p) → Measure (X k))
    [∀ k, SigmaFinite (μ k)] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → (∀ k : Fin p, X k) → ℝ}
    (hq : IsParametricDensityModel (Measure.pi μ) Θ q) {θ θStar : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Θ) (hmarg : ∀ ϑ ∈ Θ, ∀ j z, 0 < ∫ w, q ϑ (Function.update z j w) ∂(μ j))
    {f : (∀ k : Fin p, X k) → ℝ} (hf_slice : ∀ j x,
      Integrable (fun w ↦ f (Function.update x j w) * q θ (Function.update x j w)) (μ j))
    (j : Fin p) (hInt : Integrable
      (fun x ↦ q θStar x * (pseudoLikCondExpect μ (q θ) j f x - f x)) (Measure.pi μ)) :
    Integrable (fun x ↦ q θ x *
      pseudoLikCondCov μ (q θ) j f (fun z ↦ q θStar z / q θ z) x) (Measure.pi μ) ∧
      (∫ x, q θStar x * (pseudoLikCondExpect μ (q θ) j f x - f x) ∂(Measure.pi μ)) =
        -densityExpect (Measure.pi μ) (q θ)
          (pseudoLikCondCov μ (q θ) j f (fun z ↦ q θStar z / q θ z)) := by
  let r : (∀ k : Fin p, X k) → ℝ := fun z ↦ q θStar z / q θ z
  let g₀ : (∀ k : Fin p, X k) → ℝ :=
    fun x ↦ q θStar x * (pseudoLikCondExpect μ (q θ) j f x - f x)
  have hproj := integrable_mul_coordIndep_of_slice_eq μ (hq.measurable hθ) (hq.pos hθ)
    (hmarg θ hθ) j (g := fun x ↦ -g₀ x) (K := pseudoLikCondCov μ (q θ) j f r) hInt.neg
    (pseudoLikCondCov_update μ (q θ) j f r) fun z₀ ↦ by
      let e := piSplitMeasurableEquiv X j
      let μRest := Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1
      have hg_prod : Integrable (fun pair : X j × _ ↦ g₀ (e.symm pair)) ((μ j).prod μRest) :=
        ((measurePreserving_piSplit_symm μ j).integrable_comp_emb
          e.symm.measurableEmbedding).mpr hInt
      filter_upwards [hg_prod.prod_left_ae] with y hy_int
      let x₀ := e.symm (z₀, y); let My := ∫ z, q θ (e.symm (z, y)) ∂(μ j)
      have hM_x₀ : (∫ z, q θ (Function.update x₀ j z) ∂(μ j)) = My := by
        dsimp only [My]; congr 1; funext z
        exact congrArg (q θ) (update_piSplitMeasurableEquiv_symm j z₀ z y)
      have hMy_pos : 0 < My := hM_x₀ ▸ hmarg θ hθ j x₀
      set Cf := pseudoLikCondExpect μ (q θ) j f x₀; set Cr := pseudoLikCondExpect μ (q θ) j r x₀
      have hf_cond_int := integrable_pseudoLikCondDensity_mul_update (hf_slice j x₀)
      have hπ_int := integrable_pseudoLikCondDensity_update (hmarg θ hθ j x₀)
      have hpt_g : (fun z ↦ pseudoLikCondDensity μ (q θ) j (Function.update x₀ j z) *
          r (Function.update x₀ j z) * (f (Function.update x₀ j z) - Cf)) =
          fun z ↦ -My⁻¹ * g₀ (e.symm (z, y)) := by
        ext z; rw [congrArg g₀ (update_piSplitMeasurableEquiv_symm j z₀ z y).symm,
          pseudoLikCondDensity_update, hM_x₀]
        dsimp only [g₀, r]; rw [pseudoLikCondExpect_update]
        field_simp [(hq.pos hθ _).ne', hMy_pos.ne']; ring
      have hterm1 : Integrable (fun z ↦ pseudoLikCondDensity μ (q θ) j (Function.update x₀ j z) *
          r (Function.update x₀ j z) * (f (Function.update x₀ j z) - Cf)) (μ j) := by
        rw [hpt_g]; exact hy_int.const_mul _
      have heq2 : (fun z ↦ pseudoLikCondDensity μ (q θ) j (Function.update x₀ j z) *
          Cr * (f (Function.update x₀ j z) - Cf)) =
          fun z ↦ Cr * (pseudoLikCondDensity μ (q θ) j (Function.update x₀ j z) *
            f (Function.update x₀ j z) -
            Cf * pseudoLikCondDensity μ (q θ) j (Function.update x₀ j z)) := by ext z; ring
      have hterm2 : Integrable (fun z ↦ pseudoLikCondDensity μ (q θ) j (Function.update x₀ j z) *
          Cr * (f (Function.update x₀ j z) - Cf)) (μ j) := by
        rw [heq2]; exact (integrable_sub_pt hf_cond_int (hπ_int.const_mul Cf)).const_mul Cr
      have hterm2_int0 : (∫ z, pseudoLikCondDensity μ (q θ) j (Function.update x₀ j z) *
          Cr * (f (Function.update x₀ j z) - Cf) ∂(μ j)) = 0 := by
        rw [heq2, integral_const_mul, integral_sub hf_cond_int (hπ_int.const_mul Cf),
          integral_const_mul, integral_pseudoLikCondDensity_update (hmarg θ hθ j x₀), mul_one,
          ← pseudoLikCondExpect_def, sub_self, mul_zero]
      have hcov_split : pseudoLikCondCov μ (q θ) j f r x₀ =
          (∫ z, pseudoLikCondDensity μ (q θ) j (Function.update x₀ j z) *
            r (Function.update x₀ j z) * (f (Function.update x₀ j z) - Cf) ∂(μ j)) -
          ∫ z, pseudoLikCondDensity μ (q θ) j (Function.update x₀ j z) *
            Cr * (f (Function.update x₀ j z) - Cf) ∂(μ j) := by
        rw [pseudoLikCondCov_def, ← integral_sub hterm1 hterm2]
        congr 1; funext z; dsimp only [Cf, Cr]; ring
      change (∫ z, -g₀ (e.symm (z, y)) ∂(μ j)) = My * pseudoLikCondCov μ (q θ) j f r x₀
      rw [integral_neg, hcov_split, hterm2_int0, sub_zero, hpt_g, integral_const_mul]
      field_simp [hMy_pos.ne']
  exact ⟨hproj.1, by rw [densityExpect_def, hproj.2, integral_neg, neg_neg]⟩

/-- Conditional covariance identity in the proof of Proposition
`\label{prp:SteinFormContractionPseudoLikelihood}` (Appendix C.3):
`E_{θ*}[A_θ f(X)] = -∑_{j=1}^p E_θ[Cov_θ(f(X), p_{θ*}(X) / p_θ(X) | X_{-j})]`. -/
theorem densityExpect_pseudoLik_steinOp_eq_neg_sum_condCov (μ : (j : Fin p) → Measure (X j))
    [∀ j, SigmaFinite (μ j)] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ}
    (hq : IsParametricDensityModel (Measure.pi μ) Θ q)
    {θ θStar : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    (hmarg : ∀ ϑ ∈ Θ, ∀ (j : Fin p) (z : ∀ k : Fin p, X k),
      0 < ∫ w, q ϑ (Function.update z j w) ∂(μ j))
    {f : (∀ j : Fin p, X j) → ℝ}
    (hf_slice : ∀ (j : Fin p) (x : ∀ k : Fin p, X k),
      Integrable (fun w ↦ f (Function.update x j w) * q θ (Function.update x j w)) (μ j))
    (hInt : ∀ j : Fin p, Integrable
      (fun x ↦ q θStar x * (pseudoLikCondExpect μ (q θ) j f x - f x)) (Measure.pi μ)) :
    densityExpect (Measure.pi μ) (q θStar)
        (steinOp (marginalL μ) (marginalLStar μ) pseudoLikH q θ f) =
      -∑ j : Fin p, densityExpect (Measure.pi μ) (q θ)
        (pseudoLikCondCov μ (q θ) j f (fun z ↦ q θStar z / q θ z)) := by
  have hpt_stein : (fun x ↦ q θStar x *
      steinOp (marginalL μ) (marginalLStar μ) pseudoLikH q θ f x) =
      fun x ↦ ∑ j : Fin p, q θStar x * (pseudoLikCondExpect μ (q θ) j f x - f x) := by
    ext x; rw [pseudoLik_steinOp_eq μ (hq.pos hθ) (hmarg θ hθ) (fun j ↦ hf_slice j x),
      Finset.mul_sum]
  rw [densityExpect_def, hpt_stein, integral_finset_sum' Finset.univ (fun j _ ↦ hInt j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    (integrable_and_densityExpect_condCov μ hq hθ hmarg hf_slice j (hInt j)).2

private def condCovSymmKernel (μ : (k : Fin p) → Measure (X k)) (q : (∀ k : Fin p, X k) → ℝ)
    (j : Fin p) (f r : (∀ k : Fin p, X k) → ℝ) (x : ∀ k : Fin p, X k) (zw : X j × X j) : ℝ :=
  pseudoLikCondDensity μ q j (Function.update x j zw.1) *
    pseudoLikCondDensity μ q j (Function.update x j zw.2) *
    (f (Function.update x j zw.1) - f (Function.update x j zw.2)) *
    (r (Function.update x j zw.1) - r (Function.update x j zw.2))

private lemma condCov_symmetrize (μ : (k : Fin p) → Measure (X k)) [∀ k, SigmaFinite (μ k)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → (∀ k : Fin p, X k) → ℝ}
    (hq : IsParametricDensityModel (Measure.pi μ) Θ q) {θ θStar : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Θ) (hθStar : θStar ∈ Θ)
    (hmarg : ∀ ϑ ∈ Θ, ∀ j z, 0 < ∫ w, q ϑ (Function.update z j w) ∂(μ j))
    {f : (∀ k : Fin p, X k) → ℝ} (hf_slice : ∀ j x,
      Integrable (fun w ↦ f (Function.update x j w) * q θ (Function.update x j w)) (μ j))
    (j : Fin p) (x : ∀ k : Fin p, X k) (hslice_g : Integrable (fun z ↦
      q θStar (Function.update x j z) *
        (pseudoLikCondExpect μ (q θ) j f x - f (Function.update x j z))) (μ j)) :
    Integrable (condCovSymmKernel μ (q θ) j f (fun z ↦ q θStar z / q θ z) x) ((μ j).prod (μ j)) ∧
    (∫ zw, condCovSymmKernel μ (q θ) j f (fun z ↦ q θStar z / q θ z) x zw ∂((μ j).prod (μ j))) =
      2 * pseudoLikCondCov μ (q θ) j f (fun z ↦ q θStar z / q θ z) x := by
  let r : (∀ k : Fin p, X k) → ℝ := fun z ↦ q θStar z / q θ z
  let M : ℝ := ∫ z, q θ (Function.update x j z) ∂(μ j); have hM : 0 < M := hmarg θ hθ j x
  have hM_eq : (∫ z, q θ (Function.update x j z) ∂(μ j)) = M := rfl
  let π : X j → ℝ := fun z ↦ pseudoLikCondDensity μ (q θ) j (Function.update x j z)
  let fz := fun z ↦ f (Function.update x j z); let rz := fun z ↦ r (Function.update x j z)
  have hπ_int : Integrable π (μ j) := integrable_pseudoLikCondDensity_update hM
  have hπ_one : ∫ z, π z ∂(μ j) = 1 := integral_pseudoLikCondDensity_update hM
  have hπf_int := integrable_pseudoLikCondDensity_mul_update (hf_slice j x)
  have hπr_int : Integrable (fun z ↦ π z * rz z) (μ j) := by
    have heq : (fun z ↦ π z * rz z) = fun z ↦ M⁻¹ * q θStar (Function.update x j z) := by
      ext z; dsimp only [π, rz, r]; rw [pseudoLikCondDensity_update, hM_eq]
      field_simp [(hq.pos hθ _).ne', hM.ne']
    rw [heq]; exact (integrable_of_pos_integral (hmarg θStar hθStar j x)).const_mul _
  have hπfr_int : Integrable (fun z ↦ π z * fz z * rz z) (μ j) := by
    have heq : (fun z ↦ π z * fz z * rz z) =
        fun z ↦ -(M⁻¹ * (q θStar (Function.update x j z) *
          (pseudoLikCondExpect μ (q θ) j f x - fz z))) +
          pseudoLikCondExpect μ (q θ) j f x * (π z * rz z) := by
      ext z; dsimp only [π, fz, rz, r]; rw [pseudoLikCondDensity_update, hM_eq]
      field_simp [(hq.pos hθ _).ne', hM.ne']; ring
    rw [heq]; exact integrable_add_pt (hslice_g.const_mul M⁻¹).neg (hπr_int.const_mul _)
  let Cf := pseudoLikCondExpect μ (q θ) j f x; let Cr := pseudoLikCondExpect μ (q θ) j r x
  have hcov_expand : pseudoLikCondCov μ (q θ) j f r x =
      (∫ z, π z * fz z * rz z ∂(μ j)) - Cf * Cr := by
    rw [pseudoLikCondCov_def]
    have heq : (fun z ↦ π z * (fz z - Cf) * (rz z - Cr)) =
        fun z ↦ ((π z * fz z * rz z - Cr * (π z * fz z)) - Cf * (π z * rz z)) +
          (Cf * Cr) * π z := by ext z; ring
    change (∫ z, π z * (fz z - Cf) * (rz z - Cr) ∂(μ j)) = _
    have hs1 := integrable_sub_pt hπfr_int (hπf_int.const_mul Cr)
    have hs2 := integrable_sub_pt hs1 (hπr_int.const_mul Cf)
    rw [heq, integral_add hs2 (hπ_int.const_mul (Cf * Cr)),
      integral_sub hs1 (hπr_int.const_mul Cf), integral_sub hπfr_int (hπf_int.const_mul Cr),
      integral_const_mul, integral_const_mul, integral_const_mul, hπ_one]
    change (∫ z, π z * fz z * rz z ∂(μ j)) - Cr * Cf - Cf * Cr + Cf * Cr * 1 = _; ring
  have t1 := hπfr_int.mul_prod hπ_int; have t2 := hπf_int.mul_prod hπr_int
  have t3 := hπr_int.mul_prod hπf_int; have t4 := hπ_int.mul_prod hπfr_int
  have t12 := integrable_sub_pt t1 t2; have t123 := integrable_sub_pt t12 t3
  have hK_eq : condCovSymmKernel μ (q θ) j f r x =
      fun zw ↦ ((π zw.1 * fz zw.1 * rz zw.1) * π zw.2 -
        (π zw.1 * fz zw.1) * (π zw.2 * rz zw.2) -
        (π zw.1 * rz zw.1) * (π zw.2 * fz zw.2)) +
        π zw.1 * (π zw.2 * fz zw.2 * rz zw.2) := by ext zw; dsimp only [condCovSymmKernel]; ring
  have hK_int : Integrable (condCovSymmKernel μ (q θ) j f r x) ((μ j).prod (μ j)) := by
    rw [hK_eq]; exact integrable_add_pt t123 t4
  refine ⟨hK_int, ?_⟩
  have hi1 : (∫ zw : X j × X j, (π zw.1 * fz zw.1 * rz zw.1) * π zw.2 ∂((μ j).prod (μ j))) =
      ∫ z, π z * fz z * rz z ∂(μ j) := by
    rw [integral_prod _ t1]; simp_rw [integral_const_mul, hπ_one, mul_one]
  have hi2 : (∫ zw : X j × X j, (π zw.1 * fz zw.1) * (π zw.2 * rz zw.2) ∂((μ j).prod (μ j))) =
      Cf * Cr := by rw [integral_prod _ t2]; simp_rw [integral_const_mul, integral_mul_const]; rfl
  have hi3 : (∫ zw : X j × X j, (π zw.1 * rz zw.1) * (π zw.2 * fz zw.2) ∂((μ j).prod (μ j))) =
      Cr * Cf := by rw [integral_prod _ t3]; simp_rw [integral_const_mul, integral_mul_const]; rfl
  have hi4 : (∫ zw : X j × X j, π zw.1 * (π zw.2 * fz zw.2 * rz zw.2) ∂((μ j).prod (μ j))) =
      ∫ z, π z * fz z * rz z ∂(μ j) := by
    rw [integral_prod _ t4]
    have hconst : ∀ z, (∫ w, π z * (π w * fz w * rz w) ∂(μ j)) =
        π z * ∫ w, π w * fz w * rz w ∂(μ j) := fun z ↦ integral_const_mul (π z) _
    simp_rw [hconst, integral_mul_const, hπ_one, one_mul]
  change (∫ zw, condCovSymmKernel μ (q θ) j f r x zw ∂((μ j).prod (μ j))) =
    2 * pseudoLikCondCov μ (q θ) j f r x
  rw [hK_eq, integral_add t123 t4, integral_sub t12 t3, integral_sub t1 t2, hi1, hi2, hi3, hi4,
    hcov_expand]; ring

private lemma condCov_symm_nonneg (μ : (k : Fin p) → Measure (X k))
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → (∀ k : Fin p, X k) → ℝ}
    (hq : IsParametricDensityModel (Measure.pi μ) Θ q) {θ θStar : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Θ) (hθStar : θStar ∈ Θ)
    (hmarg : ∀ ϑ ∈ Θ, ∀ j z, 0 < ∫ w, q ϑ (Function.update z j w) ∂(μ j))
    {Ψ : ℝ → ℝ} (hΨ : StrictMonoOn Ψ (Set.Ioi 0))
    (j : Fin p) (x : ∀ k : Fin p, X k) (zw : X j × X j) :
    0 ≤ condCovSymmKernel μ (q θ) j (fun z ↦ Ψ (q θStar z / q θ z))
      (fun z ↦ q θStar z / q θ z) x zw := by
  dsimp only [condCovSymmKernel]
  have hc1 := (pseudoLikCondDensity_pos (hq.pos hθ) (hmarg θ hθ j (Function.update x j zw.1))).le
  have hc2 := (pseudoLikCondDensity_pos (hq.pos hθ) (hmarg θ hθ j (Function.update x j zw.2))).le
  let a := q θStar (Function.update x j zw.1) / q θ (Function.update x j zw.1)
  let b := q θStar (Function.update x j zw.2) / q θ (Function.update x j zw.2)
  have ha : 0 < a := div_pos (hq.pos hθStar _) (hq.pos hθ _)
  have hb : 0 < b := div_pos (hq.pos hθStar _) (hq.pos hθ _)
  have hmono : 0 ≤ (Ψ a - Ψ b) * (a - b) := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hΨ ha hb hlt).le)
        (sub_nonpos.mpr hlt.le)
    · simp [heq]
    · exact mul_nonneg (sub_nonneg.mpr (hΨ hb ha hgt).le) (sub_nonneg.mpr hgt.le)
  rw [mul_assoc (pseudoLikCondDensity _ _ _ _ * _)]; exact mul_nonneg (mul_nonneg hc1 hc2) hmono

/-- **Proposition (`\label{prp:SteinFormContractionPseudoLikelihood}`, Section 5.3 &
Appendix C.3).** For `marginalL μ`, `marginalLStar μ`, and Besag's generator `pseudoLikH`, if
there exists a strictly increasing `Ψ : (0, ∞) → ℝ` such that `Ψ(p_{θ*} / p_θ) ∈ F_θ` for all
`θ* ∈ Θ`, then `(A_θ, F_θ)` is a Stein pair. -/
theorem isSteinPair_marginal_of_strictMono (μ : (j : Fin p) → Measure (X j))
    [∀ j, SigmaFinite (μ j)] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ} {domL : Set ((∀ j : Fin p, X j) → ℝ)}
    {domLStar : Set ((∀ j : Fin p, X j) → EuclideanSpace ℝ (Fin p))}
    (hq : IsParametricDensityModel (Measure.pi μ) Θ q)
    (hmarg : ∀ ϑ ∈ Θ, ∀ (j : Fin p) (z : ∀ k : Fin p, X k),
      0 < ∫ w, q ϑ (Function.update z j w) ∂(μ j))
    (hSlice : ∀ g ∈ domL, ∀ (j : Fin p) (x : ∀ k : Fin p, X k),
      Integrable (fun z ↦ g (Function.update x j z)) (μ j))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {Fθ : Set ((∀ j : Fin p, X j) → ℝ)}
    (hClass : IsSteinClass (Measure.pi μ) Θ q domL (marginalL μ)
      domLStar (marginalLStar μ) pseudoLikH θ Fθ)
    {Ψ : ℝ → ℝ} (hΨ : StrictMonoOn Ψ (Set.Ioi 0))
    (hΨMem : ∀ θStar ∈ Θ, (fun x ↦ Ψ (q θStar x / q θ x)) ∈ Fθ)
    (hIntCoord : ∀ θStar ∈ Θ, ∀ j : Fin p, Integrable (fun x ↦
      q θStar x * (pseudoLikCondExpect μ (q θ) j (fun z ↦ Ψ (q θStar z / q θ z)) x -
        Ψ (q θStar x / q θ x))) (Measure.pi μ)) :
    IsSteinPair (Measure.pi μ) Θ (marginalL μ) (marginalLStar μ) pseudoLikH q θ Fθ := by
  intro θStar hθStar; refine ⟨fun hZero ↦ ?_, fun hEq f hf ↦ ?_⟩
  · let r := fun z ↦ q θStar z / q θ z; let fθ := fun z ↦ Ψ (r z)
    have hfθ_slice : ∀ (j : Fin p) (x : ∀ k : Fin p, X k),
        Integrable (fun w ↦ fθ (Function.update x j w) * q θ (Function.update x j w)) (μ j) :=
      hSlice _ (hClass.1 (hΨMem θStar hθStar)).2.1
    have hExp := hZero fθ (hΨMem θStar hθStar)
    rw [densityExpect_pseudoLik_steinOp_eq_neg_sum_condCov μ hq hθ hmarg
      hfθ_slice (hIntCoord θStar hθStar), neg_eq_zero] at hExp
    have hslice_prod : ∀ j : Fin p, ∀ᵐ y ∂(Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1),
        ∀ z : X j, Integrable (fun w ↦ q θStar (Function.update
          ((piSplitMeasurableEquiv X j).symm (z, y)) j w) *
          (pseudoLikCondExpect μ (q θ) j fθ ((piSplitMeasurableEquiv X j).symm (z, y)) -
            fθ (Function.update ((piSplitMeasurableEquiv X j).symm (z, y)) j w))) (μ j) :=
      fun j ↦ by
      let e := piSplitMeasurableEquiv X j
      have hg_prod : Integrable
          (fun pair : X j × _ ↦ q θStar (e.symm pair) *
            (pseudoLikCondExpect μ (q θ) j fθ (e.symm pair) - fθ (e.symm pair)))
          ((μ j).prod (Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1)) :=
        ((measurePreserving_piSplit_symm μ j).integrable_comp_emb
          e.symm.measurableEmbedding).mpr (hIntCoord θStar hθStar j)
      filter_upwards [hg_prod.prod_left_ae] with y hy z
      refine hy.congr (Eventually.of_forall fun w ↦ ?_)
      change q θStar (e.symm (w, y)) * (pseudoLikCondExpect μ (q θ) j fθ (e.symm (w, y)) -
        fθ (e.symm (w, y))) = _
      rw [← update_piSplitMeasurableEquiv_symm j z w y, pseudoLikCondExpect_update]
    have hcov_ae_nn : ∀ j : Fin p, ∀ᵐ x ∂(Measure.pi μ),
        0 ≤ pseudoLikCondCov μ (q θ) j fθ r x := fun j ↦ by
      let e := piSplitMeasurableEquiv X j
      have hae_rest : ∀ᵐ y ∂(Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1),
          ∀ z : X j, 0 ≤ pseudoLikCondCov μ (q θ) j fθ r (e.symm (z, y)) := by
        filter_upwards [hslice_prod j] with y hy z
        have hs := (condCov_symmetrize μ hq hθ hθStar hmarg hfθ_slice j (e.symm (z, y)) (hy z)).2
        have hnn : 0 ≤ ∫ zw, condCovSymmKernel μ (q θ) j fθ r (e.symm (z, y)) zw
            ∂((μ j).prod (μ j)) := integral_nonneg fun zw ↦
          condCov_symm_nonneg μ hq hθ hθStar hmarg hΨ j (e.symm (z, y)) zw
        change _ = 2 * pseudoLikCondCov μ (q θ) j fθ r (e.symm (z, y)) at hs; linarith
      filter_upwards [(quasiMeasurePreserving_piRest μ j).tendsto_ae.eventually hae_rest]
        with x hx
      have hx' : ∀ z : X j, 0 ≤ pseudoLikCondCov μ (q θ) j fθ r (e.symm (z, (e x).2)) := hx
      simpa only [e, piSplitMeasurableEquiv_symm_snd, Function.update_eq_self] using hx' (x j)
    have hcov_int := fun j ↦ (integrable_and_densityExpect_condCov μ hq hθ hmarg
      hfθ_slice j (hIntCoord θStar hθStar j)).1
    have hcov_exp_nn : ∀ j : Fin p,
        0 ≤ densityExpect (Measure.pi μ) (q θ) (pseudoLikCondCov μ (q θ) j fθ r) := fun j ↦
      integral_nonneg_of_ae <| (hcov_ae_nn j).mono fun x hx ↦ mul_nonneg (hq.pos hθ x).le hx
    have hcov_zero_ae : ∀ j : Fin p, pseudoLikCondCov μ (q θ) j fθ r =ᵐ[Measure.pi μ] 0 :=
      fun j ↦ by
        have hj0 : densityExpect (Measure.pi μ) (q θ) (pseudoLikCondCov μ (q θ) j fθ r) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hcov_exp_nn k).mp hExp j (Finset.mem_univ j)
        rw [densityExpect_def, integral_eq_zero_iff_of_nonneg_ae
          ((hcov_ae_nn j).mono fun x hx ↦ mul_nonneg (hq.pos hθ x).le hx) (hcov_int j)] at hj0
        exact hj0.mono fun x hx ↦ (mul_eq_zero.mp hx).resolve_left (hq.pos hθ x).ne'
    have hr_indep : ∀ j : Fin p, ∃ gj : (∀ i : {k : Fin p // k ≠ j}, X i.1) → ℝ,
        r =ᵐ[Measure.pi μ] fun x ↦ gj (fun i ↦ x i.1) := fun j ↦ by
      let e := piSplitMeasurableEquiv X j
      let μRest := Measure.pi fun i : {k : Fin p // k ≠ j} ↦ μ i.1
      have : NeBot (ae (μ j)) := ae_neBot.mpr (coord_measure_ne_zero μ hq hθ j)
      let gj := fun y ↦ (∫ z, q θStar (e.symm (z, y)) ∂(μ j)) / ∫ z, q θ (e.symm (z, y)) ∂(μ j)
      have hgj_meas : Measurable gj := (measurable_integral_piSplit μ j
        (hq.measurable hθStar)).div (measurable_integral_piSplit μ j (hq.measurable hθ))
      have hcov_prod0 : (fun pair : X j × _ ↦ pseudoLikCondCov μ (q θ) j fθ r (e.symm pair))
          =ᵐ[(μ j).prod μRest] 0 :=
        (measurePreserving_piSplit_symm μ j).quasiMeasurePreserving.ae_eq_comp (hcov_zero_ae j)
      have hae_aa : ∀ᵐ y ∂μRest, ∀ᵐ z ∂(μ j), r (e.symm (z, y)) = gj y := by
        have hcov_rest : ∀ᵐ y ∂μRest,
            ∀ᵐ z ∂(μ j), pseudoLikCondCov μ (q θ) j fθ r (e.symm (z, y)) = 0 :=
          Measure.ae_ae_of_ae_prod
            (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hcov_prod0)
        filter_upwards [hslice_prod j, hcov_rest] with y hy_int hy_cov
        obtain ⟨z₁, hz₁⟩ := hy_cov.exists; obtain ⟨hK_int, hK_eq_cov⟩ :=
          condCov_symmetrize μ hq hθ hθStar hmarg hfθ_slice j (e.symm (z₁, y)) (hy_int z₁)
        change _ = 2 * pseudoLikCondCov μ (q θ) j fθ r (e.symm (z₁, y)) at hK_eq_cov
        rw [hz₁, mul_zero] at hK_eq_cov
        have hK_ae0 := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall (condCov_symm_nonneg μ hq hθ hθStar hmarg hΨ j (e.symm (z₁, y))))
          hK_int).mp hK_eq_cov
        obtain ⟨w₀, hw₀⟩ := (Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hK_ae0)).exists
        have hr_const : ∀ᵐ z ∂(μ j), r (e.symm (z, y)) = r (e.symm (w₀, y)) := by
          filter_upwards [hw₀] with z hz
          dsimp only [Function.comp_apply, Prod.swap, Pi.zero_apply, condCovSymmKernel] at hz
          let u₁ := Function.update (e.symm (z₁, y)) j z
          let u₂ := Function.update (e.symm (z₁, y)) j w₀
          have hc1 := (pseudoLikCondDensity_pos (hq.pos hθ) (hmarg θ hθ j u₁)).ne'
          have hc2 := (pseudoLikCondDensity_pos (hq.pos hθ) (hmarg θ hθ j u₂)).ne'
          rw [mul_assoc (pseudoLikCondDensity _ _ _ _ * _)] at hz
          have hprod0 := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hc1 hc2)
          have hr1 : 0 < r u₁ := div_pos (hq.pos hθStar _) (hq.pos hθ _)
          have hr2 : 0 < r u₂ := div_pos (hq.pos hθStar _) (hq.pos hθ _)
          have heq_upd : r u₁ = r u₂ := by
            by_contra hne_r; rcases lt_trichotomy (r u₁) (r u₂) with hlt | heq | hgt
            · exact absurd hprod0 (mul_ne_zero (sub_ne_zero.mpr (hΨ hr1 hr2 hlt).ne)
                (sub_ne_zero.mpr hlt.ne))
            · exact hne_r heq
            · exact absurd hprod0 (mul_ne_zero (sub_ne_zero.mpr (hΨ hr2 hr1 hgt).ne')
                (sub_ne_zero.mpr hgt.ne'))
          exact (congrArg r (update_piSplitMeasurableEquiv_symm j z₁ z y)).symm.trans
            (heq_upd.trans (congrArg r (update_piSplitMeasurableEquiv_symm j z₁ w₀ y)))
        have hgj_eq : gj y = r (e.symm (w₀, y)) := by
          have hae_q : (fun z ↦ q θStar (e.symm (z, y))) =ᵐ[μ j]
              fun z ↦ r (e.symm (w₀, y)) * q θ (e.symm (z, y)) :=
            hr_const.mono fun z hz ↦ (div_eq_iff (hq.pos hθ _).ne').mp hz
          have hM_ne : (∫ z, q θ (e.symm (z, y)) ∂(μ j)) ≠ 0 := by
            have heq : (fun z ↦ q θ (e.symm (z, y))) =
                fun z ↦ q θ (Function.update (e.symm (w₀, y)) j z) := by
              ext z; exact congrArg (q θ) (update_piSplitMeasurableEquiv_symm j w₀ z y).symm
            rw [heq]; exact (hmarg θ hθ j (e.symm (w₀, y))).ne'
          dsimp only [gj]
          rw [integral_congr_ae hae_q, integral_const_mul, mul_div_cancel_right₀ _ hM_ne]
        filter_upwards [hr_const] with z hz; rw [hz, hgj_eq]
      have hset_meas : MeasurableSet {pair : _ × X j | r (e.symm pair.swap) = gj pair.1} :=
        measurableSet_eq_fun (((hq.measurable hθStar).div (hq.measurable hθ)).comp
          (e.symm.measurable.comp measurable_swap)) (hgj_meas.comp measurable_fst)
      have hprod_eq' : ∀ᵐ pair ∂((μ j).prod μRest), r (e.symm pair) = gj pair.2 :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually
          ((Measure.ae_prod_iff_ae_ae hset_meas).mpr hae_aa)
      refine ⟨gj, ((measurePreserving_piSplit μ j).quasiMeasurePreserving.tendsto_ae.eventually
        hprod_eq').mono fun x hx ↦ ?_⟩
      have hx' : r (e.symm (e x)) = gj (e x).2 := hx
      rwa [MeasurableEquiv.symm_apply_apply, funext (piSplitMeasurableEquiv_snd j x)] at hx'
    obtain ⟨c, hrc⟩ := ae_eq_const_of_forall_coord_indep μ hr_indep
    have hq_mul : q θStar =ᵐ[Measure.pi μ] fun x ↦ c * q θ x :=
      hrc.mono fun x hx ↦ (div_eq_iff (hq.pos hθ x).ne').mp hx
    have hc1 : c = 1 := by
      have h1 := hq.integral_eq_one hθStar
      rwa [integral_congr_ae hq_mul, integral_const_mul, hq.integral_eq_one hθ, mul_one] at h1
    exact ((hq.ae_eq_iff hθStar hθ).mp (hq_mul.mono fun x hx ↦ by
      simpa only [hc1, one_mul] using hx)).symm
  · subst hEq; have hf_dom := hClass.1 hf
    have hprob := isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hq hθ
    have hf_int : Integrable (fun x ↦ q θ x * f x) (Measure.pi μ) :=
      integrable_mul_of_memLp_modelMeasure (hq.measurable hθ) (hq.pos hθ) hprob hf_dom.1
    have hpt : (fun x ↦ q θ x * steinOp (marginalL μ) (marginalLStar μ) pseudoLikH q θ f x) =
        fun x ↦ ∑ j : Fin p, (q θ x * pseudoLikCondExpect μ (q θ) j f x - q θ x * f x) := by
      ext x; rw [pseudoLik_steinOp_eq μ (hq.pos hθ) (hmarg θ hθ)
        (fun j ↦ hSlice _ hf_dom.2.1 j x), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
    have htower := fun j ↦
      densityExpect_pseudoLikCondExpect_eq μ (hq.measurable hθ) (hq.pos hθ) (hmarg θ hθ) j hf_int
    rw [densityExpect_def, hpt,
      integral_finset_sum' Finset.univ (fun j _ ↦ integrable_sub_pt (htower j).1 hf_int)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [integral_sub (htower j).1 hf_int,
      ← densityExpect_def, ← densityExpect_def, (htower j).2, sub_self]

/-- Specialization of Proposition `\label{prp:SteinFormContractionPseudoLikelihood}` to bounded
strictly increasing functions `Ψ : (0, ∞) → ℝ` (such as `arctan` or `t ↦ t / (1 + t)`), where
coordinatewise integrability under `q θStar` holds automatically. -/
theorem isSteinPair_marginal_of_strictMono_bounded (μ : (j : Fin p) → Measure (X j))
    [∀ j, SigmaFinite (μ j)] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → (∀ j : Fin p, X j) → ℝ} {domL : Set ((∀ j : Fin p, X j) → ℝ)}
    {domLStar : Set ((∀ j : Fin p, X j) → EuclideanSpace ℝ (Fin p))}
    (hq : IsParametricDensityModel (Measure.pi μ) Θ q)
    (hmarg : ∀ ϑ ∈ Θ, ∀ (j : Fin p) (z : ∀ k : Fin p, X k),
      0 < ∫ w, q ϑ (Function.update z j w) ∂(μ j))
    (hSlice : ∀ g ∈ domL, ∀ (j : Fin p) (x : ∀ k : Fin p, X k),
      Integrable (fun z ↦ g (Function.update x j z)) (μ j))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {Fθ : Set ((∀ j : Fin p, X j) → ℝ)}
    (hClass : IsSteinClass (Measure.pi μ) Θ q domL (marginalL μ)
      domLStar (marginalLStar μ) pseudoLikH θ Fθ)
    {Ψ : ℝ → ℝ} (hΨ : StrictMonoOn Ψ (Set.Ioi 0)) {B : ℝ} (hΨ_bdd : ∀ t : ℝ, 0 < t → |Ψ t| ≤ B)
    (hΨMem : ∀ θStar ∈ Θ, (fun x ↦ Ψ (q θStar x / q θ x)) ∈ Fθ) :
    IsSteinPair (Measure.pi μ) Θ (marginalL μ) (marginalLStar μ) pseudoLikH q θ Fθ := by
  refine isSteinPair_marginal_of_strictMono μ hq hmarg hSlice hθ hClass hΨ hΨMem
    fun θStar hθStar j ↦ ?_
  let fθ := fun z ↦ Ψ (q θStar z / q θ z); have hfθ_dom := hClass.1 (hΨMem θStar hθStar)
  have hprob := isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hq hθ
  have hfθ_qθ_int : Integrable (fun x ↦ q θ x * fθ x) (Measure.pi μ) :=
    integrable_mul_of_memLp_modelMeasure (hq.measurable hθ) (hq.pos hθ) hprob hfθ_dom.1
  have hfθ_meas : AEStronglyMeasurable fθ (Measure.pi μ) :=
    ((hq.measurable hθ).aemeasurable.inv.aestronglyMeasurable.mul
      hfθ_qθ_int.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ inv_mul_cancel_left₀ (hq.pos hθ x).ne' (fθ x))
  have hfθ_bdd : ∀ x, |fθ x| ≤ max B 0 := fun x ↦
    (hΨ_bdd _ (div_pos (hq.pos hθStar x) (hq.pos hθ x))).trans (le_max_left B 0)
  have hqStar_int := integrable_of_integral_eq_one (hq.integral_eq_one hθStar)
  have hcond_meas : AEStronglyMeasurable (pseudoLikCondExpect μ (q θ) j fθ) (Measure.pi μ) :=
    ((hq.measurable hθ).aemeasurable.inv.aestronglyMeasurable.mul
      (densityExpect_pseudoLikCondExpect_eq μ (hq.measurable hθ) (hq.pos hθ)
        (hmarg θ hθ) j hfθ_qθ_int).1.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ inv_mul_cancel_left₀ (hq.pos hθ x).ne' _)
  have hcond_bdd : ∀ x, |pseudoLikCondExpect μ (q θ) j fθ x| ≤ max B 0 := fun x ↦ by
    rw [pseudoLikCondExpect_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_le_of_eq (integral_mono
      (integrable_pseudoLikCondDensity_mul_update (hSlice _ hfθ_dom.2.1 j x)).norm
      ((integrable_pseudoLikCondDensity_update (hmarg θ hθ j x)).mul_const (max B 0)) fun z ↦ ?_)
      (by rw [integral_mul_const, integral_pseudoLikCondDensity_update (hmarg θ hθ j x), one_mul]))
    rw [norm_mul, Real.norm_of_nonneg
      (pseudoLikCondDensity_pos (hq.pos hθ) (hmarg θ hθ j _)).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfθ_bdd _)
      (pseudoLikCondDensity_pos (hq.pos hθ) (hmarg θ hθ j _)).le
  refine (hqStar_int.mul_const (2 * max B 0)).mono'
    (hqStar_int.aestronglyMeasurable.mul (hcond_meas.sub hfθ_meas))
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hq.pos hθStar x).le]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (hq.pos hθStar x).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hcond_bdd x, hfθ_bdd x]

end KernelAndSteinPair

end Papers.arxiv_2610_29510

end
