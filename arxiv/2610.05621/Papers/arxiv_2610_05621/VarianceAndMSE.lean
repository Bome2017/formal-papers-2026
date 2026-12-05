module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Felipe Quintino, "Exact
   finite-sample bias, variance, and MSE of normalized scale-invariant inequality indices under
   Gamma mixture models", arXiv:2610.05621, https://arxiv.org/abs/2610.05621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2610_05621.PopulationAndBias
public import TauCeti.Probability.Distributions.Dirichlet.Density

import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Data.Finset.Powerset
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Exact Variance and MSE of NSIIs under Gamma Mixture Models

Exact finite-sample second moment, variance, and MSE of $\widehat{I(g)}$ under finite Gamma
mixtures (`arXiv:2610.05621`, §3): overlap functional $H_q$, second moment
(`prop:second-moment`), Dirichlet mixture expansion, simplex chart form
(Remark 3.2), exact variance (`thm:variance`) and MSE (`cor:MSE`), single-Gamma specialization
(`cor:variance-gamma`), and the $m = n$ variance reduction (Remark 3.6).

## Main declarations

- `overlapOrderEmb`, `overlapSubOrderEmb`, `overlapSecondMoment`, `hqMoment`, `hqMoment_eq`:
  canonical overlap embeddings and $H_q$.
- `second_moment_nsiiEstimator_eq`, `hqMoment_eq_mixture`,
  `dirichletExpectation_overlap_eq_integral`: second moment (`prop:second-moment`), Dirichlet
  mixture form, and simplex chart integral (Remark 3.2).
- `memLp_two_nsiiEstimator`, `variance_nsiiEstimator_eq`, `nsiiEstimatorMSE_eq`: exact variance
  (`thm:variance`) and MSE (`cor:MSE`).
- `variance_nsiiEstimator_gamma_eq`, `nsiiEstimatorMSE_gamma_eq`,
  `variance_nsiiEstimator_singleGamma_eq`, `nsiiEstimatorMSE_singleGamma_eq`,
  `variance_nsiiEstimator_gamma_eq_self`, `variance_nsiiEstimator_singleGamma_eq_self`:
  single-Gamma specializations (`cor:variance-gamma`) and $m = n$ reduction (Remark 3.6).

## Source correspondence

Source: `NPRI_paper.tex` (`arXiv:2610.05621`, §3,
lines 1764--2285).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_05621

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Overlap Index Embeddings and Second-Moment Functional (`eq:Hq`) -/

/-- Canonical strictly increasing embedding `Fin m ↪o Fin n` selecting
$\{0, \ldots, q - 1\} \cup \{m, \ldots, 2m - q - 1\}$, overlapping with `Fin.castLE` on
exact cardinality `q`. -/
def overlapOrderEmb {m n q : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ if hi : (i : ℕ) < q then ⟨i.1, by omega⟩ else ⟨m + (i.1 - q), by omega⟩)
    (fun a b hab ↦ by
      have ha_lt := a.isLt; have hb_lt := b.isLt; dsimp only
      split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega))

theorem overlapOrderEmb_apply {m n q : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) (i : Fin m) :
    overlapOrderEmb hqm hdq i =
      if hi : (i : ℕ) < q then ⟨i.1, by omega⟩ else ⟨m + (i.1 - q), by omega⟩ := by rfl

@[simp]
theorem overlapOrderEmb_apply_lt {m n q : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n)
    {i : Fin m} (hi : (i : ℕ) < q) : overlapOrderEmb hqm hdq i = ⟨i.1, by omega⟩ := by
  rw [overlapOrderEmb_apply, dite_eq_left hi]

@[simp]
theorem overlapOrderEmb_apply_ge {m n q : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n)
    {i : Fin m} (hi : q ≤ (i : ℕ)) : overlapOrderEmb hqm hdq i = ⟨m + (i.1 - q), by omega⟩ := by
  rw [overlapOrderEmb_apply, dite_eq_right (Nat.not_lt.mpr hi)]

theorem mem_range_overlapOrderEmb_iff {m n q : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n)
    (x : Fin n) :
    x ∈ Set.range (overlapOrderEmb hqm hdq) ↔
      (x : ℕ) < q ∨ (m ≤ (x : ℕ) ∧ (x : ℕ) < 2 * m - q) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩; have hi := i.isLt
    by_cases hq : (i : ℕ) < q <;> [exact Or.inl (by simp [hq]);
      exact Or.inr (by simp [Nat.not_lt.mp hq]; omega)]
  · rintro (hxq | ⟨hmx, hx2⟩) <;>
      [exact ⟨⟨x.1, by omega⟩, Fin.ext (by simp [hxq])⟩;
       exact ⟨⟨q + (x.1 - m), by omega⟩, Fin.ext (by simp; omega)⟩]

theorem mem_image_overlapOrderEmb_iff {m n q : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n)
    (x : Fin n) :
    x ∈ Finset.univ.image (overlapOrderEmb hqm hdq) ↔
      (x : ℕ) < q ∨ (m ≤ (x : ℕ) ∧ (x : ℕ) < 2 * m - q) := by
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range] using
    mem_range_overlapOrderEmb_iff hqm hdq x

theorem card_image_castLE_inter_overlapOrderEmb {m n q : ℕ} (hmn : m ≤ n) (hqm : q ≤ m)
    (hdq : 2 * m - q ≤ n) :
    (Finset.univ.image (Fin.castLE hmn) ∩ Finset.univ.image (overlapOrderEmb hqm hdq)).card =
      q := by
  have hinter : Finset.univ.image (Fin.castLE hmn) ∩ Finset.univ.image (overlapOrderEmb hqm hdq) =
      Finset.univ.image (Fin.castLE (hqm.trans hmn) : Fin q → Fin n) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      mem_image_overlapOrderEmb_iff hqm hdq]
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨⟨⟨j.1, by omega⟩, hj⟩, Or.inl (hj ▸ j.isLt)⟩⟩
    rintro ⟨⟨i, rfl⟩, hq | ⟨hm, _⟩⟩
    · exact ⟨⟨i.1, hq⟩, Fin.ext rfl⟩
    · exfalso; have := i.isLt; simp at hm; omega
  rw [hinter, Finset.card_image_of_injective _ (Fin.castLE_injective (hqm.trans hmn)),
    Finset.card_univ, Fintype.card_fin]

/-- Subvector overlap embedding `Fin m ↪o Fin (2 * m - q)` corresponding to the target space
`Fin d_q` of `\label{eq:Hq-mixture}`. -/
def overlapSubOrderEmb {m q : ℕ} (hqm : q ≤ m) : Fin m ↪o Fin (2 * m - q) :=
  overlapOrderEmb hqm le_rfl

theorem overlapSubOrderEmb_def {m q : ℕ} (hqm : q ≤ m) :
    overlapSubOrderEmb hqm = overlapOrderEmb hqm le_rfl := by rfl

@[simp]
theorem overlapSubOrderEmb_apply_lt {m q : ℕ} (hqm : q ≤ m) {i : Fin m} (hi : (i : ℕ) < q) :
    overlapSubOrderEmb hqm i = ⟨i.1, by omega⟩ :=
  overlapOrderEmb_apply_lt hqm le_rfl hi

@[simp]
theorem overlapSubOrderEmb_apply_ge {m q : ℕ} (hqm : q ≤ m) {i : Fin m} (hi : q ≤ (i : ℕ)) :
    overlapSubOrderEmb hqm i = ⟨m + (i.1 - q), by omega⟩ :=
  overlapOrderEmb_apply_ge hqm le_rfl hi

theorem castLE_comp_overlapSubOrderEmb {m n q : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) :
    Fin.castLE hdq ∘ overlapSubOrderEmb hqm = overlapOrderEmb hqm hdq := by
  funext i; ext; by_cases hi : (i : ℕ) < q <;> [simp [hi]; simp [Nat.not_lt.mp hi]]

theorem castLE_overlapSubOrderEmb {m n q : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) (i : Fin m) :
    Fin.castLE hdq (overlapSubOrderEmb hqm i) = overlapOrderEmb hqm hdq i :=
  congrFun (castLE_comp_overlapSubOrderEmb hqm hdq) i

/-- Overlap second-moment functional
$\mathbb{E}[g(U_1^*,\ldots,U_m^*) g(U_1^*,\ldots,U_q^*,U_{m+1}^*,\ldots,U_{2m-q}^*)]$
evaluated on an arbitrary sample `X` under `P`. -/
noncomputable def overlapSecondMoment {m n q : ℕ} (g : (Fin m → ℝ) → ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (X : Fin n → Ω → ℝ)
    (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) : ℝ :=
  ∫ ω, g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (Fin.castLE (by omega) i)) *
    g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (overlapOrderEmb hqm hdq i)) ∂P

theorem overlapSecondMoment_def {m n q : ℕ} (g : (Fin m → ℝ) → ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (X : Fin n → Ω → ℝ)
    (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) :
    overlapSecondMoment g P X hqm hdq =
      ∫ ω, g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp
        (Fin.castLE (by omega) i)) *
        g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp
          (overlapOrderEmb hqm hdq i)) ∂P := by rfl

/-- Canonical overlap second moment $H_q$, defined on the canonical latent
Gamma mixture sample with unit rate $\lambda = 1$ (since $(X_1/S, \ldots, X_n/S)$ is
scale-invariant in $\lambda$). -/
noncomputable def hqMoment {m ℓ : ℕ} (g : (Fin m → ℝ) → ℝ)
    (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ) (n q : ℕ)
    (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) : ℝ :=
  overlapSecondMoment g (canonicalLatentSampleMeasure n π α 1) (fun i ω ↦ (ω i).2) hqm hdq

theorem hqMoment_def {m ℓ : ℕ} (g : (Fin m → ℝ) → ℝ)
    (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ) (n q : ℕ)
    (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) :
    hqMoment g π α n q hqm hdq =
      overlapSecondMoment g (canonicalLatentSampleMeasure n π α 1)
        (fun i ω ↦ (ω i).2) hqm hdq := by rfl

/-- Unfolded formula for `hqMoment` matching `\label{eq:Hq}`. -/
theorem hqMoment_eq {m ℓ : ℕ} (g : (Fin m → ℝ) → ℝ)
    (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ) (n q : ℕ)
    (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) :
    hqMoment g π α n q hqm hdq =
      ∫ ω, g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ (ω r).2)).ofLp
        (Fin.castLE (by omega) i)) *
        g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ (ω r).2)).ofLp
          (overlapOrderEmb hqm hdq i)) ∂canonicalLatentSampleMeasure n π α 1 := by rfl

private lemma measurable_g_dirichletNormalize_comp {m n : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : Measurable g) (e : Fin m → Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ g (fun i : Fin m ↦ (dirichletNormalize x).ofLp (e i))) :=
  hg.comp (Measurable.of_eval fun i ↦ ((continuous_apply (e i)).comp
    (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable.comp measurable_dirichletNormalize)

private lemma gammaMixtureMeasure_eq_map_one {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ))
    (α : Fin ℓ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    gammaMixtureMeasure π α lam = (gammaMixtureMeasure π α 1).map (lam⁻¹ * ·) := by
  ext s hs; rw [Measure.map_apply (measurable_const_mul lam⁻¹) hs]
  simp_rw [gammaMixtureMeasure_def, finiteMixtureMeasure_def, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmap := TauCeti.Probability.gammaMeasure_map_const_mul (a := α r) (r := (1 : ℝ))
    (inv_pos.mpr hlam)
  rw [div_inv_eq_mul, one_mul] at hmap
  rw [← hmap, Measure.map_apply (measurable_const_mul lam⁻¹) hs]

/-- By scale invariance of $(X_1/S, \ldots, X_n/S)$, `overlapSecondMoment` for any Gamma mixture
sample `(π, α, lam)` equals the canonical rate-free `hqMoment`. -/
theorem overlapSecondMoment_eq_hqMoment {m n q ℓ : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n)
    {g : (Fin m → ℝ) → ℝ} (hg : Measurable g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    overlapSecondMoment g P X hqm hdq = hqMoment g π α n q hqm hdq := by
  let ψ : (Fin n → ℝ) → ℝ := fun x ↦
    g (fun i : Fin m ↦ (dirichletNormalize x).ofLp (Fin.castLE (by omega) i)) *
      g (fun i : Fin m ↦ (dirichletNormalize x).ofLp (overlapOrderEmb hqm hdq i))
  have hψ_meas : Measurable ψ :=
    (measurable_g_dirichletNormalize_comp hg _).mul (measurable_g_dirichletNormalize_comp hg _)
  have hθ₁ : IsGammaMixtureParams π α 1 := ⟨hθ.weights_pos, hθ.alpha_pos, one_pos⟩
  have _ := isProbabilityMeasure_canonicalLatentSampleMeasure n hθ₁
  have hX₁ := (isLatentGammaMixtureSample_canonical n hθ₁).isGammaMixtureSample
  have _ := isProbabilityMeasure_gammaMixtureMeasure hθ₁
  have _ := isProbabilityMeasure_gammaMixtureMeasure hθ
  have hmul : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ lam⁻¹ * x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hscale : (canonicalLatentSampleMeasure n π α 1).map
      (fun (ω : Fin n → Fin ℓ × ℝ) (i : Fin n) ↦ lam⁻¹ * (ω i).2) =
      Measure.pi (fun _ : Fin n ↦ gammaMixtureMeasure π α lam) := by
    rw [show (fun (ω : Fin n → Fin ℓ × ℝ) (i : Fin n) ↦ lam⁻¹ * (ω i).2) =
        (fun (x : Fin n → ℝ) (i : Fin n) ↦ lam⁻¹ * x i) ∘
          (fun (ω : Fin n → Fin ℓ × ℝ) (i : Fin n) ↦ (ω i).2) from rfl,
      ← Measure.map_map hmul (measurable_pi_iff.mpr hX₁.measurable_X), (hX₁.hasLaw_pi hθ₁).map_eq,
      Measure.pi_map_pi (fun _ : Fin n ↦ (measurable_const_mul lam⁻¹).aemeasurable)]
    congr 1; funext _; exact (gammaMixtureMeasure_eq_map_one π α hθ.lam_pos).symm
  rw [overlapSecondMoment_def, ← integral_map (measurable_pi_iff.mpr hX.measurable_X).aemeasurable
    hψ_meas.aestronglyMeasurable, (hX.hasLaw_pi hθ).map_eq, ← hscale]
  change ∫ x, ψ x ∂((canonicalLatentSampleMeasure n π α 1).map
      fun (ω : Fin n → Fin ℓ × ℝ) (i : Fin n) ↦ lam⁻¹ * (ω i).2) = _
  have hmeas_lX : Measurable (fun (ω : Fin n → Fin ℓ × ℝ) (i : Fin n) ↦ lam⁻¹ * (ω i).2) :=
    hmul.comp (measurable_pi_iff.mpr hX₁.measurable_X)
  rw [integral_map hmeas_lX.aemeasurable hψ_meas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [ψ]; rw [dirichletNormalize_const_mul (inv_ne_zero hθ.lam_pos.ne')]

/-! ### 2. Combinatorial Second Moment (`prop:second-moment`) -/

private def partEquiv {n : ℕ} (A B : Finset (Fin n)) :
    Fin n ≃ (↥(A ∩ B) ⊕ ↥(A \ B)) ⊕ (↥(B \ A) ⊕ ↥((A ∪ B)ᶜ)) where
  toFun x := if hA : x ∈ A then
      if hB : x ∈ B then Sum.inl (Sum.inl ⟨x, Finset.mem_inter.mpr ⟨hA, hB⟩⟩)
      else Sum.inl (Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨hA, hB⟩⟩)
    else if hB : x ∈ B then Sum.inr (Sum.inl ⟨x, Finset.mem_sdiff.mpr ⟨hB, hA⟩⟩)
    else Sum.inr (Sum.inr ⟨x, by simp [hA, hB]⟩)
  invFun | Sum.inl (Sum.inl y) | Sum.inl (Sum.inr y)
         | Sum.inr (Sum.inl y) | Sum.inr (Sum.inr y) => y.1
  left_inv x := by by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
  right_inv s := by
    rcases s with (⟨y, hy⟩ | ⟨y, hy⟩) | (⟨y, hy⟩ | ⟨y, hy⟩) <;>
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union,
        not_or] at hy <;> simp [hy.1, hy.2]

private lemma exists_perm_of_pair_card_eq {n : ℕ} {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hA : A₁.card = A₂.card) (hB : B₁.card = B₂.card)
    (hAB : (A₁ ∩ B₁).card = (A₂ ∩ B₂).card) :
    ∃ σ : Equiv.Perm (Fin n), (∀ x ∈ A₁, σ x ∈ A₂) ∧ (∀ x ∈ B₁, σ x ∈ B₂) := by
  have hc10 : (A₁ \ B₁).card = (A₂ \ B₂).card := by
    have := Finset.card_sdiff_add_card_inter A₁ B₁
    have := Finset.card_sdiff_add_card_inter A₂ B₂; omega
  have hc01 : (B₁ \ A₁).card = (B₂ \ A₂).card := by
    have h1 := Finset.card_sdiff_add_card_inter B₁ A₁
    have h2 := Finset.card_sdiff_add_card_inter B₂ A₂; rw [Finset.inter_comm] at h1 h2; omega
  have hc00 : ((A₁ ∪ B₁)ᶜ).card = ((A₂ ∪ B₂)ᶜ).card := by
    have := Finset.card_union_add_card_inter A₁ B₁
    have := Finset.card_union_add_card_inter A₂ B₂
    simp only [Finset.card_compl, Fintype.card_fin]; omega
  let e₁₂ := Finset.equivOfCardEq hAB; let e₁₀ := Finset.equivOfCardEq hc10
  let e₀₁ := Finset.equivOfCardEq hc01
  let σ : Equiv.Perm (Fin n) := (partEquiv A₁ B₁).trans ((Equiv.sumCongr (Equiv.sumCongr e₁₂ e₁₀)
    (Equiv.sumCongr e₀₁ (Finset.equivOfCardEq hc00))).trans (partEquiv A₂ B₂).symm)
  refine ⟨σ, fun x hxA ↦ ?_, fun x hxB ↦ ?_⟩ <;>
    [by_cases hxB : x ∈ B₁; by_cases hxA : x ∈ A₁] <;>
    simp only [σ, Equiv.trans_apply, partEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, hxA, hxB, ↓reduceDIte]
  · exact (Finset.mem_inter.mp (e₁₂ ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩).2).1
  · exact (Finset.mem_sdiff.mp (e₁₀ ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxB⟩⟩).2).1
  · exact (Finset.mem_inter.mp (e₁₂ ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩).2).2
  · exact (Finset.mem_sdiff.mp (e₀₁ ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩).2).1

private lemma exists_perm_of_embedding_range {m n : ℕ} (σ : Equiv.Perm (Fin n))
    {f e : Fin m → Fin n} (hf : Function.Injective f) (h : ∀ i, σ (f i) ∈ Set.range e) :
    ∃ τ : Equiv.Perm (Fin m), ∀ i, e (τ i) = σ (f i) := by
  let g : Fin m → Fin m := fun i ↦ Classical.choose (h i)
  have hg : ∀ i, e (g i) = σ (f i) := fun i ↦ Classical.choose_spec (h i)
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun i j hij ↦ hf (σ.injective (by rw [← hg i, ← hg j, hij])), rfl⟩), hg⟩

private lemma card_filter_orderEmb_inter_eq {m n q : ℕ} (hqm : q ≤ m) (e₁ : Fin m ↪o Fin n) :
    (Finset.univ.filter fun e₂ : Fin m ↪o Fin n ↦
        (Finset.univ.image e₁ ∩ Finset.univ.image e₂).card = q).card =
      m.choose q * (n - m).choose (m - q) := by
  have hc : ∀ e : Fin m ↪o Fin n, (Finset.univ.image e).card = m := fun e ↦ by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have hbij : (Finset.univ.filter fun e₂ : Fin m ↪o Fin n ↦
        (Finset.univ.image e₁ ∩ Finset.univ.image e₂).card = q).card =
      ((Finset.univ.powersetCard m).filter fun B ↦ (B ∩ Finset.univ.image e₁).card = q).card :=
    Finset.card_bij (fun e₂ _ ↦ Finset.univ.image e₂)
      (fun e₂ he₂ ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hc e₂⟩, by simpa [Finset.inter_comm] using he₂⟩)
      (fun e₂ _ e₂' _ hEq ↦ (Finset.orderEmbOfFin_unique' (hc e₂') fun i ↦
          hEq ▸ Finset.mem_image_of_mem e₂ (Finset.mem_univ i)).trans
        (Finset.orderEmbOfFin_unique' (hc e₂') fun i ↦
          Finset.mem_image_of_mem e₂' (Finset.mem_univ i)).symm)
      (fun B hB ↦ by
        obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
        have himg : Finset.univ.image (B.orderEmbOfFin (Finset.mem_powersetCard.mp hB1).2) = B :=
          by rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
            Finset.range_orderEmbOfFin]
        exact ⟨B.orderEmbOfFin _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [himg, Finset.inter_comm]; exact hB2⟩, himg⟩)
  rw [hbij, Finset.card_filter_powersetCard_card_inter Finset.univ _ hqm, Finset.univ_inter,
    hc e₁, Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl, Fintype.card_fin,
    hc e₁]

private lemma map_pi_comp_perm {n ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) (σ : Equiv.Perm (Fin n)) :
    P.map (fun ω (r : Fin n) ↦ X (σ r) ω) = P.map (fun ω (r : Fin n) ↦ X r ω) := by
  have _ := isProbabilityMeasure_gammaMixtureMeasure hθ
  have hm : Measurable (fun (x : Fin n → ℝ) (r : Fin n) ↦ x (σ r)) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (σ r)
  rw [show (fun ω (r : Fin n) ↦ X (σ r) ω) = (fun x r ↦ x (σ r)) ∘ (fun ω r ↦ X r ω) from rfl,
    ← Measure.map_map hm (measurable_pi_iff.mpr hX.measurable_X), (hX.hasLaw_pi hθ).map_eq]
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun x : Fin n → ℝ ↦ fun r ↦ x (σ r)) ⁻¹' Set.pi univ s =
        Set.pi univ (fun r ↦ s (σ.symm r)) by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h r ↦ by simpa using h (σ.symm r), fun h r ↦ by simpa using h (σ r)⟩,
    Measure.pi_pi]
  exact Fintype.prod_equiv σ.symm (fun r ↦ gammaMixtureMeasure π α lam (s (σ.symm r)))
    (fun r ↦ gammaMixtureMeasure π α lam (s r)) fun _ ↦ rfl

private lemma ae_posOrthant_gammaMixtureSample {n ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) :
    ∀ᵐ ω ∂P, (fun i : Fin n ↦ X i ω) ∈ posOrthant n := by
  simp_rw [mem_posOrthant_iff, ae_all_iff]
  exact fun i ↦ (ae_map_iff (hX.hasLaw_X i).aemeasurable measurableSet_Ioi).mp
    ((hX.hasLaw_X i).map_eq.symm ▸ ae_pos_gammaMixtureMeasure π α lam)

private lemma dirichletNormalize_mem_posOrthant {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) : (dirichletNormalize x).ofLp ∈ posOrthant n :=
  mem_posOrthant_iff.mpr fun r ↦ by
    rw [dirichletNormalize_apply]
    exact div_pos ((mem_posOrthant_iff.mp hx) r) (sum_pos_of_mem_posOrthant hn hx)

private lemma norm_nsii_prod_le {m k : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {v : Fin k → ℝ} (hv : v ∈ posOrthant k) (hsum : ∑ r : Fin k, v r = 1)
    {e₁ e₂ : Fin m → Fin k} (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) :
    ‖g (fun i ↦ v (e₁ i)) * g (fun i ↦ v (e₂ i))‖ ≤ (nsiiConst g) ^ 2 := by
  have hle : ∀ {e : Fin m → Fin k}, Function.Injective e →
      0 ≤ g (fun i ↦ v (e i)) ∧ g (fun i ↦ v (e i)) ≤ nsiiConst g := fun {e} he ↦ by
    have hv' := mem_posOrthant_iff.mp hv
    have hp : (fun i : Fin m ↦ v (e i)) ∈ posOrthant m := mem_posOrthant_iff.mpr fun i ↦ hv' (e i)
    refine ⟨hg.nonneg_on hp, (hg.le_nsiiConst_mul_sum hp).trans ?_⟩
    have h1 : ∑ i : Fin m, v (e i) ≤ 1 := by
      rw [← hsum, ← Finset.sum_image (fun _ _ _ _ h ↦ he h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ (hv' r).le
    simpa using mul_le_mul_of_nonneg_left h1 hg.nsiiConst_pos.le
  obtain ⟨h0₁, h1₁⟩ := hle he₁; obtain ⟨h0₂, h1₂⟩ := hle he₂
  rw [Real.norm_of_nonneg (mul_nonneg h0₁ h0₂), sq]
  exact mul_le_mul h1₁ h1₂ h0₂ hg.nsiiConst_pos.le

private lemma integrable_overlap_sample {m n ℓ : ℕ} (hn : 1 ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) {e₁ e₂ : Fin m → Fin n}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) :
    Integrable (fun ω ↦
      g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (e₁ i)) *
      g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (e₂ i))) P := by
  have hm := ((measurable_g_dirichletNormalize_comp hg.measurable e₁).mul
    (measurable_g_dirichletNormalize_comp hg.measurable e₂)).comp
    (measurable_pi_iff.mpr hX.measurable_X)
  refine (integrable_const ((nsiiConst g) ^ 2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_posOrthant_gammaMixtureSample hX] with ω hω
  exact norm_nsii_prod_le hg (dirichletNormalize_mem_posOrthant hn hω)
    (sum_dirichletNormalize (sum_pos_of_mem_posOrthant hn hω).ne') he₁ he₂

private lemma integrable_overlap_dirichlet {m k : ℕ} (hk : 1 ≤ k) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {b : Fin k → ℝ} (hb : ∀ i, 0 < b i) {e₁ e₂ : Fin m → Fin k}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) :
    Integrable (fun v : EuclideanSpace ℝ (Fin k) ↦
      g (fun i : Fin m ↦ v.ofLp (e₁ i)) * g (fun i : Fin m ↦ v.ofLp (e₂ i)))
      (dirichletMeasure b) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have _ := isProbabilityMeasure_dirichletMeasure hb
  have hc : ∀ e : Fin m → Fin k,
      Measurable (fun v : EuclideanSpace ℝ (Fin k) ↦ g (fun i : Fin m ↦ v.ofLp (e i))) :=
    fun e ↦ hg.measurable.comp (Measurable.of_eval fun i ↦
      ((continuous_apply (e i)).comp (EuclideanSpace.equiv (Fin k) ℝ).continuous).measurable)
  refine (integrable_const ((nsiiConst g) ^ 2)).mono'
    ((hc e₁).mul (hc e₂)).aestronglyMeasurable ?_
  filter_upwards [ae_posOrthant_dirichletMeasure b,
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := b)] with v hv hsum
  exact norm_nsii_prod_le hg hv hsum he₁ he₂

private lemma integral_prod_orderEmb_eq_hqMoment {m n q ℓ : ℕ} (hmn : m ≤ n)
    (hqm : q ≤ m) (hdq : 2 * m - q ≤ n) {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X)
    (e₁ e₂ : Fin m ↪o Fin n)
    (hq : (Finset.univ.image e₁ ∩ Finset.univ.image e₂).card = q) :
    ∫ ω, g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (e₁ i)) *
        g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (e₂ i)) ∂P =
      hqMoment g π α n q hqm hdq := by
  have hn : 1 ≤ n := hg.m_pos.trans hmn
  have hc : ∀ e : Fin m ↪o Fin n, (Finset.univ.image e).card = m := fun e ↦ by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨σ, hσA, hσB⟩ := exists_perm_of_pair_card_eq
    ((hc (Fin.castLEOrderEmb hmn)).trans (hc e₁).symm)
    ((hc (overlapOrderEmb hqm hdq)).trans (hc e₂).symm)
    ((card_image_castLE_inter_overlapOrderEmb hmn hqm hdq).trans hq.symm)
  obtain ⟨τ₁, hτ₁⟩ := exists_perm_of_embedding_range σ (Fin.castLE_injective hmn) fun i ↦ by
    simpa using hσA (Fin.castLE hmn i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨τ₂, hτ₂⟩ := exists_perm_of_embedding_range σ (overlapOrderEmb hqm hdq).injective
    fun i ↦ by
      simpa using hσB (overlapOrderEmb hqm hdq i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let φ : (Fin n → ℝ) → ℝ := fun x ↦
    g (fun i : Fin m ↦ (dirichletNormalize x).ofLp (Fin.castLE (by omega) i)) *
      g (fun i : Fin m ↦ (dirichletNormalize x).ofLp (overlapOrderEmb hqm hdq i))
  have hφ_meas : Measurable φ :=
    (measurable_g_dirichletNormalize_comp hg.measurable _).mul
      (measurable_g_dirichletNormalize_comp hg.measurable _)
  have h_ae : (fun ω ↦ g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (e₁ i)) *
      g (fun i : Fin m ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (e₂ i))) =ᵐ[P]
      fun ω ↦ φ (fun r ↦ X (σ r) ω) := by
    filter_upwards [ae_posOrthant_gammaMixtureSample hX] with ω hω
    have hstep : ∀ (e : Fin m ↪o Fin n) (f : Fin m → Fin n) (τ : Equiv.Perm (Fin m)),
        (∀ i, e (τ i) = σ (f i)) →
        g (fun i ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (e i)) =
          g (fun i ↦ (dirichletNormalize (fun r ↦ X (σ r) ω)).ofLp (f i)) := fun e f τ hτ ↦ by
      have hp : (fun i ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp (e i)) ∈ posOrthant m :=
        mem_posOrthant_iff.mpr fun i ↦
          mem_posOrthant_iff.mp (dirichletNormalize_mem_posOrthant hn hω) (e i)
      rw [← hg.symm_on τ hp]
      refine congrArg g (funext fun i ↦ ?_)
      change (dirichletNormalize (fun r ↦ X r ω)).ofLp (e (τ i)) =
        (dirichletNormalize (fun r ↦ X (σ r) ω)).ofLp (f i)
      rw [hτ i, dirichletNormalize_apply, dirichletNormalize_apply]
      congr 1; exact (Fintype.sum_equiv σ (fun r ↦ X (σ r) ω) (fun r ↦ X r ω) fun _ ↦ rfl).symm
    rw [hstep e₁ (Fin.castLE (by omega)) τ₁ hτ₁, hstep e₂ (overlapOrderEmb hqm hdq) τ₂ hτ₂]
  have hXσ : Measurable (fun ω (r : Fin n) ↦ X (σ r) ω) :=
    measurable_pi_iff.mpr fun r ↦ hX.measurable_X (σ r)
  rw [integral_congr_ae h_ae, ← integral_map hXσ.aemeasurable hφ_meas.aestronglyMeasurable,
    map_pi_comp_perm hθ hX σ, integral_map (measurable_pi_iff.mpr hX.measurable_X).aemeasurable
      hφ_meas.aestronglyMeasurable]
  exact overlapSecondMoment_eq_hqMoment hqm hdq hg.measurable hθ hX

/-- **Proposition (`prop:second-moment`)**: Exact finite-sample second moment of $\widehat{I(g)}$
under an i.i.d. Gamma mixture sample of size $n \ge m$:
$\mathbb{E}[\widehat{I(g)}^2] = \frac{n^2}{m^2 C_g^2 \binom{n}{m}} \sum_{q=q_0}^m
\binom{m}{q}\binom{n-m}{m-q} H_q$. -/
theorem second_moment_nsiiEstimator_eq {m n ℓ : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    ∫ ω, (nsiiEstimator g (fun i ↦ X i ω)) ^ 2 ∂P =
      ((n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * nsiiConst g ^ 2 * (n.choose m : ℝ))) *
        ∑ q ∈ (Finset.Icc (2 * m - n) m).attach,
          ((m.choose q.1 : ℝ) * ((n - m).choose (m - q.1) : ℝ)) *
            hqMoment g π α n q.1 (Finset.mem_Icc.mp q.2).2
              (by have := (Finset.mem_Icc.mp q.2).1; omega) := by
  have hn : 1 ≤ n := hg.m_pos.trans hmn
  let U : Ω → Fin n → ℝ := fun ω ↦ (dirichletNormalize (fun r ↦ X r ω)).ofLp
  have h_sq_ae : (fun ω ↦ (nsiiEstimator g (fun i ↦ X i ω)) ^ 2) =ᵐ[P] fun ω ↦
      ((n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * nsiiConst g ^ 2)) * ((n.choose m : ℝ) ^ 2)⁻¹ *
        ∑ e₁ : Fin m ↪o Fin n, ∑ e₂ : Fin m ↪o Fin n, g (U ω ∘ e₁) * g (U ω ∘ e₂) := by
    filter_upwards [ae_posOrthant_gammaMixtureSample hX] with ω hω
    rw [nsiiEstimator_eq_uStat_dirichletNormalize hn hg hω, uStat_eq_sum_orderEmbedding,
      mul_pow, mul_pow, inv_pow, sq (∑ e : Fin m ↪o Fin n, _), Finset.sum_mul_sum]
    dsimp only [U]; ring
  have hterm : ∀ e₁ e₂ : Fin m ↪o Fin n, Integrable (fun ω ↦ g (U ω ∘ e₁) * g (U ω ∘ e₂)) P :=
    fun e₁ e₂ ↦ integrable_overlap_sample hn hg hX e₁.injective e₂.injective
  rw [integral_congr_ae h_sq_ae, integral_const_mul,
    integral_finsetSum _ fun e₁ _ ↦ integrable_finsetSum _ fun e₂ _ ↦ hterm e₁ e₂]
  simp_rw [integral_finsetSum _ fun e₂ _ ↦ hterm _ e₂]
  let F : (Fin m ↪o Fin n) → (Fin m ↪o Fin n) → ℝ := fun e₁ e₂ ↦
    ∫ ω, g (U ω ∘ e₁) * g (U ω ∘ e₂) ∂P
  have hpart : ∀ e₁ : Fin m ↪o Fin n, ∑ e₂ : Fin m ↪o Fin n, F e₁ e₂ =
      ∑ q ∈ (Finset.Icc (2 * m - n) m).attach, ∑ e₂ ∈ Finset.univ.filter
        (fun e₂ : Fin m ↪o Fin n ↦ (Finset.univ.image e₁ ∩ Finset.univ.image e₂).card = q.1),
        F e₁ e₂ := fun e₁ ↦ by
    rw [Finset.sum_attach (Finset.Icc (2 * m - n) m) (fun q ↦ ∑ e₂ ∈ Finset.univ.filter
      (fun e₂ : Fin m ↪o Fin n ↦ (Finset.univ.image e₁ ∩ Finset.univ.image e₂).card = q),
      F e₁ e₂)]
    symm; refine Finset.sum_fiberwise_of_maps_to (fun e₂ _ ↦ Finset.mem_Icc.mpr ?_) (F e₁)
    have hc : ∀ e : Fin m ↪o Fin n, (Finset.univ.image e).card = m := fun e ↦ by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    have := (Finset.card_le_card
      (Finset.inter_subset_left (s₂ := Finset.univ.image e₂))).trans_eq (hc e₁)
    have := (Finset.card_le_univ (Finset.univ.image e₁ ∪ Finset.univ.image e₂)).trans_eq
      (Fintype.card_fin n)
    have := Finset.card_union_add_card_inter (Finset.univ.image e₁) (Finset.univ.image e₂)
    rw [hc e₁, hc e₂] at *; omega
  have hsum_part : ∑ e₁ : Fin m ↪o Fin n, ∑ e₂ : Fin m ↪o Fin n, F e₁ e₂ = (n.choose m : ℝ) *
      ∑ q ∈ (Finset.Icc (2 * m - n) m).attach,
        ((m.choose q.1 : ℝ) * ((n - m).choose (m - q.1) : ℝ)) *
          hqMoment g π α n q.1 (Finset.mem_Icc.mp q.2).2
            (by have := (Finset.mem_Icc.mp q.2).1; omega) := by
    simp_rw [hpart]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hqm : q.1 ≤ m := (Finset.mem_Icc.mp q.2).2
    have hdq : 2 * m - q.1 ≤ n := by have := (Finset.mem_Icc.mp q.2).1; omega
    have hinner : ∀ e₁ : Fin m ↪o Fin n, ∑ e₂ ∈ Finset.univ.filter (fun e₂ : Fin m ↪o Fin n ↦
        (Finset.univ.image e₁ ∩ Finset.univ.image e₂).card = q.1), F e₁ e₂ =
        ((m.choose q.1 : ℝ) * ((n - m).choose (m - q.1) : ℝ)) *
          hqMoment g π α n q.1 hqm hdq := fun e₁ ↦ by
      dsimp only [F, U, Function.comp_def]
      rw [Finset.sum_congr rfl fun e₂ he₂ ↦ integral_prod_orderEmb_eq_hqMoment hmn hqm hdq hg hθ
          hX e₁ e₂ (Finset.mem_filter.mp he₂).2,
        Finset.sum_const, card_filter_orderEmb_inter_eq hqm e₁, nsmul_eq_mul]
      push_cast; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ,
      ProbabilityTheory.card_orderEmbedding_fin m n, nsmul_eq_mul]
  change ((n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * nsiiConst g ^ 2)) * ((n.choose m : ℝ) ^ 2)⁻¹ *
      ∑ e₁ : Fin m ↪o Fin n, ∑ e₂ : Fin m ↪o Fin n, F e₁ e₂ = _
  rw [hsum_part]; field_simp [(Nat.cast_pos.mpr (Nat.choose_pos hmn)).ne']

/-! ### 3. Dirichlet Mixture Representation of $H_q$ (`eq:Hq-mixture`) and Simplex Chart -/

/-- **Equation**: Dirichlet mixture formula for $H_q$. -/
theorem hqMoment_eq_mixture {m n q ℓ : ℕ} (hqm : q ≤ m) (hdq : 2 * m - q ≤ n)
    {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} (hπ : ∀ r : Fin ℓ, 0 < π.weights r) (hα : ∀ r : Fin ℓ, 0 < α r) :
    hqMoment g π α n q hqm hdq =
      ∑ j₁ : Fin (2 * m - q) → Fin ℓ, (∏ i : Fin (2 * m - q), (π.weights (j₁ i) : ℝ)) *
        (∑ i : Fin (2 * m - q), α (j₁ i)) * ((∑ i : Fin (2 * m - q), α (j₁ i)) + 1) *
        dirichletExpectation (α ∘ j₁) (fun v ↦
          g (fun i : Fin m ↦ v (Fin.castLE (by omega) i)) *
          g (fun i : Fin m ↦ v (overlapSubOrderEmb hqm i))) *
        ∑ j₂ : Fin (n - (2 * m - q)) → Fin ℓ,
          (∏ i : Fin (n - (2 * m - q)), (π.weights (j₂ i) : ℝ)) /
            (((∑ i : Fin (2 * m - q), α (j₁ i)) + ∑ i : Fin (n - (2 * m - q)), α (j₂ i)) *
              ((∑ i : Fin (2 * m - q), α (j₁ i)) +
                ∑ i : Fin (n - (2 * m - q)), α (j₂ i) + 1)) := by
  have hm_dq : m ≤ 2 * m - q := by omega
  have hdq_pos : 1 ≤ 2 * m - q := hg.m_pos.trans hm_dq
  have hn_pos : 1 ≤ n := hdq_pos.trans hdq
  have hθ₁ : IsGammaMixtureParams π α 1 := ⟨hπ, hα, one_pos⟩
  let P₁ := canonicalLatentSampleMeasure n π α 1
  let Y₁ : Fin n → (Fin n → Fin ℓ × ℝ) → Fin ℓ := fun i ω ↦ (ω i).1
  let X₁ : Fin n → (Fin n → Fin ℓ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have _ : IsProbabilityMeasure P₁ := isProbabilityMeasure_canonicalLatentSampleMeasure n hθ₁
  have hYX₁ := isLatentGammaMixtureSample_canonical n hθ₁
  let fn : (Fin n → ℝ) → ℝ := fun x ↦
    g (fun i : Fin m ↦ (dirichletNormalize x).ofLp (Fin.castLE (by omega) i)) *
      g (fun i : Fin m ↦ (dirichletNormalize x).ofLp (overlapOrderEmb hqm hdq i))
  let fdq : (Fin (2 * m - q) → ℝ) → ℝ := fun v ↦
    g (fun i : Fin m ↦ v (Fin.castLE hm_dq i)) * g (fun i : Fin m ↦ v (overlapSubOrderEmb hqm i))
  have hfdq_meas : Measurable fdq :=
    (hg.measurable.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).mul
      (hg.measurable.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  have hfdq_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃v : Fin (2 * m - q) → ℝ⦄,
      v ∈ posOrthant (2 * m - q) → fdq (c • v) = c ^ 2 * fdq v := fun c hc v hv ↦ by
    have hv' := mem_posOrthant_iff.mp hv
    change g (c • fun i ↦ v (Fin.castLE hm_dq i)) *
        g (c • fun i ↦ v (overlapSubOrderEmb hqm i)) = c ^ 2 * fdq v
    rw [hg.homog_on hc (mem_posOrthant_iff.mpr fun i ↦ hv' (Fin.castLE hm_dq i)),
      hg.homog_on hc (mem_posOrthant_iff.mpr fun i ↦ hv' (overlapSubOrderEmb hqm i))]
    dsimp only [fdq]; ring
  rw [hqMoment_eq, integral_latentGammaMixture_eq_sum hθ₁ hYX₁ (φ := fn)
    (integrable_overlap_sample hn_pos hg hYX₁.isGammaMixtureSample
      (Fin.castLE_injective (by omega : m ≤ n)) (overlapOrderEmb hqm hdq).injective)]
  have hcond_eval : ∀ j : Fin n → Fin ℓ,
      ∫ ω, fn (fun i ↦ X₁ i ω) ∂(P₁[| {ω | ∀ i : Fin n, Y₁ i ω = j i}]) =
        (((∑ i : Fin (2 * m - q), α (j (Fin.castLE hdq i))) *
            ((∑ i : Fin (2 * m - q), α (j (Fin.castLE hdq i))) + 1)) /
          ((∑ i : Fin n, α (j i)) * ((∑ i : Fin n, α (j i)) + 1))) *
          dirichletExpectation (fun i : Fin (2 * m - q) ↦ α (j (Fin.castLE hdq i))) fdq := by
    intro j
    obtain ⟨hdir_law, _⟩ := gammaDirichlet_mixture_rep_sample hn_pos hθ₁ hYX₁ j
    have hmeas_fu : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦
        fdq (fun r : Fin (2 * m - q) ↦ u.ofLp (Fin.castLE hdq r))) :=
      hfdq_meas.comp (Measurable.of_eval fun r ↦ ((continuous_apply (Fin.castLE hdq r)).comp
        (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable)
    have hsub := dirichlet_subvector_integral_pow (p := 2) hdq_pos
      ⟨Fin.castLE hdq, Fin.castLE_injective hdq⟩ (a := α ∘ j) (fun i ↦ hα (j i))
      hfdq_meas hfdq_hom (integrable_overlap_dirichlet hdq_pos hg
        (fun i ↦ hα (j (Fin.castLE hdq i)))
        (Fin.castLE_injective hm_dq) (overlapSubOrderEmb hqm).injective)
    simp only [Function.Embedding.coeFn_mk, Function.comp_apply, Finset.prod_range_succ,
      Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero, Nat.cast_one] at hsub
    dsimp only [P₁, Y₁, X₁]
    have hasm : AEStronglyMeasurable
        (fun u : EuclideanSpace ℝ (Fin n) ↦ fdq fun r ↦ u.ofLp (Fin.castLE hdq r))
        ((P₁[| {ω | ∀ i : Fin n, Y₁ i ω = j i}]).map
          fun ω ↦ dirichletNormalize fun i ↦ (ω i).2) := by
      rw [hdir_law.map_eq]; exact hmeas_fu.aestronglyMeasurable
    rw [show (fun ω : Fin n → Fin ℓ × ℝ ↦ fn (fun i ↦ (ω i).2)) =
        fun ω : Fin n → Fin ℓ × ℝ ↦ fdq (fun r : Fin (2 * m - q) ↦
          (dirichletNormalize (fun i ↦ (ω i).2)).ofLp (Fin.castLE hdq r)) from
        funext fun ω ↦ by
          dsimp only [fn, fdq]; congr 2; funext i; rw [castLE_overlapSubOrderEmb hqm hdq i]]
    change ∫ (ω : Fin n → Fin ℓ × ℝ),
        (fun u : EuclideanSpace ℝ (Fin n) ↦ fdq fun r ↦ u.ofLp (Fin.castLE hdq r))
          (dirichletNormalize fun i ↦ (ω i).2) ∂_ = _
    rw [← integral_map hdir_law.aemeasurable hasm, hdir_law.map_eq, hsub]
    have hS : 0 < ∑ i : Fin n, α (j i) :=
      Finset.sum_pos (fun i _ ↦ hα (j i)) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    have hS1 : 0 < ∑ i : Fin n, α (j i) + 1 := by linarith
    field_simp [hS.ne', hS1.ne']
  change (∑ j : Fin n → Fin ℓ, (∏ i : Fin n, (π.weights (j i) : ℝ)) *
      ∫ ω, fn (fun i ↦ X₁ i ω) ∂(P₁[| {ω | ∀ i : Fin n, Y₁ i ω = j i}])) = _
  simp_rw [hcond_eval]
  let term : (Fin n → Fin ℓ) → ℝ := fun j ↦ (∏ i : Fin n, (π.weights (j i) : ℝ)) *
    ((((∑ i : Fin (2 * m - q), α (j (Fin.castLE hdq i))) *
        ((∑ i : Fin (2 * m - q), α (j (Fin.castLE hdq i))) + 1)) /
      ((∑ i : Fin n, α (j i)) * ((∑ i : Fin n, α (j i)) + 1))) *
      dirichletExpectation (fun i : Fin (2 * m - q) ↦ α (j (Fin.castLE hdq i))) fdq)
  change ∑ j : Fin n → Fin ℓ, term j = _
  rw [← Fintype.sum_equiv (finProdEquivFun hdq (Fin ℓ))
      (fun p ↦ term (finProdEquivFun hdq (Fin ℓ) p)) term (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_; dsimp only [term]
  rw [finProdEquivFun_prod hdq (fun r ↦ (π.weights r : ℝ)) (j₁, j₂),
    finProdEquivFun_sum hdq α (j₁, j₂)]
  simp_rw [finProdEquivFun_apply_castLE]
  rw [show (fun i : Fin (2 * m - q) ↦ α (j₁ i)) = α ∘ j₁ from rfl]; dsimp only [fdq]; ring

/-- General simplex chart integral representation of `dirichletExpectation` on
`dirichletChartRegion i₀`. -/
theorem dirichletExpectation_eq_integral_dirichletChartRegion {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : Fin d) {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) :
    dirichletExpectation a f =
      (Real.Gamma (∑ i : Fin d, a i) / ∏ i : Fin d, Real.Gamma (a i)) *
        ∫ x in dirichletChartRegion i₀,
          f (dirichletChart i₀ x).ofLp *
            ∏ i : Fin d, (dirichletChart i₀ x).ofLp i ^ (a i - 1) := by
  have hmeas_ofLp : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ f v.ofLp) :=
    hf_meas.comp (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  rw [dirichletExpectation_def, dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
    integral_map measurable_dirichletChart.aemeasurable hmeas_ofLp.aestronglyMeasurable,
    show dirichletChartPDF a i₀ = fun x ↦ ENNReal.ofReal (dirichletChartPDFReal a i₀ x) from
      funext (dirichletChartPDF_eq_ofReal a i₀),
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_dirichletChartPDFReal a i₀).aemeasurable
      (Filter.Eventually.of_forall (dirichletChartPDFReal_nonneg ha i₀)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [dirichletChartPDFReal_of_notMem a hx, zero_smul], ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_dirichletChartRegion i₀) fun x hx ↦ ?_
  rw [smul_eq_mul, dirichletChartPDFReal_of_mem a hx,
    Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ (dirichletChart i₀ x).ofLp i ^ (a i - 1)) i₀]
  change _ = _ * (f (dirichletChart i₀ x).ofLp * ((dirichletChart i₀ x i₀) ^ (a i₀ - 1) *
    ∏ j : {i // i ≠ i₀}, (dirichletChart i₀ x j) ^ (a j - 1)))
  simp_rw [dirichletChart_apply_self, dirichletChart_apply_coe]; ring

/-- **Remark 3.2**: Simplex integral representation of the overlap Dirichlet expectation in
`\label{eq:Hq-mixture}` on `dirichletChartRegion i₀`. -/
theorem dirichletExpectation_overlap_eq_integral {m q : ℕ} (hqm : q ≤ m)
    {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {a : Fin (2 * m - q) → ℝ} (ha : ∀ i, 0 < a i) (i₀ : Fin (2 * m - q)) :
    dirichletExpectation a (fun v ↦
        g (fun i : Fin m ↦ v (Fin.castLE (by omega) i)) *
        g (fun i : Fin m ↦ v (overlapSubOrderEmb hqm i))) =
      (Real.Gamma (∑ i : Fin (2 * m - q), a i) /
          ∏ i : Fin (2 * m - q), Real.Gamma (a i)) *
        ∫ x in dirichletChartRegion i₀,
          g (fun i : Fin m ↦ (dirichletChart i₀ x).ofLp (Fin.castLE (by omega) i)) *
            g (fun i : Fin m ↦ (dirichletChart i₀ x).ofLp (overlapSubOrderEmb hqm i)) *
            ∏ i : Fin (2 * m - q), (dirichletChart i₀ x).ofLp i ^ (a i - 1) :=
  dirichletExpectation_eq_integral_dirichletChartRegion ha i₀
    ((hg.measurable.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).mul
      (hg.measurable.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)))

/-! ### 4. Exact Variance and MSE (`thm:variance`, `cor:MSE`) -/

/-- The estimator $\widehat{I(g)}$ belongs to $L^2(\mathbb{P})$ since it lies in $[0, 1]$
almost surely. -/
theorem memLp_two_nsiiEstimator {m n ℓ : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) :
    MemLp (fun ω ↦ nsiiEstimator g (fun i ↦ X i ω)) 2 P := by
  refine MemLp.of_bound ((measurable_nsiiEstimator hg.measurable).comp
    (measurable_pi_iff.mpr hX.measurable_X)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_posOrthant_gammaMixtureSample hX] with ω hω
  have hmem := nsiiEstimator_mem_Icc hmn hg hω
  rw [Real.norm_of_nonneg hmem.1]; exact hmem.2

/-- **Theorem (`thm:variance`)**: Exact finite-sample variance of $\widehat{I(g)}$ under
$\mathrm{GM}(\boldsymbol{\theta})$ for $n \ge m$. -/
theorem variance_nsiiEstimator_eq {m n ℓ : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    Var[fun ω ↦ nsiiEstimator g (fun i ↦ X i ω); P] =
      ((n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * nsiiConst g ^ 2)) *
        ((n.choose m : ℝ)⁻¹ *
          ∑ q ∈ (Finset.Icc (2 * m - n) m).attach,
            ((m.choose q.1 : ℝ) * ((n - m).choose (m - q.1) : ℝ)) *
              hqMoment g π α n q.1 (Finset.mem_Icc.mp q.2).2
                (by have := (Finset.mem_Icc.mp q.2).1; omega) -
          (∑ j : Fin n → Fin ℓ, (∏ i : Fin n, (π.weights (j i) : ℝ)) *
            ((∑ i : Fin m, α (j (Fin.castLE hmn i))) / (∑ i : Fin n, α (j i))) *
              dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g) ^ 2) := by
  rw [ProbabilityTheory.variance_eq_sub (memLp_two_nsiiEstimator hmn hg hX)]
  change (∫ ω, (nsiiEstimator g (fun i ↦ X i ω)) ^ 2 ∂P) -
      (∫ ω, nsiiEstimator g (fun i ↦ X i ω) ∂P) ^ 2 = _
  rw [second_moment_nsiiEstimator_eq hmn hg hθ hX, integral_nsiiEstimator_eq hmn hg hθ hX]; ring

/-- Exact bias--variance decomposition $\mathrm{MSE}[\widehat{I(g)}] =
\mathrm{Var}[\widehat{I(g)}] + \mathrm{Bias}(\widehat{I(g)}, I(g))^2$. -/
theorem nsiiEstimatorMSE_eq_variance_add_bias_sq {m n : ℕ} {g : (Fin m → ℝ) → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μX : Measure ℝ} {X : Fin n → Ω → ℝ}
    (hT : MemLp (fun ω ↦ nsiiEstimator g (fun i ↦ X i ω)) 2 P) :
    nsiiEstimatorMSE P g μX X =
      Var[fun ω ↦ nsiiEstimator g (fun i ↦ X i ω); P] +
        (nsiiEstimatorBias P g μX X) ^ 2 := by
  let T : Ω → ℝ := fun ω ↦ nsiiEstimator g (fun i ↦ X i ω); let c : ℝ := nsii g μX
  have hT_int : Integrable T P := memLp_one_iff_integrable.mp (hT.mono_exponent (by norm_num))
  have hT_sq : Integrable (fun ω ↦ T ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hT.aestronglyMeasurable).mp hT
  have hT_sub : Integrable (fun ω ↦ T ω ^ 2 - 2 * c * T ω) P :=
    hT_sq.sub (hT_int.const_mul (2 * c))
  rw [nsiiEstimatorMSE_def, nsiiEstimatorBias_def, ProbabilityTheory.variance_eq_sub hT]
  change (∫ ω, (T ω - c) ^ 2 ∂P) = ((∫ ω, T ω ^ 2 ∂P) - (∫ ω, T ω ∂P) ^ 2) +
    ((∫ ω, T ω ∂P) - c) ^ 2
  rw [show (fun ω ↦ (T ω - c) ^ 2) = fun ω ↦ (T ω ^ 2 - 2 * c * T ω) + c ^ 2 from
      funext fun _ ↦ by ring,
    integral_add hT_sub (integrable_const (c ^ 2)),
    integral_sub hT_sq (hT_int.const_mul (2 * c)), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]; ring

/-- **Corollary (`cor:MSE`)**: Exact finite-sample MSE of $\widehat{I(g)}$ under
$\mathrm{GM}(\boldsymbol{\theta})$ for $n \ge m$. -/
theorem nsiiEstimatorMSE_eq {m n ℓ : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    nsiiEstimatorMSE P g (gammaMixtureMeasure π α lam) X =
      (1 / ((m : ℝ) ^ 2 * nsiiConst g ^ 2)) *
        (((n : ℝ) ^ 2 / (n.choose m : ℝ)) *
            ∑ q ∈ (Finset.Icc (2 * m - n) m).attach,
              ((m.choose q.1 : ℝ) * ((n - m).choose (m - q.1) : ℝ)) *
                hqMoment g π α n q.1 (Finset.mem_Icc.mp q.2).2
                  (by have := (Finset.mem_Icc.mp q.2).1; omega) -
          ((n : ℝ) * ∑ j : Fin n → Fin ℓ, (∏ i : Fin n, (π.weights (j i) : ℝ)) *
            ((∑ i : Fin m, α (j (Fin.castLE hmn i))) / (∑ i : Fin n, α (j i))) *
              dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g) ^ 2 +
          (∑ j₁ : Fin m → Fin ℓ, (∏ i : Fin m, (π.weights (j₁ i) : ℝ)) *
            (∑ i : Fin m, α (j₁ i)) * dirichletExpectation (α ∘ j₁) g *
              ∑ j₂ : Fin (n - m) → Fin ℓ, (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) *
                ((n : ℝ) / ((∑ i : Fin m, α (j₁ i)) + ∑ i : Fin (n - m), α (j₂ i)) -
                  1 / ∑ r : Fin ℓ, (π.weights r : ℝ) * α r)) ^ 2) := by
  rw [nsiiEstimatorMSE_eq_variance_add_bias_sq (memLp_two_nsiiEstimator hmn hg hX),
    variance_nsiiEstimator_eq hmn hg hθ hX, nsiiEstimatorBias_eq hmn hg hθ hX]; ring

/-! ### 5. Single-Gamma Specialization (`cor:variance-gamma`) and $m = n$ Reduction -/

private lemma sum_Icc_choose_mul_choose {m n : ℕ} (hmn : m ≤ n) :
    ∑ q ∈ Finset.Icc (2 * m - n) m, m.choose q * (n - m).choose (m - q) = n.choose m := by
  have hvan := Nat.add_choose_eq m (n - m) m
  rw [Nat.add_sub_cancel' hmn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvan
  rw [hvan]; refine Finset.sum_subset (fun q hq ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.mem_Icc.mp hq).2)) fun q hq hnot ↦ ?_
  have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have : q < 2 * m - n := by by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hqm⟩)
  rw [Nat.choose_eq_zero_of_lt (by omega : n - m < m - q), mul_zero]

/-- **Corollary (`cor:variance-gamma`)**: Single-Gamma specialization ($\ell = 1$) of
`thm:variance`. -/
theorem variance_nsiiEstimator_gamma_eq {m n : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin 1)} {α : Fin 1 → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    Var[fun ω ↦ nsiiEstimator g (fun i ↦ X i ω); P] =
      ((n : ℝ) / ((m : ℝ) ^ 2 * ((n : ℝ) * α 0 + 1) * nsiiConst g ^ 2 * (n.choose m : ℝ))) *
        ∑ q ∈ (Finset.Icc (2 * m - n) m).attach,
          ((m.choose q.1 : ℝ) * ((n - m).choose (m - q.1) : ℝ)) *
            (((2 * m - q.1 : ℕ) : ℝ) * (((2 * m - q.1 : ℕ) : ℝ) * α 0 + 1) *
              dirichletExpectation (fun _ : Fin (2 * m - q.1) ↦ α 0) (fun v ↦
                g (fun i : Fin m ↦
                  v (Fin.castLE (by have := (Finset.mem_Icc.mp q.2).2; omega) i)) *
                g (fun i : Fin m ↦ v (overlapSubOrderEmb (Finset.mem_Icc.mp q.2).2 i))) -
              ((m : ℝ) ^ 2 * ((n : ℝ) * α 0 + 1) / (n : ℝ)) *
                (dirichletExpectation (fun _ : Fin m ↦ α 0) g) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hg.m_pos.trans hmn)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hg.m_pos
  have hα0 : 0 < α 0 := hθ.alpha_pos 0
  have hna1 : 0 < (n : ℝ) * α 0 + 1 := by positivity
  let E_m := dirichletExpectation (fun _ : Fin m ↦ α 0) g
  have hsum_exp : ∑ j : Fin n → Fin 1, (∏ i : Fin n, (π.weights (j i) : ℝ)) *
        ((∑ i : Fin m, α (j (Fin.castLE hmn i))) / (∑ i : Fin n, α (j i))) *
          dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g =
      ((m : ℝ) / (n : ℝ)) * E_m := by
    rw [Finset.sum_eq_single (fun _ ↦ 0)
      (fun j _ hne ↦ absurd (funext fun i ↦ Fin.eq_zero (j i)) hne) (by simp)]
    simp only [π.weights_apply_eq_one 0, NNReal.coe_one, Finset.prod_const_one, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, E_m]
    field_simp [hα0.ne', hn_pos.ne']
  have hhq : ∀ q ∈ (Finset.Icc (2 * m - n) m).attach,
      hqMoment g π α n q.1 (Finset.mem_Icc.mp q.2).2
          (by have := (Finset.mem_Icc.mp q.2).1; omega) =
        ((2 * m - q.1 : ℕ) : ℝ) * (((2 * m - q.1 : ℕ) : ℝ) * α 0 + 1) *
          dirichletExpectation (fun _ : Fin (2 * m - q.1) ↦ α 0) (fun v ↦
            g (fun i : Fin m ↦
              v (Fin.castLE (by have := (Finset.mem_Icc.mp q.2).2; omega) i)) *
            g (fun i : Fin m ↦ v (overlapSubOrderEmb (Finset.mem_Icc.mp q.2).2 i))) /
          ((n : ℝ) * ((n : ℝ) * α 0 + 1)) := fun q _ ↦ by
    have hqm : q.1 ≤ m := (Finset.mem_Icc.mp q.2).2
    have hdq : 2 * m - q.1 ≤ n := by have := (Finset.mem_Icc.mp q.2).1; omega
    rw [hqMoment_eq_mixture hqm hdq hg hθ.weights_pos hθ.alpha_pos,
      Finset.sum_eq_single (fun _ ↦ 0)
        (fun j₁ _ hne ↦ absurd (funext fun i ↦ Fin.eq_zero (j₁ i)) hne) (by simp),
      Finset.sum_eq_single (fun _ ↦ 0)
        (fun j₂ _ hne ↦ absurd (funext fun i ↦ Fin.eq_zero (j₂ i)) hne) (by simp)]
    have hsub : ((2 * m - q.1 : ℕ) : ℝ) + ((n - (2 * m - q.1) : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hdq
    simp only [π.weights_apply_eq_one 0, NNReal.coe_one, Finset.prod_const_one, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (α ∘ fun _ : Fin (2 * m - q.1) ↦ (0 : Fin 1)) = fun _ ↦ α 0 from rfl]
    rw [show ((2 * m - q.1 : ℕ) : ℝ) * α 0 + ((n - (2 * m - q.1) : ℕ) : ℝ) * α 0 =
      (n : ℝ) * α 0 by rw [← add_mul, hsub]]
    field_simp [hα0.ne', hn_pos.ne', hna1.ne']
  have hvan : ∑ q ∈ (Finset.Icc (2 * m - n) m).attach,
      ((m.choose q.1 : ℝ) * ((n - m).choose (m - q.1) : ℝ)) = (n.choose m : ℝ) := by
    rw [Finset.sum_attach (Finset.Icc (2 * m - n) m)
      (fun q ↦ (m.choose q : ℝ) * ((n - m).choose (m - q) : ℝ))]
    exact_mod_cast sum_Icc_choose_mul_choose hmn
  rw [variance_nsiiEstimator_eq hmn hg hθ hX, hsum_exp,
    Finset.sum_congr rfl fun q hq ↦ by rw [hhq q hq]]
  simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hvan]
  dsimp only [E_m]; field_simp [hn_pos.ne', hm_pos.ne', hna1.ne', hg.nsiiConst_pos.ne',
    (Nat.cast_pos.mpr (Nat.choose_pos hmn)).ne']
  simp_rw [mul_comm (α 0)]

/-- **Corollary (`cor:variance-gamma`)**: For a single-Gamma model ($\ell = 1$), the finite-sample
MSE equals the variance: $\mathrm{MSE}[\widehat{I(g)}] = \mathrm{Var}[\widehat{I(g)}]$. -/
theorem nsiiEstimatorMSE_gamma_eq {m n : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin 1)} {α : Fin 1 → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    nsiiEstimatorMSE P g (gammaMixtureMeasure π α lam) X =
      Var[fun ω ↦ nsiiEstimator g (fun i ↦ X i ω); P] := by
  rw [nsiiEstimatorMSE_eq_variance_add_bias_sq (memLp_two_nsiiEstimator hmn hg hX),
    nsiiEstimatorBias_gamma_eq_zero hmn hg hθ hX, sq, mul_zero, add_zero]

private lemma singleGamma_params_sample {n : ℕ} {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (gammaMeasure a lam) P) :
    let π : StdSimplex ℝ≥0 (Fin 1) := Convexity.StdSimplex.single 0
    IsGammaMixtureParams π (fun _ ↦ a) lam ∧
      gammaMixtureMeasure π (fun _ ↦ a) lam = gammaMeasure a lam ∧
      IsGammaMixtureSample P π (fun _ ↦ a) lam X := by
  let π : StdSimplex ℝ≥0 (Fin 1) := Convexity.StdSimplex.single 0
  have hgm := gammaMixtureMeasure_fin_one π (fun _ ↦ a) lam
  exact ⟨⟨fun r ↦ by rw [π.weights_apply_eq_one r]; exact zero_lt_one, fun _ ↦ ha, hlam⟩,
    hgm, ⟨hX_meas, hX_ind, fun i ↦ by rw [hgm]; exact hX_law i⟩⟩

/-- Single-Gamma specialization of `cor:variance-gamma` stated directly on `gammaMeasure a lam`
($a, \lambda > 0$). -/
theorem variance_nsiiEstimator_singleGamma_eq {m n : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (gammaMeasure a lam) P) :
    Var[fun ω ↦ nsiiEstimator g (fun i ↦ X i ω); P] =
      ((n : ℝ) / ((m : ℝ) ^ 2 * ((n : ℝ) * a + 1) * nsiiConst g ^ 2 * (n.choose m : ℝ))) *
        ∑ q ∈ (Finset.Icc (2 * m - n) m).attach,
          ((m.choose q.1 : ℝ) * ((n - m).choose (m - q.1) : ℝ)) *
            (((2 * m - q.1 : ℕ) : ℝ) * (((2 * m - q.1 : ℕ) : ℝ) * a + 1) *
              dirichletExpectation (fun _ : Fin (2 * m - q.1) ↦ a) (fun v ↦
                g (fun i : Fin m ↦
                  v (Fin.castLE (by have := (Finset.mem_Icc.mp q.2).2; omega) i)) *
                g (fun i : Fin m ↦ v (overlapSubOrderEmb (Finset.mem_Icc.mp q.2).2 i))) -
              ((m : ℝ) ^ 2 * ((n : ℝ) * a + 1) / (n : ℝ)) *
                (dirichletExpectation (fun _ : Fin m ↦ a) g) ^ 2) := by
  obtain ⟨hθ, _, hX⟩ := singleGamma_params_sample ha hlam hX_meas hX_ind hX_law
  exact variance_nsiiEstimator_gamma_eq hmn hg hθ hX

/-- Single-Gamma equality $\mathrm{MSE}[\widehat{I(g)}] =
\mathrm{Var}[\widehat{I(g)}]$ stated directly on `gammaMeasure a lam` ($a, \lambda > 0$). -/
theorem nsiiEstimatorMSE_singleGamma_eq {m n : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (gammaMeasure a lam) P) :
    nsiiEstimatorMSE P g (gammaMeasure a lam) X =
      Var[fun ω ↦ nsiiEstimator g (fun i ↦ X i ω); P] := by
  obtain ⟨hθ, hgm, hX⟩ := singleGamma_params_sample ha hlam hX_meas hX_ind hX_law
  simpa [hgm] using nsiiEstimatorMSE_gamma_eq hmn hg hθ hX

private lemma variance_dirichlet_div_nsiiConst_eq {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin n → ℝ) → ℝ} (hg : IsNSIIGenerator n g) {a : ℝ} (ha : 0 < a) :
    Var[fun v : EuclideanSpace ℝ (Fin n) ↦ g v.ofLp / nsiiConst g;
        dirichletMeasure (fun _ : Fin n ↦ a)] =
      (nsiiConst g ^ 2)⁻¹ * (dirichletExpectation (fun _ : Fin n ↦ a) (fun v ↦ g v ^ 2) -
        (dirichletExpectation (fun _ : Fin n ↦ a) g) ^ 2) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ := isProbabilityMeasure_dirichletMeasure fun _ : Fin n ↦ ha
  have hmem : MemLp (fun v : EuclideanSpace ℝ (Fin n) ↦ g v.ofLp) 2
      (dirichletMeasure (fun _ : Fin n ↦ a)) := by
    refine MemLp.of_bound (hg.measurable.comp
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable).aestronglyMeasurable
      (nsiiConst g) ?_
    filter_upwards [ae_posOrthant_dirichletMeasure (fun _ : Fin n ↦ a),
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin n ↦ a)] with v hv hsum
    rw [Real.norm_of_nonneg (hg.nonneg_on hv)]
    simpa [show ∑ i : Fin n, v.ofLp i = 1 from hsum] using hg.le_nsiiConst_mul_sum hv
  rw [show (fun v : EuclideanSpace ℝ (Fin n) ↦ g v.ofLp / nsiiConst g) =
      fun v ↦ g v.ofLp * (nsiiConst g)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    ProbabilityTheory.variance_mul_const, ProbabilityTheory.variance_eq_sub hmem,
    inv_pow, mul_comm _ ((nsiiConst g ^ 2)⁻¹)]
  simp only [Pi.pow_apply, dirichletExpectation_def]

/-- **Remark 3.6**: When $m = n$ in the single-Gamma model ($\ell = 1$), the only possible
intersection cardinality is $q = q_0 = n = d_q$, so $\mathrm{Var}[\widehat{I(g)}]$
reduces to $\mathrm{Var}_{\mathrm{Dir}_n(\alpha,\ldots,\alpha)}[g(V_1,\ldots,V_n)/C_g]$. -/
theorem variance_nsiiEstimator_gamma_eq_self {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : IsNSIIGenerator n g) {π : StdSimplex ℝ≥0 (Fin 1)} {α : Fin 1 → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    Var[fun ω ↦ nsiiEstimator g (fun i ↦ X i ω); P] =
      Var[fun v : EuclideanSpace ℝ (Fin n) ↦ g v.ofLp / nsiiConst g;
        dirichletMeasure (fun _ : Fin n ↦ α 0)] := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hg.m_pos
  have hα0 : 0 < α 0 := hθ.alpha_pos 0
  have hna1 : 0 < (n : ℝ) * α 0 + 1 := by positivity
  have h2nn : 2 * n - n = n := by omega
  have hIcc : (Finset.Icc (2 * n - n) n).attach =
      {⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩} := by
    ext ⟨q, hq⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    have := Finset.mem_Icc.mp hq; omega
  have hdir_sq :
      dirichletExpectation (fun _ : Fin (2 * n - n) ↦ α 0) (fun v ↦
          g (fun i : Fin n ↦ v (Fin.castLE (by omega) i)) *
          g (fun i : Fin n ↦ v (overlapSubOrderEmb (le_refl n) i))) =
        dirichletExpectation (fun _ : Fin n ↦ α 0) (fun v ↦ g v ^ 2) := by
    rw [show (fun v : Fin (2 * n - n) → ℝ ↦
        g (fun i : Fin n ↦ v (Fin.castLE (by omega) i)) *
        g (fun i : Fin n ↦ v (overlapSubOrderEmb (le_refl n) i))) =
        fun v ↦ g (fun i : Fin n ↦ v (Fin.cast h2nn.symm i)) ^ 2 from funext fun v ↦ by
      rw [show (fun i : Fin n ↦ v (overlapSubOrderEmb (le_refl n) i)) =
          fun i : Fin n ↦ v (Fin.cast h2nn.symm i) from funext fun i ↦ by
        rw [overlapSubOrderEmb_apply_lt (le_refl n) i.isLt]; rfl, sq]; rfl]
    exact (fun (k₁ : ℕ) (hk : k₁ = n) ↦ by subst hk; rfl : ∀ k₁ (hk : k₁ = n),
      dirichletExpectation (fun _ : Fin k₁ ↦ α 0)
        (fun v ↦ g (fun i ↦ v (Fin.cast hk.symm i)) ^ 2) =
      dirichletExpectation (fun _ : Fin n ↦ α 0) (fun v ↦ g v ^ 2)) (2 * n - n) h2nn
  rw [variance_nsiiEstimator_gamma_eq (le_refl n) hg hθ hX,
    variance_dirichlet_div_nsiiConst_eq hg.m_pos hg hα0, hIcc, Finset.sum_singleton]
  simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one, mul_one, one_mul, hdir_sq, h2nn]
  field_simp [hn_pos.ne', hna1.ne', hg.nsiiConst_pos.ne']

/-- **Remark 3.6** stated directly on `gammaMeasure a lam` ($a, \lambda > 0$). -/
theorem variance_nsiiEstimator_singleGamma_eq_self {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : IsNSIIGenerator n g) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (gammaMeasure a lam) P) :
    Var[fun ω ↦ nsiiEstimator g (fun i ↦ X i ω); P] =
      Var[fun v : EuclideanSpace ℝ (Fin n) ↦ g v.ofLp / nsiiConst g;
        dirichletMeasure (fun _ : Fin n ↦ a)] := by
  obtain ⟨hθ, _, hX⟩ := singleGamma_params_sample ha hlam hX_meas hX_ind hX_law
  exact variance_nsiiEstimator_gamma_eq_self hg hθ hX

end Papers.arxiv_2610_05621
