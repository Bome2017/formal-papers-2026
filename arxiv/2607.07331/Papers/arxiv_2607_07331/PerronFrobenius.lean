module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Lorenzetti, George Weiss, "The
   strong stability of the Perron-Frobenius semigroup and almost global attractivity",
   arXiv:2607.07331 (arXiv:2607.07331v1), https://arxiv.org/abs/2607.07331, DOI:
   https://doi.org/10.1016/j.sysconle.2025.106029. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07331.Defs

import Mathlib.MeasureTheory.Function.LpOrder

/-!
# The Perron–Frobenius Semigroup on $\Lambda^c$

This module formalizes the Perron–Frobenius transfer operator and strongly continuous contraction
semigroup of Pietro Lorenzetti and George Weiss, *"The strong stability of the
Perron-Frobenius semigroup and almost global attractivity"* (`arXiv:2607.07331v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2607_07331.perronFrobeniusOperator`,
  `Papers.arxiv_2607_07331.perronFrobeniusSemigroupOnCompl`,
  `Papers.arxiv_2607_07331.setIntegral_perronFrobeniusOperator`,
  `Papers.arxiv_2607_07331.existsUnique_perronFrobeniusOperator_of_nonneg`,
  `Papers.arxiv_2607_07331.perronFrobeniusOperator_eq_rnDerivL1`,
  `Papers.arxiv_2607_07331.perronFrobeniusOperator_eq_posPart_sub_negPart`
- `Papers.arxiv_2607_07331.setIntegral_perronFrobeniusOperator_inter_flowDomainSlice`,
  `Papers.arxiv_2607_07331.ae_eq_perronFrobeniusOperator_inter_flowDomainSlice`,
  `Papers.arxiv_2607_07331.det_fderiv_flow_neg_nonneg`,
  `Papers.arxiv_2607_07331.perronFrobeniusOperator_explicit`
- `Papers.arxiv_2607_07331.perronFrobeniusOperator_posPart`,
  `Papers.arxiv_2607_07331.perronFrobeniusOperator_negPart`,
  `Papers.arxiv_2607_07331.perronFrobeniusOperator_abs`,
  `Papers.arxiv_2607_07331.norm_perronFrobeniusOperator_eq`
- `Papers.arxiv_2607_07331.perronFrobenius_semigroup_properties`
- `Papers.arxiv_2607_07331.backwardPerronFrobeniusSemigroup`,
  `Papers.arxiv_2607_07331.exists_ne_zero_perronFrobeniusUnivOperator_eq_zero_of_disjoint`,
  `Papers.arxiv_2607_07331.perronFrobeniusGroup_isometry_and_symm`

## Source correspondence

- `art165.tex` (`arXiv:2607.07331v1`):
  - `\label{def:F-P}`, `\label{eq:PF_pos_neg}` (L643–662):
    `perronFrobeniusOperator`, `perronFrobeniusSemigroupOnCompl`,
    `setIntegral_perronFrobeniusOperator`, `perronFrobeniusOperator_eq_posPart_sub_negPart`.
  - Remarks at L664–679: `existsUnique_perronFrobeniusOperator_of_nonneg`,
    `perronFrobeniusOperator_eq_rnDerivL1`,
    `flowPreimageSet_singleton_empty_and_setIntegral_eq_zero`.
  - `\label{lmm:PF_expl}`, `\label{eq:det_pos}`
    (L681–722): `setIntegral_perronFrobeniusOperator_inter_flowDomainSlice`,
    `setIntegral_perronFrobeniusOperator_diff_flowDomainSlice_eq_zero`,
    `ae_eq_perronFrobeniusOperator_inter_flowDomainSlice`, `det_fderiv_flow_neg_pos`,
    `det_fderiv_flow_neg_nonneg`, `perronFrobeniusOperator_explicit`.
  - `\label{lmm:abs}`, `\label{eq:contr_1}` (L724–750, L814–818):
    `perronFrobeniusOperator_posPart`, `perronFrobeniusOperator_negPart`,
    `perronFrobeniusOperator_abs`, `norm_perronFrobeniusOperator_eq`.
  - `\label{thm:sem}`, `\label{eq:PF_positive}` (L757–876):
    `perronFrobeniusOperator_zero`, `perronFrobeniusOperator_add`,
    `continuousAt_zero_perronFrobeniusSemigroupOnCompl`,
    `tendsto_perronFrobeniusSemigroupOnCompl_nhdsWithin_zero`,
    `norm_perronFrobeniusOperator_le`, `perronFrobeniusOperator_nonneg`,
    `perronFrobenius_semigroup_properties`.
  - Remark at L892–913: `perronFrobeniusUnivOperator`, `backwardPerronFrobeniusSemigroup`,
    `perronFrobeniusUnivOperator_eq_zero_of_disjoint`,
    `exists_ne_zero_perronFrobeniusUnivOperator_eq_zero_of_disjoint`,
    `flowDomainSlice_eq_univ_and_isometry_of_pos`,
    `flowDomainSlice_eq_univ_and_isometry_of_neg`,
    `isCompleteVectorField_of_pos_neg_flowDomainSlice_eq_univ`,
    `perronFrobeniusGroup_isometry_and_symm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07331

open Filter Function Manifold MeasureTheory Metric Set TauCeti TauCeti.Semigroups ODE
open scoped ContDiff Manifold Topology ENNReal NNReal

/-! ### 1. Definition and Radon–Nikodym Characterization of the Perron–Frobenius Operator -/

section DefinitionAndRadonNikodym

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Λ : Set (EuclideanSpace ℝ (Fin n))}

private lemma lp_posPart_sub_negPart {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (g : Lp ℝ 1 ν) : Lp.posPart g - Lp.negPart g = g := by
  ext1
  filter_upwards [Lp.coeFn_sub (Lp.posPart g) (Lp.negPart g), Lp.coeFn_posPart g,
    Lp.coeFn_negPart_eq_max g] with x hx1 hx2 hx3
  rw [hx1, Pi.sub_apply, hx2, hx3]
  rcases le_total (g x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

/-- For an invariant set $\Lambda \subseteq \mathbb{R}^n$, its complement $\Lambda^c$ is Borel
measurable. -/
theorem IsInvariantSet.measurableSet_compl (hΛ : IsInvariantSet f Λ) : MeasurableSet Λᶜ :=
  hΛ.isClosed.measurableSet.compl

/-- For an invariant set $\Lambda \subseteq \mathbb{R}^n$ and $t \ge 0$, the guarded preimage of
$\Lambda^c$ under $\phi_t$ is contained in $\Lambda^c$. -/
theorem IsInvariantSet.flowPreimageSet_compl_subset (hΛ : IsInvariantSet f Λ) {t : ℝ}
    (ht : 0 ≤ t) : flowPreimageSet f t Λᶜ ⊆ Λᶜ :=
  (isInvariantSet_iff_flowPreimageSet_compl_subset.mp hΛ).2 t ht

/-- The Perron–Frobenius operator $\mathbb{T}_t : L^1(\Lambda^c) \to L^1(\Lambda^c)$ at time
$t \ge 0$ associated to $\dot{x} = f(x)$ on the complement of an invariant set $\Lambda$. -/
def perronFrobeniusOperator (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ) {t : ℝ}
    (ht : 0 ≤ t) :
    Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ) →L[ℝ]
      Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ) :=
  ODE.perronFrobeniusOp volume f hf hΛ.measurableSet_compl t
    (flowPreimageSet_def f t Λᶜ ▸ hΛ.flowPreimageSet_compl_subset ht)

/-- Unapplied unfolding equation for `perronFrobeniusOperator`. -/
theorem perronFrobeniusOperator_def (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ) {t : ℝ}
    (ht : 0 ≤ t) :
    perronFrobeniusOperator hf hΛ ht =
      ODE.perronFrobeniusOp volume f hf hΛ.measurableSet_compl t
        (flowPreimageSet_def f t Λᶜ ▸ hΛ.flowPreimageSet_compl_subset ht) := by
  rfl

/-- Applied unfolding equation for `perronFrobeniusOperator`. -/
@[simp, grind =]
theorem perronFrobeniusOperator_apply (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ) {t : ℝ}
    (ht : 0 ≤ t) (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :
    perronFrobeniusOperator hf hΛ ht ρ =
      ODE.perronFrobeniusOp volume f hf hΛ.measurableSet_compl t
        (flowPreimageSet_def f t Λᶜ ▸ hΛ.flowPreimageSet_compl_subset ht) ρ := by
  rfl

/-- The Perron–Frobenius strongly continuous contraction semigroup $\{\mathbb{T}_t\}_{t \ge 0}$
on $L^1(\Lambda^c)$ associated to $\dot{x} = f(x)$ and an invariant set $\Lambda$. -/
def perronFrobeniusSemigroupOnCompl (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ) :
    ContractionSemigroup (Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :=
  ODE.perronFrobeniusSemigroup volume f hf hΛ.measurableSet_compl
    (fun t ht ↦ flowPreimageSet_def f t Λᶜ ▸ hΛ.flowPreimageSet_compl_subset ht)

/-- Unfolding equation for `perronFrobeniusSemigroupOnCompl`. -/
theorem perronFrobeniusSemigroupOnCompl_def (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ) :
    perronFrobeniusSemigroupOnCompl hf hΛ =
      ODE.perronFrobeniusSemigroup volume f hf hΛ.measurableSet_compl
        (fun t ht ↦ flowPreimageSet_def f t Λᶜ ▸ hΛ.flowPreimageSet_compl_subset ht) := by
  rfl

/-- Evaluation of `perronFrobeniusSemigroupOnCompl` at $t \in \mathbb{R}_{\ge 0}$. -/
@[simp, grind =]
theorem perronFrobeniusSemigroupOnCompl_apply (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    (t : ℝ≥0) :
    perronFrobeniusSemigroupOnCompl hf hΛ t = perronFrobeniusOperator hf hΛ t.2 := by
  rw [perronFrobeniusSemigroupOnCompl_def, ODE.perronFrobeniusSemigroup_apply,
    perronFrobeniusOperator_def]

/-- Evaluation of `realOperator` for `perronFrobeniusSemigroupOnCompl` at $t \ge 0$. -/
theorem perronFrobeniusSemigroupOnCompl_realOperator_of_nonneg (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ) {t : ℝ} (ht : 0 ≤ t) :
    (perronFrobeniusSemigroupOnCompl hf hΛ).realOperator t =
      perronFrobeniusOperator hf hΛ ht := by
  rw [perronFrobeniusSemigroupOnCompl_def,
    ODE.perronFrobeniusSemigroup_realOperator_of_nonneg volume f hf hΛ.measurableSet_compl _ ht,
    perronFrobeniusOperator_def]

/-- Defining set-integral transfer identity on Borel measurable subsets $A \subseteq \Lambda^c$:
$\int_A [\mathbb{T}_t \rho](x)\,\mathrm{d}x = \int_{\phi_t^{-1}(A)} \rho(x)\,\mathrm{d}x$. -/
theorem setIntegral_perronFrobeniusOperator (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAΛ : A ⊆ Λᶜ) :
    ∫ x in A, perronFrobeniusOperator hf hΛ ht ρ x ∂volume =
      ∫ x in flowPreimageSet f t A, ρ x ∂volume := by
  have hres : ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ).restrict A =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict A := by
    rw [Measure.restrict_restrict hA, inter_eq_left.mpr hAΛ]
  rw [← hres, perronFrobeniusOperator_def,
    ODE.setIntegral_perronFrobeniusOp volume hf hΛ.measurableSet_compl t _ ρ hA,
    inter_eq_left.mpr hAΛ, ← flowPreimageSet_def]

/-- Uniqueness of the Perron–Frobenius density: an element $g \in L^1(\Lambda^c)$ satisfying the
transfer identity over all Borel measurable $A \subseteq \Lambda^c$ must equal
$\mathbb{T}_t \rho$. -/
theorem eq_perronFrobeniusOperator_of_setIntegral_eq (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ) {t : ℝ} (ht : 0 ≤ t)
    {ρ g : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)}
    (hg : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → A ⊆ Λᶜ →
      ∫ x in A, g x ∂volume = ∫ x in flowPreimageSet f t A, ρ x ∂volume) :
    g = perronFrobeniusOperator hf hΛ ht ρ := by
  rw [perronFrobeniusOperator_def]
  refine ODE.eq_perronFrobeniusOp_of_setIntegral_eq volume hf hΛ.measurableSet_compl t _
    fun B hB ↦ ?_
  rw [Measure.restrict_restrict hB, hg (B ∩ Λᶜ) (hB.inter hΛ.measurableSet_compl)
    inter_subset_right, flowPreimageSet_def]

/-- Radon–Nikodym characterization for nonnegative densities: when $0 \le \rho$,
$\mathbb{T}_t \rho$ equals the $L^1(\Lambda^c)$ Radon–Nikodym derivative of the pushforward
density measure. -/
theorem perronFrobeniusOperator_eq_rnDerivL1 (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t : ℝ} (ht : 0 ≤ t)
    {ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)} (hρ : 0 ≤ ρ) :
    perronFrobeniusOperator hf hΛ ht ρ =
      have : IsFiniteMeasure (ODE.perronFrobeniusMeasure volume f t Λᶜ ρ) :=
        ODE.isFiniteMeasure_perronFrobeniusMeasure volume hf t
          (flowPreimageSet_def f t Λᶜ ▸ hΛ.flowPreimageSet_compl_subset ht) ρ
      (ODE.perronFrobeniusMeasure volume f t Λᶜ ρ).rnDerivL1
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ) := by
  rw [perronFrobeniusOperator_def]
  exact ODE.perronFrobeniusOp_eq_rnDerivL1 volume hf hΛ.measurableSet_compl t _ hρ

/-- Existence and uniqueness of $\mathbb{T}_t \rho$ via Radon–Nikodym for $0 \le \rho$: there is a
unique nonnegative element of $L^1(\Lambda^c)$ satisfying the set-integral transfer identity over
all Borel measurable subsets $A \subseteq \Lambda^c$. -/
theorem existsUnique_perronFrobeniusOperator_of_nonneg (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)} (hρ : 0 ≤ ρ) :
    ∃! g : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ),
      0 ≤ g ∧ ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → A ⊆ Λᶜ →
        ∫ x in A, g x ∂volume = ∫ x in flowPreimageSet f t A, ρ x ∂volume := by
  refine ⟨perronFrobeniusOperator hf hΛ ht ρ, ⟨?_, fun A hA hAΛ ↦
    setIntegral_perronFrobeniusOperator hf hΛ ht ρ hA hAΛ⟩,
    fun g hg ↦ eq_perronFrobeniusOperator_of_setIntegral_eq hf hΛ ht hg.2⟩
  rw [perronFrobeniusOperator_def]
  exact ODE.perronFrobeniusOp_nonneg volume hf hΛ.measurableSet_compl t _ hρ

/-- Positive and negative part decomposition:
$\mathbb{T}_t \rho = \mathbb{T}_t \rho^+ - \mathbb{T}_t \rho^-$. -/
theorem perronFrobeniusOperator_eq_posPart_sub_negPart (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :
    perronFrobeniusOperator hf hΛ ht ρ =
      perronFrobeniusOperator hf hΛ ht (Lp.posPart ρ) -
        perronFrobeniusOperator hf hΛ ht (Lp.negPart ρ) := by
  rw [← map_sub, lp_posPart_sub_negPart]

/-- Backward-escape compatibility: if the backward trajectory from $x$ escapes before reaching
$-t$ ($-t \notin I_x$), then $\phi_t^{-1}(\{x\}) = \emptyset$ while $\mathbb{T}_t \rho$ remains
well-defined with vanishing singleton transfer integral. -/
theorem flowPreimageSet_singleton_empty_and_setIntegral_eq_zero (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ) {t : ℝ} (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin n)}
    (hx : -t ∉ flowInterval f x) :
    flowPreimageSet f t {x} = ∅ ∧
      ∀ ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ),
        ∫ y in ({x} : Set (EuclideanSpace ℝ (Fin n))),
          perronFrobeniusOperator hf hΛ ht ρ y
            ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ) = 0 := by
  have hempty : flowPreimageSet f t {x} = ∅ :=
    flowPreimageSet_singleton_eq_empty_of_neg_notMem hf hx
  refine ⟨hempty, fun ρ ↦ ?_⟩
  rw [perronFrobeniusOperator_def,
    ODE.setIntegral_perronFrobeniusOp volume hf hΛ.measurableSet_compl t _ ρ
      (measurableSet_singleton x)]
  have hsub : ODE.flowPreimage (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t ({x} ∩ Λᶜ) ⊆ ∅ := by
    rw [← hempty, flowPreimageSet_def]
    exact ODE.flowPreimage_mono f t inter_subset_left
  rw [subset_empty_iff.mp hsub, setIntegral_empty]

end DefinitionAndRadonNikodym

/-! ### 2. Explicit Backward-Flow Jacobian Representation and Modulus Commutation -/

section ExplicitFormulaAndModulus

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Λ : Set (EuclideanSpace ℝ (Fin n))}

/-- Restriction of the transfer integral to the backward domain slice $D_{-t}$: for every Borel
measurable $A \subseteq \Lambda^c$,
$\int_A [\mathbb{T}_t \rho](x)\,\mathrm{d}x =
\int_{A \cap D_{-t}} [\mathbb{T}_t \rho](x)\,\mathrm{d}x$. -/
theorem setIntegral_perronFrobeniusOperator_inter_flowDomainSlice (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAΛ : A ⊆ Λᶜ) :
    ∫ x in A, perronFrobeniusOperator hf hΛ ht ρ x ∂volume =
      ∫ x in A ∩ flowDomainSlice f (-t), perronFrobeniusOperator hf hΛ ht ρ x ∂volume := by
  have hD : MeasurableSet (flowDomainSlice f (-t)) :=
    (isOpen_and_contDiffOn_flowDomainSlice hf (-t)).1.measurableSet
  have hres₁ : ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ).restrict A =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict A := by
    rw [Measure.restrict_restrict hA, inter_eq_left.mpr hAΛ]
  have hres₂ : ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ).restrict
      (A ∩ flowDomainSlice f (-t)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (A ∩ flowDomainSlice f (-t)) := by
    rw [Measure.restrict_restrict (hA.inter hD), inter_eq_left.mpr (inter_subset_left.trans hAΛ)]
  rw [← hres₁, ← hres₂, perronFrobeniusOperator_def, flowDomainSlice_def]
  exact ODE.setIntegral_perronFrobeniusOp_inter_flowSlice volume hf hΛ.measurableSet_compl t _ ρ
    hA

/-- The integral of $\mathbb{T}_t \rho$ over $A \setminus D_{-t}$ vanishes for every Borel
measurable $A \subseteq \Lambda^c$. -/
theorem setIntegral_perronFrobeniusOperator_diff_flowDomainSlice_eq_zero (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAΛ : A ⊆ Λᶜ) :
    ∫ x in A \ flowDomainSlice f (-t), perronFrobeniusOperator hf hΛ ht ρ x ∂volume = 0 := by
  have hDc : MeasurableSet (flowDomainSlice f (-t))ᶜ :=
    (isOpen_and_contDiffOn_flowDomainSlice hf (-t)).1.isClosed_compl.measurableSet
  have hae := ae_restrict_of_ae (s := A)
    (ODE.coeFn_perronFrobeniusOp_of_notMem_flowSlice volume hf hΛ.measurableSet_compl t
      (flowPreimageSet_def f t Λᶜ ▸ hΛ.flowPreimageSet_compl_subset ht) ρ)
  have hmeas_eq : (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ).restrict
      (ODE.flowSlice (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f (-t))ᶜ).restrict A =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (A \ flowDomainSlice f (-t)) := by
    rw [← flowDomainSlice_def, Measure.restrict_restrict hA,
      Measure.restrict_restrict (hA.inter hDc), inter_eq_left.mpr (inter_subset_left.trans hAΛ),
      Set.sdiff_eq]
  refine integral_eq_zero_of_ae ?_
  rw [← hmeas_eq, perronFrobeniusOperator_def]
  exact hae

/-- Explicit Jacobian formula for $\mathbb{T}_t \rho$: for every Borel measurable
$A \subseteq \Lambda^c$, almost everywhere on $A \cap D_{-t}$ with respect to Lebesgue measure,
$[\mathbb{T}_t \rho](x) = \rho(\phi_{-t}(x)) \det \frac{\partial \phi_{-t}(x)}{\partial x}$. -/
theorem ae_eq_perronFrobeniusOperator_inter_flowDomainSlice (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAΛ : A ⊆ Λᶜ) :
    ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (A ∩ flowDomainSlice f (-t))),
      perronFrobeniusOperator hf hΛ ht ρ x =
        ρ (flow f (-t) x) * (fderiv ℝ (flow f (-t)) x).det := by
  have hD : MeasurableSet (flowDomainSlice f (-t)) :=
    (isOpen_and_contDiffOn_flowDomainSlice hf (-t)).1.measurableSet
  have hae := ae_restrict_of_ae (s := A)
    (ODE.coeFn_perronFrobeniusOp_of_mem_flowSlice volume hf hΛ.measurableSet_compl t
      (flowPreimageSet_def f t Λᶜ ▸ hΛ.flowPreimageSet_compl_subset ht) ρ)
  have hmeas_eq : (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ).restrict
      (ODE.flowSlice (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f (-t))).restrict A =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (A ∩ flowDomainSlice f (-t)) := by
    rw [← flowDomainSlice_def, Measure.restrict_restrict hA,
      Measure.restrict_restrict (hA.inter hD), inter_eq_left.mpr (inter_subset_left.trans hAΛ)]
  rw [← hmeas_eq]
  filter_upwards [hae] with x hx
  rw [perronFrobeniusOperator_apply, hx, flow_def f]

/-- Strict positivity of the backward-flow Jacobian determinant on $A \cap D_{-t}$. -/
theorem det_fderiv_flow_neg_pos (hf : ContDiff ℝ 1 f) {t : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ A ∩ flowDomainSlice f (-t)) :
    0 < (fderiv ℝ (flow f (-t)) x).det := by
  have hx' : (-t, x) ∈ flowDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f := by
    simpa only [mem_flowDomainSlice, mem_flowInterval] using hx.2
  rw [flow_def f]
  exact ODE.det_fderiv_flowOf_pos hf hx'

/-- Nonnegativity of the backward-flow Jacobian determinant on $A \cap D_{-t}$. -/
theorem det_fderiv_flow_neg_nonneg (hf : ContDiff ℝ 1 f) {t : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ A ∩ flowDomainSlice f (-t)) :
    0 ≤ (fderiv ℝ (flow f (-t)) x).det :=
  (det_fderiv_flow_neg_pos hf hx).le

/-- Combined backward-slice integral identity, explicit almost-everywhere Jacobian formula, and
Jacobian determinant nonnegativity for $\mathbb{T}_t \rho$ on Borel subsets
$A \subseteq \Lambda^c$. -/
theorem perronFrobeniusOperator_explicit (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAΛ : A ⊆ Λᶜ) :
    (∫ x in A, perronFrobeniusOperator hf hΛ ht ρ x ∂volume =
        ∫ x in A ∩ flowDomainSlice f (-t), perronFrobeniusOperator hf hΛ ht ρ x ∂volume) ∧
      (∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (A ∩ flowDomainSlice f (-t))),
        perronFrobeniusOperator hf hΛ ht ρ x =
          ρ (flow f (-t) x) * (fderiv ℝ (flow f (-t)) x).det) ∧
      (∀ x ∈ A ∩ flowDomainSlice f (-t), 0 ≤ (fderiv ℝ (flow f (-t)) x).det) :=
  ⟨setIntegral_perronFrobeniusOperator_inter_flowDomainSlice hf hΛ ht ρ hA hAΛ,
    ae_eq_perronFrobeniusOperator_inter_flowDomainSlice hf hΛ ht ρ hA hAΛ,
    fun _ hx ↦ det_fderiv_flow_neg_nonneg hf hx⟩

/-- Positive-part commutation: $(\mathbb{T}_t \rho)^+ = \mathbb{T}_t (\rho^+)$. -/
theorem perronFrobeniusOperator_posPart (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :
    perronFrobeniusOperator hf hΛ ht (Lp.posPart ρ) =
      Lp.posPart (perronFrobeniusOperator hf hΛ ht ρ) := by
  rw [perronFrobeniusOperator_def]
  exact ODE.perronFrobeniusOp_posPart volume hf hΛ.measurableSet_compl t _ ρ

/-- Negative-part commutation: $(\mathbb{T}_t \rho)^- = \mathbb{T}_t (\rho^-)$. -/
theorem perronFrobeniusOperator_negPart (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :
    perronFrobeniusOperator hf hΛ ht (Lp.negPart ρ) =
      Lp.negPart (perronFrobeniusOperator hf hΛ ht ρ) := by
  rw [perronFrobeniusOperator_def]
  exact ODE.perronFrobeniusOp_negPart volume hf hΛ.measurableSet_compl t _ ρ

/-- Modulus commutation: $\mathbb{T}_t |\rho| = |\mathbb{T}_t \rho|$ for all $t \ge 0$ and
$\rho \in L^1(\Lambda^c)$. -/
theorem perronFrobeniusOperator_abs (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :
    perronFrobeniusOperator hf hΛ ht |ρ| = |perronFrobeniusOperator hf hΛ ht ρ| := by
  rw [perronFrobeniusOperator_def]
  exact ODE.perronFrobeniusOp_abs volume hf hΛ.measurableSet_compl t _ ρ

/-- Exact $L^1(\Lambda^c)$ norm identity:
$\|\mathbb{T}_t \rho\|_{L^1(\Lambda^c)} =
\int_{\phi_t^{-1}(\Lambda^c)} |\rho(x)|\,\mathrm{d}x$. -/
theorem norm_perronFrobeniusOperator_eq (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :
    ‖perronFrobeniusOperator hf hΛ ht ρ‖ =
      ∫ x in flowPreimageSet f t Λᶜ, |ρ x| ∂volume := by
  rw [perronFrobeniusOperator_def,
    ODE.norm_perronFrobeniusOp_apply_eq volume hf hΛ.measurableSet_compl t _ ρ,
    ← flowPreimageSet_def]

end ExplicitFormulaAndModulus

/-! ### 3. Positive Strongly Continuous Contraction Semigroup Properties -/

section SemigroupProperties

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Λ : Set (EuclideanSpace ℝ (Fin n))}

/-- Identity property at $t = 0$: $\mathbb{T}_0 = \mathrm{I}$ on $L^1(\Lambda^c)$. -/
@[simp]
theorem perronFrobeniusOperator_zero (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ) :
    perronFrobeniusOperator hf hΛ (le_refl (0 : ℝ)) =
      ContinuousLinearMap.id ℝ
        (Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) := by
  rw [perronFrobeniusOperator_def, ODE.perronFrobeniusOp_zero]

/-- Semigroup composition property: $\mathbb{T}_{t + \tau} = \mathbb{T}_t \mathbb{T}_\tau$ for
all $t, \tau \ge 0$. -/
theorem perronFrobeniusOperator_add (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    perronFrobeniusOperator hf hΛ (add_nonneg ht hτ) =
      (perronFrobeniusOperator hf hΛ ht).comp (perronFrobeniusOperator hf hΛ hτ) := by
  rw [perronFrobeniusOperator_def, perronFrobeniusOperator_def, perronFrobeniusOperator_def]
  exact ODE.perronFrobeniusOp_comp_of_mul_nonneg volume hf hΛ.measurableSet_compl t τ
    (mul_nonneg ht hτ) _ _ _

/-- Strong continuity at $t = 0$ on $\mathbb{R}_{\ge 0}$:
$t \mapsto \mathbb{T}_t \rho$ is continuous at $0$ for every $\rho \in L^1(\Lambda^c)$. -/
theorem continuousAt_zero_perronFrobeniusSemigroupOnCompl (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :
    ContinuousAt (fun t : ℝ≥0 ↦ perronFrobeniusSemigroupOnCompl hf hΛ t ρ) 0 :=
  (perronFrobeniusSemigroupOnCompl hf hΛ).continuousAt_zero ρ

/-- Right-hand strong continuity at $0$ in real time:
$\lim_{t \to 0,\, t \ge 0} \mathbb{T}_t \rho = \rho$ for all $\rho \in L^1(\Lambda^c)$. -/
theorem tendsto_perronFrobeniusSemigroupOnCompl_nhdsWithin_zero (hf : ContDiff ℝ 1 f)
    (hΛ : IsInvariantSet f Λ)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :
    Tendsto (fun t : ℝ ↦ (perronFrobeniusSemigroupOnCompl hf hΛ).realOperator t ρ)
      (𝓝[≥] 0) (𝓝 ρ) := by
  have hcont := (perronFrobeniusSemigroupOnCompl hf hΛ).realOperator_continuousAt_zero ρ
  rw [ContinuousAt, StronglyContinuousSemigroup.realOperator_zero_apply] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- Contraction bound: $\|\mathbb{T}_t \rho\|_{L^1(\Lambda^c)} \le \|\rho\|_{L^1(\Lambda^c)}$ for
all $t \ge 0$ and $\rho \in L^1(\Lambda^c)$. -/
theorem norm_perronFrobeniusOperator_le (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t : ℝ} (ht : 0 ≤ t)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)) :
    ‖perronFrobeniusOperator hf hΛ ht ρ‖ ≤ ‖ρ‖ := by
  rw [perronFrobeniusOperator_def]
  exact ODE.norm_perronFrobeniusOp_apply_le volume hf hΛ.measurableSet_compl t _ ρ

/-- Positivity of the Perron–Frobenius semigroup: $\rho \ge 0 \implies \mathbb{T}_t \rho \ge 0$
for all $t \ge 0$. -/
theorem perronFrobeniusOperator_nonneg (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ)
    {t : ℝ} (ht : 0 ≤ t)
    {ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)} (hρ : 0 ≤ ρ) :
    0 ≤ perronFrobeniusOperator hf hΛ ht ρ := by
  rw [perronFrobeniusOperator_def]
  exact ODE.perronFrobeniusOp_nonneg volume hf hΛ.measurableSet_compl t _ hρ

/-- Complete statement that $\{\mathbb{T}_t\}_{t \ge 0}$ is a positive strongly continuous
semigroup of contractions on $L^1(\Lambda^c)$. -/
theorem perronFrobenius_semigroup_properties (hf : ContDiff ℝ 1 f) (hΛ : IsInvariantSet f Λ) :
    (perronFrobeniusOperator hf hΛ (le_refl (0 : ℝ)) =
        ContinuousLinearMap.id ℝ
          (Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ))) ∧
      (∀ (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 ≤ τ),
        perronFrobeniusOperator hf hΛ (add_nonneg ht hτ) =
          (perronFrobeniusOperator hf hΛ ht).comp (perronFrobeniusOperator hf hΛ hτ)) ∧
      (∀ ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ),
        Tendsto (fun t : ℝ ↦ (perronFrobeniusSemigroupOnCompl hf hΛ).realOperator t ρ)
          (𝓝[≥] 0) (𝓝 ρ)) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t)
        (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)),
        ‖perronFrobeniusOperator hf hΛ ht ρ‖ ≤ ‖ρ‖) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t)
        (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Λᶜ)),
        0 ≤ ρ → 0 ≤ perronFrobeniusOperator hf hΛ ht ρ) :=
  ⟨perronFrobeniusOperator_zero hf hΛ,
    fun _ _ ht hτ ↦ perronFrobeniusOperator_add hf hΛ ht hτ,
    tendsto_perronFrobeniusSemigroupOnCompl_nhdsWithin_zero hf hΛ,
    fun _ ht ρ ↦ norm_perronFrobeniusOperator_le hf hΛ ht ρ,
    fun _ ht _ hρ ↦ perronFrobeniusOperator_nonneg hf hΛ ht hρ⟩

end SemigroupProperties

/-! ### 4. Backward Semigroup, Non-Injectivity under Escape, and Isometric Group Extension -/

section BackwardAndIsometricGroup

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Full-space Perron–Frobenius operator $\mathbb{T}_t : L^1(\mathbb{R}^n) \to L^1(\mathbb{R}^n)$
for arbitrary $t \in \mathbb{R}$ (corresponding to $\Lambda = \emptyset$, $\Lambda^c =
\mathbb{R}^n$). -/
def perronFrobeniusUnivOperator (hf : ContDiff ℝ 1 f) (t : ℝ) :
    Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ) →L[ℝ]
      Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ) :=
  ODE.perronFrobeniusOp volume f hf MeasurableSet.univ t (fun _ _ ↦ mem_univ _)

/-- Unfolding equation for `perronFrobeniusUnivOperator`. -/
theorem perronFrobeniusUnivOperator_def (hf : ContDiff ℝ 1 f) (t : ℝ) :
    perronFrobeniusUnivOperator hf t =
      ODE.perronFrobeniusOp volume f hf MeasurableSet.univ t (fun _ _ ↦ mem_univ _) := by
  rfl

/-- Applied unfolding equation for `perronFrobeniusUnivOperator`. -/
@[simp, grind =]
theorem perronFrobeniusUnivOperator_apply (hf : ContDiff ℝ 1 f) (t : ℝ)
    (ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ)) :
    perronFrobeniusUnivOperator hf t ρ =
      ODE.perronFrobeniusOp volume f hf MeasurableSet.univ t (fun _ _ ↦ mem_univ _) ρ := by
  rfl

/-- The backward Perron–Frobenius contraction semigroup $s \mapsto \mathbb{T}_{-s}$ ($s \ge 0$)
on $L^1(\mathbb{R}^n)$ when $\Lambda = \emptyset$. -/
def backwardPerronFrobeniusSemigroup (hf : ContDiff ℝ 1 f) :
    ContractionSemigroup (Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ)) :=
  ODE.perronFrobeniusBackwardSemigroup volume f hf

/-- Unfolding equation for `backwardPerronFrobeniusSemigroup`. -/
theorem backwardPerronFrobeniusSemigroup_def (hf : ContDiff ℝ 1 f) :
    backwardPerronFrobeniusSemigroup hf = ODE.perronFrobeniusBackwardSemigroup volume f hf := by
  rfl

/-- Evaluation of `backwardPerronFrobeniusSemigroup` at $s \in \mathbb{R}_{\ge 0}$. -/
@[simp, grind =]
theorem backwardPerronFrobeniusSemigroup_apply (hf : ContDiff ℝ 1 f) (s : ℝ≥0) :
    backwardPerronFrobeniusSemigroup hf s = perronFrobeniusUnivOperator hf (-s.1) := by
  rw [backwardPerronFrobeniusSemigroup_def, ODE.perronFrobeniusBackwardSemigroup_apply,
    perronFrobeniusUnivOperator_def]

/-- If $M \cap D_t = \emptyset$ and $\rho \in L^1(\mathbb{R}^n)$ is supported on $M$ (vanishes
almost everywhere on $M^c$), then $\mathbb{T}_t \rho = 0$. -/
theorem perronFrobeniusUnivOperator_eq_zero_of_disjoint (hf : ContDiff ℝ 1 f) (t : ℝ)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : Disjoint M (flowDomainSlice f t))
    {ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ)}
    (hρ : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Mᶜ), ρ x = 0) :
    perronFrobeniusUnivOperator hf t ρ = 0 := by
  rw [flowDomainSlice_def] at hM
  rw [perronFrobeniusUnivOperator_def]
  exact ODE.perronFrobeniusOp_eq_zero_of_disjoint_flowSlice volume hf t hM hρ

/-- If a Borel measurable set $M \subseteq \mathbb{R}^n$ of positive Lebesgue measure satisfies
$M \cap D_t = \emptyset$, then $\mathbb{T}_t$ annihilates a nonzero element supported on $M$ and
is therefore not injective. -/
theorem exists_ne_zero_perronFrobeniusUnivOperator_eq_zero_of_disjoint (hf : ContDiff ℝ 1 f)
    (t : ℝ) {M : Set (EuclideanSpace ℝ (Fin n))} (hMm : MeasurableSet M)
    (hMpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) M)
    (hdisj : Disjoint M (flowDomainSlice f t)) :
    (∃ ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ), ρ ≠ 0 ∧
        (∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Mᶜ), ρ x = 0) ∧
        perronFrobeniusUnivOperator hf t ρ = 0) ∧
      ¬ Function.Injective (perronFrobeniusUnivOperator hf t) := by
  have huniv : (⋃ k : ℕ, ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = univ :=
    eq_univ_of_forall fun x ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.mpr ⟨k, by rw [mem_ball, dist_zero_right]; linarith⟩
  have hne : ¬ ∀ k : ℕ,
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (M ∩ ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = 0 := fun hall ↦
    hMpos.ne' (by rw [← inter_univ M, ← huniv, inter_iUnion]; exact measure_iUnion_null hall)
  push Not at hne
  obtain ⟨k, hk⟩ := hne
  let B := M ∩ ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)
  have hBm : MeasurableSet B := hMm.inter isOpen_ball.measurableSet
  have hBfin : (volume : Measure (EuclideanSpace ℝ (Fin n))) B < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hint : Integrable (B.indicator fun _ ↦ (1 : ℝ))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ) := by
    rw [Measure.restrict_univ, integrable_indicator_iff hBm]
    exact integrableOn_const hBfin.ne
  let ρ : Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ) :=
    (memLp_one_iff_integrable.mpr hint).toLp (B.indicator fun _ ↦ (1 : ℝ))
  have hae : ⇑ρ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ]
      B.indicator fun _ ↦ (1 : ℝ) :=
    (memLp_one_iff_integrable.mpr hint).coeFn_toLp
  have hae_vol : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ρ x = B.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [(ae_restrict_iff' MeasurableSet.univ).mp hae] with x hx
    exact hx (mem_univ x)
  have hsupp : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Mᶜ), ρ x = 0 := by
    filter_upwards [ae_restrict_of_ae hae_vol, ae_restrict_mem hMm.compl] with x hx hxM
    have hxB : x ∉ B := fun h ↦ hxM h.1
    rw [hx, indicator_of_notMem hxB]
  have hT0 : perronFrobeniusUnivOperator hf t ρ = 0 :=
    perronFrobeniusUnivOperator_eq_zero_of_disjoint hf t hdisj hsupp
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by
    have hnorm : ‖ρ‖ = ((volume : Measure (EuclideanSpace ℝ (Fin n))) B).toReal := by
      rw [lp1_norm_eq_integral_abs]
      have habs : (fun x ↦ |ρ x|) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict univ]
          B.indicator fun _ ↦ (1 : ℝ) := by
        filter_upwards [hae] with x hx
        rw [hx, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
      rw [integral_congr_ae habs, Measure.restrict_univ, integral_indicator hBm,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [h0, norm_zero] at hnorm
    exact (ENNReal.toReal_pos hk hBfin.ne).ne' hnorm.symm
  refine ⟨⟨ρ, hρ_ne, hsupp, hT0⟩, fun hinj ↦ hρ_ne (hinj ?_)⟩
  rw [hT0, map_zero]

/-- If $D_{t_0} = \mathbb{R}^n$ for one $t_0 > 0$, then $D_t = \mathbb{R}^n$ and $\mathbb{T}_t$ is
an isometry on $L^1(\mathbb{R}^n)$ for every $t \ge 0$. -/
theorem flowDomainSlice_eq_univ_and_isometry_of_pos (hf : ContDiff ℝ 1 f) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hD : flowDomainSlice f t₀ = univ) {t : ℝ} (ht : 0 ≤ t) :
    flowDomainSlice f t = univ ∧ Isometry (perronFrobeniusUnivOperator hf t) := by
  rw [flowDomainSlice_def] at hD ⊢
  have hDt : ODE.flowSlice (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t = univ :=
    ODE.flowSlice_eq_univ_of_pos_of_flowSlice_eq_univ hf ht₀ hD ht
  refine ⟨hDt, ?_⟩
  rw [perronFrobeniusUnivOperator_def]
  exact ODE.perronFrobeniusOp_isometry_of_flowSlice_eq_univ volume hf hDt

/-- If $D_{t_0} = \mathbb{R}^n$ for one $t_0 < 0$, then $D_t = \mathbb{R}^n$ and $\mathbb{T}_t$ is
an isometry on $L^1(\mathbb{R}^n)$ for every $t \le 0$ (so the backward semigroup is
isometric). -/
theorem flowDomainSlice_eq_univ_and_isometry_of_neg (hf : ContDiff ℝ 1 f) {t₀ : ℝ} (ht₀ : t₀ < 0)
    (hD : flowDomainSlice f t₀ = univ) {t : ℝ} (ht : t ≤ 0) :
    flowDomainSlice f t = univ ∧ Isometry (perronFrobeniusUnivOperator hf t) := by
  rw [flowDomainSlice_def] at hD ⊢
  have hDt : ODE.flowSlice (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t = univ :=
    ODE.flowSlice_eq_univ_of_neg_of_flowSlice_eq_univ hf ht₀ hD ht
  refine ⟨hDt, ?_⟩
  rw [perronFrobeniusUnivOperator_def]
  exact ODE.perronFrobeniusOp_isometry_of_flowSlice_eq_univ volume hf hDt

/-- If $D_{t_1} = \mathbb{R}^n$ for some $t_1 > 0$ and $D_{t_2} = \mathbb{R}^n$ for some
$t_2 < 0$, then the vector field $f$ is complete on $\mathbb{R}$. -/
theorem isCompleteVectorField_of_pos_neg_flowDomainSlice_eq_univ (hf : ContDiff ℝ 1 f)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hD₁ : flowDomainSlice f t₁ = univ)
    (ht₂ : t₂ < 0) (hD₂ : flowDomainSlice f t₂ = univ) :
    IsCompleteVectorField (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f := by
  refine (isCompleteVectorField_iff_maximalIntegralCurveInterval
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (v := f)).mpr fun x ↦ ?_
  refine eq_univ_of_forall fun t ↦ mem_flowDomain.mp ?_
  rcases le_total 0 t with ht | ht
  · have h := (flowDomainSlice_eq_univ_and_isometry_of_pos hf ht₁ hD₁ ht).1
    exact mem_flowInterval.mp (mem_flowDomainSlice.mp (h.symm ▸ mem_univ x))
  · have h := (flowDomainSlice_eq_univ_and_isometry_of_neg hf ht₂ hD₂ ht).1
    exact mem_flowInterval.mp (mem_flowDomainSlice.mp (h.symm ▸ mem_univ x))

/-- When $f$ is complete, `ODE.perronFrobeniusGroup` extends `perronFrobeniusUnivOperator` to a
strongly continuous group of linear isometries on $L^1(\mathbb{R}^n)$ with inverse
$\mathbb{T}_t^{-1} = \mathbb{T}_{-t}$. -/
theorem perronFrobeniusGroup_isometry_and_symm (hf : ContDiff ℝ 1 f)
    (hc : IsCompleteVectorField (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f) (t : ℝ) :
    ODE.perronFrobeniusGroup volume f hf hc t = perronFrobeniusUnivOperator hf t ∧
      Isometry (ODE.perronFrobeniusGroup volume f hf hc t) ∧
      ((ODE.perronFrobeniusGroup volume f hf hc).toContinuousLinearEquiv
        t).symm.toContinuousLinearMap =
        ODE.perronFrobeniusGroup volume f hf hc (-t) :=
  ⟨by rw [ODE.perronFrobeniusGroup_apply, perronFrobeniusUnivOperator_def],
    ODE.perronFrobeniusGroup_isometry volume f hf hc t,
    ODE.perronFrobeniusGroup_neg_eq_symm volume f hf hc t⟩

end BackwardAndIsometricGroup

end Papers.arxiv_2607_07331
