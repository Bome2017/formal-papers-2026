module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.TwoMarginalDecomposition

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Generators

/-!
# Two-Marginal Mixture Equivalence and Minimizer Characterization

This module formalizes the main equivalence and minimizer characterization theorems of Section 4.1
of Luo and Zhang (*Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures
with Application to Domain Adaptation*, `arXiv:2606.26482v1`), all proved under standard Lean axioms
inside `namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Main equivalence and minimizer characterization**:
  `Papers.«arxiv-2606.26482».admissibleMixtureCost_eq_ofReal_phi_mixtureDist`,
  `Papers.«arxiv-2606.26482».admissibleMixtureDist_eq_mixtureDist`,
  `Papers.«arxiv-2606.26482».exists_isMinOn_admissibleMixtureCost`,
  `Papers.«arxiv-2606.26482».isMinOn_discreteMixtureObj_iff_eq`,
  `Papers.«arxiv-2606.26482».mem_argmin_admissibleMixtureCost_iff_of_posRepr`,
  `Papers.«arxiv-2606.26482».mem_argmin_admissibleMixtureCost_iff`,
  `Papers.«arxiv-2606.26482».mem_argmin_admissibleMixtureCost_iff_isMinOn`.
- **Non-vacuity concrete witness**:
  `Papers.«arxiv-2606.26482».twoMarginal_dirac_fin_two_witness`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 4.1
  (`\label{thm:two marginal equivalent}`, `\label{eq:admissible mixture distance}`,
  `\label{eq:mixture minimizer}`, lines 635–697):
  - Equivalence $\mathrm{MW}_{\mathcal{A},\varphi}^d(\nu_0,\nu_1) =
    W_{\mathcal{A},\varphi}(\nu_0,\nu_1)$ with $W = W_\varphi^d$ under
    `IsIdentifiableMixtureFamily A` and $\mathcal{A} \subseteq \mathcal{P}_\varphi^d(X)$.
  - Characterization of minimizers as mixtures $\sum_{j_0,j_1} w_{j_0,j_1}^\ast
    \gamma_{j_0,j_1}$ of optimal atom couplings along optimal discrete couplings.
- The dictionary inclusions, coupling decomposition lemma, and upper/lower bounds appear in
  `Papers/arxiv-2606.26482/TwoMarginalDecomposition.lean`.

## Formalization notes

- In the proof of Theorem 4.1 (line 682 of `ex_article_my.tex`), the displayed conditional component
  coupling $\gamma'_{j_0,j_1}$ omits the mixture weight factor $\lambda_j$ inside the sum
  $\frac{1}{w'_{j_0,j_1}} \sum_{j \in \Lambda_{0,j_0}\cap \Lambda_{1,j_1}} \gamma_j$ (which fails
  to be a probability measure when the $\lambda_j$ are non-uniform), and line 691 writes a single
  sum $\sum_{j=1}^J w'_j \varphi(W_\varphi^d(\mu_{0,j'_0},\mu_{1,j'_1}))$ instead of the double
  sum over $(j_0, j_1)$. The formalized proof uses the properly weighted convex combination
  $(w'_{j_0,j_1})^{-1} \sum_{j \in \Lambda_{j_0,j_1}} \lambda_j \gamma_j$ and the double sum over
  $(j_0, j_1)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Two-Marginal Equivalence and Minimizer Characterization -/

section MainEquivalence

/-- Exact evaluation of `admissibleMixtureCost` via `mixtureDist` under mixture identifiability. -/
theorem admissibleMixtureCost_eq_ofReal_phi_mixtureDist {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) (ν₀ ν₁ : mixtureFamily A) :
    admissibleMixtureCost A φ ν₀.1 ν₁.1 =
      ENNReal.ofReal
        (φ (mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁)) := by
  have hdist :
      admissibleMixtureDist A φ ν₀.1 ν₁.1 =
        mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁ :=
    le_antisymm (admissibleMixtureDist_le_mixtureDist hφ hA ν₀ ν₁)
      (mixtureDist_le_admissibleMixtureDist hId hφ hA ν₀ ν₁)
  have hlt : admissibleMixtureCost A φ ν₀.1 ν₁.1 < ⊤ :=
    admissibleMixtureCost_lt_top hφ hA ν₀ ν₁
  have hinv_lt : Real.invENNReal φ (admissibleMixtureCost A φ ν₀.1 ν₁.1) < ⊤ :=
    invENNReal_lt_top_iff.mpr hlt
  have hnn : 0 ≤ admissibleMixtureDist A φ ν₀.1 ν₁.1 := by
    rw [admissibleMixtureDist_def]
    exact ENNReal.toReal_nonneg
  calc
    admissibleMixtureCost A φ ν₀.1 ν₁.1
        = Real.applyENNReal φ (Real.invENNReal φ (admissibleMixtureCost A φ ν₀.1 ν₁.1)) :=
          (applyENNReal_invENNReal hφ _).symm
    _ = Real.applyENNReal φ (ENNReal.ofReal (admissibleMixtureDist A φ ν₀.1 ν₁.1)) := by
          rw [admissibleMixtureDist_def, ENNReal.ofReal_toReal hinv_lt.ne]
    _ = ENNReal.ofReal (φ (admissibleMixtureDist A φ ν₀.1 ν₁.1)) :=
          Real.applyENNReal_ofReal φ hnn
    _ = ENNReal.ofReal
          (φ (mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁)) := by
          rw [hdist]

/-- **Theorem 4.1 (`thm:two marginal equivalent`)**: Under mixture identifiability of `A` and
$\mathcal{A} \subseteq \mathcal{P}_\varphi^d(X)$, the mixture-restricted continuous transport
distance $\mathrm{MW}_{\mathcal{A},\varphi}^d(\nu_0, \nu_1)$ coincides with the discrete mixture
distance $W_{\mathcal{A},\varphi}(\nu_0, \nu_1)$ with atomic metric $W_\varphi^d$. -/
theorem admissibleMixtureDist_eq_mixtureDist {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) (ν₀ ν₁ : mixtureFamily A) :
    admissibleMixtureDist A φ ν₀.1 ν₁.1 =
      mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁ :=
  le_antisymm (admissibleMixtureDist_le_mixtureDist hφ hA ν₀ ν₁)
    (mixtureDist_le_admissibleMixtureDist hId hφ hA ν₀ ν₁)

/-- Existence of a minimizer in `mixtureFamily (optimalAtomCouplings φ A)` attaining
`admissibleMixtureCost A φ ν₀.1 ν₁.1`. -/
theorem exists_isMinOn_admissibleMixtureCost {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) (ν₀ ν₁ : mixtureFamily A) :
    let adm : Set (Measure (X × X)) :=
      {γ | γ ∈ mixtureFamily (atomCouplings A) ∧ IsCoupling γ ν₀.1 ν₁.1}
    ∃ γ ∈ adm,
      IsMinOn (fun γ' : Measure (X × X) ↦
          ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ') adm γ ∧
        γ ∈ mixtureFamily (optimalAtomCouplings φ A) ∧
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ = admissibleMixtureCost A φ ν₀.1 ν₁.1 := by
  intro adm
  obtain ⟨J₀, _, lam₀, μ₀, hp₀, _, hν₀⟩ := exists_posInjRepr_of_mem_mixtureFamily ν₀
  obtain ⟨J₁, _, lam₁, μ₁, hp₁, _, hν₁⟩ := exists_posInjRepr_of_mem_mixtureFamily ν₁
  obtain ⟨w, hw, _, hd⟩ := exists_isDiscreteCoupling_discreteMixtureDist_eq
    (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ hp₀.isWeightVec hp₁.isWeightVec μ₀ μ₁
  have _ : ∀ j₀, IsProbabilityMeasure (μ₀ j₀).1 := fun j₀ ↦
    ((hasFinitePhiMoment_iff φ _).mp (hA _ (μ₀ j₀).2)).1
  have _ : ∀ j₁, IsProbabilityMeasure (μ₁ j₁).1 := fun j₁ ↦
    ((hasFinitePhiMoment_iff φ _).mp (hA _ (μ₁ j₁).2)).1
  choose γ_atom hγ_atom using fun j₀ j₁ ↦ exists_isOptimalPhiCoupling hφ (μ₀ j₀).1 (μ₁ j₁).1
  let γ_star : Measure (X × X) := ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • γ_atom j₀ j₁
  have hγ_opt_mix : γ_star ∈ mixtureFamily (optimalAtomCouplings φ A) :=
    mem_mixtureFamily_optimalAtomCouplings_of_isOptimalPhiCoupling hp₀.isWeightVec hw hγ_atom
  have hγ_adm : γ_star ∈ adm :=
    ⟨mixtureFamily_optimalAtomCouplings_subset φ A hγ_opt_mix, by
      rw [hν₀, hν₁]
      exact isCoupling_sum_smul_of_isDiscreteCoupling hw
        fun j₀ j₁ ↦ ((isOptimalPhiCoupling_iff φ _ _ _).mp (hγ_atom j₀ j₁)).1⟩
  have hsum_nn : 0 ≤ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) :=
    Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
      mul_nonneg (hw.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))
  have hmix_eq := mixtureDist_eq_discreteMixtureDist hId
    (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁
    hp₀.isWeightVec hν₀ hp₁.isWeightVec hν₁
  have hphi_eq :
      ∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) =
        φ (mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁) := by
    rw [hmix_eq, hd, Real.apply_invNonneg hφ.bijOn hsum_nn]
  have hcost_eq :
      ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ_star =
        admissibleMixtureCost A φ ν₀.1 ν₁.1 := by
    rw [lintegral_applyENNReal_sum_smul_isOptimalPhiCoupling hφ hA hw.nonneg hγ_atom, hphi_eq,
      admissibleMixtureCost_eq_ofReal_phi_mixtureDist hId hφ hA ν₀ ν₁]
  refine ⟨γ_star, hγ_adm, fun γ' hγ' ↦ ?_, hγ_opt_mix, hcost_eq⟩
  change ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ_star ≤
    ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ'
  rw [hcost_eq, admissibleMixtureCost_def]
  exact iInf₂_le γ' hγ'

/-- Equivalence between discrete objective minimization and `discreteMixtureDist = invNonneg`. -/
theorem isMinOn_discreteMixtureObj_iff_eq {α : Type*} {W : α → α → ℝ} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁) (μ₀ : J₀ → α) (μ₁ : J₁ → α)
    {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w) :
    IsMinOn (fun w' : J₀ → J₁ → ℝ ↦ ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)))
        {w' | IsDiscreteCoupling lam₀ lam₁ w'} w ↔
      discreteMixtureDist W φ lam₀ μ₀ lam₁ μ₁ =
        Real.invNonneg φ (∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) := by
  obtain ⟨w₀, hw₀, hsInf, hd₀⟩ :=
    exists_isDiscreteCoupling_discreteMixtureDist_eq W φ hlam₀ hlam₁ μ₀ μ₁
  have hnn : ∀ {v}, IsDiscreteCoupling lam₀ lam₁ v →
      0 ≤ ∑ j₀, ∑ j₁, v j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) := fun hv ↦
    Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
      mul_nonneg (hv.nonneg j₀ j₁) (hφ.bijOn.mapsTo (hW_nonneg _ _))
  have hcont : Continuous fun w' : J₀ → J₁ → ℝ ↦
      ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) :=
    continuous_finsetSum _ fun j₀ _ ↦ continuous_finsetSum _ fun j₁ _ ↦
      (((continuous_apply j₁).comp (continuous_apply j₀)) :
        Continuous (fun w' : J₀ → J₁ → ℝ ↦ w' j₀ j₁)).mul continuous_const
  constructor
  · intro hmin
    have hle : ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) ≤
        ∑ j₀, ∑ j₁, w₀ j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) := hmin hw₀
    have hge : ∑ j₀, ∑ j₁, w₀ j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) ≤
        ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) := by
      rw [hsInf]
      exact csInf_le ((isCompact_setOf_isDiscreteCoupling lam₀ lam₁).image hcont).bddBelow
        ⟨w, hw, rfl⟩
    rw [hd₀, le_antisymm hge hle]
  · intro heq w' hw'
    have heq' :
        Real.invNonneg φ (∑ j₀, ∑ j₁, w₀ j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) =
          Real.invNonneg φ (∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) := by
      rw [← hd₀, heq]
    have hsum_eq : ∑ j₀, ∑ j₁, w₀ j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) =
        ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) :=
      hφ.strictMonoOn_invNonneg.injOn (hnn hw₀) (hnn hw) heq'
    change ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) ≤
      ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))
    rw [← hsum_eq, hsInf]
    exact csInf_le ((isCompact_setOf_isDiscreteCoupling lam₀ lam₁).image hcont).bddBelow
      ⟨w', hw', rfl⟩

/-- **Minimizer characterization (`eq:mixture minimizer`)** for strictly positive injective
representations `(lam₀, μ₀)` and `(lam₁, μ₁)`. -/
theorem mem_argmin_admissibleMixtureCost_iff_of_posRepr {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {ν₀ ν₁ : mixtureFamily A}
    {J₀ J₁ : ℕ} {lam₀ : Fin J₀ → ℝ} (hp₀ : IsPosWeightVec lam₀) {μ₀ : Fin J₀ → A}
    (hinj₀ : Function.Injective (fun j₀ ↦ (μ₀ j₀).1))
    (hν₀ : ν₀.1 = ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1)
    {lam₁ : Fin J₁ → ℝ} (hp₁ : IsPosWeightVec lam₁) {μ₁ : Fin J₁ → A}
    (hinj₁ : Function.Injective (fun j₁ ↦ (μ₁ j₁).1))
    (hν₁ : ν₁.1 = ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1)
    (γ : Measure (X × X)) :
    (γ ∈ mixtureFamily (atomCouplings A) ∧ IsCoupling γ ν₀.1 ν₁.1 ∧
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ = admissibleMixtureCost A φ ν₀.1 ν₁.1) ↔
      ∃ (w : Fin J₀ → Fin J₁ → ℝ) (γ_atom : Fin J₀ → Fin J₁ → Measure (X × X)),
        IsDiscreteCoupling lam₀ lam₁ w ∧
        discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ lam₀ μ₀ lam₁ μ₁ =
          Real.invNonneg φ
            (∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) ∧
        (∀ j₀ j₁, IsOptimalPhiCoupling φ (γ_atom j₀ j₁) (μ₀ j₀).1 (μ₁ j₁).1) ∧
        γ = ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • γ_atom j₀ j₁ := by
  have hmix_eq := mixtureDist_eq_discreteMixtureDist hId
    (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁
    hp₀.isWeightVec hν₀ hp₁.isWeightVec hν₁
  have hcost_eq := admissibleMixtureCost_eq_ofReal_phi_mixtureDist hId hφ hA ν₀ ν₁
  constructor
  · rintro ⟨hγ_mix, hγ_coup, hγ_cost⟩
    obtain ⟨w', γ', hw', hγ'_coup, hγ'_opt0, hγ_eq⟩ :=
      exists_coupling_decomposition_of_mem_mixtureFamily hId hφ
        (fun μ hμ ↦ ((hasFinitePhiMoment_iff φ μ).mp (hA μ hμ)).1)
        hp₀ hinj₀ hν₀ hp₁ hinj₁ hν₁ hγ_mix hγ_coup
    let c : X × X → ℝ≥0∞ := fun z ↦ Real.applyENNReal φ (edist z.1 z.2)
    let f : Fin J₀ × Fin J₁ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (w' p.1 p.2) *
        ENNReal.ofReal (φ (phiWassersteinDist φ (μ₀ p.1).1 (μ₁ p.2).1))
    let g : Fin J₀ × Fin J₁ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (w' p.1 p.2) * ∫⁻ z, c z ∂(γ' p.1 p.2)
    have hfg_le : ∀ p, f p ≤ g p := fun p ↦ by
      dsimp only [f, g]
      gcongr
      rw [← phiTransportCost_eq_applyENNReal_phiWassersteinDist hφ
        (hA _ (μ₀ p.1).2) (hA _ (μ₁ p.2).2), phiTransportCost_def]
      exact iInf₂_le (γ' p.1 p.2) (hγ'_coup p.1 p.2)
    have hg_sum : ∑ p : Fin J₀ × Fin J₁, g p =
        ENNReal.ofReal
          (φ (mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁)) := by
      rw [Fintype.sum_prod_type]
      calc
        ∑ j₀, ∑ j₁, ENNReal.ofReal (w' j₀ j₁) * ∫⁻ z, c z ∂(γ' j₀ j₁)
            = ∫⁻ z, c z ∂(∑ j₀, ∑ j₁, ENNReal.ofReal (w' j₀ j₁) • γ' j₀ j₁) := by
              simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
        _ = ∫⁻ z, c z ∂γ := by rw [← hγ_eq]
        _ = admissibleMixtureCost A φ ν₀.1 ν₁.1 := hγ_cost
        _ = ENNReal.ofReal
              (φ (mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁)) :=
              hcost_eq
    have hf_sum : ∑ p : Fin J₀ × Fin J₁, f p =
        ENNReal.ofReal
          (∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) := by
      rw [Fintype.sum_prod_type, ENNReal.ofReal_sum_of_nonneg (fun j₀ _ ↦
        Finset.sum_nonneg fun j₁ _ ↦
          mul_nonneg (hw'.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _)))]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦
        mul_nonneg (hw'.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))]
      exact Finset.sum_congr rfl fun j₁ _ ↦ by
        simp only [f, ENNReal.ofReal_mul (hw'.nonneg j₀ j₁)]
    have hsum_nn : 0 ≤ ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) :=
      Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
        mul_nonneg (hw'.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))
    have hdisc_le := discreteMixtureDist_le_of_isDiscreteCoupling hφ
      (fun a b : A ↦ phiWassersteinDist_nonneg φ a.1 b.1)
      hp₀.isWeightVec hp₁.isWeightVec μ₀ μ₁ hw'
    have hmix_nn :
        0 ≤ mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁ :=
      mixtureDist_nonneg _ hφ ν₀ ν₁
    have hphi_le :
        φ (mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁) ≤
          ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) := by
      rw [hmix_eq]
      exact (hφ.monotoneOn (by rw [← hmix_eq]; exact hmix_nn)
        (Real.invNonneg_nonneg hφ.bijOn _) hdisc_le).trans_eq
        (Real.apply_invNonneg hφ.bijOn hsum_nn)
    have hsum_eq_enn : ∑ p, f p = ∑ p, g p := by
      refine le_antisymm (Finset.sum_le_sum fun p _ ↦ hfg_le p) ?_
      rw [hf_sum, hg_sum]
      exact ENNReal.ofReal_le_ofReal hphi_le
    have hinv_eq :
        discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ lam₀ μ₀ lam₁ μ₁ =
          Real.invNonneg φ
            (∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) := by
      have hof : ENNReal.ofReal
          (∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) =
          ENNReal.ofReal
            (φ (mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁)) :=
        hf_sum.symm.trans (hsum_eq_enn.trans hg_sum)
      have hr : ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) =
          φ (mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁) :=
        (ENNReal.ofReal_eq_ofReal_iff hsum_nn (hφ.bijOn.mapsTo hmix_nn)).mp hof
      rw [hr, Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn hmix_nn, hmix_eq]
    have hg_ne_top : ∀ p, g p ≠ ⊤ := fun p ↦ by
      have hle : g p ≤ ∑ q, g q := Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ p)
      exact ne_top_of_le_ne_top (hg_sum ▸ ENNReal.ofReal_ne_top) hle
    have hf_ne_top : ∀ p, f p ≠ ⊤ := fun p ↦ ne_top_of_le_ne_top (hg_ne_top p) (hfg_le p)
    have hterm_eq : ∀ p, f p = g p := by
      have hreal_eq : ∀ p ∈ (Finset.univ : Finset (Fin J₀ × Fin J₁)),
          (f p).toReal = (g p).toReal :=
        (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
          (fun p _ ↦ ENNReal.toReal_mono (hg_ne_top p) (hfg_le p))).mp (by
            rw [← ENNReal.toReal_sum (fun p _ ↦ hf_ne_top p),
              ← ENNReal.toReal_sum (fun p _ ↦ hg_ne_top p), hsum_eq_enn])
      intro p
      rw [← ENNReal.ofReal_toReal (hf_ne_top p), ← ENNReal.ofReal_toReal (hg_ne_top p),
        hreal_eq p (Finset.mem_univ p)]
    refine ⟨w', γ', hw', hinv_eq, fun j₀ j₁ ↦ ?_, hγ_eq⟩
    rcases eq_or_lt_of_le (hw'.nonneg j₀ j₁) with hw0 | hpos
    · exact hγ'_opt0 j₀ j₁ hw0.symm
    · have hne0 : ENNReal.ofReal (w' j₀ j₁) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
      have hmul := hterm_eq (j₀, j₁)
      dsimp only [f, g] at hmul
      have hc_eq : ∫⁻ z, c z ∂(γ' j₀ j₁) =
          ENNReal.ofReal (φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) :=
        ((ENNReal.mul_right_inj hne0 ENNReal.ofReal_ne_top).mp hmul).symm
      refine (isOptimalPhiCoupling_iff φ _ _ _).mpr ⟨hγ'_coup j₀ j₁, ?_⟩
      rw [hc_eq, phiTransportCost_eq_applyENNReal_phiWassersteinDist hφ
        (hA _ (μ₀ j₀).2) (hA _ (μ₁ j₁).2)]
  · rintro ⟨w, γ_atom, hw, hinv_eq, hγ_opt, rfl⟩
    refine ⟨mixtureFamily_optimalAtomCouplings_subset φ A
      (mem_mixtureFamily_optimalAtomCouplings_of_isOptimalPhiCoupling hp₀.isWeightVec hw hγ_opt),
      ?_, ?_⟩
    · rw [hν₀, hν₁]
      exact isCoupling_sum_smul_of_isDiscreteCoupling hw
        fun j₀ j₁ ↦ ((isOptimalPhiCoupling_iff φ _ _ _).mp (hγ_opt j₀ j₁)).1
    · have hsum_nn : 0 ≤ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) :=
        Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
          mul_nonneg (hw.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))
      rw [lintegral_applyENNReal_sum_smul_isOptimalPhiCoupling hφ hA hw.nonneg hγ_opt, hcost_eq,
        hmix_eq, hinv_eq, Real.apply_invNonneg hφ.bijOn hsum_nn]

private lemma sum_posAtoms_prod_fiber {J₀ J₁ α₀ α₁ M : Type*} [Fintype J₀] [Fintype J₁]
    [DecidableEq α₀] [DecidableEq α₁] [AddCommMonoid M]
    (lam₀ : J₀ → ℝ) (μ₀ : J₀ → α₀) (lam₁ : J₁ → ℝ) (μ₁ : J₁ → α₁) (F : J₀ → J₁ → M)
    (hzero : ∀ j₀ j₁, (μ₀ j₀ ∉ posAtoms lam₀ μ₀ ∨ μ₁ j₁ ∉ posAtoms lam₁ μ₁) → F j₀ j₁ = 0) :
    (∑ a : posAtoms lam₀ μ₀, ∑ b : posAtoms lam₁ μ₁,
      ∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1),
        ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = b.1), F j₀ j₁) =
      ∑ j₀, ∑ j₁, F j₀ j₁ := by
  have hinner (j₀ : J₀) :
      (∑ b : posAtoms lam₁ μ₁, ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = b.1), F j₀ j₁) =
        ∑ j₁, F j₀ j₁ :=
    sum_posAtoms_fiber lam₁ μ₁ (F j₀) fun j₁ hj₁ ↦ hzero j₀ j₁ (Or.inr hj₁)
  calc
    (∑ a : posAtoms lam₀ μ₀, ∑ b : posAtoms lam₁ μ₁,
        ∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1),
          ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = b.1), F j₀ j₁)
        = ∑ a : posAtoms lam₀ μ₀,
            ∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1),
              ∑ b : posAtoms lam₁ μ₁,
                ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = b.1), F j₀ j₁ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : posAtoms lam₀ μ₀,
          ∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1), ∑ j₁, F j₀ j₁ := by
          refine Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun j₀ _ ↦ hinner j₀
    _ = ∑ j₀, ∑ j₁, F j₀ j₁ :=
          sum_posAtoms_fiber lam₀ μ₀ (fun j₀ ↦ ∑ j₁, F j₀ j₁) fun j₀ hj₀ ↦
            Finset.sum_eq_zero fun j₁ _ ↦ hzero j₀ j₁ (Or.inl hj₀)

/-- **Minimizer characterization (`eq:mixture minimizer`)** for arbitrary finite representations
`(lam₀, μ₀)` and `(lam₁, μ₁)` with `IsWeightVec` weights (allowing duplicate atoms or zero
weights). -/
theorem mem_argmin_admissibleMixtureCost_iff {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {ν₀ ν₁ : mixtureFamily A}
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁]
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {μ₀ : J₀ → A}
    (hν₀ : ν₀.1 = ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁) {μ₁ : J₁ → A}
    (hν₁ : ν₁.1 = ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1)
    (γ : Measure (X × X)) :
    (γ ∈ mixtureFamily (atomCouplings A) ∧ IsCoupling γ ν₀.1 ν₁.1 ∧
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ = admissibleMixtureCost A φ ν₀.1 ν₁.1) ↔
      ∃ (w : J₀ → J₁ → ℝ) (γ_atom : J₀ → J₁ → Measure (X × X)),
        IsDiscreteCoupling lam₀ lam₁ w ∧
        discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ lam₀ μ₀ lam₁ μ₁ =
          Real.invNonneg φ
            (∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) ∧
        (∀ j₀ j₁, IsOptimalPhiCoupling φ (γ_atom j₀ j₁) (μ₀ j₀).1 (μ₁ j₁).1) ∧
        γ = ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • γ_atom j₀ j₁ := by
  classical
  have hmix_eq := mixtureDist_eq_discreteMixtureDist hId
    (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁ hlam₀ hν₀ hlam₁ hν₁
  have hcost_eq := admissibleMixtureCost_eq_ofReal_phi_mixtureDist hId hφ hA ν₀ ν₁
  constructor
  · intro hmin
    have hp₀S := isPosWeightVec_mergedWeight hlam₀ μ₀
    have hp₁S := isPosWeightVec_mergedWeight hlam₁ μ₁
    let e₀ : Fin (Fintype.card (posAtoms lam₀ μ₀)) ≃ posAtoms lam₀ μ₀ :=
      (Fintype.equivFin _).symm
    let e₁ : Fin (Fintype.card (posAtoms lam₁ μ₁)) ≃ posAtoms lam₁ μ₁ :=
      (Fintype.equivFin _).symm
    let lam₀r := fun k₀ ↦ mergedWeight lam₀ μ₀ (e₀ k₀).1
    let μ₀r := fun k₀ ↦ (e₀ k₀).1
    let lam₁r := fun k₁ ↦ mergedWeight lam₁ μ₁ (e₁ k₁).1
    let μ₁r := fun k₁ ↦ (e₁ k₁).1
    have hp₀r : IsPosWeightVec lam₀r := isPosWeightVec_iff lam₀r |>.mpr
      ⟨fun k₀ ↦ hp₀S.pos (e₀ k₀), by
        rw [e₀.sum_comp (fun a : posAtoms lam₀ μ₀ ↦ mergedWeight lam₀ μ₀ a.1)]
        exact hp₀S.sum_eq_one⟩
    have hp₁r : IsPosWeightVec lam₁r := isPosWeightVec_iff lam₁r |>.mpr
      ⟨fun k₁ ↦ hp₁S.pos (e₁ k₁), by
        rw [e₁.sum_comp (fun b : posAtoms lam₁ μ₁ ↦ mergedWeight lam₁ μ₁ b.1)]
        exact hp₁S.sum_eq_one⟩
    have hν₀r : ν₀.1 = ∑ k₀, ENNReal.ofReal (lam₀r k₀) • (μ₀r k₀).1 := by
      rw [hν₀, e₀.sum_comp (fun a : posAtoms lam₀ μ₀ ↦
          ENNReal.ofReal (mergedWeight lam₀ μ₀ a.1) • (a.1 : Measure X)),
        sum_smul_mergedWeight_eq hlam₀ μ₀ Subtype.val]
    have hν₁r : ν₁.1 = ∑ k₁, ENNReal.ofReal (lam₁r k₁) • (μ₁r k₁).1 := by
      rw [hν₁, e₁.sum_comp (fun b : posAtoms lam₁ μ₁ ↦
          ENNReal.ofReal (mergedWeight lam₁ μ₁ b.1) • (b.1 : Measure X)),
        sum_smul_mergedWeight_eq hlam₁ μ₁ Subtype.val]
    obtain ⟨w_red, γ_red, hw_red, hinv_red, hγ_red_opt, hγ_eq_red⟩ :=
      (mem_argmin_admissibleMixtureCost_iff_of_posRepr hId hφ hA hp₀r
        (fun _ _ h ↦ e₀.injective (Subtype.ext (Subtype.ext h))) hν₀r
        hp₁r (fun _ _ h ↦ e₁.injective (Subtype.ext (Subtype.ext h))) hν₁r γ).mp hmin
    have _ : ∀ j₀, IsProbabilityMeasure (μ₀ j₀).1 := fun j₀ ↦
      ((hasFinitePhiMoment_iff φ _).mp (hA _ (μ₀ j₀).2)).1
    have _ : ∀ j₁, IsProbabilityMeasure (μ₁ j₁).1 := fun j₁ ↦
      ((hasFinitePhiMoment_iff φ _).mp (hA _ (μ₁ j₁).2)).1
    choose γ_fb hγ_fb using fun j₀ j₁ ↦ exists_isOptimalPhiCoupling hφ (μ₀ j₀).1 (μ₁ j₁).1
    let w : J₀ → J₁ → ℝ := fun j₀ j₁ ↦
      if h₀ : μ₀ j₀ ∈ posAtoms lam₀ μ₀ then
        if h₁ : μ₁ j₁ ∈ posAtoms lam₁ μ₁ then
          (lam₀ j₀ / mergedWeight lam₀ μ₀ (μ₀ j₀)) *
            (lam₁ j₁ / mergedWeight lam₁ μ₁ (μ₁ j₁)) *
            w_red (e₀.symm ⟨μ₀ j₀, h₀⟩) (e₁.symm ⟨μ₁ j₁, h₁⟩)
        else 0
      else 0
    let γ_atom : J₀ → J₁ → Measure (X × X) := fun j₀ j₁ ↦
      if h₀ : μ₀ j₀ ∈ posAtoms lam₀ μ₀ then
        if h₁ : μ₁ j₁ ∈ posAtoms lam₁ μ₁ then
          γ_red (e₀.symm ⟨μ₀ j₀, h₀⟩) (e₁.symm ⟨μ₁ j₁, h₁⟩)
        else γ_fb j₀ j₁
      else γ_fb j₀ j₁
    have hw_not0 {j₀ j₁} (h₀ : μ₀ j₀ ∉ posAtoms lam₀ μ₀) : w j₀ j₁ = 0 := by
      dsimp only [w]; split_ifs; rfl
    have hw_not1 {j₀ j₁} (h₁ : μ₁ j₁ ∉ posAtoms lam₁ μ₁) : w j₀ j₁ = 0 := by
      dsimp only [w]; split_ifs; all_goals rfl
    have hw_dc : IsDiscreteCoupling lam₀ lam₁ w := by
      refine ⟨fun j₀ j₁ ↦ ?_, fun j₀ ↦ ?_, fun j₁ ↦ ?_⟩
      · dsimp only [w]
        split_ifs with h₀ h₁
        · exact mul_nonneg (mul_nonneg
            (div_nonneg (hlam₀.nonneg j₀) (mergedWeight_pos hlam₀ h₀).le)
            (div_nonneg (hlam₁.nonneg j₁) (mergedWeight_pos hlam₁ h₁).le)) (hw_red.nonneg _ _)
        · exact le_rfl
        · exact le_rfl
      · by_cases h₀ : μ₀ j₀ ∈ posAtoms lam₀ μ₀
        · let k₀ := e₀.symm ⟨μ₀ j₀, h₀⟩
          rw [← sum_posAtoms_fiber lam₁ μ₁ (fun j₁ ↦ w j₀ j₁)
              (fun _ h₁ ↦ hw_not1 h₁), ← e₁.sum_comp]
          have hfib (k₁ : Fin (Fintype.card (posAtoms lam₁ μ₁))) :
              ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = (e₁ k₁).1), w j₀ j₁ =
                (lam₀ j₀ / mergedWeight lam₀ μ₀ (μ₀ j₀)) * w_red k₀ k₁ := by
            have hcongr : ∀ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = (e₁ k₁).1),
                w j₀ j₁ = (lam₁ j₁ / mergedWeight lam₁ μ₁ (e₁ k₁).1) *
                  ((lam₀ j₀ / mergedWeight lam₀ μ₀ (μ₀ j₀)) * w_red k₀ k₁) := fun j₁ hj₁ ↦ by
              have hm : μ₁ j₁ = (e₁ k₁).1 := (Finset.mem_filter.mp hj₁).2
              have h₁ : μ₁ j₁ ∈ posAtoms lam₁ μ₁ := hm ▸ (e₁ k₁).2
              have hek : e₁.symm ⟨μ₁ j₁, h₁⟩ = k₁ := by
                rw [← e₁.symm_apply_apply k₁]
                exact congrArg e₁.symm (Subtype.ext hm)
              dsimp only [w]
              split_ifs
              rw [hek, hm]
              change (lam₀ j₀ / mergedWeight lam₀ μ₀ (μ₀ j₀)) *
                  (lam₁ j₁ / mergedWeight lam₁ μ₁ (e₁ k₁).1) * w_red k₀ k₁ = _
              ring
            rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
              sum_div_mergedWeight_eq_one hlam₁ (e₁ k₁).2, one_mul]
          rw [Finset.sum_congr rfl fun k₁ _ ↦ hfib k₁, ← Finset.mul_sum, hw_red.sum_snd k₀]
          have hmk : lam₀r k₀ = mergedWeight lam₀ μ₀ (μ₀ j₀) := by simp [lam₀r, k₀]
          rw [hmk, div_mul_cancel₀ _ (mergedWeight_pos hlam₀ h₀).ne']
        · rw [lam_eq_zero_of_notMem_posAtoms hlam₀ h₀]
          exact Finset.sum_eq_zero fun _ _ ↦ hw_not0 h₀
      · by_cases h₁ : μ₁ j₁ ∈ posAtoms lam₁ μ₁
        · let k₁ := e₁.symm ⟨μ₁ j₁, h₁⟩
          rw [← sum_posAtoms_fiber lam₀ μ₀ (fun j₀ ↦ w j₀ j₁)
              (fun _ h₀ ↦ hw_not0 h₀), ← e₀.sum_comp]
          have hfib (k₀ : Fin (Fintype.card (posAtoms lam₀ μ₀))) :
              ∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = (e₀ k₀).1), w j₀ j₁ =
                (lam₁ j₁ / mergedWeight lam₁ μ₁ (μ₁ j₁)) * w_red k₀ k₁ := by
            have hcongr : ∀ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = (e₀ k₀).1),
                w j₀ j₁ = (lam₀ j₀ / mergedWeight lam₀ μ₀ (e₀ k₀).1) *
                  ((lam₁ j₁ / mergedWeight lam₁ μ₁ (μ₁ j₁)) * w_red k₀ k₁) := fun j₀ hj₀ ↦ by
              have hm : μ₀ j₀ = (e₀ k₀).1 := (Finset.mem_filter.mp hj₀).2
              have h₀ : μ₀ j₀ ∈ posAtoms lam₀ μ₀ := hm ▸ (e₀ k₀).2
              have hek : e₀.symm ⟨μ₀ j₀, h₀⟩ = k₀ := by
                rw [← e₀.symm_apply_apply k₀]
                exact congrArg e₀.symm (Subtype.ext hm)
              dsimp only [w]
              split_ifs
              rw [hek, hm]
              change (lam₀ j₀ / mergedWeight lam₀ μ₀ (e₀ k₀).1) *
                  (lam₁ j₁ / mergedWeight lam₁ μ₁ (μ₁ j₁)) * w_red k₀ k₁ = _
              ring
            rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
              sum_div_mergedWeight_eq_one hlam₀ (e₀ k₀).2, one_mul]
          rw [Finset.sum_congr rfl fun k₀ _ ↦ hfib k₀, ← Finset.mul_sum, hw_red.sum_fst k₁]
          have hmk : lam₁r k₁ = mergedWeight lam₁ μ₁ (μ₁ j₁) := by simp [lam₁r, k₁]
          rw [hmk, div_mul_cancel₀ _ (mergedWeight_pos hlam₁ h₁).ne']
        · rw [lam_eq_zero_of_notMem_posAtoms hlam₁ h₁]
          exact Finset.sum_eq_zero fun _ _ ↦ hw_not1 h₁
    have hγ_atom_opt : ∀ j₀ j₁, IsOptimalPhiCoupling φ (γ_atom j₀ j₁) (μ₀ j₀).1 (μ₁ j₁).1 :=
      fun j₀ j₁ ↦ by
      dsimp only [γ_atom]
      split_ifs with h₀ h₁
      · simpa [μ₀r, μ₁r] using hγ_red_opt (e₀.symm ⟨μ₀ j₀, h₀⟩) (e₁.symm ⟨μ₁ j₁, h₁⟩)
      · exact hγ_fb j₀ j₁
      · exact hγ_fb j₀ j₁
    have hcell_wt (a : posAtoms lam₀ μ₀) (b : posAtoms lam₁ μ₁) :
        ∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1),
          ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = b.1), w j₀ j₁ =
          w_red (e₀.symm a) (e₁.symm b) := by
      have hcongr : ∀ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1),
          ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = b.1), w j₀ j₁ =
            (lam₀ j₀ / mergedWeight lam₀ μ₀ a.1) * w_red (e₀.symm a) (e₁.symm b) := by
        intro j₀ hj₀
        have hm₀ : μ₀ j₀ = a.1 := (Finset.mem_filter.mp hj₀).2
        have h₀ : μ₀ j₀ ∈ posAtoms lam₀ μ₀ := hm₀ ▸ a.2
        have hk₀ : e₀.symm ⟨μ₀ j₀, h₀⟩ = e₀.symm a := congrArg e₀.symm (Subtype.ext hm₀)
        have hinner : ∀ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = b.1),
            w j₀ j₁ = (lam₁ j₁ / mergedWeight lam₁ μ₁ b.1) *
              ((lam₀ j₀ / mergedWeight lam₀ μ₀ a.1) * w_red (e₀.symm a) (e₁.symm b)) := by
          intro j₁ hj₁
          have hm₁ : μ₁ j₁ = b.1 := (Finset.mem_filter.mp hj₁).2
          have h₁ : μ₁ j₁ ∈ posAtoms lam₁ μ₁ := hm₁ ▸ b.2
          have hk₁ : e₁.symm ⟨μ₁ j₁, h₁⟩ = e₁.symm b := congrArg e₁.symm (Subtype.ext hm₁)
          dsimp only [w]
          split_ifs
          rw [hk₀, hk₁, hm₀, hm₁]
          ring
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
          sum_div_mergedWeight_eq_one hlam₁ b.2, one_mul]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
        sum_div_mergedWeight_eq_one hlam₀ a.2, one_mul]
    have hobj_eq :
        ∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) =
          ∑ k₀, ∑ k₁,
            w_red k₀ k₁ * φ (phiWassersteinDist φ (μ₀r k₀).1 (μ₁r k₁).1) := by
      rw [← sum_posAtoms_prod_fiber lam₀ μ₀ lam₁ μ₁
          (fun j₀ j₁ ↦ w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1))
          (fun j₀ j₁ hnot ↦ by rcases hnot with h₀ | h₁ <;> [rw [hw_not0 h₀]; rw [hw_not1 h₁]] <;>
            simp),
        ← e₀.sum_comp]
      refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      rw [← e₁.sum_comp]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      have hcongr : ∀ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = (e₀ k₀).1),
          ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = (e₁ k₁).1),
            w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) =
          (∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = (e₁ k₁).1), w j₀ j₁) *
            φ (phiWassersteinDist φ (μ₀r k₀).1 (μ₁r k₁).1) := fun j₀ hj₀ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j₁ hj₁ ↦ by
          rw [(Finset.mem_filter.mp hj₀).2, (Finset.mem_filter.mp hj₁).2]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hcell_wt (e₀ k₀) (e₁ k₁),
        e₀.symm_apply_apply, e₁.symm_apply_apply]
    have hγ_sum_eq :
        ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • γ_atom j₀ j₁ = γ := by
      rw [← sum_posAtoms_prod_fiber lam₀ μ₀ lam₁ μ₁
          (fun j₀ j₁ ↦ ENNReal.ofReal (w j₀ j₁) • γ_atom j₀ j₁)
          (fun j₀ j₁ hnot ↦ by rcases hnot with h₀ | h₁ <;> [rw [hw_not0 h₀]; rw [hw_not1 h₁]] <;>
            simp),
        ← e₀.sum_comp, hγ_eq_red]
      refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      rw [← e₁.sum_comp]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      have hcongr : ∀ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = (e₀ k₀).1),
          ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = (e₁ k₁).1),
            ENNReal.ofReal (w j₀ j₁) • γ_atom j₀ j₁ =
          (∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = (e₁ k₁).1),
            ENNReal.ofReal (w j₀ j₁)) • γ_red k₀ k₁ := fun j₀ hj₀ ↦ by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
        have hm₀ : μ₀ j₀ = (e₀ k₀).1 := (Finset.mem_filter.mp hj₀).2
        have hm₁ : μ₁ j₁ = (e₁ k₁).1 := (Finset.mem_filter.mp hj₁).2
        have h₀ : μ₀ j₀ ∈ posAtoms lam₀ μ₀ := hm₀ ▸ (e₀ k₀).2
        have h₁ : μ₁ j₁ ∈ posAtoms lam₁ μ₁ := hm₁ ▸ (e₁ k₁).2
        have hk₀ : e₀.symm ⟨μ₀ j₀, h₀⟩ = k₀ := by
          rw [← e₀.symm_apply_apply k₀]
          exact congrArg e₀.symm (Subtype.ext hm₀)
        have hk₁ : e₁.symm ⟨μ₁ j₁, h₁⟩ = k₁ := by
          rw [← e₁.symm_apply_apply k₁]
          exact congrArg e₁.symm (Subtype.ext hm₁)
        simp only [γ_atom, h₀, h₁, ↓reduceDIte, hk₀, hk₁]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul]
      have heq_enn :
          (∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = (e₀ k₀).1),
            ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = (e₁ k₁).1),
              ENNReal.ofReal (w j₀ j₁)) = ENNReal.ofReal (w_red k₀ k₁) := by
        have hcongr_enn : ∀ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = (e₀ k₀).1),
            (∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = (e₁ k₁).1),
              ENNReal.ofReal (w j₀ j₁)) =
            ENNReal.ofReal (∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ μ₁ j₁ = (e₁ k₁).1),
              w j₀ j₁) := fun j₀ _ ↦
          (ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦ hw_dc.nonneg j₀ j₁).symm
        rw [Finset.sum_congr rfl hcongr_enn,
          ← ENNReal.ofReal_sum_of_nonneg (fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
            hw_dc.nonneg j₀ j₁),
          hcell_wt (e₀ k₀) (e₁ k₁), e₀.symm_apply_apply, e₁.symm_apply_apply]
      rw [heq_enn]
    refine ⟨w, γ_atom, hw_dc, ?_, hγ_atom_opt, hγ_sum_eq.symm⟩
    have hdisc_red :
        discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ lam₀ μ₀ lam₁ μ₁ =
          discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1)
            φ lam₀r μ₀r lam₁r μ₁r := by
      rw [← hmix_eq]
      exact mixtureDist_eq_discreteMixtureDist hId
        (fun a b : A ↦ phiWassersteinDist φ a.1 b.1)
        φ ν₀ ν₁ hp₀r.isWeightVec hν₀r hp₁r.isWeightVec hν₁r
    rw [hdisc_red]
    exact hinv_red.trans (congrArg (Real.invNonneg φ) hobj_eq.symm)
  · rintro ⟨w, γ_atom, hw, hinv_eq, hγ_opt, rfl⟩
    refine ⟨mixtureFamily_optimalAtomCouplings_subset φ A
      (mem_mixtureFamily_optimalAtomCouplings_of_isOptimalPhiCoupling hlam₀ hw hγ_opt),
      ?_, ?_⟩
    · rw [hν₀, hν₁]
      exact isCoupling_sum_smul_of_isDiscreteCoupling hw
        fun j₀ j₁ ↦ ((isOptimalPhiCoupling_iff φ _ _ _).mp (hγ_opt j₀ j₁)).1
    · have hsum_nn : 0 ≤ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) :=
        Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
          mul_nonneg (hw.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))
      rw [lintegral_applyENNReal_sum_smul_isOptimalPhiCoupling hφ hA hw.nonneg hγ_opt, hcost_eq,
        hmix_eq, hinv_eq, Real.apply_invNonneg hφ.bijOn hsum_nn]

/-- `IsMinOn`-form of the minimizer characterization (`eq:mixture minimizer`). -/
theorem mem_argmin_admissibleMixtureCost_iff_isMinOn {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) {ν₀ ν₁ : mixtureFamily A}
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁]
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {μ₀ : J₀ → A}
    (hν₀ : ν₀.1 = ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁) {μ₁ : J₁ → A}
    (hν₁ : ν₁.1 = ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1)
    (γ : Measure (X × X)) :
    (γ ∈ mixtureFamily (atomCouplings A) ∧ IsCoupling γ ν₀.1 ν₁.1 ∧
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ = admissibleMixtureCost A φ ν₀.1 ν₁.1) ↔
      ∃ (w : J₀ → J₁ → ℝ) (γ_atom : J₀ → J₁ → Measure (X × X)),
        IsDiscreteCoupling lam₀ lam₁ w ∧
        IsMinOn (fun w' : J₀ → J₁ → ℝ ↦
            ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1))
          {w' | IsDiscreteCoupling lam₀ lam₁ w'} w ∧
        (∀ j₀ j₁, IsOptimalPhiCoupling φ (γ_atom j₀ j₁) (μ₀ j₀).1 (μ₁ j₁).1) ∧
        γ = ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • γ_atom j₀ j₁ := by
  rw [mem_argmin_admissibleMixtureCost_iff hId hφ hA hlam₀ hν₀ hlam₁ hν₁]
  constructor <;> rintro ⟨w, γ_atom, hw, hopt, hγ_opt, rfl⟩ <;>
    refine ⟨w, γ_atom, hw, ?_, hγ_opt, rfl⟩
  · exact (isMinOn_discreteMixtureObj_iff_eq hφ
      (fun a b : A ↦ phiWassersteinDist_nonneg φ a.1 b.1) hlam₀ hlam₁ μ₀ μ₁ hw).mpr hopt
  · exact (isMinOn_discreteMixtureObj_iff_eq hφ
      (fun a b : A ↦ phiWassersteinDist_nonneg φ a.1 b.1) hlam₀ hlam₁ μ₀ μ₁ hw).mp hopt

end MainEquivalence

/-! ### 2. Non-Vacuity Concrete Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete two-marginal Dirac mixture witness on `EuclideanSpace ℝ (Fin 2)` with `φ = id`:
verifies joint satisfiability of `IsIdentifiableMixtureFamily A`, `Real.IsMatkowskiMinkowski id`,
`HasFinitePhiMoment id` on `A`, exact evaluation `admissibleMixtureDist = mixtureDist = 3`, and
optimality of the explicit coupling `(1/3) δ_{(x₀, y₀)} + (2/3) δ_{(x₁, y₁)}`. -/
theorem twoMarginal_dirac_fin_two_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
    let y₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (3 : ℝ)
    let y₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ) +
      EuclideanSpace.single 1 (3 : ℝ)
    let A : Set (Measure (EuclideanSpace ℝ (Fin 2))) := Set.range Measure.dirac
    let lam : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let μ₀ : Fin 2 → A := ![⟨Measure.dirac x₀, x₀, rfl⟩, ⟨Measure.dirac x₁, x₁, rfl⟩]
    let μ₁ : Fin 2 → A := ![⟨Measure.dirac y₀, y₀, rfl⟩, ⟨Measure.dirac y₁, y₁, rfl⟩]
    let ν₀ : mixtureFamily A :=
      ⟨∑ j, ENNReal.ofReal (lam j) • (μ₀ j).1,
        mem_mixtureFamily_iff.mpr ⟨2, inferInstance, fun j ↦ (μ₀ j).1, lam,
          fun j ↦ (μ₀ j).2, ⟨fun j ↦ by fin_cases j <;> norm_num [lam],
            by simp [Fin.sum_univ_two, lam]; norm_num⟩, rfl⟩⟩
    let ν₁ : mixtureFamily A :=
      ⟨∑ j, ENNReal.ofReal (lam j) • (μ₁ j).1,
        mem_mixtureFamily_iff.mpr ⟨2, inferInstance, fun j ↦ (μ₁ j).1, lam,
          fun j ↦ (μ₁ j).2, ⟨fun j ↦ by fin_cases j <;> norm_num [lam],
            by simp [Fin.sum_univ_two, lam]; norm_num⟩, rfl⟩⟩
    let γ_star : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (1 / 3) • Measure.dirac (x₀, y₀) +
        ENNReal.ofReal (2 / 3) • Measure.dirac (x₁, y₁)
    x₀ ≠ x₁ ∧ y₀ ≠ y₁ ∧ IsPosWeightVec lam ∧
      IsIdentifiableMixtureFamily A ∧ Real.IsMatkowskiMinkowski id ∧
      (∀ μ ∈ A, HasFinitePhiMoment id μ) ∧
      admissibleMixtureDist A id ν₀.1 ν₁.1 = 3 ∧
      mixtureDist A (fun a b : A ↦ phiWassersteinDist id a.1 b.1) id ν₀ ν₁ = 3 ∧
      γ_star ∈ mixtureFamily (optimalAtomCouplings id A) ∧
      IsCoupling γ_star ν₀.1 ν₁.1 ∧
      ∫⁻ z, Real.applyENNReal id (edist z.1 z.2) ∂γ_star =
        admissibleMixtureCost A id ν₀.1 ν₁.1 := by
  intro x₀ x₁ y₀ y₁ A lam μ₀ μ₁ ν₀ ν₁ γ_star
  have hx01 : x₀ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [x₀, x₁] at h0
  have hy01 : y₀ ≠ y₁ := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [y₀, y₁] at h0
  have hlam_pos : IsPosWeightVec lam :=
    (isPosWeightVec_iff lam).mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num [lam], by simp [Fin.sum_univ_two, lam]; norm_num⟩
  have hId : IsIdentifiableMixtureFamily A := isIdentifiableMixtureFamily_dirac
  have hφ : Real.IsMatkowskiMinkowski id := Real.isMatkowskiMinkowski_id
  have hA : ∀ μ ∈ A, HasFinitePhiMoment id μ := by
    rintro _ ⟨x, rfl⟩
    exact hasFinitePhiMoment_dirac hφ x
  let pPt : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
  let qPt : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![y₀, y₁]
  have hμ₀_pt : ∀ j : Fin 2, (μ₀ j).1 = Measure.dirac (pPt j) := fun j ↦ by
    fin_cases j <;> rfl
  have hμ₁_pt : ∀ j : Fin 2, (μ₁ j).1 = Measure.dirac (qPt j) := fun j ↦ by
    fin_cases j <;> rfl
  have hw_eval (j₀ j₁ : Fin 2) :
      phiWassersteinDist id (μ₀ j₀).1 (μ₁ j₁).1 = dist (pPt j₀) (qPt j₁) := by
    rw [hμ₀_pt j₀, hμ₁_pt j₁, phiWassersteinDist_dirac hφ]
  have hdist_ge : ∀ i j : Fin 2, (3 : ℝ) ≤ dist (pPt i) (qPt j) := fun i j ↦ by
    have hcoord : (qPt j) 1 - (pPt i) 1 = 3 := by
      fin_cases i <;> fin_cases j <;> simp [pPt, qPt, x₀, x₁, y₀, y₁]
    have hnorm : |(qPt j) 1 - (pPt i) 1| ≤ ‖qPt j - pPt i‖ := by
      simpa using PiLp.norm_apply_le (qPt j - pPt i) 1
    rw [hcoord, abs_of_pos (by norm_num)] at hnorm
    simpa [dist_comm, dist_eq_norm] using hnorm
  have hdist00 : dist (pPt 0) (qPt 0) = 3 := by
    change dist x₀ y₀ = 3
    rw [dist_zero_left]
    simp [y₀]
  have hdist11 : dist (pPt 1) (qPt 1) = 3 := by
    change dist x₁ y₁ = 3
    rw [dist_eq_norm]
    have hsub : x₁ - y₁ = -EuclideanSpace.single (1 : Fin 2) (3 : ℝ) := by
      ext k; fin_cases k <;> simp [x₁, y₁]
    rw [hsub, norm_neg]
    simp
  have hmix_eq :
      mixtureDist A (fun a b : A ↦ phiWassersteinDist id a.1 b.1) id ν₀ ν₁ = 3 := by
    rw [mixtureDist_eq_discreteMixtureDist hId (fun a b : A ↦ phiWassersteinDist id a.1 b.1)
      id ν₀ ν₁ hlam_pos.isWeightVec rfl hlam_pos.isWeightVec rfl]
    obtain ⟨w, hw, _, hd⟩ := exists_isDiscreteCoupling_discreteMixtureDist_eq
      (fun a b : A ↦ phiWassersteinDist id a.1 b.1) id hlam_pos.isWeightVec
      hlam_pos.isWeightVec μ₀ μ₁
    have hle :
        discreteMixtureDist (fun a b : A ↦ phiWassersteinDist id a.1 b.1) id lam μ₀ lam μ₁ ≤
          3 := by
      refine (discreteMixtureDist_le_of_isDiscreteCoupling hφ
        (fun a b : A ↦ phiWassersteinDist_nonneg id a.1 b.1)
        hlam_pos.isWeightVec hlam_pos.isWeightVec μ₀ μ₁
        (isDiscreteCoupling_diag hlam_pos.isWeightVec.nonneg)).trans_eq ?_
      have hsum : (∑ j₀ : Fin 2, ∑ j₁ : Fin 2,
          (if j₀ = j₁ then lam j₀ else 0) *
            id (phiWassersteinDist id (μ₀ j₀).1 (μ₁ j₁).1)) = 3 := by
        simp_rw [hw_eval, id_eq]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [↓reduceIte]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01,
          ite_eq_right_iff.mpr fun h ↦ absurd h h10,
          zero_mul, add_zero, zero_mul, zero_add, hdist00, hdist11]
        simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      change Real.invNonneg id
          (∑ j₀ : Fin 2, ∑ j₁ : Fin 2,
            (if j₀ = j₁ then lam j₀ else 0) *
              id (phiWassersteinDist id (μ₀ j₀).1 (μ₁ j₁).1)) = 3
      rw [hsum]
      simpa only [id_eq] using Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (by norm_num)
    have hge :
        3 ≤ discreteMixtureDist (fun a b : A ↦ phiWassersteinDist id a.1 b.1)
          id lam μ₀ lam μ₁ := by
      rw [hd]
      have hsum_ge : 3 ≤ ∑ j₀ : Fin 2, ∑ j₁ : Fin 2,
          w j₀ j₁ * id (phiWassersteinDist id (μ₀ j₀).1 (μ₁ j₁).1) := by
        calc
          (3 : ℝ) = ∑ j₀ : Fin 2, ∑ j₁ : Fin 2, w j₀ j₁ * 3 := by
              simp_rw [← Finset.sum_mul]
              rw [hw.sum_sum_eq_one hlam_pos.isWeightVec, one_mul]
          _ ≤ ∑ j₀ : Fin 2, ∑ j₁ : Fin 2,
                w j₀ j₁ * id (phiWassersteinDist id (μ₀ j₀).1 (μ₁ j₁).1) := by
              refine Finset.sum_le_sum fun j₀ _ ↦ Finset.sum_le_sum fun j₁ _ ↦ ?_
              rw [hw_eval j₀ j₁, id_eq]
              exact mul_le_mul_of_nonneg_left (hdist_ge j₀ j₁) (hw.nonneg j₀ j₁)
      have hsum_nn : 0 ≤ ∑ j₀ : Fin 2, ∑ j₁ : Fin 2,
          w j₀ j₁ * id (phiWassersteinDist id (μ₀ j₀).1 (μ₁ j₁).1) :=
        Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
          mul_nonneg (hw.nonneg j₀ j₁) (by rw [id_eq]; exact phiWassersteinDist_nonneg id _ _)
      change (3 : ℝ) ≤ Real.invNonneg id _
      rw [← show Real.invNonneg id (id (3 : ℝ)) = 3 from
        Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (by norm_num)]
      exact hφ.monotoneOn_invNonneg (by norm_num) hsum_nn hsum_ge
    exact le_antisymm hle hge
  have hadm_eq : admissibleMixtureDist A id ν₀.1 ν₁.1 = 3 := by
    rw [admissibleMixtureDist_eq_mixtureDist hId hφ hA ν₀ ν₁, hmix_eq]
  let w_diag : Fin 2 → Fin 2 → ℝ := fun j₀ j₁ ↦ if j₀ = j₁ then lam j₀ else 0
  let γ_atom : Fin 2 → Fin 2 → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun j₀ j₁ ↦ Measure.dirac (pPt j₀, qPt j₁)
  have hγ_opt : ∀ j₀ j₁, IsOptimalPhiCoupling id (γ_atom j₀ j₁) (μ₀ j₀).1 (μ₁ j₁).1 := by
    intro j₀ j₁
    rw [hμ₀_pt j₀, hμ₁_pt j₁, isOptimalPhiCoupling_iff]
    refine ⟨TauCeti.isCoupling_dirac_dirac _ _, ?_⟩
    have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Real.applyENNReal id (edist z.1 z.2) :=
      (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp measurable_edist
    rw [phiTransportCost_eq_applyENNReal_phiWassersteinDist hφ (hA _ ⟨_, rfl⟩) (hA _ ⟨_, rfl⟩),
      phiWassersteinDist_dirac hφ, lintegral_dirac' _ hmeas, edist_dist,
      Real.applyENNReal_ofReal id dist_nonneg, id_eq]
  have hγ_star_eq : γ_star = ∑ j₀, ∑ j₁, ENNReal.ofReal (w_diag j₀ j₁) • γ_atom j₀ j₁ := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [w_diag, ↓reduceIte, h01, h10, ENNReal.ofReal_zero, zero_smul, add_zero, zero_add]
    rfl
  have hγ_opt_mix : γ_star ∈ mixtureFamily (optimalAtomCouplings id A) := by
    rw [hγ_star_eq]
    exact mem_mixtureFamily_optimalAtomCouplings_of_isOptimalPhiCoupling hlam_pos.isWeightVec
      (isDiscreteCoupling_diag hlam_pos.isWeightVec.nonneg) hγ_opt
  have hγ_coup : IsCoupling γ_star ν₀.1 ν₁.1 := by
    rw [hγ_star_eq]
    exact isCoupling_sum_smul_of_isDiscreteCoupling
      (isDiscreteCoupling_diag hlam_pos.isWeightVec.nonneg)
      fun j₀ j₁ ↦ ((isOptimalPhiCoupling_iff id _ _ _).mp (hγ_opt j₀ j₁)).1
  have hγ_cost :
      ∫⁻ z, Real.applyENNReal id (edist z.1 z.2) ∂γ_star =
        admissibleMixtureCost A id ν₀.1 ν₁.1 := by
    rw [hγ_star_eq, lintegral_applyENNReal_sum_smul_isOptimalPhiCoupling hφ hA
        (isDiscreteCoupling_diag hlam_pos.isWeightVec.nonneg).nonneg hγ_opt,
      admissibleMixtureCost_eq_ofReal_phi_mixtureDist hId hφ hA ν₀ ν₁, hmix_eq]
    simp_rw [hw_eval, id_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    congr 1
    simp only [↓reduceIte, h01, h10, zero_mul, add_zero, zero_add, hdist00, hdist11, lam,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hx01, hy01, hlam_pos, hId, hφ, hA, hadm_eq, hmix_eq, hγ_opt_mix, hγ_coup, hγ_cost⟩

end Witness

end Papers.arxiv_2606_26482

end
