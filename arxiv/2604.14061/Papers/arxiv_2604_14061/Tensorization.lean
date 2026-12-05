module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2604_14061.IncrementalPhi
public import Papers.arxiv_2604_14061.OptimalTransport

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Projection

/-!
# Exact Euclidean Tensorization of Information-Regularized OT and Incremental Rate-Distortion

This module formalizes the exact Euclidean tensorization properties stated in Section III
(lines 332–337) of Jingbo Liu, *Two-Sided Bounds for Entropic Optimal Transport via a
Rate-Distortion Integral* (`arXiv:2604.14061v1`, `CC0 1.0`), over the Euclidean $\ell^2$-product
carrier `l2ProdMeasure` on `WithLp 2 (E₁ × E₂)`:

* **Super-additivity and product additivity of mutual information**
  (`add_mutualInfo_le_of_fst_eq_prod`, `mutualInfo_prod_coupling_eq_add`), proved from the
  Pythagorean KL projection identity `TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw`,
  `InformationTheory.fitLaw_snd_prod`, and `TauCeti.klDiv_prod_prod`.
* **Standard Gaussian product compatibility** (`l2ProdMeasure_stdGaussian`):
  `l2ProdMeasure (stdGaussian E₁) (stdGaussian E₂) = stdGaussian (WithLp 2 (E₁ × E₂))`.
* **Exact tensorization of `infoRegularizedOT`** (`infoRegularizedOT_l2ProdMeasure`,
  `infoRegularizedOT_stdGaussian_l2ProdMeasure`):
  `${\sf f}(\gamma_1 \otimes_2 \gamma_2, \mu_1 \otimes_2 \mu_2, \beta) =
  {\sf f}(\gamma_1, \mu_1, \beta) + {\sf f}(\gamma_2, \mu_2, \beta)`.
* **Exact tensorization of `incrementalPhi`** (`incrementalPhi_l2ProdMeasure`):
  `\phi(\mu_1 \otimes_2 \mu_2, \alpha) = \phi(\mu_1, \alpha) + \phi(\mu_2, \alpha)`.

## Main declarations

* `Papers.«arxiv-2604.14061».add_mutualInfo_le_of_fst_eq_prod`
* `Papers.«arxiv-2604.14061».mutualInfo_prod_coupling_eq_add`
* `Papers.«arxiv-2604.14061».l2ProdMeasure_stdGaussian`
* `Papers.«arxiv-2604.14061».infoRegularizedOT_l2ProdMeasure`,
  `Papers.«arxiv-2604.14061».infoRegularizedOT_stdGaussian_l2ProdMeasure`
* `Papers.«arxiv-2604.14061».incrementalPhi_l2ProdMeasure`

## Source correspondence

* `ISIT2026.tex`, Section III (lines 332–337):
  - Standard Gaussian product law (`\gamma_1 \times \gamma_2`): `l2ProdMeasure_stdGaussian`.
  - Tensorization of `{\sf f}` (`\label{thm2}` remark, lines 334–336):
    `infoRegularizedOT_l2ProdMeasure`, `infoRegularizedOT_stdGaussian_l2ProdMeasure`.
  - Tensorization of `\phi` (line 337): `incrementalPhi_l2ProdMeasure` (using the radius-indexed
    `incrementalPhi`; see `Papers.«arxiv-2604.14061».Errata` for `literalIncrementalPhi`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_14061

/-! ### 1. Mutual Information Super-Additivity and Product Additivity -/

section MutualInfoTensorization

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Super-additivity of mutual information under product first marginal**: if a probability
measure `ρ` on `(X₁ × X₂) × (Z₁ × Z₂)` has product first marginal `ρ.fst = γ₁.prod γ₂`, then
the sum of the mutual informations of the two coordinate pairs `(X₁, Z₁)` and `(X₂, Z₂)` is at
most `InformationTheory.mutualInfo ρ`. -/
theorem add_mutualInfo_le_of_fst_eq_prod
    {X₁ X₂ Z₁ Z₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    {γ₁ : Measure X₁} {γ₂ : Measure X₂} [IsProbabilityMeasure γ₁] [IsProbabilityMeasure γ₂]
    {ρ : Measure ((X₁ × X₂) × (Z₁ × Z₂))} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = γ₁.prod γ₂) :
    InformationTheory.mutualInfo (ρ.map fun q ↦ (q.1.1, q.2.1)) +
      InformationTheory.mutualInfo (ρ.map fun q ↦ (q.1.2, q.2.2)) ≤
    InformationTheory.mutualInfo ρ := by
  let μ : Measure (Z₁ × Z₂) := ρ.snd
  let e : (X₁ × X₂) × (Z₁ × Z₂) ≃ᵐ X₂ × (X₁ × (Z₁ × Z₂)) :=
    { toFun := fun q ↦ (q.1.2, (q.1.1, q.2))
      invFun := fun p ↦ ((p.2.1, p.1), p.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun :=
        (measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      measurable_invFun :=
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
          (measurable_snd.comp measurable_snd) }
  let σ : Measure (X₂ × (X₁ × (Z₁ × Z₂))) := ρ.map e
  have hm_sub : Measurable (fun q : (X₁ × X₂) × (Z₁ × Z₂) ↦ (q.1.1, q.2)) := by fun_prop
  have hσ_fst : σ.fst = γ₂ := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    change ρ.map (Prod.snd ∘ Prod.fst) = γ₂
    rw [← Measure.map_map measurable_snd measurable_fst]
    change ρ.fst.snd = γ₂
    rw [hfst, Measure.snd_prod]
  have hσ_snd_eq : σ.snd = ρ.map (fun q ↦ (q.1.1, q.2)) := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable]; rfl
  have hσ_snd_fst : σ.snd.fst = γ₁ := by
    rw [hσ_snd_eq, Measure.fst, Measure.map_map measurable_fst hm_sub]
    change ρ.map (Prod.fst ∘ Prod.fst) = γ₁
    rw [← Measure.map_map measurable_fst measurable_fst]
    change ρ.fst.fst = γ₁
    rw [hfst, Measure.fst_prod]
  have hσ_snd_snd : σ.snd.snd = μ := by
    rw [hσ_snd_eq, Measure.snd, Measure.map_map measurable_snd hm_sub]; rfl
  have hprod_map : ((γ₁.prod γ₂).prod μ).map e = γ₂.prod (γ₁.prod μ) := by
    refine Measure.ext_prod₃ fun {s} {t} {u} hs ht hu ↦ ?_
    rw [Measure.map_apply e.measurable (hs.prod (ht.prod hu)),
      show e ⁻¹' (s ×ˢ t ×ˢ u) = (t ×ˢ s) ×ˢ u by
        ext ⟨⟨_, _⟩, _⟩; simp [e, and_left_comm, and_assoc]]
    simp only [Measure.prod_prod]; ring
  have hmi_eq : InformationTheory.mutualInfo ρ =
      InformationTheory.klDiv σ (γ₂.prod (γ₁.prod μ)) := by
    rw [InformationTheory.mutualInfo_def, hfst]
    change InformationTheory.klDiv ρ ((γ₁.prod γ₂).prod μ) = _
    rw [← klDiv_map_measurableEquiv ρ ((γ₁.prod γ₂).prod μ) e, hprod_map]
  have hmap_snd : (γ₂.prod (γ₁.prod μ)).map Prod.snd = γ₁.prod μ := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hσ_snd_def : σ.map Prod.snd = σ.snd := rfl
  have hmi1 : InformationTheory.mutualInfo (ρ.map fun q ↦ (q.1.1, q.2.1)) ≤
      InformationTheory.mutualInfo σ.snd := by
    have hmap1 : σ.snd.map (Prod.map id Prod.fst) = ρ.map (fun q ↦ (q.1.1, q.2.1)) := by
      rw [hσ_snd_eq, Measure.map_map (measurable_id.prodMap measurable_fst) hm_sub]; rfl
    rw [← hmap1]
    exact InformationTheory.mutualInfo_map_prodMap_le σ.snd measurable_id measurable_fst
  have hmi2 : InformationTheory.mutualInfo (ρ.map fun q ↦ (q.1.2, q.2.2)) ≤
      InformationTheory.mutualInfo σ := by
    have hmap2 : σ.map (Prod.map id (Prod.snd ∘ Prod.snd)) =
        ρ.map (fun q ↦ (q.1.2, q.2.2)) := by
      rw [Measure.map_map (measurable_id.prodMap (measurable_snd.comp measurable_snd)) e.measurable]
      rfl
    rw [← hmap2]
    exact InformationTheory.mutualInfo_map_prodMap_le σ measurable_id
      (measurable_snd.comp measurable_snd)
  rw [hmi_eq, TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw measurable_snd hσ_snd_def, hmap_snd]
  by_cases hac : σ.snd ≪ γ₁.prod μ
  · have hkl1 : InformationTheory.klDiv σ.snd (γ₁.prod μ) = InformationTheory.mutualInfo σ.snd := by
      rw [InformationTheory.mutualInfo_def, hσ_snd_fst, hσ_snd_snd]
    rw [hkl1, InformationTheory.fitLaw_snd_prod γ₂ hac, ← hσ_fst,
      ← InformationTheory.mutualInfo_def]
    exact add_le_add hmi1 hmi2
  · rw [InformationTheory.klDiv_of_not_ac hac, top_add]; exact le_top

private def prodProdCommME (A B C D : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] :
    (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) where
  toFun := fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))
  invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma map_prodProdProdComm_prod_prod
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    ((a.prod b).prod (c.prod d)).map (prodProdCommME A B C D) =
      (a.prod c).prod (b.prod d) :=
  ((measurePreserving_prodAssoc a c (b.prod d)).symm.comp
    (((MeasurePreserving.id a).prod ((MeasurePreserving.id c).prod
      Measure.measurePreserving_swap)).comp
      (((MeasurePreserving.id a).prod (measurePreserving_prodAssoc c d b)).comp
        (((MeasurePreserving.id a).prod Measure.measurePreserving_swap).comp
          (measurePreserving_prodAssoc a b (c.prod d)))))).map_eq

/-- **Additivity of mutual information for product couplings**: pushing `ρ₁.prod ρ₂` along
`((x₁, z₁), (x₂, z₂)) ↦ ((x₁, x₂), (z₁, z₂))` yields a coupling of `γ₁.prod γ₂` and
`μ₁.prod μ₂` whose mutual information equals
`InformationTheory.mutualInfo ρ₁ + InformationTheory.mutualInfo ρ₂`. -/
theorem mutualInfo_prod_coupling_eq_add
    {X₁ X₂ Z₁ Z₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    {γ₁ : Measure X₁} {μ₁ : Measure Z₁} {γ₂ : Measure X₂} {μ₂ : Measure Z₂}
    [IsProbabilityMeasure γ₁] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure γ₂] [IsProbabilityMeasure μ₂]
    {ρ₁ : Measure (X₁ × Z₁)} {ρ₂ : Measure (X₂ × Z₂)}
    (h₁ : TauCeti.IsCoupling ρ₁ γ₁ μ₁) (h₂ : TauCeti.IsCoupling ρ₂ γ₂ μ₂) :
    InformationTheory.mutualInfo
      ((ρ₁.prod ρ₂).map fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))) =
      InformationTheory.mutualInfo ρ₁ + InformationTheory.mutualInfo ρ₂ := by
  have : IsProbabilityMeasure ρ₁ := h₁.isProbabilityMeasure
  have : IsProbabilityMeasure ρ₂ := h₂.isProbabilityMeasure
  let e := prodProdCommME X₁ Z₁ X₂ Z₂
  have hcoupl : TauCeti.IsCoupling ((ρ₁.prod ρ₂).map e) (γ₁.prod γ₂) (μ₁.prod μ₂) :=
    h₁.prodProdProdComm h₂
  change InformationTheory.mutualInfo ((ρ₁.prod ρ₂).map e) = _
  rw [InformationTheory.mutualInfo_def, hcoupl.fst_eq, hcoupl.snd_eq,
    ← map_prodProdProdComm_prod_prod γ₁ μ₁ γ₂ μ₂,
    klDiv_map_measurableEquiv (ρ₁.prod ρ₂) ((γ₁.prod μ₁).prod (γ₂.prod μ₂)) e,
    TauCeti.klDiv_prod_prod, InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def,
    h₁.fst_eq, h₁.snd_eq, h₂.fst_eq, h₂.snd_eq]

end MutualInfoTensorization

/-! ### 2. Standard Gaussian Product Compatibility and `WithLp 2` Coupling Bridges -/

section StdGaussianAndBridges

private lemma secondCountable_withLp_prod (E₁ E₂ : Type*)
    [TopologicalSpace E₁] [SecondCountableTopology E₁]
    [TopologicalSpace E₂] [SecondCountableTopology E₂] :
    SecondCountableTopology (WithLp 2 (E₁ × E₂)) :=
  (Homeomorph.mk (WithLp.equiv 2 (E₁ × E₂)) (WithLp.prod_continuous_ofLp 2 E₁ E₂)
    (WithLp.prod_continuous_toLp 2 E₁ E₂)).secondCountableTopology

/-- The Euclidean $\ell^2$-product of standard Gaussian measures on finite-dimensional real inner
product spaces `E₁` and `E₂` equals `ProbabilityTheory.stdGaussian (WithLp 2 (E₁ × E₂))`. -/
theorem l2ProdMeasure_stdGaussian
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] :
    l2ProdMeasure (ProbabilityTheory.stdGaussian E₁) (ProbabilityTheory.stdGaussian E₂) =
      ProbabilityTheory.stdGaussian (WithLp 2 (E₁ × E₂)) := by
  have _ : FiniteDimensional ℝ (WithLp 2 (E₁ × E₂)) :=
    (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.finiteDimensional
  have _ : CompleteSpace (WithLp 2 (E₁ × E₂)) := FiniteDimensional.completeSpace ℝ _
  have _ := secondCountable_withLp_prod E₁ E₂
  refine Measure.ext_of_charFun (E := WithLp 2 (E₁ × E₂)) (funext fun t ↦ ?_)
  rw [l2ProdMeasure_def, MeasureTheory.charFun_prod, ProbabilityTheory.charFun_stdGaussian,
    ProbabilityTheory.charFun_stdGaussian, ProbabilityTheory.charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have hnorm : (‖t‖ : ℂ) ^ 2 =
      (‖(WithLp.ofLp t).1‖ : ℂ) ^ 2 + (‖(WithLp.ofLp t).2‖ : ℂ) ^ 2 := by
    exact_mod_cast WithLp.prod_norm_sq_eq_of_L2 t
  rw [hnorm]; ring

private def prodToL2PairME (E₁ E₂ : Type*) [MeasurableSpace E₁] [MeasurableSpace E₂] :
    (E₁ × E₁) × (E₂ × E₂) ≃ᵐ WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) :=
  (prodProdCommME E₁ E₁ E₂ E₂).trans
    ((MeasurableEquiv.toLp 2 (E₁ × E₂)).prodCongr (MeasurableEquiv.toLp 2 (E₁ × E₂)))

private def l2PairToProdPairME (E₁ E₂ : Type*) [MeasurableSpace E₁] [MeasurableSpace E₂] :
    WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) ≃ᵐ (E₁ × E₂) × (E₁ × E₂) :=
  (MeasurableEquiv.toLp 2 (E₁ × E₂)).symm.prodCongr (MeasurableEquiv.toLp 2 (E₁ × E₂)).symm

private lemma coupling_l2_of_couplings {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {γ₁ μ₁ : Measure E₁} {γ₂ μ₂ : Measure E₂}
    [IsProbabilityMeasure γ₁] [IsProbabilityMeasure γ₂]
    {ρ₁ : Measure (E₁ × E₁)} {ρ₂ : Measure (E₂ × E₂)}
    (h₁ : TauCeti.IsCoupling ρ₁ γ₁ μ₁) (h₂ : TauCeti.IsCoupling ρ₂ γ₂ μ₂) :
    TauCeti.IsCoupling ((ρ₁.prod ρ₂).map (prodToL2PairME E₁ E₂))
      (l2ProdMeasure γ₁ γ₂) (l2ProdMeasure μ₁ μ₂) := by
  have : IsProbabilityMeasure ρ₁ := h₁.isProbabilityMeasure
  have : IsProbabilityMeasure ρ₂ := h₂.isProbabilityMeasure
  have hmap_eq : (ρ₁.prod ρ₂).map (prodToL2PairME E₁ E₂) =
      ((ρ₁.prod ρ₂).map (prodProdCommME E₁ E₁ E₂ E₂)).map
        (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) := by
    rw [Measure.map_map
      ((WithLp.measurable_toLp 2 (E₁ × E₂)).prodMap (WithLp.measurable_toLp 2 (E₁ × E₂)))
      (prodProdCommME E₁ E₁ E₂ E₂).measurable]
    rfl
  rw [hmap_eq, l2ProdMeasure_def, l2ProdMeasure_def]
  exact (h₁.prodProdProdComm h₂).map
    (WithLp.measurable_toLp 2 (E₁ × E₂)) (WithLp.measurable_toLp 2 (E₁ × E₂))

private lemma mutualInfo_coupling_l2_eq_add {E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {γ₁ μ₁ : Measure E₁} {γ₂ μ₂ : Measure E₂}
    [IsProbabilityMeasure γ₁] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure γ₂] [IsProbabilityMeasure μ₂]
    {ρ₁ : Measure (E₁ × E₁)} {ρ₂ : Measure (E₂ × E₂)}
    (h₁ : TauCeti.IsCoupling ρ₁ γ₁ μ₁) (h₂ : TauCeti.IsCoupling ρ₂ γ₂ μ₂) :
    InformationTheory.mutualInfo ((ρ₁.prod ρ₂).map (prodToL2PairME E₁ E₂)) =
      InformationTheory.mutualInfo ρ₁ + InformationTheory.mutualInfo ρ₂ := by
  have : IsProbabilityMeasure ρ₁ := h₁.isProbabilityMeasure
  have : IsProbabilityMeasure ρ₂ := h₂.isProbabilityMeasure
  have hmid_coupl : TauCeti.IsCoupling ((ρ₁.prod ρ₂).map (prodProdCommME E₁ E₁ E₂ E₂))
      (γ₁.prod γ₂) (μ₁.prod μ₂) := h₁.prodProdProdComm h₂
  have hl2_coupl := coupling_l2_of_couplings h₁ h₂
  let ge : (E₁ × E₂) × (E₁ × E₂) ≃ᵐ WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) :=
    (MeasurableEquiv.toLp 2 (E₁ × E₂)).prodCongr (MeasurableEquiv.toLp 2 (E₁ × E₂))
  have hmap_eq : (ρ₁.prod ρ₂).map (prodToL2PairME E₁ E₂) =
      ((ρ₁.prod ρ₂).map (prodProdCommME E₁ E₁ E₂ E₂)).map ge := by
    rw [Measure.map_map ge.measurable (prodProdCommME E₁ E₁ E₂ E₂).measurable]; rfl
  have hprod_ge : ((γ₁.prod γ₂).prod (μ₁.prod μ₂)).map ge =
      (l2ProdMeasure γ₁ γ₂).prod (l2ProdMeasure μ₁ μ₂) := by
    change ((γ₁.prod γ₂).prod (μ₁.prod μ₂)).map (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) = _
    rw [l2ProdMeasure_def, l2ProdMeasure_def, ← Measure.map_prod_map _ _
      (WithLp.measurable_toLp 2 (E₁ × E₂)) (WithLp.measurable_toLp 2 (E₁ × E₂))]
  rw [InformationTheory.mutualInfo_def, hl2_coupl.fst_eq, hl2_coupl.snd_eq, hmap_eq, ← hprod_ge,
    klDiv_map_measurableEquiv _ _ ge, ← hmid_coupl.fst_eq, ← hmid_coupl.snd_eq,
    ← InformationTheory.mutualInfo_def]
  exact mutualInfo_prod_coupling_eq_add h₁ h₂

private lemma split_l2_coupling_basic {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {γ₁ μ₁ : Measure E₁} {γ₂ μ₂ : Measure E₂}
    [IsProbabilityMeasure γ₁] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure γ₂] [IsProbabilityMeasure μ₂]
    {ρ : Measure (WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂))}
    (hρ : TauCeti.IsCoupling ρ (l2ProdMeasure γ₁ γ₂) (l2ProdMeasure μ₁ μ₂)) :
    let ρ' := ρ.map (l2PairToProdPairME E₁ E₂)
    let ρ₁ := ρ'.map (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ (q.1.1, q.2.1))
    let ρ₂ := ρ'.map (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ (q.1.2, q.2.2))
    TauCeti.IsCoupling ρ₁ γ₁ μ₁ ∧ TauCeti.IsCoupling ρ₂ γ₂ μ₂ ∧
      InformationTheory.mutualInfo ρ₁ + InformationTheory.mutualInfo ρ₂ ≤
        InformationTheory.mutualInfo ρ := by
  intro ρ' ρ₁ ρ₂
  have : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  have hρ'_coupl : TauCeti.IsCoupling ρ' (γ₁.prod γ₂) (μ₁.prod μ₂) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst (l2PairToProdPairME E₁ E₂).measurable]
      change ρ.map (WithLp.ofLp ∘ Prod.fst) = γ₁.prod γ₂
      rw [← Measure.map_map (WithLp.measurable_ofLp 2 (E₁ × E₂)) measurable_fst]
      change ρ.fst.map WithLp.ofLp = γ₁.prod γ₂
      rw [hρ.fst_eq, map_ofLp_l2ProdMeasure]
    · rw [Measure.snd, Measure.map_map measurable_snd (l2PairToProdPairME E₁ E₂).measurable]
      change ρ.map (WithLp.ofLp ∘ Prod.snd) = μ₁.prod μ₂
      rw [← Measure.map_map (WithLp.measurable_ofLp 2 (E₁ × E₂)) measurable_snd]
      change ρ.snd.map WithLp.ofLp = μ₁.prod μ₂
      rw [hρ.snd_eq, map_ofLp_l2ProdMeasure]
  have h1_coupl : TauCeti.IsCoupling ρ₁ γ₁ μ₁ := by
    have h := hρ'_coupl.map measurable_fst measurable_fst
    change TauCeti.IsCoupling ρ₁ (γ₁.prod γ₂).fst (μ₁.prod μ₂).fst at h
    simpa [Measure.fst_prod] using h
  have h2_coupl : TauCeti.IsCoupling ρ₂ γ₂ μ₂ := by
    have h := hρ'_coupl.map measurable_snd measurable_snd
    change TauCeti.IsCoupling ρ₂ (γ₁.prod γ₂).snd (μ₁.prod μ₂).snd at h
    simpa [Measure.snd_prod] using h
  have he_prod : ((l2ProdMeasure γ₁ γ₂).prod (l2ProdMeasure μ₁ μ₂)).map
      (l2PairToProdPairME E₁ E₂) = (γ₁.prod γ₂).prod (μ₁.prod μ₂) := by
    change ((l2ProdMeasure γ₁ γ₂).prod (l2ProdMeasure μ₁ μ₂)).map
        (Prod.map WithLp.ofLp WithLp.ofLp) = _
    rw [← Measure.map_prod_map _ _ (WithLp.measurable_ofLp 2 (E₁ × E₂))
      (WithLp.measurable_ofLp 2 (E₁ × E₂)), map_ofLp_l2ProdMeasure, map_ofLp_l2ProdMeasure]
  have hmi_eq : InformationTheory.mutualInfo ρ' = InformationTheory.mutualInfo ρ := by
    rw [InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def,
      hρ.fst_eq, hρ.snd_eq, hρ'_coupl.fst_eq, hρ'_coupl.snd_eq, ← he_prod]
    exact klDiv_map_measurableEquiv ρ ((l2ProdMeasure γ₁ γ₂).prod (l2ProdMeasure μ₁ μ₂))
      (l2PairToProdPairME E₁ E₂)
  have : IsProbabilityMeasure ρ' := hρ'_coupl.isProbabilityMeasure
  exact ⟨h1_coupl, h2_coupl, hmi_eq ▸ add_mutualInfo_le_of_fst_eq_prod hρ'_coupl.fst_eq⟩

private lemma integral_prodToL2Pair_add {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {ρ₁ : Measure (E₁ × E₁)} {ρ₂ : Measure (E₂ × E₂)}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {f : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) → ℝ}
    {f₁ : E₁ × E₁ → ℝ} {f₂ : E₂ × E₂ → ℝ}
    (hf : AEStronglyMeasurable f ((ρ₁.prod ρ₂).map (prodToL2PairME E₁ E₂)))
    (hf₁ : Integrable f₁ ρ₁) (hf₂ : Integrable f₂ ρ₂)
    (heq : ∀ w, f (prodToL2PairME E₁ E₂ w) = f₁ w.1 + f₂ w.2) :
    ∫ p, f p ∂((ρ₁.prod ρ₂).map (prodToL2PairME E₁ E₂)) =
      (∫ p, f₁ p ∂ρ₁) + ∫ p, f₂ p ∂ρ₂ := by
  rw [integral_map (prodToL2PairME E₁ E₂).measurable.aemeasurable hf,
    show (fun w ↦ f (prodToL2PairME E₁ E₂ w)) = fun w ↦ f₁ w.1 + f₂ w.2 from funext heq,
    integral_add ((TauCeti.isCoupling_prod ρ₁ ρ₂).integrable_comp_fst hf₁)
      ((TauCeti.isCoupling_prod ρ₁ ρ₂).integrable_comp_snd hf₂),
    (TauCeti.isCoupling_prod ρ₁ ρ₂).integral_comp_fst hf₁.aestronglyMeasurable,
    (TauCeti.isCoupling_prod ρ₁ ρ₂).integral_comp_snd hf₂.aestronglyMeasurable]

private lemma integral_split_l2_add {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {ρ : Measure (WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂))}
    (f : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) → ℝ)
    {f₁ : E₁ × E₁ → ℝ} {f₂ : E₂ × E₂ → ℝ}
    (hf₁ : Integrable f₁ ((ρ.map (l2PairToProdPairME E₁ E₂)).map fun q ↦ (q.1.1, q.2.1)))
    (hf₂ : Integrable f₂ ((ρ.map (l2PairToProdPairME E₁ E₂)).map fun q ↦ (q.1.2, q.2.2)))
    (heq : ∀ p, f p = f₁ ((l2PairToProdPairME E₁ E₂ p).1.1, (l2PairToProdPairME E₁ E₂ p).2.1) +
      f₂ ((l2PairToProdPairME E₁ E₂ p).1.2, (l2PairToProdPairME E₁ E₂ p).2.2)) :
    ∫ p, f p ∂ρ =
      (∫ p, f₁ p ∂((ρ.map (l2PairToProdPairME E₁ E₂)).map fun q ↦ (q.1.1, q.2.1))) +
        ∫ p, f₂ p ∂((ρ.map (l2PairToProdPairME E₁ E₂)).map fun q ↦ (q.1.2, q.2.2)) := by
  have hm1 : Measurable (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ (q.1.1, q.2.1)) := by fun_prop
  have hm2 : Measurable (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ (q.1.2, q.2.2)) := by fun_prop
  have h1p : Integrable (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ f₁ (q.1.1, q.2.1))
      (ρ.map (l2PairToProdPairME E₁ E₂)) :=
    (integrable_map_measure hf₁.aestronglyMeasurable hm1.aemeasurable).mp hf₁
  have h2p : Integrable (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ f₂ (q.1.2, q.2.2))
      (ρ.map (l2PairToProdPairME E₁ E₂)) :=
    (integrable_map_measure hf₂.aestronglyMeasurable hm2.aemeasurable).mp hf₂
  have hmap := integral_map (l2PairToProdPairME E₁ E₂).measurable.aemeasurable
    (h1p.add h2p).aestronglyMeasurable
  calc ∫ p, f p ∂ρ
      = ∫ p, (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ f₁ (q.1.1, q.2.1) + f₂ (q.1.2, q.2.2))
          (l2PairToProdPairME E₁ E₂ p) ∂ρ := by simp_rw [heq]
    _ = ∫ q, (f₁ (q.1.1, q.2.1) + f₂ (q.1.2, q.2.2)) ∂(ρ.map (l2PairToProdPairME E₁ E₂)) :=
        hmap.symm
    _ = _ := by
        rw [integral_add h1p h2p, ← integral_map hm1.aemeasurable hf₁.aestronglyMeasurable,
          ← integral_map hm2.aemeasurable hf₂.aestronglyMeasurable]

end StdGaussianAndBridges

/-! ### 3. Exact Tensorization of `infoRegularizedOT` -/

section InfoRegularizedOTTensorization

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [SecondCountableTopology E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [SecondCountableTopology E₂]

private lemma infoRegularizedOT_l2ProdMeasure_le
    {γ₁ μ₁ : Measure E₁} {γ₂ μ₂ : Measure E₂}
    [IsProbabilityMeasure γ₁] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure γ₂] [IsProbabilityMeasure μ₂]
    (hγ₁ : Integrable (fun x : E₁ ↦ ‖x‖ ^ 2) γ₁)
    (hμ₁ : Integrable (fun z : E₁ ↦ ‖z‖ ^ 2) μ₁)
    (hγ₂ : Integrable (fun x : E₂ ↦ ‖x‖ ^ 2) γ₂)
    (hμ₂ : Integrable (fun z : E₂ ↦ ‖z‖ ^ 2) μ₂)
    {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (l2ProdMeasure γ₁ γ₂) (l2ProdMeasure μ₁ μ₂) β ≤
      infoRegularizedOT γ₁ μ₁ β + infoRegularizedOT γ₂ μ₂ β := by
  have _ := secondCountable_withLp_prod E₁ E₂
  rw [infoRegularizedOT_def]
  refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) ?_
  rintro _ ⟨R, hR, rfl⟩
  have hR_pos : 0 < R := hR
  have hw_le : infoConstrainedOT (l2ProdMeasure γ₁ γ₂) (l2ProdMeasure μ₁ μ₂) R ≤
      infoRegularizedOT γ₁ μ₁ β + infoRegularizedOT γ₂ μ₂ β + β * R := by
    rw [infoConstrainedOT_def]
    refine csSup_le (Set.Nonempty.image _ ⟨(l2ProdMeasure γ₁ γ₂).prod (l2ProdMeasure μ₁ μ₂),
      prod_mem_admissibleInfoCouplings _ _ _⟩) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    rcases mem_admissibleInfoCouplings_iff.mp hρ with ⟨hcoupl, hmi_R⟩
    obtain ⟨h1_coupl, h2_coupl, hmi_le⟩ := split_l2_coupling_basic hcoupl
    have hint_eq := integral_split_l2_add (fun p ↦ ⟪p.1, p.2⟫)
      (integrable_inner_of_isCoupling h1_coupl hγ₁ hμ₁)
      (integrable_inner_of_isCoupling h2_coupl hγ₂ hμ₂)
      (fun p ↦ by rw [WithLp.prod_inner_apply]; rfl)
    set ρ' := ρ.map (l2PairToProdPairME E₁ E₂)
    set ρ₁ := ρ'.map (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ (q.1.1, q.2.1))
    set ρ₂ := ρ'.map (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ (q.1.2, q.2.2))
    have hmi_lt : InformationTheory.mutualInfo ρ₁ + InformationTheory.mutualInfo ρ₂ < ⊤ :=
      (hmi_le.trans hmi_R).trans_lt ENNReal.ofReal_lt_top
    have hmi1_ne := (lt_of_le_of_lt le_self_add hmi_lt).ne
    have hmi2_ne := (lt_of_le_of_lt le_add_self hmi_lt).ne
    set R₁ : ℝ := (InformationTheory.mutualInfo ρ₁).toReal
    set R₂ : ℝ := (InformationTheory.mutualInfo ρ₂).toReal
    have hR_sum : R₁ + R₂ ≤ R := (ENNReal.ofReal_le_ofReal_iff hR_pos.le).mp (by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hmi1_ne, ENNReal.ofReal_toReal hmi2_ne]
      exact hmi_le.trans hmi_R)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := if β = 0 then 1 else ε / (2 * β)
    have hδ : 0 < δ := by
      dsimp only [δ]; split_ifs; exacts [zero_lt_one, div_pos hε (by positivity)]
    have hmem1 : ρ₁ ∈ admissibleInfoCouplings γ₁ μ₁ (R₁ + δ) :=
      mem_admissibleInfoCouplings_iff.mpr ⟨h1_coupl, by
        rw [← ENNReal.ofReal_toReal hmi1_ne]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    have hmem2 : ρ₂ ∈ admissibleInfoCouplings γ₂ μ₂ (R₂ + δ) :=
      mem_admissibleInfoCouplings_iff.mpr ⟨h2_coupl, by
        rw [← ENNReal.ofReal_toReal hmi2_ne]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    have hw1 := le_infoConstrainedOT_of_mem hmem1 hγ₁ hμ₁
    have hw2 := le_infoConstrainedOT_of_mem hmem2 hγ₂ hμ₂
    have hf1 := le_infoRegularizedOT_of_pos hγ₁ hμ₁ hβ (by positivity : 0 < R₁ + δ)
    have hf2 := le_infoRegularizedOT_of_pos hγ₂ hμ₂ hβ (by positivity : 0 < R₂ + δ)
    have hβδ : 2 * β * δ ≤ ε := by
      dsimp only [δ]; split_ifs with h0
      · simp [h0, hε.le]
      · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm h0)
        rw [show 2 * β * (ε / (2 * β)) = ε by field_simp [hβ_pos.ne']]
    have hβR : β * R₁ + β * R₂ ≤ β * R := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hR_sum hβ
    linarith
  linarith

private lemma infoConstrainedOT_add_le_l2ProdMeasure
    {γ₁ μ₁ : Measure E₁} {γ₂ μ₂ : Measure E₂}
    [IsProbabilityMeasure γ₁] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure γ₂] [IsProbabilityMeasure μ₂]
    (hγ₁ : Integrable (fun x : E₁ ↦ ‖x‖ ^ 2) γ₁)
    (hμ₁ : Integrable (fun z : E₁ ↦ ‖z‖ ^ 2) μ₁)
    (hγ₂ : Integrable (fun x : E₂ ↦ ‖x‖ ^ 2) γ₂)
    (hμ₂ : Integrable (fun z : E₂ ↦ ‖z‖ ^ 2) μ₂)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    infoConstrainedOT γ₁ μ₁ R₁ + infoConstrainedOT γ₂ μ₂ R₂ ≤
      infoConstrainedOT (l2ProdMeasure γ₁ γ₂) (l2ProdMeasure μ₁ μ₂) (R₁ + R₂) := by
  have _ := secondCountable_withLp_prod E₁ E₂
  have hγ := integrable_norm_sq_l2ProdMeasure hγ₁ hγ₂
  have hμ := integrable_norm_sq_l2ProdMeasure hμ₁ hμ₂
  rw [← le_sub_iff_add_le, infoConstrainedOT_def]
  refine csSup_le (Set.Nonempty.image _ ⟨γ₁.prod μ₁, prod_mem_admissibleInfoCouplings γ₁ μ₁ R₁⟩) ?_
  rintro _ ⟨ρ₁, hρ₁, rfl⟩
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', infoConstrainedOT_def]
  refine csSup_le (Set.Nonempty.image _ ⟨γ₂.prod μ₂, prod_mem_admissibleInfoCouplings γ₂ μ₂ R₂⟩) ?_
  rintro _ ⟨ρ₂, hρ₂, rfl⟩
  rcases mem_admissibleInfoCouplings_iff.mp hρ₁ with ⟨hc₁, hm₁⟩
  rcases mem_admissibleInfoCouplings_iff.mp hρ₂ with ⟨hc₂, hm₂⟩
  have : IsProbabilityMeasure ρ₁ := hc₁.isProbabilityMeasure
  have : IsProbabilityMeasure ρ₂ := hc₂.isProbabilityMeasure
  have hint_eq := integral_prodToL2Pair_add
    (integrable_inner_of_isCoupling (coupling_l2_of_couplings hc₁ hc₂) hγ hμ).aestronglyMeasurable
    (integrable_inner_of_isCoupling hc₁ hγ₁ hμ₁)
    (integrable_inner_of_isCoupling hc₂ hγ₂ hμ₂)
    (fun w ↦ by rw [WithLp.prod_inner_apply]; rfl)
  rw [le_sub_iff_add_le', ← hint_eq]
  refine le_infoConstrainedOT_of_mem (mem_admissibleInfoCouplings_iff.mpr
    ⟨coupling_l2_of_couplings hc₁ hc₂, ?_⟩) hγ hμ
  rw [mutualInfo_coupling_l2_eq_add hc₁ hc₂, ENNReal.ofReal_add hR₁ hR₂]
  exact add_le_add hm₁ hm₂

/-- **Exact Euclidean tensorization of `infoRegularizedOT`**: for arbitrary probability measures
`γ₁, μ₁` on `E₁` and `γ₂, μ₂` on `E₂` with finite second moments and `0 ≤ β`,
`infoRegularizedOT (l2ProdMeasure γ₁ γ₂) (l2ProdMeasure μ₁ μ₂) β =
infoRegularizedOT γ₁ μ₁ β + infoRegularizedOT γ₂ μ₂ β`. -/
theorem infoRegularizedOT_l2ProdMeasure
    {γ₁ μ₁ : Measure E₁} {γ₂ μ₂ : Measure E₂}
    [IsProbabilityMeasure γ₁] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure γ₂] [IsProbabilityMeasure μ₂]
    (hγ₁ : Integrable (fun x : E₁ ↦ ‖x‖ ^ 2) γ₁)
    (hμ₁ : Integrable (fun z : E₁ ↦ ‖z‖ ^ 2) μ₁)
    (hγ₂ : Integrable (fun x : E₂ ↦ ‖x‖ ^ 2) γ₂)
    (hμ₂ : Integrable (fun z : E₂ ↦ ‖z‖ ^ 2) μ₂)
    {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (l2ProdMeasure γ₁ γ₂) (l2ProdMeasure μ₁ μ₂) β =
      infoRegularizedOT γ₁ μ₁ β + infoRegularizedOT γ₂ μ₂ β := by
  refine le_antisymm (infoRegularizedOT_l2ProdMeasure_le hγ₁ hμ₁ hγ₂ hμ₂ hβ) ?_
  have _ := secondCountable_withLp_prod E₁ E₂
  have hγ := integrable_norm_sq_l2ProdMeasure hγ₁ hγ₂
  have hμ := integrable_norm_sq_l2ProdMeasure hμ₁ hμ₂
  rw [← le_sub_iff_add_le, infoRegularizedOT_def]
  refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) ?_
  rintro _ ⟨R₁, hR₁, rfl⟩
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', infoRegularizedOT_def]
  refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) ?_
  rintro _ ⟨R₂, hR₂, rfl⟩
  have hR₁_pos : 0 < R₁ := hR₁
  have hR₂_pos : 0 < R₂ := hR₂
  have hsum := infoConstrainedOT_add_le_l2ProdMeasure hγ₁ hμ₁ hγ₂ hμ₂ hR₁_pos.le hR₂_pos.le
  have hreg := le_infoRegularizedOT_of_pos hγ hμ hβ (add_pos hR₁_pos hR₂_pos)
  rw [mul_add] at hreg
  linarith

/-- **Exact Euclidean tensorization of `infoRegularizedOT` for standard Gaussian source measures**
(Section III, lines 333–336):
`infoRegularizedOT (stdGaussian (WithLp 2 (E₁ × E₂))) (l2ProdMeasure μ₁ μ₂) β =
infoRegularizedOT (stdGaussian E₁) μ₁ β + infoRegularizedOT (stdGaussian E₂) μ₂ β`. -/
theorem infoRegularizedOT_stdGaussian_l2ProdMeasure
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable (fun z : E₁ ↦ ‖z‖ ^ 2) μ₁)
    (hμ₂ : Integrable (fun z : E₂ ↦ ‖z‖ ^ 2) μ₂)
    {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (ProbabilityTheory.stdGaussian (WithLp 2 (E₁ × E₂)))
        (l2ProdMeasure μ₁ μ₂) β =
      infoRegularizedOT (ProbabilityTheory.stdGaussian E₁) μ₁ β +
        infoRegularizedOT (ProbabilityTheory.stdGaussian E₂) μ₂ β := by
  rw [← l2ProdMeasure_stdGaussian]
  exact infoRegularizedOT_l2ProdMeasure integrable_norm_sq_stdGaussian hμ₁
    integrable_norm_sq_stdGaussian hμ₂ hβ

end InfoRegularizedOTTensorization

/-! ### 4. Exact Tensorization of `incrementalPhi` -/

section IncrementalPhiTensorization

private lemma prod_selfCoupling_mem
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable (fun z : E₁ ↦ ‖z‖ ^ 2) μ₁)
    (hμ₂ : Integrable (fun z : E₂ ↦ ‖z‖ ^ 2) μ₂)
    {σ₁ σ₂ : ℝ} {ρ₁ : Measure (E₁ × E₁)} {ρ₂ : Measure (E₂ × E₂)}
    (hρ₁ : ρ₁ ∈ selfCouplingsWithin μ₁ σ₁) (hρ₂ : ρ₂ ∈ selfCouplingsWithin μ₂ σ₂) :
    let ρ := (ρ₁.prod ρ₂).map (prodToL2PairME E₁ E₂)
    ρ ∈ selfCouplingsWithin (l2ProdMeasure μ₁ μ₂) (Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) ∧
      InformationTheory.mutualInfo ρ =
        InformationTheory.mutualInfo ρ₁ + InformationTheory.mutualInfo ρ₂ := by
  intro ρ
  rcases mem_selfCouplingsWithin_iff.mp hρ₁ with ⟨h1_coupl, hint1, hdist1⟩
  rcases mem_selfCouplingsWithin_iff.mp hρ₂ with ⟨h2_coupl, hint2, hdist2⟩
  have : IsProbabilityMeasure ρ₁ := h1_coupl.isProbabilityMeasure
  have : IsProbabilityMeasure ρ₂ := h2_coupl.isProbabilityMeasure
  have _ := secondCountable_withLp_prod E₁ E₂
  have hcoupl := coupling_l2_of_couplings h1_coupl h2_coupl
  have hint_ρ := integrable_dist_sq_of_isCoupling hcoupl
    (integrable_norm_sq_l2ProdMeasure hμ₁ hμ₂) (integrable_norm_sq_l2ProdMeasure hμ₁ hμ₂)
  have hdist_eq := integral_prodToL2Pair_add hint_ρ.aestronglyMeasurable hint1 hint2 fun w ↦ by
    rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, ← dist_eq_norm]; rfl
  have hdist_le : ∫ p : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂), dist p.1 p.2 ^ 2 ∂ρ ≤
      Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2) ^ 2 := by
    rw [hdist_eq, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact add_le_add hdist1 hdist2
  exact ⟨mem_selfCouplingsWithin_iff.mpr ⟨hcoupl, hint_ρ, hdist_le⟩,
    mutualInfo_coupling_l2_eq_add h1_coupl h2_coupl⟩

/-- **Exact Euclidean tensorization of `incrementalPhi`** (Section III, line 337):
for any probability measures `μ₁, μ₂` with finite second moments on finite-dimensional real normed
spaces `E₁, E₂`,
`incrementalPhi (l2ProdMeasure μ₁ μ₂) α = incrementalPhi μ₁ α + incrementalPhi μ₂ α`. -/
theorem incrementalPhi_l2ProdMeasure
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable (fun z : E₁ ↦ ‖z‖ ^ 2) μ₁)
    (hμ₂ : Integrable (fun z : E₂ ↦ ‖z‖ ^ 2) μ₂) (α : ℝ) :
    incrementalPhi (l2ProdMeasure μ₁ μ₂) α =
      incrementalPhi μ₁ α + incrementalPhi μ₂ α := by
  have _ : FiniteDimensional ℝ (WithLp 2 (E₁ × E₂)) :=
    (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.finiteDimensional
  have _ := secondCountable_withLp_prod E₁ E₂
  have hμ := integrable_norm_sq_l2ProdMeasure hμ₁ hμ₂
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    nth_rw 3 [incrementalPhi_def]
    refine le_ciInf fun ⟨σ₁, hσ₁⟩ ↦ ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    nth_rw 2 [incrementalPhi_def]
    refine le_ciInf fun ⟨σ₂, hσ₂⟩ ↦ ?_
    rw [sub_le_iff_le_add']
    let σ : ℝ := Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)
    have hσ : 0 < σ := Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂))
    have henn : ennrealSelfRateDistortion (l2ProdMeasure μ₁ μ₂) σ ≤
        ennrealSelfRateDistortion μ₁ σ₁ + ennrealSelfRateDistortion μ₂ σ₂ := by
      rw [ennrealSelfRateDistortion_def, ennrealSelfRateDistortion_def,
        ennrealSelfRateDistortion_def, ENNReal.iInf_add]
      refine le_iInf fun ρ₁ ↦ ?_; rw [ENNReal.iInf_add]; refine le_iInf fun hρ₁ ↦ ?_
      rw [ENNReal.add_iInf₂]; refine le_iInf₂ fun ρ₂ hρ₂ ↦ ?_
      obtain ⟨hmem, hmi⟩ := prod_selfCoupling_mem hμ₁ hμ₂ hρ₁ hρ₂
      rw [← ennrealSelfRateDistortion_def]
      exact (ennrealSelfRateDistortion_le_of_mem hmem).trans_eq hmi
    have hfin1 := ennrealSelfRateDistortion_ne_top_of_pos hμ₁ hσ₁
    have hfin2 := ennrealSelfRateDistortion_ne_top_of_pos hμ₂ hσ₂
    have hreal : selfRateDistortion (l2ProdMeasure μ₁ μ₂) σ ≤
        selfRateDistortion μ₁ σ₁ + selfRateDistortion μ₂ σ₂ := by
      rw [selfRateDistortion_def, selfRateDistortion_def, selfRateDistortion_def,
        ← ENNReal.toReal_add hfin1 hfin2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) henn
    have hphi := incrementalPhi_le_of_pos (l2ProdMeasure μ₁ μ₂) α hσ
    rw [show σ ^ 2 = σ₁ ^ 2 + σ₂ ^ 2 from Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      add_div] at hphi
    linarith
  · refine le_incrementalPhi fun σ hσ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfin := ennrealSelfRateDistortion_ne_top_of_pos hμ hσ
    have hlt : ennrealSelfRateDistortion (l2ProdMeasure μ₁ μ₂) σ <
        ENNReal.ofReal (selfRateDistortion (l2ProdMeasure μ₁ μ₂) σ + ε / 2) := by
      rw [selfRateDistortion_def]; nth_rw 1 [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (half_pos hε))).mpr (by linarith)
    rw [ennrealSelfRateDistortion_def, iInf_lt_iff] at hlt
    obtain ⟨ρ, hρ_lt⟩ := hlt; rw [iInf_lt_iff] at hρ_lt; obtain ⟨hρ, hmi_lt⟩ := hρ_lt
    rcases mem_selfCouplingsWithin_iff.mp hρ with ⟨hcoupl, _, hdist_le⟩
    obtain ⟨h1_coupl, h2_coupl, hmi_le⟩ := split_l2_coupling_basic hcoupl
    have hint1 := integrable_dist_sq_of_isCoupling h1_coupl hμ₁ hμ₁
    have hint2 := integrable_dist_sq_of_isCoupling h2_coupl hμ₂ hμ₂
    have hdist_eq := integral_split_l2_add (fun p ↦ dist p.1 p.2 ^ 2) hint1 hint2 fun p ↦ by
      rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, ← dist_eq_norm]; rfl
    set ρ' := ρ.map (l2PairToProdPairME E₁ E₂)
    set ρ₁ := ρ'.map (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ (q.1.1, q.2.1))
    set ρ₂ := ρ'.map (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ (q.1.2, q.2.2))
    have hmi_lt_top : InformationTheory.mutualInfo ρ₁ + InformationTheory.mutualInfo ρ₂ < ⊤ :=
      hmi_le.trans_lt (hmi_lt.trans_le le_top)
    have hmi1_ne := (lt_of_le_of_lt le_self_add hmi_lt_top).ne
    have hmi2_ne := (lt_of_le_of_lt le_add_self hmi_lt_top).ne
    have hmi_real :
        (InformationTheory.mutualInfo ρ₁).toReal + (InformationTheory.mutualInfo ρ₂).toReal ≤
          selfRateDistortion (l2ProdMeasure μ₁ μ₂) σ + ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg (selfRateDistortion_nonneg _ _)
        (half_pos hε).le)).mp (by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hmi1_ne, ENNReal.ofReal_toReal hmi2_ne]
          exact hmi_le.trans hmi_lt.le)
    let δ : ℝ := if α = 0 then 1 else Real.sqrt (ε * α ^ 2 / 4)
    have hδ : 0 < δ := by
      dsimp only [δ]; split_ifs; exacts [zero_lt_one, Real.sqrt_pos.mpr (by positivity)]
    set d₁ : ℝ := ∫ p : E₁ × E₁, dist p.1 p.2 ^ 2 ∂ρ₁
    set d₂ : ℝ := ∫ p : E₂ × E₂, dist p.1 p.2 ^ 2 ∂ρ₂
    have hd₁_nn : 0 ≤ d₁ := integral_nonneg fun _ ↦ sq_nonneg _
    have hd₂_nn : 0 ≤ d₂ := integral_nonneg fun _ ↦ sq_nonneg _
    let σ₁ : ℝ := Real.sqrt (d₁ + δ ^ 2)
    let σ₂ : ℝ := Real.sqrt (d₂ + δ ^ 2)
    have hσ₁_sq : σ₁ ^ 2 = d₁ + δ ^ 2 := Real.sq_sqrt (by positivity)
    have hσ₂_sq : σ₂ ^ 2 = d₂ + δ ^ 2 := Real.sq_sqrt (by positivity)
    have hmem1 : ρ₁ ∈ selfCouplingsWithin μ₁ σ₁ :=
      mem_selfCouplingsWithin_iff.mpr ⟨h1_coupl, hint1, by rw [hσ₁_sq]; linarith [sq_nonneg δ]⟩
    have hmem2 : ρ₂ ∈ selfCouplingsWithin μ₂ σ₂ :=
      mem_selfCouplingsWithin_iff.mpr ⟨h2_coupl, hint2, by rw [hσ₂_sq]; linarith [sq_nonneg δ]⟩
    have hrd1 : selfRateDistortion μ₁ σ₁ ≤ (InformationTheory.mutualInfo ρ₁).toReal := by
      rw [selfRateDistortion_def]; exact ENNReal.toReal_mono hmi1_ne
        (ennrealSelfRateDistortion_le_of_mem hmem1)
    have hrd2 : selfRateDistortion μ₂ σ₂ ≤ (InformationTheory.mutualInfo ρ₂).toReal := by
      rw [selfRateDistortion_def]; exact ENNReal.toReal_mono hmi2_ne
        (ennrealSelfRateDistortion_le_of_mem hmem2)
    have hphi1 := incrementalPhi_le_of_pos μ₁ α (Real.sqrt_pos.mpr (by positivity) : 0 < σ₁)
    have hphi2 := incrementalPhi_le_of_pos μ₂ α (Real.sqrt_pos.mpr (by positivity) : 0 < σ₂)
    have hdiv_le : σ₁ ^ 2 / α ^ 2 + σ₂ ^ 2 / α ^ 2 ≤ σ ^ 2 / α ^ 2 + ε / 2 := by
      rw [← add_div]
      by_cases hα : α = 0
      · rw [hα, zero_pow two_ne_zero, div_zero, div_zero, zero_add]
        exact (half_pos hε).le
      · have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
        have hδ_sq : δ ^ 2 = ε * α ^ 2 / 4 := by
          dsimp only [δ]; split_ifs; exact Real.sq_sqrt (by positivity)
        have hδ2 : 2 * δ ^ 2 / α ^ 2 = ε / 2 := by rw [hδ_sq]; field_simp; ring
        have hnum : σ₁ ^ 2 + σ₂ ^ 2 ≤ σ ^ 2 + 2 * δ ^ 2 := by rw [hσ₁_sq, hσ₂_sq]; linarith
        calc (σ₁ ^ 2 + σ₂ ^ 2) / α ^ 2
            ≤ (σ ^ 2 + 2 * δ ^ 2) / α ^ 2 := div_le_div_of_nonneg_right hnum hα2.le
          _ = σ ^ 2 / α ^ 2 + ε / 2 := by rw [add_div, hδ2]
    linarith

end IncrementalPhiTensorization

end Papers.arxiv_2604_14061

end
