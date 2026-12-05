module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Chen, Sebastian Wilcox,
   "Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes", arXiv:2607.18692v1,
   https://arxiv.org/abs/2607.18692v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18692.SpectralDescriptors
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Persistent Spectral Curves and Weight-Independence of Persistent Homology

Formalization of the persistent spectral curves and persistent homology comparison in Section 5
("Spectral Descriptors and Implementation") of Chen and Wilcox (*Geometry-Induced Hodge Stars on
Rips and Dowker--Rips Complexes*, `arXiv:2607.18692`), proving that weighted harmonic transition
maps along subcomplex inclusions reproduce the weight-independent persistent homology inclusion
maps on categorical simplicial homology.

## Main declarations

- **Persistent spectral curves**: `persistentEigenvalueCurve`, `persistentFirstNonzeroCurve`,
  `persistentHeatTraceCurve`, `persistentSpectralEntropyCurve`,
  `persistentEigenvalueCurve_nonneg`, `persistentFirstNonzeroCurve_pos`,
  `persistentHeatTraceCurve_pos`, `antitone_persistentHeatTraceCurve`,
  `tendsto_persistentHeatTraceCurve_atTop`, `persistentSpectralEntropyCurve_nonneg`,
  `persistentSpectralEntropyCurve_le_log_faceCount`.
- **Inclusion-induced persistent homology and harmonic comparison**:
  `inclusionHomologyMap`, `inclusionHomologyMap_self`, `inclusionHomologyMap_comp`,
  `inducedSimplicialHomologyMap`, `harmonicHomologyEquiv`, `weightedHarmonicTransition`,
  `weightedHarmonicTransition_apply`, `harmonicHomologyEquiv_comp_weightedHarmonicTransition`,
  `transport_weightedHarmonicTransition_eq_inclusionHomologyMap`,
  `transport_weightedHarmonicTransition_indep_weights`, `weightedHarmonicTransition_self`,
  `weightedHarmonicTransition_comp`, `harmonicSubspaceWeightEquiv`,
  `harmonicSubspaceWeightEquiv_apply`, `harmonicSubspaceWeightEquiv_eq_trans`,
  `harmonicSubspaceWeightEquiv_symm`.

## Source correspondence

- `paper_hodge_star.tex`, Section 5 (`\label{sec:descriptors}`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix InnerProductSpace MatrixOrder

namespace Papers.arxiv_2607_18692.SpectralPersistence

open AbstractSimplicialComplex

section PersistentCurves

variable {T ι : Type*} [LinearOrder ι] (F : T → AbstractSimplicialComplex ι)
  [∀ t, Finite (TauCeti.SetLike.Face (F t))]

/-- Persistent `j`-th eigenvalue curve `t \mapsto \lambda_j^{(k)}(t)` along a family of
simplicial complexes `F : T → AbstractSimplicialComplex ι` with weights `w`, guarded to `0` at
scales with at most `j` cells of dimension `k`. -/
def persistentEigenvalueCurve (w : ∀ t k, (F t).RealizationCell k → ℝ) (k j : ℕ) (t : T) : ℝ :=
  let := Fintype.ofFinite ((F t).RealizationCell k)
  let := Classical.decEq ((F t).RealizationCell k)
  if h : j < Fintype.card ((F t).RealizationCell k) then
    laplacianEigenvalues (F t) (w t) k ⟨j, h⟩
  else 0

/-- Within bounds `j < \mathrm{card}(\mathcal{C}_k(F(t)))`, `persistentEigenvalueCurve` equals
the `j`-th eigenvalue at scale `t`. -/
theorem persistentEigenvalueCurve_eq (w : ∀ t k, (F t).RealizationCell k → ℝ) (k j : ℕ) (t : T)
    [Fintype ((F t).RealizationCell k)] [DecidableEq ((F t).RealizationCell k)]
    (h : j < Fintype.card ((F t).RealizationCell k)) :
    persistentEigenvalueCurve F w k j t = laplacianEigenvalues (F t) (w t) k ⟨j, h⟩ := by
  dsimp [persistentEigenvalueCurve]
  have hcard : Fintype.card ((F t).RealizationCell k) =
      @Fintype.card ((F t).RealizationCell k) (Fintype.ofFinite ((F t).RealizationCell k)) :=
    congrArg (@Fintype.card ((F t).RealizationCell k)) (Subsingleton.elim _ _)
  have h' : j <
      @Fintype.card ((F t).RealizationCell k) (Fintype.ofFinite ((F t).RealizationCell k)) :=
    hcard ▸ h
  rw [dite_eq_left h']
  exact laplacianEigenvalues_congr_inst (F t) (w t) k _ _ _ _ h' h

/-- Persistent first nonzero eigenvalue curve `t \mapsto \lambda_{\beta_k(t)}^{(k)}(t)`. -/
def persistentFirstNonzeroCurve (w : ∀ t k, (F t).RealizationCell k → ℝ) (k : ℕ) (t : T) : ℝ :=
  firstNonzeroEigenvalue (F t) (w t) k

/-- Definitional equation for `persistentFirstNonzeroCurve`. -/
theorem persistentFirstNonzeroCurve_def (w : ∀ t k, (F t).RealizationCell k → ℝ) (k : ℕ) (t : T) :
    persistentFirstNonzeroCurve F w k t = firstNonzeroEigenvalue (F t) (w t) k :=
  rfl

/-- Persistent heat-trace curve `t \mapsto \mathrm{Tr}(e^{-s \widehat{\Delta}_k^{W(t)}(t)})`. -/
def persistentHeatTraceCurve (w : ∀ t k, (F t).RealizationCell k → ℝ) (k : ℕ) (s : ℝ) (t : T) :
    ℝ :=
  heatTrace (F t) (w t) k s

/-- Definitional equation for `persistentHeatTraceCurve`. -/
theorem persistentHeatTraceCurve_def (w : ∀ t k, (F t).RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    (t : T) :
    persistentHeatTraceCurve F w k s t = heatTrace (F t) (w t) k s :=
  rfl

/-- Persistent spectral-entropy curve `t \mapsto S(\rho_k^{W(t)}(s; t))`. -/
def persistentSpectralEntropyCurve (w : ∀ t k, (F t).RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    (t : T) : ℝ :=
  spectralEntropy (F t) (w t) k s

/-- Definitional equation for `persistentSpectralEntropyCurve`. -/
theorem persistentSpectralEntropyCurve_def (w : ∀ t k, (F t).RealizationCell k → ℝ) (k : ℕ)
    (s : ℝ) (t : T) :
    persistentSpectralEntropyCurve F w k s t = spectralEntropy (F t) (w t) k s :=
  rfl

/-- Under positive weights at every scale, `persistentEigenvalueCurve` is nonnegative. -/
theorem persistentEigenvalueCurve_nonneg {w : ∀ t k, (F t).RealizationCell k → ℝ}
    (hw : ∀ t, (F t).IsPositiveSimplicialWeight (w t)) (k j : ℕ) (t : T) :
    0 ≤ persistentEigenvalueCurve F w k j t := by
  let := Fintype.ofFinite ((F t).RealizationCell k)
  classical
  by_cases h : j < Fintype.card ((F t).RealizationCell k)
  · rw [persistentEigenvalueCurve_eq F w k j t h]
    exact laplacianEigenvalues_nonneg (F t) (hw t) k _
  · dsimp [persistentEigenvalueCurve]
    rw [dite_eq_right (by convert h)]

/-- Under positive weights at every scale, `persistentFirstNonzeroCurve` is positive whenever
`\beta_k(F(t)) < f_k(F(t))`. -/
theorem persistentFirstNonzeroCurve_pos {w : ∀ t k, (F t).RealizationCell k → ℝ}
    (hw : ∀ t, (F t).IsPositiveSimplicialWeight (w t)) (k : ℕ) (t : T)
    (h : (F t).bettiNumber ℝ k < (F t).faceCount k) :
    0 < persistentFirstNonzeroCurve F w k t :=
  firstNonzeroEigenvalue_pos (F t) (hw t) k h

/-- The persistent heat-trace curve is positive whenever `(F t).RealizationCell k` is nonempty. -/
theorem persistentHeatTraceCurve_pos (w : ∀ t k, (F t).RealizationCell k → ℝ) (k : ℕ) (s : ℝ)
    (t : T) (h : Nonempty ((F t).RealizationCell k)) :
    0 < persistentHeatTraceCurve F w k s t :=
  heatTrace_pos (F t) (w t) k s h

/-- For fixed scale `t` and positive weights, `s ↦ persistentHeatTraceCurve F w k s t` is
antitone. -/
theorem antitone_persistentHeatTraceCurve {w : ∀ t k, (F t).RealizationCell k → ℝ}
    (hw : ∀ t, (F t).IsPositiveSimplicialWeight (w t)) (k : ℕ) (t : T) :
    Antitone (fun s ↦ persistentHeatTraceCurve F w k s t) :=
  antitone_heatTrace (F t) (hw t) k

/-- For fixed scale `t` and positive weights, `persistentHeatTraceCurve` converges to
`(F t).bettiNumber ℝ k` as `s → ∞`. -/
theorem tendsto_persistentHeatTraceCurve_atTop {w : ∀ t k, (F t).RealizationCell k → ℝ}
    (hw : ∀ t, (F t).IsPositiveSimplicialWeight (w t)) (k : ℕ) (t : T) :
    Tendsto (fun s ↦ persistentHeatTraceCurve F w k s t) atTop
      (𝓝 ((F t).bettiNumber ℝ k : ℝ)) :=
  tendsto_heatTrace_atTop (F t) (hw t) k

/-- The persistent spectral-entropy curve is always nonnegative. -/
theorem persistentSpectralEntropyCurve_nonneg (w : ∀ t k, (F t).RealizationCell k → ℝ) (k : ℕ)
    (s : ℝ) (t : T) :
    0 ≤ persistentSpectralEntropyCurve F w k s t :=
  spectralEntropy_nonneg (F t) (w t) k s

/-- At any scale with a `k`-cell, the persistent spectral entropy is at most `\log f_k(F(t))`. -/
theorem persistentSpectralEntropyCurve_le_log_faceCount (w : ∀ t k, (F t).RealizationCell k → ℝ)
    (k : ℕ) (s : ℝ) (t : T) [Nonempty ((F t).RealizationCell k)] :
    persistentSpectralEntropyCurve F w k s t ≤ Real.log ((F t).faceCount k) :=
  spectralEntropy_le_log_faceCount (F t) (w t) k s

end PersistentCurves

section PersistenceAndHarmonicComparison

open CategoryTheory

universe u
variable {ι : Type u} [LinearOrder ι]

/-- Inclusion-induced map `H_k(K; \mathbb{R}) \to H_k(L; \mathbb{R})` on categorical homology of
ordered simplicial chain complexes for any subcomplex inclusion `hKL : K ≤ L`. -/
def inclusionHomologyMap {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) (k : ℕ) :
    (TauCeti.orderedSimplicialChainComplex K ℝ).homology k ⟶
      (TauCeti.orderedSimplicialChainComplex L ℝ).homology k :=
  HomologicalComplex.homologyMap
    (TauCeti.orderedSimplicialChainComplexMap ℝ
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL)) k

/-- Definitional equation for `inclusionHomologyMap`. -/
theorem inclusionHomologyMap_def {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) (k : ℕ) :
    inclusionHomologyMap hKL k =
      HomologicalComplex.homologyMap
        (TauCeti.orderedSimplicialChainComplexMap ℝ
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL)) k :=
  rfl

private theorem inclusion_self (K : AbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (show K.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex from le_rfl) =
      PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex := by
  apply DFunLike.coe_injective
  simp

private theorem inclusion_comp {K L P : AbstractSimplicialComplex ι} (hKL : K ≤ L) (hLP : L ≤ P) :
    PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (show K.toPreAbstractSimplicialComplex ≤ P.toPreAbstractSimplicialComplex
          from hKL.trans hLP) =
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (show L.toPreAbstractSimplicialComplex ≤ P.toPreAbstractSimplicialComplex from hLP)).comp
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (show K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex from hKL)) := by
  apply DFunLike.coe_injective
  ext x
  simp

/-- The identity inclusion induces the identity map on persistent homology. -/
@[simp]
theorem inclusionHomologyMap_self (K : AbstractSimplicialComplex ι) (k : ℕ) :
    inclusionHomologyMap (le_refl K) k = 𝟙 _ := by
  rw [inclusionHomologyMap_def, inclusion_self, TauCeti.orderedSimplicialChainComplexMap_id,
    HomologicalComplex.homologyMap_id]

/-- Inclusion-induced homology maps compose functorially across `K ≤ L ≤ P`. -/
theorem inclusionHomologyMap_comp {K L P : AbstractSimplicialComplex ι}
    (hKL : K ≤ L) (hLP : L ≤ P) (k : ℕ) :
    inclusionHomologyMap (hKL.trans hLP) k =
      inclusionHomologyMap hKL k ≫ inclusionHomologyMap hLP k := by
  rw [inclusionHomologyMap_def, inclusion_comp hKL hLP,
    TauCeti.orderedSimplicialChainComplexMap_comp, HomologicalComplex.homologyMap_comp,
    ← inclusionHomologyMap_def, ← inclusionHomologyMap_def]

/-- Inclusion of a subcomplex preserves simplicial cycles in every degree. -/
theorem map_mem_ker_orderedOutBoundary {K L : AbstractSimplicialComplex ι}
    (hKL : K ≤ L) (k : ℕ) {z : TauCeti.OrderedSimplicialChain K ℝ k}
    (hz : z ∈ LinearMap.ker (K.orderedOutBoundary ℝ k)) :
    TauCeti.OrderedSimplicialChain.map ℝ
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL) k z ∈
      LinearMap.ker (L.orderedOutBoundary ℝ k) := by
  cases k with
  | zero => exact LinearMap.mem_ker.mpr rfl
  | succ m =>
    rw [LinearMap.mem_ker, AbstractSimplicialComplex.orderedOutBoundary_succ] at hz ⊢
    change TauCeti.OrderedSimplicialChain.boundary ℝ m z = 0 at hz
    change (TauCeti.OrderedSimplicialChain.boundary ℝ m ∘ₗ
      TauCeti.OrderedSimplicialChain.map ℝ
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL) (m + 1)) z = 0
    rw [TauCeti.OrderedSimplicialChain.boundary_comp_map, LinearMap.comp_apply, hz, map_zero]

/-- Concrete inclusion-induced linear map `H_k(K; \mathbb{R}) \to H_k(L; \mathbb{R})` on
simplicial homology quotients. -/
def inducedSimplicialHomologyMap {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) (k : ℕ) :
    K.SimplicialHomology ℝ k →ₗ[ℝ] L.SimplicialHomology ℝ k :=
  let f := PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (show K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex from hKL)
  Submodule.mapQ _ _
    (((TauCeti.OrderedSimplicialChain.map ℝ f k).comp
        (LinearMap.ker (K.orderedOutBoundary ℝ k)).subtype).codRestrict
      (LinearMap.ker (L.orderedOutBoundary ℝ k))
      (fun z ↦ map_mem_ker_orderedOutBoundary hKL k z.property))
    (by
      rintro z ⟨u, hu⟩
      rw [Submodule.mem_comap, Submodule.mem_comap]
      refine ⟨TauCeti.OrderedSimplicialChain.map ℝ f (k + 1) u, ?_⟩
      change (TauCeti.OrderedSimplicialChain.boundary ℝ k ∘ₗ
        TauCeti.OrderedSimplicialChain.map ℝ f (k + 1)) u =
        (TauCeti.OrderedSimplicialChain.map ℝ f k) ((K.orderedOutBoundary ℝ k).ker.subtype z)
      rw [TauCeti.OrderedSimplicialChain.boundary_comp_map, LinearMap.comp_apply, hu])

/-- Action of `inducedSimplicialHomologyMap hKL k` on the homology class of a cycle `z`. -/
@[simp]
theorem inducedSimplicialHomologyMap_mk {K L : AbstractSimplicialComplex ι}
    (hKL : K ≤ L) (k : ℕ) (z : LinearMap.ker (K.orderedOutBoundary ℝ k)) :
    inducedSimplicialHomologyMap hKL k (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨TauCeti.OrderedSimplicialChain.map ℝ
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL) k z.1,
          map_mem_ker_orderedOutBoundary hKL k z.property⟩ :=
  rfl

/-- Canonical isomorphism `ℋ_k^{(w)}(K) ≃ₗ[ℝ] H_k(C_•(K; ℝ))` identifying `w`-harmonic
`k`-chains with the `k`-th categorical homology of the ordered simplicial chain complex of `K`. -/
def harmonicHomologyEquiv (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    K.harmonicSubspace hw k ≃ₗ[ℝ] ((TauCeti.orderedSimplicialChainComplex K ℝ).homology k) :=
  (K.harmonicHomologyEquiv hw k).trans (K.orderedSimplicialChainComplexHomologyEquiv ℝ k).symm

/-- Definitional decomposition of `harmonicHomologyEquiv`. -/
theorem harmonicHomologyEquiv_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    harmonicHomologyEquiv K hw k =
      (K.harmonicHomologyEquiv hw k).trans
        (K.orderedSimplicialChainComplexHomologyEquiv ℝ k).symm :=
  rfl

private theorem d_apply_eq_boundary (K : AbstractSimplicialComplex ι) (n : ℕ)
    (w : (TauCeti.orderedSimplicialChainComplex K ℝ).X (n + 1)) :
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ n)).toLinearEquiv
      (((TauCeti.orderedSimplicialChainComplex K ℝ).d (n + 1) n).hom w) =
    TauCeti.OrderedSimplicialChain.boundary ℝ n
      ((eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ (n + 1))).toLinearEquiv w) := by
  have hd : (TauCeti.orderedSimplicialChainComplex K ℝ).d (n + 1) n ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ n) =
    eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ (n + 1)) ≫
      ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary ℝ n) := by
    simp [TauCeti.orderedSimplicialChainComplex_d]
  exact congr($hd w)

private theorem orderedSimplicialChainComplexHomologyEquiv_apply_sc_inv
    (K : AbstractSimplicialComplex ι) (k : ℕ)
    (hi : (ComplexShape.down ℕ).prev k = k + 1) (hj : (ComplexShape.down ℕ).next k = k - 1)
    (x : LinearMap.ker ((TauCeti.orderedSimplicialChainComplex K ℝ).sc' (k + 1) k (k - 1)).g.hom) :
    K.orderedSimplicialChainComplexHomologyEquiv ℝ k
      (((TauCeti.orderedSimplicialChainComplex K ℝ).homologyIsoSc' (k + 1) k (k - 1) hi hj ≪≫
        ((TauCeti.orderedSimplicialChainComplex K ℝ).sc'
          (k + 1) k (k - 1)).moduleCatHomologyIso).inv
        (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk
        ⟨(eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ k)).toLinearEquiv x.1,
          by
            cases k with
            | zero => exact LinearMap.mem_ker.mpr rfl
            | succ m =>
              change TauCeti.OrderedSimplicialChain.boundary ℝ m _ = 0
              have hx := LinearMap.mem_ker.mp x.2
              rw [← d_apply_eq_boundary K m x.1]
              change _ = 0
              rw [show ((TauCeti.orderedSimplicialChainComplex K ℝ).d (m + 1) m).hom x.1 = 0
                  from hx, map_zero]⟩ := by
  let C := TauCeti.orderedSimplicialChainComplex K ℝ
  cases k with
  | zero =>
    let S' := C.sc' 1 0 0
    let e0 : C.homology 0 ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫ S'.moduleCatHomologyIso
    let eX0 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ 0)).toLinearEquiv
    let eX1 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ 1)).toLinearEquiv
    let fK : (S'.g.hom.ker : Type u) ≃ₗ[ℝ] LinearMap.ker (K.orderedOutBoundary ℝ 0) :=
      { toFun := fun z ↦ ⟨eX0 z.1, LinearMap.mem_ker.mpr rfl⟩
        invFun := fun y ↦ ⟨eX0.symm y.1, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y.1) = 0
          rw [hd0]; rfl)⟩
        left_inv := fun z ↦ Subtype.ext (eX0.symm_apply_apply z.1)
        right_inv := fun y ↦ Subtype.ext (eX0.apply_symm_apply y.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX0 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX0 _ _) }
    have hf : Submodule.map fK.toLinearMap S'.moduleCatToCycles.range =
        Submodule.comap (K.orderedOutBoundary ℝ 0).ker.subtype
          (TauCeti.OrderedSimplicialChain.boundary ℝ 0).range := by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨z, _⟩, ⟨w, hw⟩, hzy⟩
        refine ⟨eX1 w, ?_⟩
        have hw' : (C.d 1 0).hom w = z := congrArg Subtype.val hw
        have hy' : eX0 z = y := congrArg Subtype.val hzy
        rw [← d_apply_eq_boundary K 0 w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX0.symm y, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y) = 0
          rw [hd0]; rfl)⟩, ⟨eX1.symm u, Subtype.ext ?_⟩, Subtype.ext (eX0.apply_symm_apply y)⟩
        apply eX0.injective
        change eX0 ((C.d 1 0).hom (eX1.symm u)) = eX0 (eX0.symm y)
        rw [d_apply_eq_boundary K 0 (eX1.symm u), eX1.apply_symm_apply, eX0.apply_symm_apply, hu]
    let eQ : S'.moduleCatLeftHomologyData.H ≃ₗ[ℝ] K.SimplicialHomology ℝ 0 :=
      Submodule.Quotient.equiv _ _ fK hf
    let xH : S'.moduleCatLeftHomologyData.H := Submodule.Quotient.mk x
    have h0 : e0.toLinearEquiv (e0.inv xH) = xH := by
      change e0.hom (e0.inv xH) = xH
      exact CategoryTheory.Iso.inv_hom_id_apply e0 xH
    have hsub : eQ (e0.toLinearEquiv (e0.inv xH)) =
        Submodule.Quotient.mk ⟨eX0 x.1, LinearMap.mem_ker.mpr rfl⟩ := by
      rw [h0]
      rfl
    have heqv (z : C.homology 0) :
        K.orderedSimplicialChainComplexHomologyEquiv ℝ 0 z = eQ (e0.toLinearEquiv z) :=
      rfl
    change K.orderedSimplicialChainComplexHomologyEquiv ℝ 0 (e0.inv xH) = _
    rw [heqv]
    exact hsub
  | succ m =>
    let S' := C.sc' (m + 2) (m + 1) m
    let e0 : C.homology (m + 1) ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' (m + 2) (m + 1) m (by simp) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    let eX0 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ m)).toLinearEquiv
    let eX1 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ (m + 1))).toLinearEquiv
    let eX2 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ (m + 2))).toLinearEquiv
    let fK : (S'.g.hom.ker : Type u) ≃ₗ[ℝ] LinearMap.ker (K.orderedOutBoundary ℝ (m + 1)) :=
      { toFun := fun z ↦ ⟨eX1 z.1, LinearMap.mem_ker.mpr (by
          change TauCeti.OrderedSimplicialChain.boundary ℝ m (eX1 z.1) = 0
          rw [← d_apply_eq_boundary K m z.1]
          have hz : (C.d (m + 1) m).hom z.1 = 0 := LinearMap.mem_ker.mp z.2
          rw [hz, map_zero])⟩
        invFun := fun y ↦ ⟨eX1.symm y.1, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (m + 1) m).hom (eX1.symm y.1)) = eX0 0
          rw [d_apply_eq_boundary K m (eX1.symm y.1), eX1.apply_symm_apply, map_zero]
          exact LinearMap.mem_ker.mp y.2)⟩
        left_inv := fun z ↦ Subtype.ext (eX1.symm_apply_apply z.1)
        right_inv := fun y ↦ Subtype.ext (eX1.apply_symm_apply y.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX1 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX1 _ _) }
    have hf : Submodule.map fK.toLinearMap S'.moduleCatToCycles.range =
        Submodule.comap (K.orderedOutBoundary ℝ (m + 1)).ker.subtype
          (TauCeti.OrderedSimplicialChain.boundary ℝ (m + 1)).range := by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨z, _⟩, ⟨w, hw⟩, hzy⟩
        refine ⟨eX2 w, ?_⟩
        have hw' : (C.d (m + 2) (m + 1)).hom w = z := congrArg Subtype.val hw
        have hy' : eX1 z = y := congrArg Subtype.val hzy
        rw [← d_apply_eq_boundary K (m + 1) w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX1.symm y, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (m + 1) m).hom (eX1.symm y)) = eX0 0
          rw [d_apply_eq_boundary K m (eX1.symm y), eX1.apply_symm_apply, map_zero]
          exact LinearMap.mem_ker.mp hy)⟩,
          ⟨eX2.symm u, Subtype.ext ?_⟩, Subtype.ext (eX1.apply_symm_apply y)⟩
        apply eX1.injective
        change eX1 ((C.d (m + 2) (m + 1)).hom (eX2.symm u)) = eX1 (eX1.symm y)
        rw [d_apply_eq_boundary K (m + 1) (eX2.symm u), eX2.apply_symm_apply,
          eX1.apply_symm_apply, hu]
    let eQ : S'.moduleCatLeftHomologyData.H ≃ₗ[ℝ] K.SimplicialHomology ℝ (m + 1) :=
      Submodule.Quotient.equiv _ _ fK hf
    let xH : S'.moduleCatLeftHomologyData.H := Submodule.Quotient.mk x
    have h0 : e0.toLinearEquiv (e0.inv xH) = xH := by
      change e0.hom (e0.inv xH) = xH
      exact CategoryTheory.Iso.inv_hom_id_apply e0 xH
    have hsub : eQ (e0.toLinearEquiv (e0.inv xH)) =
        Submodule.Quotient.mk ⟨eX1 x.1, LinearMap.mem_ker.mpr (by
          change TauCeti.OrderedSimplicialChain.boundary ℝ m (eX1 x.1) = 0
          rw [← d_apply_eq_boundary K m x.1]
          have hx := LinearMap.mem_ker.mp x.2
          rw [show (C.d (m + 1) m).hom x.1 = 0 from hx, map_zero])⟩ := by
      rw [h0]
      rfl
    have heqv (z : C.homology (m + 1)) :
        K.orderedSimplicialChainComplexHomologyEquiv ℝ (m + 1) z = eQ (e0.toLinearEquiv z) :=
      rfl
    change K.orderedSimplicialChainComplexHomologyEquiv ℝ (m + 1) (e0.inv xH) = _
    rw [heqv]
    exact hsub

private theorem orderedSimplicialChainComplexHomologyEquiv_naturality
    {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) (k : ℕ) :
    (L.orderedSimplicialChainComplexHomologyEquiv ℝ k).toLinearMap ∘ₗ
        (inclusionHomologyMap hKL k).hom =
      inducedSimplicialHomologyMap hKL k ∘ₗ
        (K.orderedSimplicialChainComplexHomologyEquiv ℝ k).toLinearMap := by
  let f := PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (show K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex from hKL)
  let C := TauCeti.orderedSimplicialChainComplex K ℝ
  let D := TauCeti.orderedSimplicialChainComplex L ℝ
  let φ := TauCeti.orderedSimplicialChainComplexMap ℝ f
  have hi : (ComplexShape.down ℕ).prev k = k + 1 := by simp
  have hj : (ComplexShape.down ℕ).next k = k - 1 := by cases k <;> simp
  let S₁ := C.sc' (k + 1) k (k - 1)
  let S₂ := D.sc' (k + 1) k (k - 1)
  let e₁ := C.homologyIsoSc' (k + 1) k (k - 1) hi hj ≪≫ S₁.moduleCatHomologyIso
  let e₂ := D.homologyIsoSc' (k + 1) k (k - 1) hi hj ≪≫ S₂.moduleCatHomologyIso
  ext z
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
    ((K.orderedSimplicialChainComplexHomologyEquiv ℝ k) z)
  have hL : ∃ x : LinearMap.ker S₁.g.hom,
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ k)).toLinearEquiv x.1 =
        u.1 := by
    let eXK := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ k)).toLinearEquiv
    refine ⟨⟨eXK.symm u.1, LinearMap.mem_ker.mpr ?_⟩, eXK.apply_symm_apply u.1⟩
    cases k with
    | zero =>
      have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
      change (C.d 0 0).hom (eXK.symm u.1) = 0
      rw [hd0]; rfl
    | succ m =>
      let eXm := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ m)).toLinearEquiv
      apply eXm.injective
      change eXm ((C.d (m + 1) m).hom (eXK.symm u.1)) = eXm 0
      rw [d_apply_eq_boundary K m (eXK.symm u.1), eXK.apply_symm_apply, map_zero]
      exact LinearMap.mem_ker.mp u.property
  obtain ⟨x, hx⟩ := hL
  have hzx : z = e₁.inv (Submodule.Quotient.mk x) := by
    apply (K.orderedSimplicialChainComplexHomologyEquiv ℝ k).injective
    rw [← hu, orderedSimplicialChainComplexHomologyEquiv_apply_sc_inv]
    exact congrArg Submodule.Quotient.mk (Subtype.ext hx.symm)
  subst hzx
  let xK : S₁.moduleCatLeftHomologyData.K := x
  have hy_ker : (φ.f k).hom x.1 ∈ LinearMap.ker S₂.g.hom := by
    rw [LinearMap.mem_ker]
    change (D.d k (k - 1)).hom ((φ.f k).hom x.1) = 0
    have hcomm := congr($(φ.comm k (k - 1)) x.1)
    change (D.d k (k - 1)) ((φ.f k) x.1) = (φ.f (k - 1)) ((C.d k (k - 1)) x.1) at hcomm
    have hx0 : (C.d k (k - 1)).hom x.1 = 0 := LinearMap.mem_ker.mp x.2
    rw [show (D.d k (k - 1)).hom ((φ.f k).hom x.1) = (D.d k (k - 1)) ((φ.f k) x.1) from rfl,
      hcomm, show (C.d k (k - 1)) x.1 = 0 from hx0, map_zero]
  let y : LinearMap.ker S₂.g.hom := ⟨(φ.f k).hom x.1, hy_ker⟩
  let yK : S₂.moduleCatLeftHomologyData.K := y
  have hc_eq : HomologicalComplex.cyclesMap φ k
      ((C.cyclesIsoSc' (k + 1) k (k - 1) hi hj).inv (S₁.moduleCatCyclesIso.inv xK)) =
      (D.cyclesIsoSc' (k + 1) k (k - 1) hi hj).inv (S₂.moduleCatCyclesIso.inv yK) := by
    apply (ModuleCat.mono_iff_injective (D.iCycles k)).mp inferInstance
    rw [← CategoryTheory.comp_apply (HomologicalComplex.cyclesMap φ k) (D.iCycles k),
      HomologicalComplex.cyclesMap_i, CategoryTheory.comp_apply,
      ← CategoryTheory.comp_apply (C.cyclesIsoSc' (k + 1) k (k - 1) hi hj).inv (C.iCycles k),
      C.cyclesIsoSc'_inv_iCycles,
      ← CategoryTheory.comp_apply S₁.moduleCatCyclesIso.inv S₁.iCycles,
      S₁.moduleCatCyclesIso_inv_iCycles,
      ← CategoryTheory.comp_apply (D.cyclesIsoSc' (k + 1) k (k - 1) hi hj).inv (D.iCycles k),
      D.cyclesIsoSc'_inv_iCycles,
      ← CategoryTheory.comp_apply S₂.moduleCatCyclesIso.inv S₂.iCycles,
      S₂.moduleCatCyclesIso_inv_iCycles]
    rfl
  have hmap : (inclusionHomologyMap hKL k) (e₁.inv (Submodule.Quotient.mk x)) =
      e₂.inv (Submodule.Quotient.mk y) := by
    have hs1 : S₁.moduleCatHomologyIso.inv (S₁.moduleCatLeftHomologyData.π xK) =
        S₁.homologyπ (S₁.moduleCatCyclesIso.inv xK) := by
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, S₁.moduleCatCyclesIso_inv_π]
    have hs2 : (C.homologyIsoSc' (k + 1) k (k - 1) hi hj).inv
          (S₁.homologyπ (S₁.moduleCatCyclesIso.inv xK)) =
        C.homologyπ k ((C.cyclesIsoSc' (k + 1) k (k - 1) hi hj).inv
          (S₁.moduleCatCyclesIso.inv xK)) := by
      simpa only [CategoryTheory.comp_apply] using
        congr($(C.π_homologyIsoSc'_inv (k + 1) k (k - 1) hi hj) (S₁.moduleCatCyclesIso.inv xK))
    have hs3 : (HomologicalComplex.homologyMap φ k)
          (C.homologyπ k ((C.cyclesIsoSc' (k + 1) k (k - 1) hi hj).inv
            (S₁.moduleCatCyclesIso.inv xK))) =
        D.homologyπ k (HomologicalComplex.cyclesMap φ k
          ((C.cyclesIsoSc' (k + 1) k (k - 1) hi hj).inv (S₁.moduleCatCyclesIso.inv xK))) := by
      simpa only [CategoryTheory.comp_apply] using
        congr($(HomologicalComplex.homologyπ_naturality φ k)
          ((C.cyclesIsoSc' (k + 1) k (k - 1) hi hj).inv (S₁.moduleCatCyclesIso.inv xK)))
    have hs4 : (D.homologyIsoSc' (k + 1) k (k - 1) hi hj).inv
          (S₂.homologyπ (S₂.moduleCatCyclesIso.inv yK)) =
        D.homologyπ k ((D.cyclesIsoSc' (k + 1) k (k - 1) hi hj).inv
          (S₂.moduleCatCyclesIso.inv yK)) := by
      simpa only [CategoryTheory.comp_apply] using
        congr($(D.π_homologyIsoSc'_inv (k + 1) k (k - 1) hi hj) (S₂.moduleCatCyclesIso.inv yK))
    have hs5 : S₂.moduleCatHomologyIso.inv (S₂.moduleCatLeftHomologyData.π yK) =
        S₂.homologyπ (S₂.moduleCatCyclesIso.inv yK) := by
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, S₂.moduleCatCyclesIso_inv_π]
    change (HomologicalComplex.homologyMap φ k)
      ((C.homologyIsoSc' (k + 1) k (k - 1) hi hj).inv
        (S₁.moduleCatHomologyIso.inv (S₁.moduleCatLeftHomologyData.π xK))) =
      (D.homologyIsoSc' (k + 1) k (k - 1) hi hj).inv
        (S₂.moduleCatHomologyIso.inv (S₂.moduleCatLeftHomologyData.π yK))
    rw [hs1, hs2, hs3, hc_eq, ← hs4, ← hs5]
  change (L.orderedSimplicialChainComplexHomologyEquiv ℝ k)
      ((inclusionHomologyMap hKL k) (e₁.inv (Submodule.Quotient.mk x))) =
    inducedSimplicialHomologyMap hKL k
      ((K.orderedSimplicialChainComplexHomologyEquiv ℝ k) (e₁.inv (Submodule.Quotient.mk x)))
  rw [hmap, orderedSimplicialChainComplexHomologyEquiv_apply_sc_inv,
    orderedSimplicialChainComplexHomologyEquiv_apply_sc_inv, inducedSimplicialHomologyMap_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  have hf : φ.f k ≫ eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := L) ℝ k) =
      eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) ℝ k) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map ℝ f k) := by
    simp [φ, TauCeti.orderedSimplicialChainComplexMap_f]
  exact congr($hf x.1)

/-- Harmonic transition map `ℋ_k^{(w_K)}(K) \to ℋ_k^{(w_L)}(L)` induced by a subcomplex
inclusion `hKL : K ≤ L`: rescale a `w_K`-harmonic chain to a simplicial cycle on `K`, include into
`L`, unscale by `w_L^{-1/2}`, and project orthogonally onto `ℋ_k^{(w_L)}(L)`. -/
def weightedHarmonicTransition {K L : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] [Finite (TauCeti.SetLike.Face L)] (hKL : K ≤ L)
    {wK : ∀ k : ℕ, K.RealizationCell k → ℝ} {wL : ∀ k : ℕ, L.RealizationCell k → ℝ}
    (hwK : K.IsPositiveSimplicialWeight wK) (hwL : L.IsPositiveSimplicialWeight wL) (k : ℕ) :
    K.harmonicSubspace hwK k →ₗ[ℝ] L.harmonicSubspace hwL k :=
  (L.harmonicHomologyEquiv hwL k).symm.toLinearMap.comp
    ((inducedSimplicialHomologyMap hKL k).comp (K.harmonicHomologyEquiv hwK k).toLinearMap)

/-- Explicit Hodge-projection formula for `weightedHarmonicTransition`: transporting a
`w_K`-harmonic chain `h` yields the orthogonal projection onto `ℋ_k^{(w_L)}(L)` of the rescaled
included cycle. -/
theorem weightedHarmonicTransition_apply {K L : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] [Finite (TauCeti.SetLike.Face L)] (hKL : K ≤ L)
    {wK : ∀ k : ℕ, K.RealizationCell k → ℝ} {wL : ∀ k : ℕ, L.RealizationCell k → ℝ}
    (hwK : K.IsPositiveSimplicialWeight wK) (hwL : L.IsPositiveSimplicialWeight wL) (k : ℕ)
    (h : K.harmonicSubspace hwK k) :
    (weightedHarmonicTransition hKL hwK hwL k h : L.HilbertChain k) =
      (L.harmonicSubspace hwL k).starProjection
        ((L.weightScaleEquiv hwL k).symm
          (TauCeti.OrderedSimplicialChain.map ℝ
            (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL) k
            (K.weightScaleEquiv hwK k h.1))) := by
  change ((L.harmonicHomologyEquiv hwL k).symm
    (inducedSimplicialHomologyMap hKL k (K.harmonicHomologyEquiv hwK k h)) :
      L.HilbertChain k) = _
  rw [K.harmonicHomologyEquiv_apply hwK k h, inducedSimplicialHomologyMap_mk,
    L.harmonicHomologyEquiv_symm_apply_mk]

/-- Compatibility of `weightedHarmonicTransition` with the canonical harmonic-to-homology
isomorphism `harmonicHomologyEquiv`. -/
theorem harmonicHomologyEquiv_comp_weightedHarmonicTransition
    {K L : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] [Finite (TauCeti.SetLike.Face L)] (hKL : K ≤ L)
    {wK : ∀ k : ℕ, K.RealizationCell k → ℝ} {wL : ∀ k : ℕ, L.RealizationCell k → ℝ}
    (hwK : K.IsPositiveSimplicialWeight wK) (hwL : L.IsPositiveSimplicialWeight wL) (k : ℕ) :
    (harmonicHomologyEquiv L hwL k).toLinearMap ∘ₗ weightedHarmonicTransition hKL hwK hwL k =
      (inclusionHomologyMap hKL k).hom ∘ₗ (harmonicHomologyEquiv K hwK k).toLinearMap := by
  refine LinearMap.ext fun h ↦ ?_
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hsym : (L.orderedSimplicialChainComplexHomologyEquiv ℝ k)
      ((harmonicHomologyEquiv L hwL k) (weightedHarmonicTransition hKL hwK hwL k h)) =
      (L.orderedSimplicialChainComplexHomologyEquiv ℝ k)
        ((inclusionHomologyMap hKL k).hom (harmonicHomologyEquiv K hwK k h)) := by
    have hL : (L.orderedSimplicialChainComplexHomologyEquiv ℝ k)
        ((harmonicHomologyEquiv L hwL k) (weightedHarmonicTransition hKL hwK hwL k h)) =
        inducedSimplicialHomologyMap hKL k (K.harmonicHomologyEquiv hwK k h) := by
      rw [harmonicHomologyEquiv_def, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      simp only [weightedHarmonicTransition, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [LinearEquiv.apply_symm_apply]
    have hnat := congrArg (· (harmonicHomologyEquiv K hwK k h))
      (orderedSimplicialChainComplexHomologyEquiv_naturality hKL k)
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hnat
    rw [harmonicHomologyEquiv_def, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hnat
    exact hL.trans hnat.symm
  exact (L.orderedSimplicialChainComplexHomologyEquiv ℝ k).injective hsym

/-- Transporting `weightedHarmonicTransition` via `harmonicHomologyEquiv` reproduces the
weight-independent persistent homology inclusion map `inclusionHomologyMap hKL k`. -/
theorem transport_weightedHarmonicTransition_eq_inclusionHomologyMap
    {K L : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] [Finite (TauCeti.SetLike.Face L)] (hKL : K ≤ L)
    {wK : ∀ k : ℕ, K.RealizationCell k → ℝ} {wL : ∀ k : ℕ, L.RealizationCell k → ℝ}
    (hwK : K.IsPositiveSimplicialWeight wK) (hwL : L.IsPositiveSimplicialWeight wL) (k : ℕ) :
    (harmonicHomologyEquiv L hwL k).toLinearMap ∘ₗ
        weightedHarmonicTransition hKL hwK hwL k ∘ₗ
        (harmonicHomologyEquiv K hwK k).symm.toLinearMap =
      (inclusionHomologyMap hKL k).hom := by
  refine LinearMap.ext fun y ↦ ?_
  have h := congrArg (· ((harmonicHomologyEquiv K hwK k).symm y))
    (harmonicHomologyEquiv_comp_weightedHarmonicTransition hKL hwK hwL k)
  simpa using h

/-- The transported harmonic transition map is completely independent of the choice of positive
weights on `K` and `L`. -/
theorem transport_weightedHarmonicTransition_indep_weights
    {K L : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] [Finite (TauCeti.SetLike.Face L)] (hKL : K ≤ L)
    {wK₁ wK₂ : ∀ k : ℕ, K.RealizationCell k → ℝ}
    {wL₁ wL₂ : ∀ k : ℕ, L.RealizationCell k → ℝ}
    (hwK₁ : K.IsPositiveSimplicialWeight wK₁) (hwL₁ : L.IsPositiveSimplicialWeight wL₁)
    (hwK₂ : K.IsPositiveSimplicialWeight wK₂) (hwL₂ : L.IsPositiveSimplicialWeight wL₂)
    (k : ℕ) :
    (harmonicHomologyEquiv L hwL₁ k).toLinearMap ∘ₗ
        weightedHarmonicTransition hKL hwK₁ hwL₁ k ∘ₗ
        (harmonicHomologyEquiv K hwK₁ k).symm.toLinearMap =
      (harmonicHomologyEquiv L hwL₂ k).toLinearMap ∘ₗ
        weightedHarmonicTransition hKL hwK₂ hwL₂ k ∘ₗ
        (harmonicHomologyEquiv K hwK₂ k).symm.toLinearMap := by
  rw [transport_weightedHarmonicTransition_eq_inclusionHomologyMap,
    transport_weightedHarmonicTransition_eq_inclusionHomologyMap]

/-- For fixed positive weight `w`, the self-inclusion harmonic transition is the identity. -/
@[simp]
theorem weightedHarmonicTransition_self (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    weightedHarmonicTransition (le_refl K) hw hw k = LinearMap.id := by
  refine LinearMap.ext fun h ↦ ?_
  apply (harmonicHomologyEquiv K hw k).injective
  have hc := congrArg (· h)
    (harmonicHomologyEquiv_comp_weightedHarmonicTransition (le_refl K) hw hw k)
  simpa [inclusionHomologyMap_self] using hc

/-- Harmonic transition maps compose functorially across `K ≤ L ≤ P` with any intermediate
positive weight `wL` on `L`. -/
theorem weightedHarmonicTransition_comp {K L P : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] [Finite (TauCeti.SetLike.Face L)]
    [Finite (TauCeti.SetLike.Face P)] (hKL : K ≤ L) (hLP : L ≤ P)
    {wK : ∀ k : ℕ, K.RealizationCell k → ℝ}
    {wL : ∀ k : ℕ, L.RealizationCell k → ℝ}
    {wP : ∀ k : ℕ, P.RealizationCell k → ℝ}
    (hwK : K.IsPositiveSimplicialWeight wK) (hwL : L.IsPositiveSimplicialWeight wL)
    (hwP : P.IsPositiveSimplicialWeight wP) (k : ℕ) :
    weightedHarmonicTransition (hKL.trans hLP) hwK hwP k =
      weightedHarmonicTransition hLP hwL hwP k ∘ₗ weightedHarmonicTransition hKL hwK hwL k := by
  refine LinearMap.ext fun h ↦ ?_
  apply (harmonicHomologyEquiv P hwP k).injective
  have h1 := congrArg (· h)
    (harmonicHomologyEquiv_comp_weightedHarmonicTransition (hKL.trans hLP) hwK hwP k)
  have h2 := congrArg (· (weightedHarmonicTransition hKL hwK hwL k h))
    (harmonicHomologyEquiv_comp_weightedHarmonicTransition hLP hwL hwP k)
  have h3 := congrArg (· h)
    (harmonicHomologyEquiv_comp_weightedHarmonicTransition hKL hwK hwL k)
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2 h3 ⊢
  rw [h1, h2, h3, inclusionHomologyMap_comp]
  rfl

/-- Canonical linear isomorphism `ℋ_k^{(w₁)}(K) ≃ₗ[ℝ] ℋ_k^{(w₂)}(K)` between the harmonic
subspaces of two arbitrary positive simplicial weight families `w₁, w₂` on `K`. -/
def harmonicSubspaceWeightEquiv {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)]
    {w₁ w₂ : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw₁ : K.IsPositiveSimplicialWeight w₁) (hw₂ : K.IsPositiveSimplicialWeight w₂) (k : ℕ) :
    K.harmonicSubspace hw₁ k ≃ₗ[ℝ] K.harmonicSubspace hw₂ k where
  toLinearMap := weightedHarmonicTransition le_rfl hw₁ hw₂ k
  invFun := weightedHarmonicTransition le_rfl hw₂ hw₁ k
  left_inv h := by
    change (weightedHarmonicTransition le_rfl hw₂ hw₁ k ∘ₗ
      weightedHarmonicTransition le_rfl hw₁ hw₂ k) h = h
    rw [← weightedHarmonicTransition_comp le_rfl le_rfl hw₁ hw₂ hw₁ k,
      weightedHarmonicTransition_self]
    rfl
  right_inv h := by
    change (weightedHarmonicTransition le_rfl hw₁ hw₂ k ∘ₗ
      weightedHarmonicTransition le_rfl hw₂ hw₁ k) h = h
    rw [← weightedHarmonicTransition_comp le_rfl le_rfl hw₂ hw₁ hw₂ k,
      weightedHarmonicTransition_self]
    rfl

/-- Explicit projection formula for `harmonicSubspaceWeightEquiv`. -/
theorem harmonicSubspaceWeightEquiv_apply {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)]
    {w₁ w₂ : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw₁ : K.IsPositiveSimplicialWeight w₁) (hw₂ : K.IsPositiveSimplicialWeight w₂) (k : ℕ)
    (h : K.harmonicSubspace hw₁ k) :
    (harmonicSubspaceWeightEquiv hw₁ hw₂ k h : K.HilbertChain k) =
      (K.harmonicSubspace hw₂ k).starProjection
        ((K.weightScaleEquiv hw₂ k).symm (K.weightScaleEquiv hw₁ k h.1)) := by
  change (weightedHarmonicTransition le_rfl hw₁ hw₂ k h : K.HilbertChain k) = _
  rw [weightedHarmonicTransition_apply, inclusion_self, TauCeti.OrderedSimplicialChain.map_id,
    LinearMap.id_apply]

/-- `harmonicSubspaceWeightEquiv` commutes with the canonical harmonic-to-homology identifications
`K.harmonicHomologyEquiv` and `harmonicHomologyEquiv`. -/
theorem harmonicSubspaceWeightEquiv_eq_trans {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)]
    {w₁ w₂ : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw₁ : K.IsPositiveSimplicialWeight w₁) (hw₂ : K.IsPositiveSimplicialWeight w₂) (k : ℕ) :
    harmonicSubspaceWeightEquiv hw₁ hw₂ k =
      (harmonicHomologyEquiv K hw₁ k).trans (harmonicHomologyEquiv K hw₂ k).symm := by
  refine LinearEquiv.ext fun h ↦ ?_
  apply (harmonicHomologyEquiv K hw₂ k).injective
  have hc := congrArg (· h)
    (harmonicHomologyEquiv_comp_weightedHarmonicTransition le_rfl hw₁ hw₂ k)
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
  simp only [inclusionHomologyMap_self, ModuleCat.hom_id, LinearMap.id_apply] at hc
  have hlhs : (harmonicSubspaceWeightEquiv hw₁ hw₂ k) h =
      weightedHarmonicTransition le_rfl hw₁ hw₂ k h := rfl
  rw [hlhs, hc, LinearEquiv.trans_apply]
  exact ((harmonicHomologyEquiv K hw₂ k).apply_symm_apply _).symm

/-- The inverse of `harmonicSubspaceWeightEquiv hw₁ hw₂ k` is
`harmonicSubspaceWeightEquiv hw₂ hw₁ k`. -/
@[simp]
theorem harmonicSubspaceWeightEquiv_symm {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)]
    {w₁ w₂ : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw₁ : K.IsPositiveSimplicialWeight w₁) (hw₂ : K.IsPositiveSimplicialWeight w₂) (k : ℕ) :
    (harmonicSubspaceWeightEquiv hw₁ hw₂ k).symm = harmonicSubspaceWeightEquiv hw₂ hw₁ k :=
  rfl

end PersistenceAndHarmonicComparison

end Papers.arxiv_2607_18692.SpectralPersistence
