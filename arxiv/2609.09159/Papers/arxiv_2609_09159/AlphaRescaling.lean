module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Loftus, "Spectral origin of the
   topological gap exponent d + η: mechanism, kernel, decomposition, and scope",
   arXiv:2609.09159 (v1), https://arxiv.org/abs/2609.09159. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.TotalPersistence

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Scale Homogeneity of Alpha-Complex Total Persistence

Proves that relabeling vertices along an equivalence preserves the $\mathbb{Z}/2\mathbb{Z}$
simplicial homology rank of a `PreAbstractSimplicialComplex`, and deduces exact linear scale
homogeneity of `AbstractSimplicialComplex.alphaTotalPersistence` under positive scalar dilation
$x \mapsto c \cdot x$ ($c > 0$), together with a concrete positive witness on the dilated unit
square `AbstractSimplicialComplex.unitSquareFour`.

## Main results

* `finrank_zmodTwoHomology_eq_of_equiv`: invariance of $\mathbb{Z}/2\mathbb{Z}$ simplicial
  homology rank under vertex-set equivalences inducing face bijections.
* `alphaTotalPersistence_image_smul`: exact scale homogeneity
  `alphaTotalPersistence (P.image (c • ·)) k = c * alphaTotalPersistence P k` for `0 < c`.
* `alphaTotalPersistence_image_smul_unitSquareFour`: explicit non-vacuous evaluation on the
  dilated unit square `unitSquareFour.image (c • ·)` at degree `1`.

## Source correspondence

Supports the scale-invariance and persistent-homology scaling framework of Matthew Loftus,
"Spectral origin of the topological gap exponent $d + \eta$: mechanism, kernel, decomposition, and
scope", `arXiv:2609.09159v1` (`spectral_integral_mechanism.tex`).
-/

public section

namespace Papers.arxiv_2609_09159

section HomologyEquiv

open CategoryTheory

universe u

private def simplexEquivOfEquiv {V₁ V₂ : Type u} (e : V₁ ≃ V₂)
    (K₁ : PreAbstractSimplicialComplex V₁) (K₂ : PreAbstractSimplicialComplex V₂)
    (hfaces : ∀ σ : Finset V₁, σ ∈ K₁ ↔ σ.map e.toEmbedding ∈ K₂) (k : ℕ) :
    K₁.Simplex k ≃ K₂.Simplex k where
  toFun σ := ⟨σ.1.map e.toEmbedding, (hfaces σ.1).mp σ.2.1, by simp [σ.2.2]⟩
  invFun τ :=
    ⟨τ.1.map e.symm.toEmbedding,
      (hfaces (τ.1.map e.symm.toEmbedding)).mpr (by
        have hmap : (τ.1.map e.symm.toEmbedding).map e.toEmbedding = τ.1 := by
          rw [Finset.map_map]
          simp
        rw [hmap]
        exact τ.2.1),
      by simp [τ.2.2]⟩
  left_inv σ := by
    ext x
    simp
  right_inv τ := by
    ext y
    simp

private noncomputable def zmodTwoChainEquivOfEquiv {V₁ V₂ : Type u} (e : V₁ ≃ V₂)
    (K₁ : PreAbstractSimplicialComplex V₁) (K₂ : PreAbstractSimplicialComplex V₂)
    (hfaces : ∀ σ : Finset V₁, σ ∈ K₁ ↔ σ.map e.toEmbedding ∈ K₂) (k : ℕ) :
    K₁.ZModTwoChain k ≃ₗ[ZMod 2] K₂.ZModTwoChain k :=
  Finsupp.domLCongr (simplexEquivOfEquiv e K₁ K₂ hfaces k)

private theorem zmodTwoBoundaryCell_map_of_equiv {V₁ V₂ : Type u} (e : V₁ ≃ V₂)
    (K₁ : PreAbstractSimplicialComplex V₁) (K₂ : PreAbstractSimplicialComplex V₂)
    (hfaces : ∀ σ : Finset V₁, σ ∈ K₁ ↔ σ.map e.toEmbedding ∈ K₂) (k : ℕ)
    (σ : K₁.Simplex (k + 1)) :
    zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces k (K₁.zmodTwoBoundaryCell σ) =
      K₂.zmodTwoBoundaryCell (simplexEquivOfEquiv e K₁ K₂ hfaces (k + 1) σ) := by
  classical
  rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def,
    PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def, map_sum]
  refine Finset.sum_bij (fun v _ ↦ ⟨e v.1, Finset.mem_map_of_mem e.toEmbedding v.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro v₁ _ v₂ _ h
    ext
    exact e.injective (congrArg Subtype.val h)
  · intro w _
    rcases Finset.mem_map.mp w.2 with ⟨v, hv, hve⟩
    refine ⟨⟨v, hv⟩, Finset.mem_attach _ _, ?_⟩
    ext
    exact hve
  · intro v _
    rw [zmodTwoChainEquivOfEquiv, Finsupp.domLCongr_single]
    congr 1
    ext x
    simp [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, simplexEquivOfEquiv,
      Finset.map_erase]

private theorem zmodTwoBoundary_comp_chainEquiv {V₁ V₂ : Type u} (e : V₁ ≃ V₂)
    (K₁ : PreAbstractSimplicialComplex V₁) (K₂ : PreAbstractSimplicialComplex V₂)
    (hfaces : ∀ σ : Finset V₁, σ ∈ K₁ ↔ σ.map e.toEmbedding ∈ K₂) (k : ℕ) :
    (K₂.zmodTwoBoundary k).comp
        (zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces (k + 1)).toLinearMap =
      (zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces k).toLinearMap.comp
        (K₁.zmodTwoBoundary k) := by
  refine Finsupp.lhom_ext fun σ a ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, zmodTwoChainEquivOfEquiv,
    Finsupp.domLCongr_single, PreAbstractSimplicialComplex.zmodTwoBoundary_single, map_smul]
  congr 1
  exact (zmodTwoBoundaryCell_map_of_equiv e K₁ K₂ hfaces k σ).symm

private noncomputable def zmodTwoChainComplexHomOfEquiv {V₁ V₂ : Type u} (e : V₁ ≃ V₂)
    (K₁ : PreAbstractSimplicialComplex V₁) (K₂ : PreAbstractSimplicialComplex V₂)
    (hfaces : ∀ σ : Finset V₁, σ ∈ K₁ ↔ σ.map e.toEmbedding ∈ K₂) :
    K₁.zmodTwoChainComplex ⟶ K₂.zmodTwoChainComplex :=
  ChainComplex.ofHom
    (fun k ↦ eqToHom (K₁.zmodTwoChainComplex_X k) ≫
      ModuleCat.ofHom (zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces k).toLinearMap ≫
      eqToHom (K₂.zmodTwoChainComplex_X k).symm)
    (fun k ↦ by
      rw [PreAbstractSimplicialComplex.zmodTwoChainComplex_d,
        PreAbstractSimplicialComplex.zmodTwoChainComplex_d]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hcomm := congrArg ModuleCat.ofHom (zmodTwoBoundary_comp_chainEquiv e K₁ K₂ hfaces k)
      simp only [ModuleCat.ofHom_comp] at hcomm
      rw [← Category.assoc (ModuleCat.ofHom _), ← Category.assoc (ModuleCat.ofHom _), hcomm,
        Category.assoc])

/-- Invariance of $\mathbb{Z}/2\mathbb{Z}$ simplicial homology rank under vertex equivalences
inducing a bijection on faces. -/
theorem finrank_zmodTwoHomology_eq_of_equiv {V₁ V₂ : Type u} (e : V₁ ≃ V₂)
    (K₁ : PreAbstractSimplicialComplex V₁) (K₂ : PreAbstractSimplicialComplex V₂)
    (hfaces : ∀ σ : Finset V₁, σ ∈ K₁ ↔ σ.map e.toEmbedding ∈ K₂) (k : ℕ) :
    Module.finrank (ZMod 2)
        ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V₁ k).obj K₁) =
      Module.finrank (ZMod 2)
        ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V₂ k).obj K₂) := by
  have hfaces_symm : ∀ τ : Finset V₂, τ ∈ K₂ ↔ τ.map e.symm.toEmbedding ∈ K₁ := by
    intro τ
    have hmap : (τ.map e.symm.toEmbedding).map e.toEmbedding = τ := by
      rw [Finset.map_map]
      simp
    simpa only [hmap] using (hfaces (τ.map e.symm.toEmbedding)).symm
  let hom : K₁.zmodTwoChainComplex ⟶ K₂.zmodTwoChainComplex :=
    zmodTwoChainComplexHomOfEquiv e K₁ K₂ hfaces
  let inv : K₂.zmodTwoChainComplex ⟶ K₁.zmodTwoChainComplex :=
    zmodTwoChainComplexHomOfEquiv e.symm K₂ K₁ hfaces_symm
  have h_hom_inv : hom ≫ inv = 𝟙 K₁.zmodTwoChainComplex := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    simp only [hom, inv, HomologicalComplex.comp_f, HomologicalComplex.id_f,
      zmodTwoChainComplexHomOfEquiv, ChainComplex.ofHom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hid :
        (zmodTwoChainEquivOfEquiv e.symm K₂ K₁ hfaces_symm n).toLinearMap.comp
          (zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces n).toLinearMap = LinearMap.id := by
      refine Finsupp.lhom_ext fun σ a ↦ ?_
      simp [zmodTwoChainEquivOfEquiv, simplexEquivOfEquiv, Finset.map_map]
    have hmod :
        ModuleCat.ofHom (zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces n).toLinearMap ≫
          ModuleCat.ofHom (zmodTwoChainEquivOfEquiv e.symm K₂ K₁ hfaces_symm n).toLinearMap =
          𝟙 _ := by
      rw [← ModuleCat.ofHom_comp, hid, ModuleCat.ofHom_id]
    have hmod' :
        eqToHom (K₁.zmodTwoChainComplex_X n) ≫
          (ModuleCat.ofHom (zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces n).toLinearMap ≫
            ModuleCat.ofHom
              (zmodTwoChainEquivOfEquiv e.symm K₂ K₁ hfaces_symm n).toLinearMap) ≫
          eqToHom (K₁.zmodTwoChainComplex_X n).symm =
          𝟙 (K₁.zmodTwoChainComplex.X n) := by
      rw [hmod, Category.id_comp, eqToHom_trans, eqToHom_refl]
    simpa only [Category.assoc] using hmod'
  have h_inv_hom : inv ≫ hom = 𝟙 K₂.zmodTwoChainComplex := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    simp only [hom, inv, HomologicalComplex.comp_f, HomologicalComplex.id_f,
      zmodTwoChainComplexHomOfEquiv, ChainComplex.ofHom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hid :
        (zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces n).toLinearMap.comp
          (zmodTwoChainEquivOfEquiv e.symm K₂ K₁ hfaces_symm n).toLinearMap = LinearMap.id := by
      refine Finsupp.lhom_ext fun τ a ↦ ?_
      simp [zmodTwoChainEquivOfEquiv, simplexEquivOfEquiv, Finset.map_map]
    have hmod :
        ModuleCat.ofHom (zmodTwoChainEquivOfEquiv e.symm K₂ K₁ hfaces_symm n).toLinearMap ≫
          ModuleCat.ofHom (zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces n).toLinearMap =
          𝟙 _ := by
      rw [← ModuleCat.ofHom_comp, hid, ModuleCat.ofHom_id]
    have hmod' :
        eqToHom (K₂.zmodTwoChainComplex_X n) ≫
          (ModuleCat.ofHom
              (zmodTwoChainEquivOfEquiv e.symm K₂ K₁ hfaces_symm n).toLinearMap ≫
            ModuleCat.ofHom (zmodTwoChainEquivOfEquiv e K₁ K₂ hfaces n).toLinearMap) ≫
          eqToHom (K₂.zmodTwoChainComplex_X n).symm =
          𝟙 (K₂.zmodTwoChainComplex.X n) := by
      rw [hmod, Category.id_comp, eqToHom_trans, eqToHom_refl]
    simpa only [Category.assoc] using hmod'
  let iso : K₁.zmodTwoChainComplex ≅ K₂.zmodTwoChainComplex :=
    ⟨hom, inv, h_hom_inv, h_inv_hom⟩
  let hiso := (HomologicalComplex.homologyFunctor (ModuleCat.{u} (ZMod 2))
    (ComplexShape.down ℕ) k).mapIso iso
  rw [PreAbstractSimplicialComplex.zmodTwoHomologyFunctor_obj,
    PreAbstractSimplicialComplex.zmodTwoHomologyFunctor_obj]
  exact hiso.toLinearEquiv.finrank_eq

end HomologyEquiv

section AlphaRescaling

private noncomputable def smulPointEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {c : ℝ} (hc : 0 < c) (P : Finset E) :
    ↥(P : Set E) ≃ ↥((P.image (fun x : E ↦ c • x) : Finset E) : Set E) where
  toFun x := ⟨c • (x : E), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp x.2))⟩
  invFun y :=
    ⟨c⁻¹ • (y : E), by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp y.2) with ⟨x, hx, hxy⟩
      rw [← hxy, inv_smul_smul₀ hc.ne']
      exact Finset.mem_coe.mpr hx⟩
  left_inv x := Subtype.ext (inv_smul_smul₀ hc.ne' (x : E))
  right_inv y := Subtype.ext (smul_inv_smul₀ hc.ne' (y : E))

private theorem mem_alphaCell_smul_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {c : ℝ} (hc : 0 < c) (P : Finset E)
    (r : ℝ) (x : ↥(P : Set E)) (y : E) :
    y ∈ AbstractSimplicialComplex.alphaCell (P : Set E) r x ↔
      c • y ∈ AbstractSimplicialComplex.alphaCell
        ((P.image (fun z : E ↦ c • z) : Finset E) : Set E)
        (c * r) (smulPointEquiv hc P x) := by
  rw [AbstractSimplicialComplex.mem_alphaCell_iff, AbstractSimplicialComplex.mem_alphaCell_iff]
  have hx' : (smulPointEquiv hc P x : E) = c • (x : E) := rfl
  have hnorm : ‖c‖ = c := Real.norm_of_nonneg hc.le
  rw [hx', dist_smul₀, hnorm, mul_le_mul_iff_right₀ hc]
  constructor
  · rintro ⟨hball, hvor⟩
    refine ⟨hball, fun w hw ↦ ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨z, hz, rfl⟩
    rw [dist_smul₀, hnorm, mul_le_mul_iff_right₀ hc]
    exact hvor z (Finset.mem_coe.mpr hz)
  · rintro ⟨hball, hvor⟩
    refine ⟨hball, fun z hz ↦ ?_⟩
    have hmem : c • z ∈ ((P.image (fun z : E ↦ c • z) : Finset E) : Set E) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hz))
    have hle := hvor (c • z) hmem
    rwa [dist_smul₀, hnorm, mul_le_mul_iff_right₀ hc] at hle

private theorem mem_alphaComplex_smul_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {c : ℝ} (hc : 0 < c) (P : Finset E)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₂ = c * r₁)
    (σ : Finset ↥(P : Set E)) :
    σ ∈ (AbstractSimplicialComplex.alphaComplex (P : Set E) r₁ hr₁).toPreAbstractSimplicialComplex ↔
      σ.map (smulPointEquiv hc P).toEmbedding ∈
        (AbstractSimplicialComplex.alphaComplex
          ((P.image (fun z : E ↦ c • z) : Finset E) : Set E)
          r₂ hr₂).toPreAbstractSimplicialComplex := by
  subst hr
  change σ ∈ AbstractSimplicialComplex.alphaComplex (P : Set E) r₁ hr₁ ↔
    σ.map (smulPointEquiv hc P).toEmbedding ∈
      AbstractSimplicialComplex.alphaComplex
        ((P.image (fun z : E ↦ c • z) : Finset E) : Set E) (c * r₁) hr₂
  rw [AbstractSimplicialComplex.mem_alphaComplex_iff,
    AbstractSimplicialComplex.mem_alphaComplex_iff]
  refine and_congr Finset.map_nonempty.symm ?_
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨c • y, Set.mem_iInter₂.mpr fun w hw ↦ ?_⟩
    rcases Finset.mem_map.mp hw with ⟨x, hx, rfl⟩
    exact (mem_alphaCell_smul_iff hc P r₁ x y).mp (Set.mem_iInter₂.mp hy x hx)
  · rintro ⟨y', hy'⟩
    refine ⟨c⁻¹ • y', Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
    have hy'' : c • (c⁻¹ • y') ∈ AbstractSimplicialComplex.alphaCell
        ((P.image (fun z : E ↦ c • z) : Finset E) : Set E) (c * r₁) (smulPointEquiv hc P x) := by
      rw [smul_inv_smul₀ hc.ne']
      exact Set.mem_iInter₂.mp hy' (smulPointEquiv hc P x) (Finset.mem_map_of_mem _ hx)
    exact (mem_alphaCell_smul_iff hc P r₁ x (c⁻¹ • y')).mpr hy''

private theorem filtrationBettiCurve_alphaComplex_image_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {c : ℝ} (hc : 0 < c) (P : Finset E) (k : ℕ)
    (r : ℝ) :
    PreAbstractSimplicialComplex.filtrationBettiCurve
        (fun r hr ↦ (AbstractSimplicialComplex.alphaComplex
          ((P.image (fun z : E ↦ c • z) : Finset E) : Set E) r hr).toPreAbstractSimplicialComplex)
        k r =
      PreAbstractSimplicialComplex.filtrationBettiCurve
        (fun r hr ↦ (AbstractSimplicialComplex.alphaComplex
          (P : Set E) r hr).toPreAbstractSimplicialComplex)
        k (r / c) := by
  by_cases hr : 0 < r
  · have hrc : 0 < r / c := div_pos hr hc
    rw [PreAbstractSimplicialComplex.filtrationBettiCurve_of_pos _ _ hr,
      PreAbstractSimplicialComplex.filtrationBettiCurve_of_pos _ _ hrc]
    congr 1
    exact (finrank_zmodTwoHomology_eq_of_equiv (smulPointEquiv hc P) _ _
      (mem_alphaComplex_smul_iff hc P hrc hr (mul_div_cancel₀ r hc.ne').symm) k).symm
  · have hrc : ¬ 0 < r / c := fun h ↦ hr ((div_pos_iff_of_pos_right hc).mp h)
    rw [PreAbstractSimplicialComplex.filtrationBettiCurve_of_nonpos _ _ hr,
      PreAbstractSimplicialComplex.filtrationBettiCurve_of_nonpos _ _ hrc]

/-- Exact scale homogeneity of `AbstractSimplicialComplex.alphaTotalPersistence` under positive
scalar dilation $x \mapsto c \cdot x$ ($c > 0$). -/
theorem alphaTotalPersistence_image_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {c : ℝ} (hc : 0 < c) (P : Finset E) (k : ℕ) :
    AbstractSimplicialComplex.alphaTotalPersistence (P.image (fun x : E ↦ c • x)) k =
      c * AbstractSimplicialComplex.alphaTotalPersistence P k := by
  rw [AbstractSimplicialComplex.alphaTotalPersistence_def,
    AbstractSimplicialComplex.alphaTotalPersistence_def,
    PreAbstractSimplicialComplex.totalSimplicialPersistence_def,
    PreAbstractSimplicialComplex.totalSimplicialPersistence_def]
  simp_rw [filtrationBettiCurve_alphaComplex_image_smul hc P k, div_eq_inv_mul]
  rw [MeasureTheory.integral_comp_mul_left_Ioi _ 0 (inv_pos.mpr hc)]
  simp [smul_eq_mul]

/-- Concrete positive witness of Alpha total persistence scaling on the dilated unit square
`AbstractSimplicialComplex.unitSquareFour`. -/
theorem alphaTotalPersistence_image_smul_unitSquareFour {c : ℝ} (hc : 0 < c) :
    AbstractSimplicialComplex.alphaTotalPersistence
        (AbstractSimplicialComplex.unitSquareFour.image (fun x ↦ c • x)) 1 =
      c * (Real.sqrt 2 / 2 - 1 / 2) ∧
    0 < AbstractSimplicialComplex.alphaTotalPersistence
        (AbstractSimplicialComplex.unitSquareFour.image (fun x ↦ c • x)) 1 := by
  have heq := alphaTotalPersistence_image_smul hc AbstractSimplicialComplex.unitSquareFour 1
  rw [AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one] at heq
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos := AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one_pos
  rw [AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one] at hpos
  exact mul_pos hc hpos

end AlphaRescaling

end Papers.arxiv_2609_09159
