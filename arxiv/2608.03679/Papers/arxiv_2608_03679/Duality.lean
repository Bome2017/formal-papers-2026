module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Filip Jankovec, "The
   pairwise Stone space of an S4 De Morgan algebra", arXiv:2608.03679,
   https://arxiv.org/abs/2608.03679. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03679.Realization
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites

/-!
# Bitopological Categorical Dualities for $\mathbf{S4}$ De Morgan and De Morgan Algebras

This module formalizes the contravariant morphism maps, naturality identities, full faithfulness
on hom-sets, and the bitopological categorical dualities
$\mathbf{S4D}^{\mathrm{op}} \simeq \mathbf{PStone}_{\mathbf{S4D}}$ and
$\mathbf{DM}^{\mathrm{op}} \simeq \mathbf{PStone}_{\mathbf{DM}}$ from Joseph McDonald and Filip
Jankovec, *The pairwise Stone space of an S4 De Morgan algebra* (`arXiv:2608.03679v1`), strictly
inside `namespace Papers.«arxiv-2608.03679»`:

- **Contravariant morphism maps, naturality, and hom-set bijections**:
  - Preimage algebra homomorphisms `ps4dAlgebraMap` ($\mathcal{A}_1(f) = f^{-1}$) and
    `dmAlgebraMap`, and preimage frame morphisms `s4SpectrumMap` ($\mathcal{S}_1(h) = h^{-1}$) and
    `dmSpectrumMap`.
  - Naturality identities `s4SpectrumMap_ps4dAlgebraMap_ps4dEval`
    ($\mathcal{S}_1(\mathcal{A}_1(f))(\psi(x)) = \psi(f(x))$) and
    `ps4dAlgebraMap_s4SpectrumMap_s4RepresentationHom`
    ($\mathcal{A}_1(\mathcal{S}_1(h))(\varphi_+(a)) = \varphi_+(h(a))$), plus their De Morgan
    counterparts.
  - Hom-set bijections `s4SpectrumMap_bijective`, `ps4dAlgebraMap_bijective`,
    `dmSpectrumMap_bijective`, and `dmAlgebraMap_bijective`.
- **Categories, fully faithful contravariant functors, and dual equivalences**:
  - Categories `S4DCat`, `PStoneS4DCat`, `DMCat`, and `PStoneDMCat`.
  - Contravariant functors `s4SpectrumFunctor`, `ps4dAlgebraFunctor`, `dmSpectrumFunctor`, and
    `pdmAlgebraFunctor`, together with `CategoryTheory.Functor.FullyFaithful` witnesses and
    `Full` / `Faithful` instances.
  - Explicit unit and counit natural isomorphisms `s4UnitIso`, `s4CounitIso`, `dmUnitIso`, and
    `dmCounitIso` constructed directly from $\varphi_+$ and $\psi$, yielding the categorical dual
    equivalences `s4dDualEquivalence` and `dmDualEquivalence`.
  - Concrete non-isomorphic objects `unitIntervalS4DObj` and `dm4S4DObj` in `S4DCat.{0}`, and
    `boolProdBoolDMObj` and `dm4DMObj` in `DMCat.{0}`.

## Main declarations

- `Papers.«arxiv-2608.03679».ps4dAlgebraMap`, `s4SpectrumMap`,
  `s4SpectrumMap_ps4dAlgebraMap_ps4dEval`, `ps4dAlgebraMap_s4SpectrumMap_s4RepresentationHom`:
  contravariant morphism maps and naturality identities.
- `Papers.«arxiv-2608.03679».s4SpectrumMap_bijective`, `ps4dAlgebraMap_bijective`,
  `dmSpectrumMap_bijective`, `dmAlgebraMap_bijective`: full faithfulness bijections on hom-sets.
- `Papers.«arxiv-2608.03679».S4DCat`, `PStoneS4DCat`, `s4SpectrumFunctor`, `ps4dAlgebraFunctor`,
  `s4UnitIso`, `s4CounitIso`, `s4dDualEquivalence`: $\mathbf{S4D}^{\mathrm{op}} \simeq
  \mathbf{PStone}_{\mathbf{S4D}}$.
- `Papers.«arxiv-2608.03679».DMCat`, `PStoneDMCat`, `dmSpectrumFunctor`, `pdmAlgebraFunctor`,
  `dmUnitIso`, `dmCounitIso`, `dmDualEquivalence`: $\mathbf{DM}^{\mathrm{op}} \simeq
  \mathbf{PStone}_{\mathbf{DM}}$.
- `Papers.«arxiv-2608.03679».unitIntervalS4DObj`, `dm4S4DObj`,
  `isEmpty_iso_unitIntervalS4DObj_dm4S4DObj`: concrete non-isomorphic objects in `S4DCat.{0}`.

## Source correspondence

Formalizes Section 4.2 (Definitions 4.6 and 4.15, Lemma 4.7, Lemma 4.8,
Lemma 4.9, Lemma 4.10, Theorem 4.11, and Theorem 4.16) of `main.tex`
(`arXiv:2608.03679v1`).
-/

public section

namespace Papers.arxiv_2608_03679

open BitopologicalSpace InvolutionLattice CategoryTheory Opposite

universe u

/-! ### Contravariant morphism maps, naturality, and hom-set bijections -/

section FunctorialMaps

section AlgebraAndSpectrumMaps

section DeMorganSpectrumMap

variable {A B : Type*} [InvolutionLattice.DeMorganAlgebra A] [InvolutionLattice.DeMorganAlgebra B]

private def spectrumComap (h : DeMorganHom A B) (x : Spectrum B) : Spectrum A where
  toPFilter :=
    Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : A | h a ∈ x})
        ⟨⊤, by change h.toFun ⊤ ∈ x; rw [h.map_top']; exact x.top_mem⟩
        (fun a ha b hb ↦
          ⟨a ⊓ b, by
            change h.toFun (a ⊓ b) ∈ x; rw [h.map_inf']; exact x.inf_mem_iff.mpr ⟨ha, hb⟩,
            inf_le_left, inf_le_right⟩)
        (fun hab ha ↦ x.mem_of_le (OrderHomClass.mono h hab) ha)
  isPrime' := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun a b hba ha hb ↦ ha (x.mem_of_le (OrderHomClass.mono h hba) hb),
      ⟨⊥, fun hbot : h.toFun ⊥ ∈ x ↦ x.bot_notMem (h.map_bot' ▸ hbot)⟩,
      fun a ha b hb ↦ ⟨a ⊔ b, fun hab : h.toFun (a ⊔ b) ∈ x ↦ ?_, le_sup_left, le_sup_right⟩⟩
    exact (Spectrum.sup_mem_iff.mp (h.map_sup' a b ▸ hab)).elim ha hb

private lemma mem_spectrumComap_iff (h : DeMorganHom A B) {x : Spectrum B} {a : A} :
    a ∈ spectrumComap h x ↔ h a ∈ x := Iff.rfl

private lemma spectrumComap_bicontinuous (h : DeMorganHom A B) :
    (spectrumBitop B).Bicontinuous (spectrumBitop A) (spectrumComap h) := by
  refine ⟨(@continuous_generateFrom_iff (Spectrum B) (Spectrum A) (spectrumComap h)
      (spectrumTopPlus B) (Set.range phiPlus)).mpr fun _ ⟨a, ha⟩ ↦ ha ▸ isOpen₁_phiPlus (h a),
    (@continuous_generateFrom_iff (Spectrum B) (Spectrum A) (spectrumComap h)
      (spectrumTopMinus B) (Set.range phiMinus)).mpr fun _ ⟨a, ha⟩ ↦ ha ▸ isOpen₂_phiMinus (h a)⟩

/-- Contravariant pairwise De Morgan frame morphism
$\mathcal{S}_1(h) : \mathcal{S}_0(B) \to \mathcal{S}_0(A)$ induced by preimage along a De Morgan
algebra homomorphism $h : A \to B$. -/
def dmSpectrumMap (h : DeMorganHom A B) :
    PairwiseDMFrameHom (spectrumBitop B) spectrumInv (spectrumBitop A) spectrumInv where
  toFun := spectrumComap h
  bicontinuous' := spectrumComap_bicontinuous h
  map_g' x := SetLike.ext fun _ ↦ by simp [mem_spectrumComap_iff, DeMorganHomClass.map_inv]

/-- Membership characterization for `dmSpectrumMap`:
$a \in \mathcal{S}_1(h)(x) \iff h(a) \in x$. -/
@[simp, grind =]
lemma mem_dmSpectrumMap_iff (h : DeMorganHom A B) {x : Spectrum B} {a : A} :
    a ∈ dmSpectrumMap h x ↔ h a ∈ x := by
  rw [← PairwiseDMFrameHom.toFun_eq_coe]; rfl

/-- Preimage of `phiPlus a` under `dmSpectrumMap h` equals `phiPlus (h a)`. -/
@[simp]
lemma preimage_dmSpectrumMap_phiPlus (h : DeMorganHom A B) (a : A) :
    dmSpectrumMap h ⁻¹' phiPlus a = phiPlus (h a) := by ext x; simp

/-- Preimage of `phiMinus a` under `dmSpectrumMap h` equals `phiMinus (h a)`. -/
@[simp]
lemma preimage_dmSpectrumMap_phiMinus (h : DeMorganHom A B) (a : A) :
    dmSpectrumMap h ⁻¹' phiMinus a = phiMinus (h a) := by ext x; simp

end DeMorganSpectrumMap

section S4SpectrumMap

variable {A B : Type*} [S4DeMorganAlgebra A] [S4DeMorganAlgebra B]

/-- Contravariant $\mathbf{PS4D}$ frame morphism
$\mathcal{S}_1(h) : \mathcal{S}_0(B) \to \mathcal{S}_0(A)$ induced by preimage along an
$\mathbf{S4}$ De Morgan algebra homomorphism $h : A \to B$. -/
def s4SpectrumMap (h : S4DeMorganHom A B) :
    PS4DFrameHom (spectrumBitop B) spectrumInv spectrumRel
      (spectrumBitop A) spectrumInv spectrumRel where
  toPairwiseDMFrameHom := dmSpectrumMap h.toDeMorganHom
  preimage_relImage' U hU := by
    obtain ⟨a, rfl⟩ := isBiclopen₁₂_spectrumBitop_iff.mp hU
    change dmSpectrumMap h.toDeMorganHom ⁻¹' relImage spectrumRel (phiPlus a) =
      relImage spectrumRel (dmSpectrumMap h.toDeMorganHom ⁻¹' phiPlus a)
    rw [← phiPlus_nabla_eq_relImage, preimage_dmSpectrumMap_phiPlus,
      preimage_dmSpectrumMap_phiPlus]
    change phiPlus (h (ModalDeMorganAlgebra.nabla a)) = relImage spectrumRel (phiPlus (h a))
    rw [h.map_nabla, phiPlus_nabla_eq_relImage]

/-- Membership characterization for `s4SpectrumMap`:
$a \in \mathcal{S}_1(h)(x) \iff h(a) \in x$. -/
@[simp, grind =]
lemma mem_s4SpectrumMap_iff (h : S4DeMorganHom A B) {x : Spectrum B} {a : A} :
    a ∈ s4SpectrumMap h x ↔ h a ∈ x := by
  rw [← PS4DFrameHom.coe_toPairwiseDMFrameHom]
  exact mem_dmSpectrumMap_iff h.toDeMorganHom

/-- Preimage of `phiPlus a` under `s4SpectrumMap h` equals `phiPlus (h a)`. -/
@[simp]
lemma preimage_s4SpectrumMap_phiPlus (h : S4DeMorganHom A B) (a : A) :
    s4SpectrumMap h ⁻¹' phiPlus a = phiPlus (h a) := by ext x; simp

/-- Preimage of `phiMinus a` under `s4SpectrumMap h` equals `phiMinus (h a)`. -/
@[simp]
lemma preimage_s4SpectrumMap_phiMinus (h : S4DeMorganHom A B) (a : A) :
    s4SpectrumMap h ⁻¹' phiMinus a = phiMinus (h a) := by ext x; simp

end S4SpectrumMap

end AlgebraAndSpectrumMaps

section PS4DMorphisms

variable {X Y : Type*} {B₁ : BitopologicalSpace X} {g₁ : X → X} {R₁ : X → X → Prop}
  {B₂ : BitopologicalSpace Y} {g₂ : Y → Y} {R₂ : Y → Y → Prop}

/-- Contravariant $\mathbf{S4}$ De Morgan algebra homomorphism
$\mathcal{A}_1(f) : \mathcal{A}_0(Y) \to \mathcal{A}_0(X)$ induced by preimage along a pairwise
frame morphism $f : X \to Y$. -/
def ps4dAlgebraMap (hX : PS4DSpace B₁ g₁ R₁) (hY : PS4DSpace B₂ g₂ R₂)
    (f : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) :
    S4DeMorganHom (DualS4Algebra B₂ g₂ R₂ hY) (DualS4Algebra B₁ g₁ R₁ hX) where
  toDeMorganHom :=
    { toFun := fun U ↦
        let hpre := f.bicontinuous.isBiclopen₁₂_preimage U.isBiclopen₁₂
        ⟨⟨f ⁻¹' (U : Set Y), hpre.1, hpre.2⟩⟩
      map_sup' := fun _ _ ↦ SetLike.coe_injective rfl
      map_inf' := fun _ _ ↦ SetLike.coe_injective rfl
      map_top' := SetLike.coe_injective rfl
      map_bot' := SetLike.coe_injective rfl
      map_inv' := fun U ↦ SetLike.ext fun x ↦ by
        change f x ∈ InvolutionLattice.inv U ↔ g₁ x ∉ f ⁻¹' (U : Set Y)
        simp [DualS4Algebra.mem_inv_iff, f.map_g] }
  map_nabla' U := SetLike.coe_injective (f.preimage_relImage U.isBiclopen₁₂)

/-- Membership characterization for `ps4dAlgebraMap`:
$x \in \mathcal{A}_1(f)(U) \iff f(x) \in U$. -/
@[simp, grind =]
lemma mem_ps4dAlgebraMap_iff (hX : PS4DSpace B₁ g₁ R₁) (hY : PS4DSpace B₂ g₂ R₂)
    (f : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) {U : DualS4Algebra B₂ g₂ R₂ hY} {x : X} :
    x ∈ ps4dAlgebraMap hX hY f U ↔ f x ∈ U := by rfl

/-- Underlying carrier of `ps4dAlgebraMap hX hY f U` is `f ⁻¹' U`. -/
@[simp]
lemma coe_ps4dAlgebraMap_apply (hX : PS4DSpace B₁ g₁ R₁) (hY : PS4DSpace B₂ g₂ R₂)
    (f : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) (U : DualS4Algebra B₂ g₂ R₂ hY) :
    ((ps4dAlgebraMap hX hY f U : DualS4Algebra B₁ g₁ R₁ hX) : Set X) = f ⁻¹' (U : Set Y) :=
  Set.ext fun _ ↦ mem_ps4dAlgebraMap_iff hX hY f

/-- Naturality of $\psi$ with respect to $\mathcal{S}_1 \circ \mathcal{A}_1$:
$\mathcal{S}_1(\mathcal{A}_1(f))(\psi_X(x)) = \psi_Y(f(x))$ for every $\mathbf{PS4D}$ frame
morphism $f : X \to Y$. -/
theorem s4SpectrumMap_ps4dAlgebraMap_ps4dEval (hX : PS4DSpace B₁ g₁ R₁) (hY : PS4DSpace B₂ g₂ R₂)
    (f : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) (x : X) :
    s4SpectrumMap (ps4dAlgebraMap hX hY f) (ps4dEval hX x) = ps4dEval hY (f x) :=
  SetLike.ext fun _ ↦ by
    simp [mem_ps4dAlgebraMap_iff hX hY f]

/-- `ps4dAlgebraMap` is injective on $\mathbf{PS4D}$ frame morphisms. -/
theorem ps4dAlgebraMap_injective (hX : PS4DSpace B₁ g₁ R₁) (hY : PS4DSpace B₂ g₂ R₂) :
    Function.Injective (ps4dAlgebraMap hX hY) := by
  intro f₁ f₂ heq
  ext x
  by_contra hne
  obtain ⟨U, hsep⟩ := exists_biclopen₁₂_sep_of_ne
    hY.isPairwiseStone.pairwiseZeroDimensional hY.isPairwiseStone.pairwiseHausdorff hne
  let U' : DualS4Algebra B₂ g₂ R₂ hY := ⟨U⟩
  have hiff : f₁ x ∈ U' ↔ f₂ x ∈ U' := by
    simpa [mem_ps4dAlgebraMap_iff] using SetLike.ext_iff.mp (DFunLike.congr_fun heq U') x
  rcases hsep with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact h2 (hiff.mp h1)
  · exact h1 (hiff.mpr h2)

private noncomputable def ps4dAlgebraMapInv (hX : PS4DSpace B₁ g₁ R₁) (hY : PS4DSpace B₂ g₂ R₂)
    (h : S4DeMorganHom (DualS4Algebra B₂ g₂ R₂ hY) (DualS4Algebra B₁ g₁ R₁ hX)) :
    PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂ :=
  ((ps4dEvalSymmFrameHom hY).comp (s4SpectrumMap h)).comp (ps4dEvalFrameHom hX)

private lemma ps4dAlgebraMap_ps4dAlgebraMapInv (hX : PS4DSpace B₁ g₁ R₁)
    (hY : PS4DSpace B₂ g₂ R₂)
    (h : S4DeMorganHom (DualS4Algebra B₂ g₂ R₂ hY) (DualS4Algebra B₁ g₁ R₁ hX)) :
    ps4dAlgebraMap hX hY (ps4dAlgebraMapInv hX hY h) = h :=
  S4DeMorganHom.ext fun U ↦ SetLike.ext fun x ↦ by
    have heval : ps4dEval hY (ps4dAlgebraMapInv hX hY h x) = s4SpectrumMap h (ps4dEval hX x) := by
      simp [ps4dAlgebraMapInv, ← ps4dRealizationHomeomorph_apply]
    rw [mem_ps4dAlgebraMap_iff, ← mem_ps4dEval_iff hY, heval, mem_s4SpectrumMap_iff,
      mem_ps4dEval_iff]

/-- `ps4dAlgebraMap` is surjective onto $\mathbf{S4}$ De Morgan homomorphisms between dual
biclopen algebras. -/
theorem ps4dAlgebraMap_surjective (hX : PS4DSpace B₁ g₁ R₁) (hY : PS4DSpace B₂ g₂ R₂) :
    Function.Surjective (ps4dAlgebraMap hX hY) :=
  fun h ↦ ⟨ps4dAlgebraMapInv hX hY h, ps4dAlgebraMap_ps4dAlgebraMapInv hX hY h⟩

/-- `ps4dAlgebraMap` is a bijection between $\mathrm{Hom}_{\mathbf{PStone}_{\mathbf{S4D}}}(X, Y)$
and $\mathrm{Hom}_{\mathbf{S4D}}(\mathcal{A}_0(Y), \mathcal{A}_0(X))$. -/
theorem ps4dAlgebraMap_bijective (hX : PS4DSpace B₁ g₁ R₁) (hY : PS4DSpace B₂ g₂ R₂) :
    Function.Bijective (ps4dAlgebraMap hX hY) :=
  ⟨ps4dAlgebraMap_injective hX hY, ps4dAlgebraMap_surjective hX hY⟩

private lemma ps4dEvalSymmFrameHom_naturality (hX : PS4DSpace B₁ g₁ R₁) (hY : PS4DSpace B₂ g₂ R₂)
    (f : PS4DFrameHom B₁ g₁ R₁ B₂ g₂ R₂) :
    (ps4dEvalSymmFrameHom hY).comp (s4SpectrumMap (ps4dAlgebraMap hX hY f)) =
      f.comp (ps4dEvalSymmFrameHom hX) :=
  PS4DFrameHom.ext fun F ↦ EquivLike.injective (ps4dRealizationHomeomorph hY) <| by
    have h := s4SpectrumMap_ps4dAlgebraMap_ps4dEval hX hY f
      ((ps4dRealizationHomeomorph hX).symm F)
    simp only [PS4DFrameHom.comp_apply, ps4dEvalSymmFrameHom_apply,
      BitopHomeomorph.apply_symm_apply, ps4dRealizationHomeomorph_apply, ← h]
    congr 1
    rw [← ps4dRealizationHomeomorph_apply, BitopHomeomorph.apply_symm_apply]

end PS4DMorphisms

section DMMorphisms

variable {X Y : Type*} {B₁ : BitopologicalSpace X} {g₁ : X → X}
  {B₂ : BitopologicalSpace Y} {g₂ : Y → Y}

/-- Contravariant De Morgan algebra homomorphism
$\mathcal{A}_1(f) : \mathcal{A}_0(Y) \to \mathcal{A}_0(X)$ induced by preimage along a pairwise
De Morgan frame morphism $f : X \to Y$. -/
def dmAlgebraMap (hX : PairwiseDeMorganStoneSpace B₁ g₁) (hY : PairwiseDeMorganStoneSpace B₂ g₂)
    (f : PairwiseDMFrameHom B₁ g₁ B₂ g₂) :
    DeMorganHom (DualDMAlgebra B₂ g₂ hY) (DualDMAlgebra B₁ g₁ hX) where
  toFun U :=
    let hpre := f.bicontinuous.isBiclopen₁₂_preimage U.isBiclopen₁₂
    ⟨⟨f ⁻¹' (U : Set Y), hpre.1, hpre.2⟩⟩
  map_sup' _ _ := SetLike.coe_injective rfl
  map_inf' _ _ := SetLike.coe_injective rfl
  map_top' := SetLike.coe_injective rfl
  map_bot' := SetLike.coe_injective rfl
  map_inv' U := SetLike.ext fun x ↦ by
    change f x ∈ InvolutionLattice.inv U ↔ g₁ x ∉ f ⁻¹' (U : Set Y)
    simp [DualDMAlgebra.mem_inv_iff, f.map_g]

/-- Membership characterization for `dmAlgebraMap`:
$x \in \mathcal{A}_1(f)(U) \iff f(x) \in U$. -/
@[simp, grind =]
lemma mem_dmAlgebraMap_iff (hX : PairwiseDeMorganStoneSpace B₁ g₁)
    (hY : PairwiseDeMorganStoneSpace B₂ g₂) (f : PairwiseDMFrameHom B₁ g₁ B₂ g₂)
    {U : DualDMAlgebra B₂ g₂ hY} {x : X} :
    x ∈ dmAlgebraMap hX hY f U ↔ f x ∈ U := by rfl

/-- Underlying carrier of `dmAlgebraMap hX hY f U` is `f ⁻¹' U`. -/
@[simp]
lemma coe_dmAlgebraMap_apply (hX : PairwiseDeMorganStoneSpace B₁ g₁)
    (hY : PairwiseDeMorganStoneSpace B₂ g₂) (f : PairwiseDMFrameHom B₁ g₁ B₂ g₂)
    (U : DualDMAlgebra B₂ g₂ hY) :
    ((dmAlgebraMap hX hY f U : DualDMAlgebra B₁ g₁ hX) : Set X) = f ⁻¹' (U : Set Y) :=
  Set.ext fun _ ↦ mem_dmAlgebraMap_iff hX hY f

/-- Naturality of $\psi$ for pairwise De Morgan Stone spaces:
$\mathcal{S}_1(\mathcal{A}_1(f))(\psi_X(x)) = \psi_Y(f(x))$ for every pairwise De Morgan frame
morphism $f : X \to Y$. -/
theorem dmSpectrumMap_dmAlgebraMap_dmEval (hX : PairwiseDeMorganStoneSpace B₁ g₁)
    (hY : PairwiseDeMorganStoneSpace B₂ g₂) (f : PairwiseDMFrameHom B₁ g₁ B₂ g₂) (x : X) :
    dmSpectrumMap (dmAlgebraMap hX hY f) (dmEval hX x) = dmEval hY (f x) :=
  SetLike.ext fun _ ↦ by
    simp [mem_dmAlgebraMap_iff hX hY f]

/-- `dmAlgebraMap` is injective on pairwise De Morgan frame morphisms. -/
theorem dmAlgebraMap_injective (hX : PairwiseDeMorganStoneSpace B₁ g₁)
    (hY : PairwiseDeMorganStoneSpace B₂ g₂) :
    Function.Injective (dmAlgebraMap hX hY) := by
  intro f₁ f₂ heq
  ext x
  by_contra hne
  obtain ⟨U, hsep⟩ := exists_biclopen₁₂_sep_of_ne
    hY.isPairwiseStone.pairwiseZeroDimensional hY.isPairwiseStone.pairwiseHausdorff hne
  let U' : DualDMAlgebra B₂ g₂ hY := ⟨U⟩
  have hiff : f₁ x ∈ U' ↔ f₂ x ∈ U' := by
    simpa [mem_dmAlgebraMap_iff] using SetLike.ext_iff.mp (DFunLike.congr_fun heq U') x
  rcases hsep with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact h2 (hiff.mp h1)
  · exact h1 (hiff.mpr h2)

private noncomputable def dmAlgebraMapInv (hX : PairwiseDeMorganStoneSpace B₁ g₁)
    (hY : PairwiseDeMorganStoneSpace B₂ g₂)
    (h : DeMorganHom (DualDMAlgebra B₂ g₂ hY) (DualDMAlgebra B₁ g₁ hX)) :
    PairwiseDMFrameHom B₁ g₁ B₂ g₂ :=
  ((dmEvalSymmFrameHom hY).comp (dmSpectrumMap h)).comp (dmEvalFrameHom hX)

private lemma dmAlgebraMap_dmAlgebraMapInv (hX : PairwiseDeMorganStoneSpace B₁ g₁)
    (hY : PairwiseDeMorganStoneSpace B₂ g₂)
    (h : DeMorganHom (DualDMAlgebra B₂ g₂ hY) (DualDMAlgebra B₁ g₁ hX)) :
    dmAlgebraMap hX hY (dmAlgebraMapInv hX hY h) = h :=
  DeMorganHom.ext fun U ↦ SetLike.ext fun x ↦ by
    have heval : dmEval hY (dmAlgebraMapInv hX hY h x) = dmSpectrumMap h (dmEval hX x) := by
      simp [dmAlgebraMapInv, ← dmRealizationHomeomorph_apply]
    rw [mem_dmAlgebraMap_iff, ← mem_dmEval_iff hY, heval, mem_dmSpectrumMap_iff, mem_dmEval_iff]

/-- `dmAlgebraMap` is surjective onto De Morgan homomorphisms between dual biclopen algebras. -/
theorem dmAlgebraMap_surjective (hX : PairwiseDeMorganStoneSpace B₁ g₁)
    (hY : PairwiseDeMorganStoneSpace B₂ g₂) :
    Function.Surjective (dmAlgebraMap hX hY) :=
  fun h ↦ ⟨dmAlgebraMapInv hX hY h, dmAlgebraMap_dmAlgebraMapInv hX hY h⟩

/-- `dmAlgebraMap` is a bijection between $\mathrm{Hom}_{\mathbf{PStone}_{\mathbf{DM}}}(X, Y)$
and $\mathrm{Hom}_{\mathbf{DM}}(\mathcal{A}_0(Y), \mathcal{A}_0(X))$. -/
theorem dmAlgebraMap_bijective (hX : PairwiseDeMorganStoneSpace B₁ g₁)
    (hY : PairwiseDeMorganStoneSpace B₂ g₂) :
    Function.Bijective (dmAlgebraMap hX hY) :=
  ⟨dmAlgebraMap_injective hX hY, dmAlgebraMap_surjective hX hY⟩

private lemma dmEvalSymmFrameHom_naturality (hX : PairwiseDeMorganStoneSpace B₁ g₁)
    (hY : PairwiseDeMorganStoneSpace B₂ g₂) (f : PairwiseDMFrameHom B₁ g₁ B₂ g₂) :
    (dmEvalSymmFrameHom hY).comp (dmSpectrumMap (dmAlgebraMap hX hY f)) =
      f.comp (dmEvalSymmFrameHom hX) :=
  PairwiseDMFrameHom.ext fun F ↦ EquivLike.injective (dmRealizationHomeomorph hY) <| by
    have h := dmSpectrumMap_dmAlgebraMap_dmEval hX hY f ((dmRealizationHomeomorph hX).symm F)
    simp only [PairwiseDMFrameHom.comp_apply, dmEvalSymmFrameHom_apply,
      BitopHomeomorph.apply_symm_apply, dmRealizationHomeomorph_apply, ← h]
    congr 1
    rw [← dmRealizationHomeomorph_apply, BitopHomeomorph.apply_symm_apply]

end DMMorphisms

section PhiMinusCounterexample

open scoped Papers.arxiv_2608_03679.UnitInterval

/-- Genuine-carrier counterexample on `unitInterval` showing that the relational image of a
negative basic open set `phiMinus a` need not equal `phiMinus (ModalDeMorganAlgebra.nabla a)`:
at $a = 1/2$, `gtHalfFilter` belongs to `relImage spectrumRel (phiMinus half)` while
`phiMinus (nabla half) = ∅`. -/
theorem relImage_phiMinus_half_ne_phiMinus_nabla_half :
    relImage spectrumRel (phiMinus UnitInterval.half) ≠
      phiMinus (ModalDeMorganAlgebra.nabla UnitInterval.half) := by
  intro heq
  have hmem : gtHalfFilter ∈ relImage spectrumRel (phiMinus UnitInterval.half) := by
    refine ⟨gtHalfFilter, ?_, spectrumRel_refl gtHalfFilter⟩
    rw [mem_phiMinus_iff, mem_gtHalfFilter_iff, UnitInterval.coe_half]
    norm_num
  rw [heq, UnitInterval.nabla_half] at hmem
  exact hmem gtHalfFilter.top_mem

end PhiMinusCounterexample

section SpectrumBijections

section S4SpectrumBijections

variable {A B : Type*} [S4DeMorganAlgebra A] [S4DeMorganAlgebra B]

/-- Naturality of $\varphi_+$ with respect to $\mathcal{A}_1 \circ \mathcal{S}_1$:
$\mathcal{A}_1(\mathcal{S}_1(h))(\varphi_+(a)) = \varphi_+(h(a))$ for every $\mathbf{S4}$
De Morgan homomorphism $h : A \to B$. -/
theorem ps4dAlgebraMap_s4SpectrumMap_s4RepresentationHom (h : S4DeMorganHom A B) (a : A) :
    ps4dAlgebraMap (spectrum_isPS4DSpace B) (spectrum_isPS4DSpace A) (s4SpectrumMap h)
        (s4RepresentationHom A a) = s4RepresentationHom B (h a) :=
  SetLike.ext fun _ ↦ by simp

/-- Naturality of `s4RepresentationEquiv` with respect to $\mathcal{A}_1 \circ \mathcal{S}_1$. -/
theorem ps4dAlgebraMap_s4SpectrumMap_s4RepresentationEquiv (h : S4DeMorganHom A B) (a : A) :
    ps4dAlgebraMap (spectrum_isPS4DSpace B) (spectrum_isPS4DSpace A) (s4SpectrumMap h)
        (s4RepresentationEquiv A a) = s4RepresentationEquiv B (h a) :=
  SetLike.ext fun _ ↦ by simp

/-- `s4SpectrumMap` is injective on $\mathbf{S4}$ De Morgan homomorphisms. -/
theorem s4SpectrumMap_injective : Function.Injective (s4SpectrumMap (A := A) (B := B)) := by
  intro h₁ h₂ heq; ext a
  have hmem : ∀ x : Spectrum B, h₁ a ∈ x ↔ h₂ a ∈ x := fun x ↦ by
    simpa using SetLike.ext_iff.mp (DFunLike.congr_fun heq x) a
  exact le_antisymm (le_of_forall_mem_spectrum fun x hx ↦ (hmem x).mp hx)
    (le_of_forall_mem_spectrum fun x hx ↦ (hmem x).mpr hx)

private noncomputable def s4SpectrumMapInv
    (f : PS4DFrameHom (spectrumBitop B) spectrumInv spectrumRel
      (spectrumBitop A) spectrumInv spectrumRel) : S4DeMorganHom A B :=
  ((s4RepresentationEquiv B).symm.toS4DeMorganHom.comp
    (ps4dAlgebraMap (spectrum_isPS4DSpace B) (spectrum_isPS4DSpace A) f)).comp
    (s4RepresentationEquiv A).toS4DeMorganHom

private lemma s4SpectrumMap_s4SpectrumMapInv
    (f : PS4DFrameHom (spectrumBitop B) spectrumInv spectrumRel
      (spectrumBitop A) spectrumInv spectrumRel) :
    s4SpectrumMap (s4SpectrumMapInv f) = f :=
  PS4DFrameHom.ext fun x ↦ SetLike.ext fun a ↦ by
    rw [mem_s4SpectrumMap_iff, ← mem_s4RepresentationEquiv_iff (A := B)]
    simp [s4SpectrumMapInv, S4DeMorganHom.comp_apply, S4DeMorganEquiv.toS4DeMorganHom_apply,
      S4DeMorganEquiv.apply_symm_apply, mem_ps4dAlgebraMap_iff, mem_s4RepresentationEquiv_iff]

/-- `s4SpectrumMap` is surjective onto $\mathbf{PS4D}$ frame morphisms between prime filter
spectra. -/
theorem s4SpectrumMap_surjective : Function.Surjective (s4SpectrumMap (A := A) (B := B)) :=
  fun f ↦ ⟨s4SpectrumMapInv f, s4SpectrumMap_s4SpectrumMapInv f⟩

/-- `s4SpectrumMap` is a bijection between $\mathrm{Hom}_{\mathbf{S4D}}(A, B)$ and
$\mathrm{Hom}_{\mathbf{PStone}_{\mathbf{S4D}}}(\mathcal{S}_0(B), \mathcal{S}_0(A))$. -/
theorem s4SpectrumMap_bijective : Function.Bijective (s4SpectrumMap (A := A) (B := B)) :=
  ⟨s4SpectrumMap_injective, s4SpectrumMap_surjective⟩

private lemma s4RepresentationEquiv_symm_naturality (h : S4DeMorganHom B A) :
    h.comp (s4RepresentationEquiv B).symm.toS4DeMorganHom =
      (s4RepresentationEquiv A).symm.toS4DeMorganHom.comp
        (ps4dAlgebraMap (spectrum_isPS4DSpace A) (spectrum_isPS4DSpace B) (s4SpectrumMap h)) :=
  S4DeMorganHom.ext fun U ↦ EquivLike.injective (s4RepresentationEquiv A) <| by
    rw [S4DeMorganHom.comp_apply, S4DeMorganHom.comp_apply,
      S4DeMorganEquiv.toS4DeMorganHom_apply, S4DeMorganEquiv.toS4DeMorganHom_apply,
      S4DeMorganEquiv.apply_symm_apply, ← ps4dAlgebraMap_s4SpectrumMap_s4RepresentationEquiv,
      S4DeMorganEquiv.apply_symm_apply]

private lemma s4Triangle_id :
    (ps4dEvalSymmFrameHom (spectrum_isPS4DSpace A)).comp
        (s4SpectrumMap (s4RepresentationEquiv A).symm.toS4DeMorganHom) =
      PS4DFrameHom.id (spectrumBitop A) spectrumInv spectrumRel :=
  PS4DFrameHom.ext fun x ↦ by
    have hmap : s4SpectrumMap (s4RepresentationEquiv A).symm.toS4DeMorganHom x =
        ps4dEval (spectrum_isPS4DSpace A) x :=
      SetLike.ext fun U ↦ by
        rw [mem_s4SpectrumMap_iff, S4DeMorganEquiv.toS4DeMorganHom_apply,
          ← mem_s4RepresentationEquiv_iff (A := A), S4DeMorganEquiv.apply_symm_apply,
          mem_ps4dEval_iff]
    rw [PS4DFrameHom.comp_apply, PS4DFrameHom.id_apply, hmap, ps4dEvalSymmFrameHom_apply,
      ← ps4dRealizationHomeomorph_apply, BitopHomeomorph.symm_apply_apply]

end S4SpectrumBijections

section DMSpectrumBijections

variable {A B : Type*} [InvolutionLattice.DeMorganAlgebra A] [InvolutionLattice.DeMorganAlgebra B]

/-- Naturality of $\varphi_+$ for De Morgan algebras:
$\mathcal{A}_1(\mathcal{S}_1(h))(\varphi_+(a)) = \varphi_+(h(a))$ for every De Morgan algebra
homomorphism $h : A \to B$. -/
theorem dmAlgebraMap_dmSpectrumMap_dmRepresentationHom (h : DeMorganHom A B) (a : A) :
    dmAlgebraMap (spectrum_isPairwiseDeMorganStoneSpace B)
        (spectrum_isPairwiseDeMorganStoneSpace A) (dmSpectrumMap h) (dmRepresentationHom A a) =
      dmRepresentationHom B (h a) :=
  SetLike.ext fun _ ↦ by simp

/-- Naturality of `dmRepresentationEquiv` with respect to $\mathcal{A}_1 \circ \mathcal{S}_1$. -/
theorem dmAlgebraMap_dmSpectrumMap_dmRepresentationEquiv (h : DeMorganHom A B) (a : A) :
    dmAlgebraMap (spectrum_isPairwiseDeMorganStoneSpace B)
        (spectrum_isPairwiseDeMorganStoneSpace A) (dmSpectrumMap h) (dmRepresentationEquiv A a) =
      dmRepresentationEquiv B (h a) :=
  SetLike.ext fun _ ↦ by simp

/-- `dmSpectrumMap` is injective on De Morgan algebra homomorphisms. -/
theorem dmSpectrumMap_injective : Function.Injective (dmSpectrumMap (A := A) (B := B)) := by
  intro h₁ h₂ heq; ext a
  have hmem : ∀ x : Spectrum B, h₁ a ∈ x ↔ h₂ a ∈ x := fun x ↦ by
    simpa using SetLike.ext_iff.mp (DFunLike.congr_fun heq x) a
  exact le_antisymm (le_of_forall_mem_spectrum fun x hx ↦ (hmem x).mp hx)
    (le_of_forall_mem_spectrum fun x hx ↦ (hmem x).mpr hx)

private noncomputable def dmSpectrumMapInv
    (f : PairwiseDMFrameHom (spectrumBitop B) spectrumInv (spectrumBitop A) spectrumInv) :
    DeMorganHom A B :=
  ((dmRepresentationEquiv B).symm.toDeMorganHom.comp
    (dmAlgebraMap (spectrum_isPairwiseDeMorganStoneSpace B)
      (spectrum_isPairwiseDeMorganStoneSpace A) f)).comp
    (dmRepresentationEquiv A).toDeMorganHom

private lemma dmSpectrumMap_dmSpectrumMapInv
    (f : PairwiseDMFrameHom (spectrumBitop B) spectrumInv (spectrumBitop A) spectrumInv) :
    dmSpectrumMap (dmSpectrumMapInv f) = f :=
  PairwiseDMFrameHom.ext fun x ↦ SetLike.ext fun a ↦ by
    rw [mem_dmSpectrumMap_iff, ← mem_dmRepresentationEquiv_iff (A := B)]
    simp [dmSpectrumMapInv, DeMorganHom.comp_apply, DeMorganEquiv.toDeMorganHom_apply,
      DeMorganEquiv.apply_symm_apply, mem_dmAlgebraMap_iff, mem_dmRepresentationEquiv_iff]

/-- `dmSpectrumMap` is surjective onto pairwise De Morgan frame morphisms between prime filter
spectra. -/
theorem dmSpectrumMap_surjective : Function.Surjective (dmSpectrumMap (A := A) (B := B)) :=
  fun f ↦ ⟨dmSpectrumMapInv f, dmSpectrumMap_dmSpectrumMapInv f⟩

/-- `dmSpectrumMap` is a bijection between $\mathrm{Hom}_{\mathbf{DM}}(A, B)$ and
$\mathrm{Hom}_{\mathbf{PStone}_{\mathbf{DM}}}(\mathcal{S}_0(B), \mathcal{S}_0(A))$. -/
theorem dmSpectrumMap_bijective : Function.Bijective (dmSpectrumMap (A := A) (B := B)) :=
  ⟨dmSpectrumMap_injective, dmSpectrumMap_surjective⟩

private lemma dmRepresentationEquiv_symm_naturality (h : DeMorganHom B A) :
    h.comp (dmRepresentationEquiv B).symm.toDeMorganHom =
      (dmRepresentationEquiv A).symm.toDeMorganHom.comp
        (dmAlgebraMap (spectrum_isPairwiseDeMorganStoneSpace A)
          (spectrum_isPairwiseDeMorganStoneSpace B) (dmSpectrumMap h)) :=
  DeMorganHom.ext fun U ↦ EquivLike.injective (dmRepresentationEquiv A) <| by
    rw [DeMorganHom.comp_apply, DeMorganHom.comp_apply,
      DeMorganEquiv.toDeMorganHom_apply, DeMorganEquiv.toDeMorganHom_apply,
      DeMorganEquiv.apply_symm_apply, ← dmAlgebraMap_dmSpectrumMap_dmRepresentationEquiv,
      DeMorganEquiv.apply_symm_apply]

private lemma dmTriangle_id :
    (dmEvalSymmFrameHom (spectrum_isPairwiseDeMorganStoneSpace A)).comp
        (dmSpectrumMap (dmRepresentationEquiv A).symm.toDeMorganHom) =
      PairwiseDMFrameHom.id (spectrumBitop A) spectrumInv :=
  PairwiseDMFrameHom.ext fun x ↦ by
    have hmap : dmSpectrumMap (dmRepresentationEquiv A).symm.toDeMorganHom x =
        dmEval (spectrum_isPairwiseDeMorganStoneSpace A) x :=
      SetLike.ext fun U ↦ by
        rw [mem_dmSpectrumMap_iff, DeMorganEquiv.toDeMorganHom_apply,
          ← mem_dmRepresentationEquiv_iff (A := A), DeMorganEquiv.apply_symm_apply,
          mem_dmEval_iff]
    rw [PairwiseDMFrameHom.comp_apply, PairwiseDMFrameHom.id_apply, hmap,
      dmEvalSymmFrameHom_apply, ← dmRealizationHomeomorph_apply,
      BitopHomeomorph.symm_apply_apply]

end DMSpectrumBijections

end SpectrumBijections

end FunctorialMaps

/-! ### Categories, fully faithful contravariant functors, and dual equivalences -/

section CategoricalDualities

/-- Bundled category $\mathbf{S4D}$ of $\mathbf{S4}$ De Morgan algebras and homomorphisms. -/
structure S4DCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- $\mathbf{S4}$ De Morgan algebra structure on `carrier`. -/
  [str : S4DeMorganAlgebra carrier]

namespace S4DCat

/-- Typeclass instance exposing `A.str` on `A.carrier`. -/
instance instS4DeMorganAlgebraCarrier (A : S4DCat.{u}) : S4DeMorganAlgebra A.carrier := A.str

/-- Category structure on `S4DCat.{u}` with morphisms `S4DeMorganHom A.carrier B.carrier` and
diagrammatic composition `(f ≫ g) x = g (f x)`. -/
instance instCategory : Category S4DCat.{u} where
  Hom A B := S4DeMorganHom A.carrier B.carrier
  id A := S4DeMorganHom.id A.carrier
  comp f g := g.comp f

/-- Underlying bundled `S4DeMorganHom` of a morphism in `S4DCat.{u}`. -/
@[expose] def hom {A B : S4DCat.{u}} (f : A ⟶ B) : S4DeMorganHom A.carrier B.carrier := f

/-- Extensionality for morphisms in `S4DCat.{u}`. -/
@[ext]
theorem hom_ext {A B : S4DCat.{u}} {f g : A ⟶ B} (h : ∀ a : A.carrier, hom f a = hom g a) :
    f = g := S4DeMorganHom.ext h

end S4DCat

/-- Bundled category $\mathbf{PStone}_{\mathbf{S4D}}$ of pairwise $\mathbf{S4}$ De Morgan Stone
spaces and pairwise frame morphisms. -/
structure PStoneS4DCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bitopological structure on `carrier`. -/
  bitop : BitopologicalSpace carrier
  /-- Twist-continuous involution on `carrier`. -/
  g : carrier → carrier
  /-- Reflexive transitive accessibility relation on `carrier`, stored as a subset of
  `carrier × carrier`. -/
  relSet : Set (carrier × carrier)
  /-- $\mathbf{PS4D}$-space axioms on `(bitop, g, fun x y ↦ (x, y) ∈ relSet)`. -/
  isPS4D : PS4DSpace bitop g (fun x y ↦ (x, y) ∈ relSet)

namespace PStoneS4DCat

/-- Binary accessibility relation on `X : PStoneS4DCat.{u}` recovered from `X.relSet`. -/
abbrev rel (X : PStoneS4DCat.{u}) (x y : X.carrier) : Prop :=
  (x, y) ∈ X.relSet

/-- Category structure on `PStoneS4DCat.{u}` with morphisms `PS4DFrameHom` and diagrammatic
composition `(f ≫ g) x = g (f x)`. -/
instance instCategory : Category PStoneS4DCat.{u} where
  Hom X Y := PS4DFrameHom X.bitop X.g X.rel Y.bitop Y.g Y.rel
  id X := PS4DFrameHom.id X.bitop X.g X.rel
  comp f g := g.comp f

/-- Underlying bundled `PS4DFrameHom` of a morphism in `PStoneS4DCat.{u}`. -/
@[expose] def hom {X Y : PStoneS4DCat.{u}} (f : X ⟶ Y) :
    PS4DFrameHom X.bitop X.g X.rel Y.bitop Y.g Y.rel := f

/-- Extensionality for morphisms in `PStoneS4DCat.{u}`. -/
@[ext]
theorem hom_ext {X Y : PStoneS4DCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X.carrier, hom f x = hom g x) : f = g := PS4DFrameHom.ext h

end PStoneS4DCat

/-- Bundled category $\mathbf{DM}$ of De Morgan algebras and De Morgan homomorphisms. -/
structure DMCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- De Morgan algebra structure on `carrier`. -/
  [str : InvolutionLattice.DeMorganAlgebra carrier]

namespace DMCat

/-- Typeclass instance exposing `A.str` on `A.carrier`. -/
instance instDeMorganAlgebraCarrier (A : DMCat.{u}) :
    InvolutionLattice.DeMorganAlgebra A.carrier := A.str

/-- Category structure on `DMCat.{u}` with morphisms `DeMorganHom A.carrier B.carrier` and
diagrammatic composition `(f ≫ g) x = g (f x)`. -/
instance instCategory : Category DMCat.{u} where
  Hom A B := DeMorganHom A.carrier B.carrier
  id A := DeMorganHom.id A.carrier
  comp f g := g.comp f

/-- Underlying bundled `DeMorganHom` of a morphism in `DMCat.{u}`. -/
@[expose] def hom {A B : DMCat.{u}} (f : A ⟶ B) : DeMorganHom A.carrier B.carrier := f

/-- Extensionality for morphisms in `DMCat.{u}`. -/
@[ext]
theorem hom_ext {A B : DMCat.{u}} {f g : A ⟶ B} (h : ∀ a : A.carrier, hom f a = hom g a) :
    f = g := DeMorganHom.ext h

end DMCat

/-- Bundled category $\mathbf{PStone}_{\mathbf{DM}}$ of pairwise De Morgan Stone spaces and
bicontinuous frame morphisms. -/
structure PStoneDMCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bitopological structure on `carrier`. -/
  bitop : BitopologicalSpace carrier
  /-- Twist-continuous involution on `carrier`. -/
  g : carrier → carrier
  /-- Pairwise De Morgan Stone space axioms on `(bitop, g)`. -/
  isPDM : PairwiseDeMorganStoneSpace bitop g

namespace PStoneDMCat

/-- Category structure on `PStoneDMCat.{u}` with morphisms `PairwiseDMFrameHom` and diagrammatic
composition `(f ≫ g) x = g (f x)`. -/
instance instCategory : Category PStoneDMCat.{u} where
  Hom X Y := PairwiseDMFrameHom X.bitop X.g Y.bitop Y.g
  id X := PairwiseDMFrameHom.id X.bitop X.g
  comp f g := g.comp f

/-- Underlying bundled `PairwiseDMFrameHom` of a morphism in `PStoneDMCat.{u}`. -/
@[expose] def hom {X Y : PStoneDMCat.{u}} (f : X ⟶ Y) :
    PairwiseDMFrameHom X.bitop X.g Y.bitop Y.g := f

/-- Extensionality for morphisms in `PStoneDMCat.{u}`. -/
@[ext]
theorem hom_ext {X Y : PStoneDMCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X.carrier, hom f x = hom g x) : f = g := PairwiseDMFrameHom.ext h

end PStoneDMCat

/-- Contravariant prime filter spectrum functor
$\mathcal{S}_F : \mathbf{S4D}^{\mathrm{op}} \to \mathbf{PStone}_{\mathbf{S4D}}$. -/
def s4SpectrumFunctor : S4DCat.{u}ᵒᵖ ⥤ PStoneS4DCat.{u} where
  obj X :=
    { carrier := Spectrum X.unop.carrier
      bitop := spectrumBitop X.unop.carrier
      g := spectrumInv
      relSet := {p | spectrumRel p.1 p.2}
      isPS4D := spectrum_isPS4DSpace X.unop.carrier }
  map f := s4SpectrumMap f.unop
  map_id X := PS4DFrameHom.ext fun x ↦ SetLike.ext fun a ↦ by
    change a ∈ s4SpectrumMap (S4DeMorganHom.id X.unop.carrier) x ↔ a ∈ x; simp
  map_comp f g := PS4DFrameHom.ext fun x ↦ SetLike.ext fun a ↦ by
    change a ∈ s4SpectrumMap ((S4DCat.hom f.unop).comp (S4DCat.hom g.unop)) x ↔
      a ∈ s4SpectrumMap g.unop (s4SpectrumMap f.unop x)
    simp [S4DCat.hom]

/-- Contravariant biclopen algebra functor
$\mathcal{A}_F : \mathbf{PStone}_{\mathbf{S4D}} \to \mathbf{S4D}^{\mathrm{op}}$. -/
def ps4dAlgebraFunctor : PStoneS4DCat.{u} ⥤ S4DCat.{u}ᵒᵖ where
  obj X := op ⟨DualS4Algebra X.bitop X.g X.rel X.isPS4D⟩
  map {X Y} f := op (ps4dAlgebraMap X.isPS4D Y.isPS4D f)
  map_id X := congrArg op <| S4DeMorganHom.ext fun U ↦ SetLike.ext fun x ↦ by
    change x ∈ ps4dAlgebraMap X.isPS4D X.isPS4D (PS4DFrameHom.id X.bitop X.g X.rel) U ↔ x ∈ U
    simp
  map_comp {X Y Z} f g := congrArg op <| S4DeMorganHom.ext fun U ↦ SetLike.ext fun x ↦ by
    change x ∈ ps4dAlgebraMap X.isPS4D Z.isPS4D
        ((PStoneS4DCat.hom g).comp (PStoneS4DCat.hom f)) U ↔
      x ∈ ps4dAlgebraMap X.isPS4D Y.isPS4D f (ps4dAlgebraMap Y.isPS4D Z.isPS4D g U)
    simp [PStoneS4DCat.hom]

/-- Full faithfulness witness for `s4SpectrumFunctor`. -/
noncomputable def s4SpectrumFunctorFullyFaithful : s4SpectrumFunctor.{u}.FullyFaithful where
  preimage f := op (s4SpectrumMapInv f)
  map_preimage f := s4SpectrumMap_s4SpectrumMapInv f
  preimage_map _ := congrArg op (s4SpectrumMap_injective (s4SpectrumMap_s4SpectrumMapInv _))

/-- `s4SpectrumFunctor` is a full functor. -/
instance instFullS4SpectrumFunctor : s4SpectrumFunctor.{u}.Full :=
  s4SpectrumFunctorFullyFaithful.full

/-- `s4SpectrumFunctor` is a faithful functor. -/
instance instFaithfulS4SpectrumFunctor : s4SpectrumFunctor.{u}.Faithful :=
  s4SpectrumFunctorFullyFaithful.faithful

/-- Full faithfulness witness for `ps4dAlgebraFunctor`. -/
noncomputable def ps4dAlgebraFunctorFullyFaithful : ps4dAlgebraFunctor.{u}.FullyFaithful where
  preimage {X Y} f := ps4dAlgebraMapInv X.isPS4D Y.isPS4D f.unop
  map_preimage {X Y} f :=
    Quiver.Hom.unop_inj (ps4dAlgebraMap_ps4dAlgebraMapInv X.isPS4D Y.isPS4D f.unop)
  preimage_map {X Y} _ :=
    ps4dAlgebraMap_injective X.isPS4D Y.isPS4D
      (ps4dAlgebraMap_ps4dAlgebraMapInv X.isPS4D Y.isPS4D _)

/-- `ps4dAlgebraFunctor` is a full functor. -/
instance instFullPS4DAlgebraFunctor : ps4dAlgebraFunctor.{u}.Full :=
  ps4dAlgebraFunctorFullyFaithful.full

/-- `ps4dAlgebraFunctor` is a faithful functor. -/
instance instFaithfulPS4DAlgebraFunctor : ps4dAlgebraFunctor.{u}.Faithful :=
  ps4dAlgebraFunctorFullyFaithful.faithful

/-- Unit natural isomorphism $\mathbf{1}_{\mathbf{S4D}^{\mathrm{op}}} \cong
\mathcal{S}_F \ggg \mathcal{A}_F$ induced by the representation isomorphism $\varphi_+$. -/
noncomputable def s4UnitIso :
    𝟭 S4DCat.{u}ᵒᵖ ≅ s4SpectrumFunctor.{u} ⋙ ps4dAlgebraFunctor.{u} where
  hom :=
    { app := fun X ↦ op (s4RepresentationEquiv X.unop.carrier).symm.toS4DeMorganHom
      naturality := fun _ _ f ↦
        Quiver.Hom.unop_inj (s4RepresentationEquiv_symm_naturality f.unop) }
  inv :=
    { app := fun X ↦ op (s4RepresentationEquiv X.unop.carrier).toS4DeMorganHom
      naturality := fun _ _ f ↦ Quiver.Hom.unop_inj <| S4DeMorganHom.ext fun b ↦
        ps4dAlgebraMap_s4SpectrumMap_s4RepresentationEquiv f.unop b }
  hom_inv_id := by
    ext X : 2
    exact Quiver.Hom.unop_inj (S4DeMorganHom.ext fun a ↦
      (s4RepresentationEquiv X.unop.carrier).symm_apply_apply a)
  inv_hom_id := by
    ext X : 2
    exact Quiver.Hom.unop_inj (S4DeMorganHom.ext fun U ↦
      (s4RepresentationEquiv X.unop.carrier).apply_symm_apply U)

/-- Counit natural isomorphism $\mathcal{A}_F \ggg \mathcal{S}_F \cong
\mathbf{1}_{\mathbf{PStone}_{\mathbf{S4D}}}$ induced by the point-evaluation isomorphism
$\psi$. -/
noncomputable def s4CounitIso :
    ps4dAlgebraFunctor.{u} ⋙ s4SpectrumFunctor.{u} ≅ 𝟭 PStoneS4DCat.{u} where
  hom :=
    { app := fun X ↦ ps4dEvalSymmFrameHom X.isPS4D
      naturality := fun X Y f ↦ ps4dEvalSymmFrameHom_naturality X.isPS4D Y.isPS4D f }
  inv :=
    { app := fun X ↦ ps4dEvalFrameHom X.isPS4D
      naturality := fun X Y f ↦ PS4DFrameHom.ext fun x ↦ by
        change (ps4dEvalFrameHom Y.isPS4D).comp f x =
          (s4SpectrumMap (ps4dAlgebraMap X.isPS4D Y.isPS4D f)).comp (ps4dEvalFrameHom X.isPS4D) x
        simp [s4SpectrumMap_ps4dAlgebraMap_ps4dEval] }
  hom_inv_id := by ext X : 2; exact ps4dEvalFrameHom_comp_ps4dEvalSymmFrameHom X.isPS4D
  inv_hom_id := by ext X : 2; exact ps4dEvalSymmFrameHom_comp_ps4dEvalFrameHom X.isPS4D

/-- Bitopological categorical duality $\mathbf{S4D}^{\mathrm{op}} \simeq
\mathbf{PStone}_{\mathbf{S4D}}$ between $\mathbf{S4}$ De Morgan algebras and pairwise
$\mathbf{S4}$ De Morgan Stone spaces. -/
noncomputable def s4dDualEquivalence : S4DCat.{u}ᵒᵖ ≌ PStoneS4DCat.{u} where
  functor := s4SpectrumFunctor.{u}
  inverse := ps4dAlgebraFunctor.{u}
  unitIso := s4UnitIso.{u}
  counitIso := s4CounitIso.{u}
  functor_unitIso_comp X := s4Triangle_id (A := X.unop.carrier)

/-- Contravariant prime filter spectrum functor
$\mathcal{S}_F : \mathbf{DM}^{\mathrm{op}} \to \mathbf{PStone}_{\mathbf{DM}}$. -/
def dmSpectrumFunctor : DMCat.{u}ᵒᵖ ⥤ PStoneDMCat.{u} where
  obj X :=
    { carrier := Spectrum X.unop.carrier
      bitop := spectrumBitop X.unop.carrier
      g := spectrumInv
      isPDM := spectrum_isPairwiseDeMorganStoneSpace X.unop.carrier }
  map f := dmSpectrumMap f.unop
  map_id X := PairwiseDMFrameHom.ext fun x ↦ SetLike.ext fun a ↦ by
    change a ∈ dmSpectrumMap (DeMorganHom.id X.unop.carrier) x ↔ a ∈ x; simp
  map_comp f g := PairwiseDMFrameHom.ext fun x ↦ SetLike.ext fun a ↦ by
    change a ∈ dmSpectrumMap ((DMCat.hom f.unop).comp (DMCat.hom g.unop)) x ↔
      a ∈ dmSpectrumMap g.unop (dmSpectrumMap f.unop x)
    simp [DMCat.hom]

/-- Contravariant biclopen algebra functor
$\mathcal{A}_F : \mathbf{PStone}_{\mathbf{DM}} \to \mathbf{DM}^{\mathrm{op}}$. -/
def pdmAlgebraFunctor : PStoneDMCat.{u} ⥤ DMCat.{u}ᵒᵖ where
  obj X := op ⟨DualDMAlgebra X.bitop X.g X.isPDM⟩
  map {X Y} f := op (dmAlgebraMap X.isPDM Y.isPDM f)
  map_id X := congrArg op <| DeMorganHom.ext fun U ↦ SetLike.ext fun x ↦ by
    change x ∈ dmAlgebraMap X.isPDM X.isPDM (PairwiseDMFrameHom.id X.bitop X.g) U ↔ x ∈ U; simp
  map_comp {X Y Z} f g := congrArg op <| DeMorganHom.ext fun U ↦ SetLike.ext fun x ↦ by
    change x ∈ dmAlgebraMap X.isPDM Z.isPDM ((PStoneDMCat.hom g).comp (PStoneDMCat.hom f)) U ↔
      x ∈ dmAlgebraMap X.isPDM Y.isPDM f (dmAlgebraMap Y.isPDM Z.isPDM g U)
    simp [PStoneDMCat.hom]

/-- Full faithfulness witness for `dmSpectrumFunctor`. -/
noncomputable def dmSpectrumFunctorFullyFaithful : dmSpectrumFunctor.{u}.FullyFaithful where
  preimage f := op (dmSpectrumMapInv f)
  map_preimage f := dmSpectrumMap_dmSpectrumMapInv f
  preimage_map _ := congrArg op (dmSpectrumMap_injective (dmSpectrumMap_dmSpectrumMapInv _))

/-- `dmSpectrumFunctor` is a full functor. -/
instance instFullDMSpectrumFunctor : dmSpectrumFunctor.{u}.Full :=
  dmSpectrumFunctorFullyFaithful.full

/-- `dmSpectrumFunctor` is a faithful functor. -/
instance instFaithfulDMSpectrumFunctor : dmSpectrumFunctor.{u}.Faithful :=
  dmSpectrumFunctorFullyFaithful.faithful

/-- Full faithfulness witness for `pdmAlgebraFunctor`. -/
noncomputable def pdmAlgebraFunctorFullyFaithful : pdmAlgebraFunctor.{u}.FullyFaithful where
  preimage {X Y} f := dmAlgebraMapInv X.isPDM Y.isPDM f.unop
  map_preimage {X Y} f :=
    Quiver.Hom.unop_inj (dmAlgebraMap_dmAlgebraMapInv X.isPDM Y.isPDM f.unop)
  preimage_map {X Y} _ :=
    dmAlgebraMap_injective X.isPDM Y.isPDM (dmAlgebraMap_dmAlgebraMapInv X.isPDM Y.isPDM _)

/-- `pdmAlgebraFunctor` is a full functor. -/
instance instFullPDMAlgebraFunctor : pdmAlgebraFunctor.{u}.Full :=
  pdmAlgebraFunctorFullyFaithful.full

/-- `pdmAlgebraFunctor` is a faithful functor. -/
instance instFaithfulPDMAlgebraFunctor : pdmAlgebraFunctor.{u}.Faithful :=
  pdmAlgebraFunctorFullyFaithful.faithful

/-- Unit natural isomorphism $\mathbf{1}_{\mathbf{DM}^{\mathrm{op}}} \cong
\mathcal{S}_F \ggg \mathcal{A}_F$ induced by the De Morgan representation isomorphism
$\varphi_+$. -/
noncomputable def dmUnitIso :
    𝟭 DMCat.{u}ᵒᵖ ≅ dmSpectrumFunctor.{u} ⋙ pdmAlgebraFunctor.{u} where
  hom :=
    { app := fun X ↦ op (dmRepresentationEquiv X.unop.carrier).symm.toDeMorganHom
      naturality := fun _ _ f ↦
        Quiver.Hom.unop_inj (dmRepresentationEquiv_symm_naturality f.unop) }
  inv :=
    { app := fun X ↦ op (dmRepresentationEquiv X.unop.carrier).toDeMorganHom
      naturality := fun _ _ f ↦ Quiver.Hom.unop_inj <| DeMorganHom.ext fun b ↦
        dmAlgebraMap_dmSpectrumMap_dmRepresentationEquiv f.unop b }
  hom_inv_id := by
    ext X : 2
    exact Quiver.Hom.unop_inj (DeMorganHom.ext fun a ↦
      (dmRepresentationEquiv X.unop.carrier).symm_apply_apply a)
  inv_hom_id := by
    ext X : 2
    exact Quiver.Hom.unop_inj (DeMorganHom.ext fun U ↦
      (dmRepresentationEquiv X.unop.carrier).apply_symm_apply U)

/-- Counit natural isomorphism $\mathcal{A}_F \ggg \mathcal{S}_F \cong
\mathbf{1}_{\mathbf{PStone}_{\mathbf{DM}}}$ induced by the point-evaluation isomorphism $\psi$. -/
noncomputable def dmCounitIso :
    pdmAlgebraFunctor.{u} ⋙ dmSpectrumFunctor.{u} ≅ 𝟭 PStoneDMCat.{u} where
  hom :=
    { app := fun X ↦ dmEvalSymmFrameHom X.isPDM
      naturality := fun X Y f ↦ dmEvalSymmFrameHom_naturality X.isPDM Y.isPDM f }
  inv :=
    { app := fun X ↦ dmEvalFrameHom X.isPDM
      naturality := fun X Y f ↦ PairwiseDMFrameHom.ext fun x ↦ by
        change ((dmEvalFrameHom Y.isPDM).comp f) x =
          ((dmSpectrumMap (dmAlgebraMap X.isPDM Y.isPDM f)).comp (dmEvalFrameHom X.isPDM)) x
        simp [dmSpectrumMap_dmAlgebraMap_dmEval] }
  hom_inv_id := by ext X : 2; exact dmEvalFrameHom_comp_dmEvalSymmFrameHom X.isPDM
  inv_hom_id := by ext X : 2; exact dmEvalSymmFrameHom_comp_dmEvalFrameHom X.isPDM

/-- Bitopological categorical duality $\mathbf{DM}^{\mathrm{op}} \simeq
\mathbf{PStone}_{\mathbf{DM}}$ between De Morgan algebras and pairwise De Morgan Stone spaces. -/
noncomputable def dmDualEquivalence : DMCat.{u}ᵒᵖ ≌ PStoneDMCat.{u} where
  functor := dmSpectrumFunctor.{u}
  inverse := pdmAlgebraFunctor.{u}
  unitIso := dmUnitIso.{u}
  counitIso := dmCounitIso.{u}
  functor_unitIso_comp X := dmTriangle_id (A := X.unop.carrier)

/-! ### Concrete non-isomorphic objects in `S4DCat.{0}` and `DMCat.{0}` -/

section ConcreteObjects

open scoped Papers.arxiv_2608_03679.UnitInterval

/-- The closed real unit interval $[0, 1]$ with two-valued Kuratowski closure as a concrete object
of `S4DCat.{0}`. -/
noncomputable def unitIntervalS4DObj : S4DCat.{0} :=
  ⟨unitInterval⟩

/-- The four-element De Morgan diamond $\mathrm{DM}_4$ equipped with the discrete identity closure
operator $\nabla = \mathrm{id}$ as a concrete object of `S4DCat.{0}`. -/
def dm4S4DObj : S4DCat.{0} :=
  @S4DCat.mk DeMorganDiamond (DeMorganAlgebra.toTrivialS4DeMorganAlgebra DeMorganDiamond)

/-- `unitIntervalS4DObj` and `dm4S4DObj` are non-isomorphic in `S4DCat.{0}`, since $\nabla$ is the
identity on `dm4S4DObj` whereas $\nabla(1/2) = 1 \ne 1/2$ in `unitIntervalS4DObj`. -/
theorem isEmpty_iso_unitIntervalS4DObj_dm4S4DObj :
    IsEmpty (unitIntervalS4DObj ≅ dm4S4DObj) := by
  refine ⟨fun e ↦ UnitInterval.nabla_half_ne_half ?_⟩
  let h := S4DCat.hom e.hom
  let k := S4DCat.hom e.inv
  let a : unitIntervalS4DObj.carrier := UnitInterval.half
  have hhom : h (@ModalDeMorganAlgebra.nabla unitIntervalS4DObj.carrier _ a) = h a := by
    rw [S4DeMorganHom.map_nabla]; rfl
  have hinv := congrArg k hhom
  have hkid : k.comp h = S4DeMorganHom.id unitIntervalS4DObj.carrier :=
    congrArg S4DCat.hom e.hom_inv_id
  have hlhs : k (h (@ModalDeMorganAlgebra.nabla unitIntervalS4DObj.carrier _ a)) =
      @ModalDeMorganAlgebra.nabla unitIntervalS4DObj.carrier _ a :=
    DFunLike.congr_fun hkid _
  have hrhs : k (h a) = a := DFunLike.congr_fun hkid _
  exact hlhs.symm.trans (hinv.trans hrhs)

/-- Under the fully faithful spectrum functor, the dual $\mathbf{PS4D}$-spaces of
`unitIntervalS4DObj` and `dm4S4DObj` are non-isomorphic in `PStoneS4DCat.{0}`. -/
theorem isEmpty_iso_spectrum_unitIntervalS4DObj_dm4S4DObj :
    IsEmpty (s4SpectrumFunctor.obj (op unitIntervalS4DObj) ≅
      s4SpectrumFunctor.obj (op dm4S4DObj)) :=
  ⟨fun e ↦ isEmpty_iso_unitIntervalS4DObj_dm4S4DObj.false
    (s4SpectrumFunctorFullyFaithful.preimageIso e).unop.symm⟩

/-- Four-element Boolean product $\mathrm{B}_2 \times \mathrm{B}_2$ (`Bool × Bool`) as a concrete
object of `DMCat.{0}`. -/
def boolProdBoolDMObj : DMCat.{0} := ⟨Bool × Bool⟩

/-- Four-element De Morgan diamond $\mathrm{DM}_4$ (`DeMorganDiamond`) as a concrete object of
`DMCat.{0}`. -/
def dm4DMObj : DMCat.{0} := ⟨DeMorganDiamond⟩

/-- `boolProdBoolDMObj` and `dm4DMObj` are non-isomorphic in `DMCat.{0}`. -/
theorem isEmpty_iso_boolProdBoolDMObj_dm4DMObj :
    IsEmpty (boolProdBoolDMObj ≅ dm4DMObj) := by
  refine ⟨fun e ↦ isEmpty_deMorganEquiv_boolProdBool_deMorganDiamond.false ?_⟩
  let h : DeMorganHom (Bool × Bool) DeMorganDiamond := DMCat.hom e.hom
  let k : DeMorganHom DeMorganDiamond (Bool × Bool) := DMCat.hom e.inv
  have hkh : k.comp h = DeMorganHom.id (Bool × Bool) := congrArg DMCat.hom e.hom_inv_id
  have hhk : h.comp k = DeMorganHom.id DeMorganDiamond := congrArg DMCat.hom e.inv_hom_id
  refine DeMorganEquiv.ofBijective h ⟨fun a b hab ↦ ?_, fun y ↦ ⟨k y, DFunLike.congr_fun hhk y⟩⟩
  exact (DFunLike.congr_fun hkh a).symm.trans ((congrArg k hab).trans (DFunLike.congr_fun hkh b))

end ConcreteObjects

end CategoricalDualities

end Papers.arxiv_2608_03679
