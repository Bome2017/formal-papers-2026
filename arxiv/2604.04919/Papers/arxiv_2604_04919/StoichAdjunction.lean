module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919,
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Papers.arxiv_2604_04919.Reconstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Net-Stoichiometric Adjunctions

This file establishes counterexamples to unrestricted strict $\mathbf{CRN}$ functoriality and
adjunction of $\mathrm{Recon}$ on $[\mathbf{A}_2, \mathbf{Vect}]_R$, together with two repaired
categorical adjunctions $\mathrm{Stoich} \dashv \mathrm{Recon}$ on net-stoichiometric morphisms in
Lean with standard Lean axioms:

1. `StoichCRN ⇄ ReactionBasedArrow` (`stoichReconAdjunction`): arbitrary linear species maps and
   pointed reaction maps intertwining net stoichiometry $t - s$.
2. `StoichCRNSet ⇄ BasedArrow` (`stoichBasedSetAdjunction`): species set maps and pointed reaction
   maps directly on $[\mathbf{A}_2, \mathbf{Vect}]_R$.

## Main declarations

- `Papers.arxiv_2604_04919.counterexampleArrowA`,
  `Papers.arxiv_2604_04919.zeroBasedArrowFin1`,
  `Papers.arxiv_2604_04919.counterexampleHomA`,
  `Papers.arxiv_2604_04919.recon_morphism_not_strict_crnHom`,
  `Papers.arxiv_2604_04919.degenerateReactionCRN`,
  `Papers.arxiv_2604_04919.degenerateReactionCRN_no_pushforward_crnHom_to_recon`,
  `Papers.arxiv_2604_04919.exists_non_pushforward_crnHom`: counterexamples on genuine carriers.
- `Papers.arxiv_2604_04919.StoichCRN`, `Papers.arxiv_2604_04919.ReactionBasedArrow`,
  `Papers.arxiv_2604_04919.stoichReactionBasedFunctor`,
  `Papers.arxiv_2604_04919.reconStoichCRNFunctor`,
  `Papers.arxiv_2604_04919.stoichReconAdjunction`: net-stoichiometric adjunction with linear
  species maps.
- `Papers.arxiv_2604_04919.StoichCRNSet`, `Papers.arxiv_2604_04919.stoichBasedSetFunctor`,
  `Papers.arxiv_2604_04919.reconBasedSetFunctor`,
  `Papers.arxiv_2604_04919.stoichBasedSetAdjunction`: net-stoichiometric adjunction directly on
  `BasedArrow`.

## Source correspondence

- Chapter 4, Proposition $\mathrm{Stoich} \dashv \mathrm{Recon}$ (`cat_crn.tex`, lines 722–782):
  `StoichCRN`, `ReactionBasedArrow`, `stoichReconAdjunction`, `StoichCRNSet`,
  `stoichBasedSetAdjunction`.

## Formalization Notes

In `arXiv:2604.04919` (`cat_crn.tex`, Chapter 4, lines 655–782):
1. Positive and negative parts of matrices do not commute with non-injective species pushforwards
   $(\phi_0)_*$ (`recon_morphism_not_strict_crnHom`). Net-stoichiometric morphisms
   (`reconStoichCRNFunctor`, `reconBasedSetFunctor`) yield well-defined functors.
2. A degenerate reaction $v_0 \to v_0$ has $S_\Gamma = 0$ while $s(e) = t(e) = 1$, forcing
   $\varphi_0 = 0$ into $\mathrm{Recon}(0)$
   (`degenerateReactionCRN_no_pushforward_crnHom_to_recon`), and linear species maps in
   $\mathbf{CRN}$ need not come from set maps (`exists_non_pushforward_crnHom`). Matching
   net-stoichiometric morphisms (`stoichReconAdjunction`, `stoichBasedSetAdjunction`) gives exact
   categorical adjunctions.
-/

@[expose] public section

namespace Papers.arxiv_2604_04919

open CategoryTheory

universe u

/-! ### Counterexamples documenting statement subtleties -/

/-- One-reaction, two-species based arrow $A$ with matrix $\binom{1}{-1}$ ($w_1 \to w_0$). -/
@[reducible]
noncomputable def counterexampleArrowA : BasedArrow.{0} :=
  ⟨Fin 1 →₀ ℝ, Fin 2 →₀ ℝ, Fin 1, Fin 2, Finsupp.basisSingleOne, Finsupp.basisSingleOne,
    Finsupp.linearCombination ℝ fun _ ↦
      Finsupp.single (0 : Fin 2) (1 : ℝ) - Finsupp.single (1 : Fin 2) (1 : ℝ)⟩

/-- One-reaction, one-species zero based arrow $A' = 0$. -/
@[reducible]
noncomputable def zeroBasedArrowFin1 : BasedArrow.{0} :=
  ⟨Fin 1 →₀ ℝ, Fin 1 →₀ ℝ, Fin 1, Fin 1, Finsupp.basisSingleOne, Finsupp.basisSingleOne, 0⟩

/-- Alias `counterexampleArrowA'` for `zeroBasedArrowFin1`. -/
noncomputable abbrev counterexampleArrowA' : BasedArrow.{0} := zeroBasedArrowFin1

/-- Valid morphism `counterexampleArrowA ⟶ counterexampleArrowA'` collapsing $w_0, w_1$ via
$f_0 \equiv 0$ with $\varphi_1 = \mathbb{1}$. -/
noncomputable def counterexampleHomA : counterexampleArrowA ⟶ counterexampleArrowA' :=
  BasedArrow.Hom.ofPushforwards (A := counterexampleArrowA) (A' := counterexampleArrowA')
    (𝟙 (⟨Option (Fin 1), none⟩ : Pointed.{0})) (fun _ : Fin 2 ↦ (0 : Fin 1)) (by
      refine Finsupp.basisSingleOne.ext fun i ↦ ?_; fin_cases i
      simp [counterexampleArrowA, counterexampleArrowA', zeroBasedArrowFin1, map_sub])

private theorem counterexampleArrowA_entries :
    counterexampleArrowA.stoichMatrix 0 0 = 1 ∧ counterexampleArrowA.stoichMatrix 1 0 = -1 := by
  simp [counterexampleArrowA]

/-- `counterexampleHomA` is a valid morphism in `BasedArrow`, yet `(speciesPushforwardLin f₀, φ₁)`
fails both `comm_s` and `comm_t` between `counterexampleArrowA.reconCRN` and
`counterexampleArrowA'.reconCRN`. -/
theorem recon_morphism_not_strict_crnHom :
    speciesPushforwardLin (BasedArrow.Hom.f₀ counterexampleHomA)
        (counterexampleArrowA.reconCRN.s (some 0)) ≠
      counterexampleArrowA'.reconCRN.s
        ((BasedArrow.Hom.φ₁ counterexampleHomA).toFun (some 0)) ∧
    speciesPushforwardLin (BasedArrow.Hom.f₀ counterexampleHomA)
        (counterexampleArrowA.reconCRN.t (some 0)) ≠
      counterexampleArrowA'.reconCRN.t
        ((BasedArrow.Hom.φ₁ counterexampleHomA).toFun (some 0)) ∧
    ¬ ∃ φ : counterexampleArrowA.reconCRN ⟶ counterexampleArrowA'.reconCRN,
        φ.φ₀ = speciesPushforwardLin (BasedArrow.Hom.f₀ counterexampleHomA) ∧
          φ.φ₁ = BasedArrow.Hom.φ₁ counterexampleHomA := by
  have hf₀ : BasedArrow.Hom.f₀ counterexampleHomA = fun _ : Fin 2 ↦ (0 : Fin 1) :=
    BasedArrow.Hom.ofPushforwards_f₀ _ _ _
  have hφ₁ : BasedArrow.Hom.φ₁ counterexampleHomA = 𝟙 (⟨Option (Fin 1), none⟩ : Pointed.{0}) :=
    BasedArrow.Hom.ofPushforwards_φ₁ _ _ _
  rcases counterexampleArrowA_entries with ⟨he0, he1⟩
  have hs : speciesPushforwardLin (BasedArrow.Hom.f₀ counterexampleHomA)
      (counterexampleArrowA.reconCRN.s (some 0)) 0 = 1 := by
    rw [hf₀, speciesPushforwardLin_apply_sum, Fin.sum_univ_two, BasedArrow.reconCRN_s_some,
      BasedArrow.reconCRN_s_some, he0, he1]
    simp only [CRN.diracVec_self]; norm_num
  have hs' : counterexampleArrowA'.reconCRN.s
      ((BasedArrow.Hom.φ₁ counterexampleHomA).toFun (some 0)) 0 = 0 := by
    rw [hφ₁]; change counterexampleArrowA'.reconCRN.s (some 0) 0 = 0
    rw [BasedArrow.reconCRN_s_some]; simp [counterexampleArrowA', zeroBasedArrowFin1]
  have ht : speciesPushforwardLin (BasedArrow.Hom.f₀ counterexampleHomA)
      (counterexampleArrowA.reconCRN.t (some 0)) 0 = 1 := by
    rw [hf₀, speciesPushforwardLin_apply_sum, Fin.sum_univ_two, BasedArrow.reconCRN_t_some,
      BasedArrow.reconCRN_t_some, he0, he1]
    simp only [CRN.diracVec_self]; norm_num
  have ht' : counterexampleArrowA'.reconCRN.t
      ((BasedArrow.Hom.φ₁ counterexampleHomA).toFun (some 0)) 0 = 0 := by
    rw [hφ₁]; change counterexampleArrowA'.reconCRN.t (some 0) 0 = 0
    rw [BasedArrow.reconCRN_t_some]; simp [counterexampleArrowA', zeroBasedArrowFin1]
  refine ⟨fun h ↦ one_ne_zero (hs.symm.trans ((congrFun h 0).trans hs')),
    fun h ↦ one_ne_zero (ht.symm.trans ((congrFun h 0).trans ht')), fun ⟨φ, h0, h1⟩ ↦ ?_⟩
  have hc := congrFun (φ.comm_s (some 0)) 0
  rw [h0, h1, hs, hs'] at hc; exact one_ne_zero hc

/-- One-species, one-reaction CRN with degenerate reaction $v_0 \to v_0$
($s(\mathrm{some}\,0) = t(\mathrm{some}\,0) = 1$). -/
@[reducible]
def degenerateReactionCRN : CRN.{0} :=
  ⟨Fin 1, Fin 1, fun o ↦ o.elim 0 fun _ _ ↦ 1, fun o ↦ o.elim 0 fun _ _ ↦ 1, rfl, rfl⟩

/-- The reaction `some 0` in `degenerateReactionCRN` satisfies `CRN.IsDegenerate`. -/
theorem isDegenerate_degenerateReactionCRN : degenerateReactionCRN.IsDegenerate (some 0) :=
  ⟨rfl, fun _ ↦ zero_le_one⟩

/-- `degenerateReactionCRN` is not catalyst-free. -/
theorem not_isCatalystFree_degenerateReactionCRN : ¬ degenerateReactionCRN.IsCatalystFree := by
  intro h; rcases (h 0 0).2.2 with hs | ht <;> exact one_ne_zero ‹_›

/-- Morphism `degenerateReactionCRN.basedStoichArrow ⟶ zeroBasedArrowFin1` with $\varphi_1 =
\mathbb{1}$ and $f_0 = \mathrm{id}$. -/
noncomputable def degenerateStoichToZeroArrow :
    degenerateReactionCRN.basedStoichArrow ⟶ zeroBasedArrowFin1 :=
  BasedArrow.Hom.ofPushforwards
    (A := degenerateReactionCRN.basedStoichArrow) (A' := zeroBasedArrowFin1)
    (𝟙 (⟨Option (Fin 1), none⟩ : Pointed.{0})) id (by
      refine Finsupp.basisSingleOne.ext fun i ↦ ?_; fin_cases i
      have h0 := CRN.pointedStoich_eq_zero_of_isDegenerate isDegenerate_degenerateReactionCRN
      change basisSetPushforward (Pi.basisFun ℝ (Fin 1)) Finsupp.basisSingleOne id
        (degenerateReactionCRN.stoichLin (Finsupp.single 0 1)) = 0
      rw [CRN.stoichLin_single, h0, smul_zero, map_zero])

/-- Every `CRN.Hom` `degenerateReactionCRN ⟶ zeroBasedArrowFin1.reconCRN` has $\varphi_0 = 0$, so
no `CRN.Hom` lifts the identity `BasedArrow` maps via any set map $\mathrm{Fin}\,1 \to
\mathrm{Fin}\,1$. -/
theorem degenerateReactionCRN_no_pushforward_crnHom_to_recon :
    (∀ φ : degenerateReactionCRN ⟶ zeroBasedArrowFin1.reconCRN, φ.φ₀ = 0) ∧
    ¬ ∃ (φ : degenerateReactionCRN ⟶ zeroBasedArrowFin1.reconCRN) (f₀ : Fin 1 → Fin 1),
        φ.φ₀ = speciesPushforwardLin f₀ := by
  have hzero : ∀ φ : degenerateReactionCRN ⟶ zeroBasedArrowFin1.reconCRN, φ.φ₀ = 0 := by
    intro φ; have hs := φ.comm_s (some 0)
    have hrhs : zeroBasedArrowFin1.reconCRN.s (φ.φ₁.toFun (some 0)) = 0 := by
      cases φ.φ₁.toFun (some 0) with
      | none => rfl
      | some i =>
        ext j; rw [BasedArrow.reconCRN_s_some]; simp [zeroBasedArrowFin1]
    rw [hrhs] at hs
    refine LinearMap.ext fun (x : Fin 1 → ℝ) ↦ funext fun (j : Fin 1) ↦ ?_
    have hx : x = x 0 • degenerateReactionCRN.s (some 0) := by
      ext k; fin_cases k; change x 0 = x 0 * 1; ring
    rw [hx, map_smul, hs, smul_zero]; rfl
  refine ⟨hzero, fun ⟨φ, f₀, hφ₀⟩ ↦ ?_⟩
  have h1 : φ.φ₀ (CRN.diracVec 0) (f₀ 0) = 0 := by rw [hzero φ]; rfl
  have h2 : φ.φ₀ (CRN.diracVec 0) (f₀ 0) = 1 := by
    rw [hφ₀, speciesPushforwardLin_diracVec, CRN.diracVec_self]
  exact one_ne_zero (h2.symm.trans h1)

/-- Catalyst-free one-species, zero-reaction CRN (`V = Fin 1`, `E = PEmpty`). -/
@[reducible]
def singleSpeciesEmptyEdgeCRN : CRN.{0} := ⟨Fin 1, PEmpty, 0, 0, rfl, rfl⟩

/-- Endomorphism of `singleSpeciesEmptyEdgeCRN` scaling the species coordinate by $2$. -/
def scaleTwoEndoCRN : singleSpeciesEmptyEdgeCRN ⟶ singleSpeciesEmptyEdgeCRN :=
  ⟨(2 : ℝ) • LinearMap.id, 𝟙 singleSpeciesEmptyEdgeCRN.pointedEdges,
    fun _ ↦ map_zero _, fun _ ↦ map_zero _⟩

/-- Scaling by $2$ defines a `CRN.Hom` on `singleSpeciesEmptyEdgeCRN` whose `stoichArrowFunctor`
species component is not induced by any set map $\mathrm{Fin}\,1 \to \mathrm{Fin}\,1$. -/
theorem exists_non_pushforward_crnHom :
    ∃ φ : singleSpeciesEmptyEdgeCRN ⟶ singleSpeciesEmptyEdgeCRN,
      ∀ f₀ : Fin 1 → Fin 1,
        (stoichArrowFunctor.map φ).right.hom ≠ speciesPushforwardLin f₀ := by
  refine ⟨scaleTwoEndoCRN, fun f₀ h ↦ ?_⟩
  have hf₀ : f₀ 0 = 0 := Subsingleton.elim _ _
  have hval := congrFun (LinearMap.congr_fun h (CRN.diracVec 0)) 0
  change ((2 : ℝ) • (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))) (CRN.diracVec 0) 0 =
    speciesPushforwardLin f₀ (CRN.diracVec 0) 0 at hval
  rw [speciesPushforwardLin_diracVec, hf₀, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul, CRN.diracVec_self] at hval
  norm_num at hval

/-! ### Repaired Theorem 1a: Net-stoichiometric adjunction (`StoichCRN ⇄ ReactionBasedArrow`) -/

/-- Wrapper equipping CRNs with net-stoichiometric morphisms preserving $t - s$. -/
structure StoichCRN : Type (u + 1) where
  /-- Construct an object of `StoichCRN` from a `CRN`. -/
  of ::
    /-- Underlying chemical reaction network. -/
    toCRN : CRN.{u}

namespace StoichCRN

/-- Net-stoichiometric morphism $(\varphi_0, \varphi_1) : \Gamma \to \Gamma'$ intertwining
`CRN.pointedStoich` ($t - s$). -/
@[ext]
structure Hom (Γ Γ' : StoichCRN.{u}) : Type u where
  /-- Linear map on species spaces. -/
  φ₀ : (Γ.toCRN.V → ℝ) →ₗ[ℝ] (Γ'.toCRN.V → ℝ)
  /-- Pointed map on reaction sets. -/
  φ₁ : Γ.toCRN.pointedEdges ⟶ Γ'.toCRN.pointedEdges
  /-- Compatibility with net stoichiometry $t - s$. -/
  comm_stoich :
    ∀ e : Option Γ.toCRN.E, φ₀ (Γ.toCRN.pointedStoich e) = Γ'.toCRN.pointedStoich (φ₁.toFun e)

/-- Every `StoichCRN.Hom` intertwines `CRN.stoichLin`. -/
theorem Hom.stoichLin_comm {Γ Γ' : StoichCRN.{u}} (φ : Hom Γ Γ') :
    φ.φ₀ ∘ₗ Γ.toCRN.stoichLin = Γ'.toCRN.stoichLin ∘ₗ pointedPushforward φ.φ₁ := by
  let f₁ : (⟨Option Γ.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option Γ'.toCRN.E, none⟩ := φ.φ₁
  change φ.φ₀ ∘ₗ Γ.toCRN.stoichLin = Γ'.toCRN.stoichLin ∘ₗ pointedPushforward f₁
  refine Finsupp.lhom_ext fun a c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, CRN.stoichLin_single, map_smul,
    φ.comm_stoich (some a), pointedPushforward_single]
  change c • Γ'.toCRN.pointedStoich (f₁.toFun (some a)) =
    Γ'.toCRN.stoichLin ((f₁.toFun (some a)).elim 0 fun b ↦ Finsupp.single b c)
  cases f₁.toFun (some a) <;> simp

end StoichCRN

/-- Large category structure on `StoichCRN`. -/
instance instLargeCategoryStoichCRN : LargeCategory StoichCRN.{u} where
  Hom := StoichCRN.Hom
  id Γ := ⟨LinearMap.id, 𝟙 Γ.toCRN.pointedEdges, fun _ ↦ rfl⟩
  comp f g := ⟨g.φ₀.comp f.φ₀, f.φ₁ ≫ g.φ₁, fun e ↦
    (congrArg g.φ₀ (f.comm_stoich e)).trans (g.comm_stoich (f.φ₁.toFun e))⟩
  id_comp f := by exact StoichCRN.Hom.ext (LinearMap.comp_id f.φ₀) (Category.id_comp f.φ₁)
  comp_id f := by exact StoichCRN.Hom.ext (LinearMap.id_comp f.φ₀) (Category.comp_id f.φ₁)
  assoc f g h := by
    exact StoichCRN.Hom.ext (LinearMap.comp_assoc f.φ₀ g.φ₀ h.φ₀) (Category.assoc f.φ₁ g.φ₁ h.φ₁)

/-- Canonical faithful functor `CRN ⥤ StoichCRN`. -/
def crnToStoichCRN : CRN.{u} ⥤ StoichCRN.{u} where
  obj := StoichCRN.of
  map φ := ⟨φ.φ₀, φ.φ₁, φ.comm_pointedStoich⟩

/-- Reaction-based quiver representation $A : V \to_{\mathbb{R}} (I_W \to \mathbb{R})$ with chosen
reaction basis `bV : Module.Basis IV ℝ V`. -/
structure ReactionBasedArrow : Type (u + 1) where
  /-- Domain vector space $V$. -/
  V : Type u
  /-- Additive group structure on $V$. -/
  [addCommGroupV : AddCommGroup V]
  /-- Real module structure on $V$. -/
  [moduleV : Module ℝ V]
  /-- Reaction basis index type $I_V$. -/
  IV : Type u
  /-- Species index type $I_W$. -/
  IW : Type u
  /-- Chosen reaction basis of $V$. -/
  bV : Module.Basis IV ℝ V
  /-- Underlying linear map $A : V \to_{\mathbb{R}} (I_W \to \mathbb{R})$. -/
  hom : V →ₗ[ℝ] (IW → ℝ)

attribute [scoped instance] ReactionBasedArrow.addCommGroupV ReactionBasedArrow.moduleV

namespace ReactionBasedArrow

/-- Stoichiometry matrix of a `ReactionBasedArrow`, given by $S_{j, i} = A(e_{V, i})(j)$. -/
noncomputable def stoichMatrix (A : ReactionBasedArrow.{u}) : Matrix A.IW A.IV ℝ :=
  fun j i ↦ A.hom (A.bV i) j

/-- Reconstructed CRN `CRN.ofStoichMatrix A.stoichMatrix` of a `ReactionBasedArrow`. -/
@[reducible]
noncomputable def reconCRN (A : ReactionBasedArrow.{u}) : CRN.{u} :=
  CRN.ofStoichMatrix A.stoichMatrix

/-- Underlying `StoichCRN` object of `A : ReactionBasedArrow`. -/
@[reducible]
noncomputable def toStoichCRN (A : ReactionBasedArrow.{u}) : StoichCRN.{u} :=
  StoichCRN.of A.reconCRN

private theorem reconCRN_pointedStoich_some (A : ReactionBasedArrow.{u}) (i : A.IV) :
    A.reconCRN.pointedStoich (some i) = A.hom (A.bV i) := by
  ext j; exact CRN.ofStoichMatrix_pointedStoich_some A.stoichMatrix i j

/-- Morphisms $(\alpha, \beta) : A \Rightarrow A'$ in `ReactionBasedArrow`. -/
@[ext]
structure Hom (A A' : ReactionBasedArrow.{u}) : Type u where
  /-- Domain linear map $\alpha : V \to_{\mathbb{R}} V'$. -/
  α : A.V →ₗ[ℝ] A'.V
  /-- Codomain linear map $\beta : \mathbb{R}^{I_W} \to_{\mathbb{R}} \mathbb{R}^{I_{W'}}$. -/
  β : (A.IW → ℝ) →ₗ[ℝ] (A'.IW → ℝ)
  /-- Commuting square condition $\beta \circ A = A' \circ \alpha$. -/
  comm : β ∘ₗ A.hom = A'.hom ∘ₗ α
  /-- Witness that $\alpha$ is a pointed-map pushforward in the chosen reaction bases. -/
  isPushforward_α :
    ∃ φ₁ : (⟨Option A.IV, none⟩ : Pointed.{u}) ⟶ ⟨Option A'.IV, none⟩,
      α = basisPointedPushforward A.bV A'.bV φ₁

namespace Hom

/-- Unique underlying pointed reaction map $\varphi_1$ of a morphism in `ReactionBasedArrow`. -/
noncomputable def φ₁ {A A' : ReactionBasedArrow.{u}} (f : Hom A A') :
    (⟨Option A.IV, none⟩ : Pointed.{u}) ⟶ ⟨Option A'.IV, none⟩ := f.isPushforward_α.choose

/-- `f.α` equals `basisPointedPushforward A.bV A'.bV f.φ₁`. -/
theorem α_eq_basisPointedPushforward {A A' : ReactionBasedArrow.{u}} (f : Hom A A') :
    f.α = basisPointedPushforward A.bV A'.bV f.φ₁ := f.isPushforward_α.choose_spec

/-- Uniqueness characterization of `f.φ₁` in `ReactionBasedArrow`. -/
theorem φ₁_eq_iff {A A' : ReactionBasedArrow.{u}} (f : Hom A A')
    (φ₁ : (⟨Option A.IV, none⟩ : Pointed.{u}) ⟶ ⟨Option A'.IV, none⟩) :
    f.φ₁ = φ₁ ↔ f.α = basisPointedPushforward A.bV A'.bV φ₁ :=
  ⟨fun h ↦ h ▸ f.α_eq_basisPointedPushforward, fun h ↦
    basisPointedPushforward_injective A.bV A'.bV (f.α_eq_basisPointedPushforward.symm.trans h)⟩

end Hom

end ReactionBasedArrow

/-- Large category structure on `ReactionBasedArrow`. -/
instance instLargeCategoryReactionBasedArrow : LargeCategory ReactionBasedArrow.{u} where
  Hom := ReactionBasedArrow.Hom
  id A := ⟨LinearMap.id, LinearMap.id,
    (LinearMap.id_comp A.hom).trans (LinearMap.comp_id A.hom).symm,
    ⟨𝟙 (⟨Option A.IV, none⟩ : Pointed.{u}), (basisPointedPushforward_id A.bV).symm⟩⟩
  comp {A A' A''} f g := ⟨g.α.comp f.α, g.β.comp f.β, by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc], by
    rcases f.isPushforward_α with ⟨φ₁, hφ₁⟩; rcases g.isPushforward_α with ⟨ψ₁, hψ₁⟩
    exact ⟨φ₁ ≫ ψ₁, by
      rw [hφ₁, hψ₁]; exact (basisPointedPushforward_comp A.bV A'.bV A''.bV _ _).symm⟩⟩
  id_comp f := by exact ReactionBasedArrow.Hom.ext (LinearMap.comp_id f.α) (LinearMap.comp_id f.β)
  comp_id f := by exact ReactionBasedArrow.Hom.ext (LinearMap.id_comp f.α) (LinearMap.id_comp f.β)
  assoc f g h := by
    exact ReactionBasedArrow.Hom.ext (LinearMap.comp_assoc f.α g.α h.α)
      (LinearMap.comp_assoc f.β g.β h.β)

private theorem reactionBased_comp_φ₁ {A A' A'' : ReactionBasedArrow.{u}} (f : A ⟶ A')
    (g : A' ⟶ A'') :
    ReactionBasedArrow.Hom.φ₁ (f ≫ g) =
      ReactionBasedArrow.Hom.φ₁ f ≫ ReactionBasedArrow.Hom.φ₁ g := by
  rw [ReactionBasedArrow.Hom.φ₁_eq_iff, basisPointedPushforward_comp A.bV A'.bV A''.bV]
  change (ReactionBasedArrow.Hom.α g).comp (ReactionBasedArrow.Hom.α f) = _
  rw [ReactionBasedArrow.Hom.α_eq_basisPointedPushforward f,
    ReactionBasedArrow.Hom.α_eq_basisPointedPushforward g]

/-- Underlying `ReactionBasedArrow` of `Γ : StoichCRN`. -/
@[reducible]
noncomputable def StoichCRN.toReactionBasedArrow (Γ : StoichCRN.{u}) : ReactionBasedArrow.{u} :=
  ⟨Γ.toCRN.E →₀ ℝ, Γ.toCRN.E, Γ.toCRN.V, Finsupp.basisSingleOne, Γ.toCRN.stoichLin⟩

/-- Stoichiometry functor $\mathrm{Stoich} : \mathrm{StoichCRN} \to \mathrm{ReactionBasedArrow}$.
-/
noncomputable def stoichReactionBasedFunctor : StoichCRN.{u} ⥤ ReactionBasedArrow.{u} where
  obj Γ := Γ.toReactionBasedArrow
  map φ := ⟨pointedPushforward φ.φ₁, φ.φ₀, φ.stoichLin_comm,
    ⟨φ.φ₁, (basisPointedPushforward_basisSingleOne φ.φ₁).symm⟩⟩
  map_id Γ := by exact ReactionBasedArrow.Hom.ext (pointedPushforward_id Γ.toCRN.E) rfl
  map_comp f g := by exact ReactionBasedArrow.Hom.ext (pointedPushforward_comp f.φ₁ g.φ₁) rfl

/-- Reconstruction functor $\mathrm{Recon} : \mathrm{ReactionBasedArrow} \to \mathrm{StoichCRN}$.
-/
noncomputable def reconStoichCRNFunctor : ReactionBasedArrow.{u} ⥤ StoichCRN.{u} where
  obj A := A.toStoichCRN
  map {A A'} f :=
    let f' : ReactionBasedArrow.Hom A A' := f
    ⟨f'.β, f'.φ₁, fun o ↦ by
      cases o with
      | none =>
        exact (congrArg f'.β (CRN.pointedStoich_none A.reconCRN)).trans <|
          (map_zero f'.β).trans <| (CRN.pointedStoich_none A'.reconCRN).symm.trans
            (congrArg A'.reconCRN.pointedStoich f'.φ₁.map_point.symm)
      | some i =>
        rw [ReactionBasedArrow.reconCRN_pointedStoich_some]
        have hc := LinearMap.congr_fun f'.comm (A.bV i); simp only [LinearMap.comp_apply] at hc
        rw [hc, f'.α_eq_basisPointedPushforward, basisPointedPushforward_basis]
        change A'.hom ((f'.φ₁.toFun (some i)).elim 0 fun i' ↦ A'.bV i') =
          A'.reconCRN.pointedStoich (f'.φ₁.toFun (some i))
        cases f'.φ₁.toFun (some i) with
        | none => exact (map_zero A'.hom).trans (CRN.pointedStoich_none A'.reconCRN).symm
        | some i' => exact (A'.reconCRN_pointedStoich_some i').symm⟩
  map_id A := by
    exact StoichCRN.Hom.ext rfl
      ((ReactionBasedArrow.Hom.φ₁_eq_iff (𝟙 A) _).mpr (basisPointedPushforward_id A.bV).symm)
  map_comp f g := by exact StoichCRN.Hom.ext rfl (reactionBased_comp_φ₁ f g)

/-- Categorical adjunction $\mathrm{Stoich} \dashv \mathrm{Recon}$ between `StoichCRN` and
`ReactionBasedArrow`. -/
noncomputable def stoichReconAdjunction :
    stoichReactionBasedFunctor.{u} ⊣ reconStoichCRNFunctor.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun Γ A ↦ {
      toFun := fun (f : Γ.toReactionBasedArrow ⟶ A) ↦
        let f' : ReactionBasedArrow.Hom Γ.toReactionBasedArrow A := f
        let f₁ : (⟨Option Γ.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option A.IV, none⟩ := f'.φ₁
        (⟨f'.β, f₁, fun o ↦ by
          cases o with
          | none =>
            exact (congrArg f'.β (CRN.pointedStoich_none Γ.toCRN)).trans <|
              (map_zero f'.β).trans <| (CRN.pointedStoich_none A.reconCRN).symm.trans
                (congrArg A.reconCRN.pointedStoich f₁.map_point.symm)
          | some e =>
            have hc := LinearMap.congr_fun f'.comm (Finsupp.single e (1 : ℝ))
            simp only [StoichCRN.toReactionBasedArrow, LinearMap.comp_apply,
              CRN.stoichLin_single, one_smul] at hc
            rw [hc, f'.α_eq_basisPointedPushforward]
            change A.hom (basisPointedPushforward Finsupp.basisSingleOne A.bV f₁
              (Finsupp.basisSingleOne e)) = A.reconCRN.pointedStoich (f₁.toFun (some e))
            rw [basisPointedPushforward_basis]
            cases f₁.toFun (some e) with
            | none => exact (map_zero A.hom).trans (CRN.pointedStoich_none A.reconCRN).symm
            | some i' => exact (A.reconCRN_pointedStoich_some i').symm⟩ : Γ ⟶ A.toStoichCRN)
      invFun := fun (g : Γ ⟶ A.toStoichCRN) ↦
        let g' : StoichCRN.Hom Γ A.toStoichCRN := g
        let g₁ : (⟨Option Γ.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option A.IV, none⟩ := g'.φ₁
        (⟨basisPointedPushforward Finsupp.basisSingleOne A.bV g₁, g'.φ₀, by
          refine Finsupp.basisSingleOne.ext fun e ↦ ?_
          change g'.φ₀ (Γ.toCRN.stoichLin (Finsupp.single e 1)) =
            A.hom (basisPointedPushforward Finsupp.basisSingleOne A.bV g₁
              (Finsupp.basisSingleOne e))
          rw [CRN.stoichLin_single, one_smul, basisPointedPushforward_basis,
            g'.comm_stoich (some e)]
          change A.reconCRN.pointedStoich (g₁.toFun (some e)) =
            A.hom ((g₁.toFun (some e)).elim 0 fun i' ↦ A.bV i')
          cases g₁.toFun (some e) with
          | none => exact (CRN.pointedStoich_none A.reconCRN).trans (map_zero A.hom).symm
          | some i' => exact A.reconCRN_pointedStoich_some i',
          ⟨g₁, rfl⟩⟩ : Γ.toReactionBasedArrow ⟶ A)
      left_inv := fun f ↦ by
        exact ReactionBasedArrow.Hom.ext
          (ReactionBasedArrow.Hom.α_eq_basisPointedPushforward f).symm rfl
      right_inv := fun _ ↦ by
        exact StoichCRN.Hom.ext rfl ((ReactionBasedArrow.Hom.φ₁_eq_iff _ _).mpr rfl) }
    homEquiv_naturality_left_symm := fun {Γ' Γ A} f g ↦ by
      refine ReactionBasedArrow.Hom.ext ?_ rfl
      let f₁ : (⟨Option Γ'.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option Γ.toCRN.E, none⟩ := f.φ₁
      let g₁ : (⟨Option Γ.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option A.IV, none⟩ := g.φ₁
      change basisPointedPushforward Finsupp.basisSingleOne A.bV (f₁ ≫ g₁) =
        (basisPointedPushforward Finsupp.basisSingleOne A.bV g₁).comp (pointedPushforward f₁)
      rw [basisPointedPushforward_comp _ Finsupp.basisSingleOne A.bV,
        basisPointedPushforward_basisSingleOne]
    homEquiv_naturality_right := fun f g ↦ by
      exact StoichCRN.Hom.ext rfl (reactionBased_comp_φ₁ f g) }

/-! ### Repaired Theorem 1b: Basis-pushforward adjunction (`StoichCRNSet ⇄ BasedArrow`) -/

/-- CRNs whose reaction net-stoichiometry vectors have finite species support, with morphisms
given by species set maps $f_0 : V \to V'$ and pointed reaction maps $\varphi_1 : E_* \to E'_*$.
-/
structure StoichCRNSet : Type (u + 1) where
  /-- Underlying chemical reaction network. -/
  toCRN : CRN.{u}
  /-- Finite support of the net stoichiometry vector of each reaction $e \in E$. -/
  finiteSupport_stoich :
    ∀ e : toCRN.E, (Function.support (toCRN.pointedStoich (some e))).Finite

namespace StoichCRNSet

/-- Construct an object of `StoichCRNSet` from any CRN with finite species `[Finite Γ.V]`. -/
def ofFiniteSpecies (Γ : CRN.{u}) [Finite Γ.V] : StoichCRNSet.{u} := ⟨Γ, fun _ ↦ Set.toFinite _⟩

/-- Finitely supported net stoichiometry vector in `X.toCRN.V →₀ ℝ`. -/
noncomputable def finsuppStoich (X : StoichCRNSet.{u}) : Option X.toCRN.E → (X.toCRN.V →₀ ℝ)
  | none => 0
  | some e => Finsupp.ofSupportFinite (X.toCRN.pointedStoich (some e)) (X.finiteSupport_stoich e)

/-- At `none`, `finsuppStoich` vanishes. -/
@[simp, grind =]
theorem finsuppStoich_none (X : StoichCRNSet.{u}) : X.finsuppStoich none = 0 := rfl

/-- Species-wise evaluation of `finsuppStoich` agrees with `CRN.pointedStoich`. -/
@[simp, grind =]
theorem finsuppStoich_apply (X : StoichCRNSet.{u}) (o : Option X.toCRN.E) (v : X.toCRN.V) :
    X.finsuppStoich o v = X.toCRN.pointedStoich o v := by
  cases o <;> simp [finsuppStoich, Finsupp.ofSupportFinite_coe]

/-- Finitely supported stoichiometric linear operator of `X : StoichCRNSet`. -/
noncomputable def finsuppStoichLin (X : StoichCRNSet.{u}) :
    (X.toCRN.E →₀ ℝ) →ₗ[ℝ] (X.toCRN.V →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun e ↦ X.finsuppStoich (some e)

/-- Action of `finsuppStoichLin` on `Finsupp.single e c`. -/
@[simp, grind =]
theorem finsuppStoichLin_single (X : StoichCRNSet.{u}) (e : X.toCRN.E) (c : ℝ) :
    X.finsuppStoichLin (Finsupp.single e c) = c • X.finsuppStoich (some e) :=
  Finsupp.linearCombination_single ℝ c e

/-- Morphisms $(f_0, \varphi_1) : X \to Y$ in `StoichCRNSet`. -/
@[ext]
structure Hom (X Y : StoichCRNSet.{u}) : Type u where
  /-- Species set map $f_0 : V \to V'$. -/
  f₀ : X.toCRN.V → Y.toCRN.V
  /-- Pointed reaction map $\varphi_1 : E_* \to E'_*$. -/
  φ₁ : X.toCRN.pointedEdges ⟶ Y.toCRN.pointedEdges
  /-- Compatibility with finitely supported net stoichiometry. -/
  comm_stoich :
    ∀ o : Option X.toCRN.E,
      Finsupp.lmapDomain ℝ ℝ f₀ (X.finsuppStoich o) = Y.finsuppStoich (φ₁.toFun o)

end StoichCRNSet

/-- Large category structure on `StoichCRNSet`. -/
instance instLargeCategoryStoichCRNSet : LargeCategory StoichCRNSet.{u} where
  Hom := StoichCRNSet.Hom
  id X := ⟨id, 𝟙 X.toCRN.pointedEdges, fun o ↦ by simp⟩
  comp f g := ⟨g.f₀ ∘ f.f₀, f.φ₁ ≫ g.φ₁, fun o ↦ by
    rw [Finsupp.lmapDomain_comp, LinearMap.comp_apply, f.comm_stoich o,
      g.comm_stoich (f.φ₁.toFun o)]; rfl⟩
  id_comp _ := by exact StoichCRNSet.Hom.ext rfl (Category.id_comp _)
  comp_id _ := by exact StoichCRNSet.Hom.ext rfl (Category.comp_id _)
  assoc _ _ _ := by exact StoichCRNSet.Hom.ext rfl (Category.assoc _ _ _)

/-- Underlying `BasedArrow` object of `X : StoichCRNSet`. -/
@[reducible]
noncomputable def StoichCRNSet.toBasedArrow (X : StoichCRNSet.{u}) : BasedArrow.{u} :=
  ⟨X.toCRN.E →₀ ℝ, X.toCRN.V →₀ ℝ, X.toCRN.E, X.toCRN.V,
    Finsupp.basisSingleOne, Finsupp.basisSingleOne, X.finsuppStoichLin⟩

/-- Underlying `StoichCRNSet` object of `A : BasedArrow`. -/
@[reducible]
noncomputable def BasedArrow.toStoichCRNSet (A : BasedArrow.{u}) : StoichCRNSet.{u} :=
  ⟨A.reconCRN, A.finiteSupport_reconCRN_pointedStoich⟩

private theorem toStoichCRNSet_finsuppStoich_some (A : BasedArrow.{u}) (i : A.IV) :
    A.toStoichCRNSet.finsuppStoich (some i) = A.bW.repr (A.hom (A.bV i)) := by
  ext j
  exact (StoichCRNSet.finsuppStoich_apply A.toStoichCRNSet (some i) j).trans
    (CRN.ofStoichMatrix_pointedStoich_some A.stoichMatrix i j)

/-- Stoichiometry functor $\mathrm{Stoich} : \mathrm{StoichCRNSet} \to \mathrm{BasedArrow}$. -/
noncomputable def stoichBasedSetFunctor : StoichCRNSet.{u} ⥤ BasedArrow.{u} where
  obj X := X.toBasedArrow
  map {X Y} f :=
    let f₁ : (⟨Option X.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option Y.toCRN.E, none⟩ := f.φ₁
    ⟨pointedPushforward f₁, Finsupp.lmapDomain ℝ ℝ f.f₀, by
      refine Finsupp.lhom_ext fun e c ↦ ?_
      change Finsupp.lmapDomain ℝ ℝ f.f₀ (X.finsuppStoichLin (Finsupp.single e c)) =
        Y.finsuppStoichLin (pointedPushforward f₁ (Finsupp.single e c))
      rw [StoichCRNSet.finsuppStoichLin_single, map_smul, f.comm_stoich (some e),
        pointedPushforward_single]
      change c • Y.finsuppStoich (f₁.toFun (some e)) = _
      cases f₁.toFun (some e) <;> simp,
    ⟨f₁, (basisPointedPushforward_basisSingleOne f₁).symm⟩,
    ⟨f.f₀, (basisSetPushforward_basisSingleOne f.f₀).symm⟩⟩
  map_id _ := by exact BasedArrow.Hom.ext (pointedPushforward_id _) (Finsupp.lmapDomain_id ℝ ℝ)
  map_comp f g := by
    exact BasedArrow.Hom.ext (pointedPushforward_comp f.φ₁ g.φ₁)
      (Finsupp.lmapDomain_comp ℝ ℝ f.f₀ g.f₀)

/-- Reconstruction functor $\mathrm{Recon} : \mathrm{BasedArrow} \to \mathrm{StoichCRNSet}$ on
$[\mathbf{A}_2, \mathbf{Vect}]_R$. -/
noncomputable def reconBasedSetFunctor : BasedArrow.{u} ⥤ StoichCRNSet.{u} where
  obj A := A.toStoichCRNSet
  map {A A'} f :=
    let f' : BasedArrow.Hom A A' := f
    ⟨f'.f₀, f'.φ₁, fun o ↦ by
      cases o with
      | none =>
        exact (map_zero (Finsupp.lmapDomain ℝ ℝ f'.f₀)).trans
          (congrArg A'.toStoichCRNSet.finsuppStoich f'.φ₁.map_point.symm)
      | some i =>
        rw [toStoichCRNSet_finsuppStoich_some, ← repr_basisSetPushforward A.bW A'.bW f'.f₀,
          ← f'.β_eq_basisSetPushforward]
        have hc := LinearMap.congr_fun f'.comm (A.bV i); simp only [LinearMap.comp_apply] at hc
        rw [hc, f'.α_eq_basisPointedPushforward, basisPointedPushforward_basis]
        change A'.bW.repr (A'.hom ((f'.φ₁.toFun (some i)).elim 0 fun i' ↦ A'.bV i')) =
          A'.toStoichCRNSet.finsuppStoich (f'.φ₁.toFun (some i))
        cases f'.φ₁.toFun (some i) with
        | none => simp; rfl
        | some i' => exact (toStoichCRNSet_finsuppStoich_some A' i').symm⟩
  map_id A := by exact StoichCRNSet.Hom.ext (basedArrow_id_f₀ A) (basedArrow_id_φ₁ A)
  map_comp f g := by exact StoichCRNSet.Hom.ext (basedArrow_comp_f₀ f g) (basedArrow_comp_φ₁ f g)

/-- Categorical adjunction $\mathrm{Stoich} \dashv \mathrm{Recon}$ directly on `BasedArrow`
($[\mathbf{A}_2, \mathbf{Vect}]_R$): `stoichBasedSetFunctor ⊣ reconBasedSetFunctor`. -/
noncomputable def stoichBasedSetAdjunction :
    stoichBasedSetFunctor.{u} ⊣ reconBasedSetFunctor.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X A ↦ {
      toFun := fun (f : X.toBasedArrow ⟶ A) ↦
        let f' : BasedArrow.Hom X.toBasedArrow A := f
        let f₁ : (⟨Option X.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option A.IV, none⟩ := f'.φ₁
        (⟨f'.f₀, f₁, fun o ↦ by
          cases o with
          | none =>
            exact (map_zero (Finsupp.lmapDomain ℝ ℝ f'.f₀)).trans
              (congrArg A.toStoichCRNSet.finsuppStoich f₁.map_point.symm)
          | some e =>
            have hc := congrArg A.bW.repr
              (LinearMap.congr_fun f'.comm (Finsupp.single e (1 : ℝ)))
            simp only [StoichCRNSet.toBasedArrow, LinearMap.comp_apply,
              StoichCRNSet.finsuppStoichLin_single, one_smul] at hc
            rw [f'.β_eq_basisSetPushforward, repr_basisSetPushforward] at hc
            simp only [StoichCRNSet.toBasedArrow, Finsupp.basisSingleOne_repr,
              LinearEquiv.refl_apply] at hc
            rw [hc, f'.α_eq_basisPointedPushforward]
            change A.bW.repr (A.hom (basisPointedPushforward Finsupp.basisSingleOne A.bV f₁
              (Finsupp.basisSingleOne e))) = A.toStoichCRNSet.finsuppStoich (f₁.toFun (some e))
            rw [basisPointedPushforward_basis]
            cases f₁.toFun (some e) with
            | none => simp; rfl
            | some i' => exact (toStoichCRNSet_finsuppStoich_some A i').symm⟩ :
          X ⟶ A.toStoichCRNSet)
      invFun := fun (g : X ⟶ A.toStoichCRNSet) ↦
        let g' : StoichCRNSet.Hom X A.toStoichCRNSet := g
        let g₁ : (⟨Option X.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option A.IV, none⟩ := g'.φ₁
        BasedArrow.Hom.ofPushforwards (A := X.toBasedArrow) (A' := A) g₁ g'.f₀ (by
          refine Finsupp.basisSingleOne.ext fun e ↦ A.bW.repr.injective ?_
          change A.bW.repr (basisSetPushforward Finsupp.basisSingleOne A.bW g'.f₀
              (X.finsuppStoichLin (Finsupp.single e 1))) =
            A.bW.repr (A.hom (basisPointedPushforward Finsupp.basisSingleOne A.bV g₁
              (Finsupp.basisSingleOne e)))
          rw [StoichCRNSet.finsuppStoichLin_single, one_smul, repr_basisSetPushforward,
            Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, basisPointedPushforward_basis,
            g'.comm_stoich (some e)]
          change A.toStoichCRNSet.finsuppStoich (g₁.toFun (some e)) =
            A.bW.repr (A.hom ((g₁.toFun (some e)).elim 0 fun i' ↦ A.bV i'))
          cases g₁.toFun (some e) with
          | none => simp; rfl
          | some i' => exact toStoichCRNSet_finsuppStoich_some A i')
      left_inv := fun f ↦ by
        exact BasedArrow.Hom.ext (BasedArrow.Hom.α_eq_basisPointedPushforward f).symm
          (BasedArrow.Hom.β_eq_basisSetPushforward f).symm
      right_inv := fun _ ↦ by
        exact StoichCRNSet.Hom.ext (BasedArrow.Hom.ofPushforwards_f₀ _ _ _)
          (BasedArrow.Hom.ofPushforwards_φ₁ _ _ _) }
    homEquiv_naturality_left_symm := fun {X' X A} f g ↦ by
      refine BasedArrow.Hom.ext ?_ ?_
      · let f₁ : (⟨Option X'.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option X.toCRN.E, none⟩ := f.φ₁
        let g₁ : (⟨Option X.toCRN.E, none⟩ : Pointed.{u}) ⟶ ⟨Option A.IV, none⟩ := g.φ₁
        change basisPointedPushforward Finsupp.basisSingleOne A.bV (f₁ ≫ g₁) =
          (basisPointedPushforward Finsupp.basisSingleOne A.bV g₁).comp (pointedPushforward f₁)
        rw [basisPointedPushforward_comp _ Finsupp.basisSingleOne A.bV,
          basisPointedPushforward_basisSingleOne]
      · let g₀ : X.toCRN.V → A.IW := g.f₀
        change basisSetPushforward Finsupp.basisSingleOne A.bW (g₀ ∘ f.f₀) =
          (basisSetPushforward Finsupp.basisSingleOne A.bW g₀).comp
            (Finsupp.lmapDomain ℝ ℝ f.f₀)
        rw [basisSetPushforward_comp _ Finsupp.basisSingleOne A.bW,
          basisSetPushforward_basisSingleOne]
    homEquiv_naturality_right := fun f g ↦ by
      exact StoichCRNSet.Hom.ext (basedArrow_comp_f₀ f g) (basedArrow_comp_φ₁ f g) }

end Papers.arxiv_2604_04919
