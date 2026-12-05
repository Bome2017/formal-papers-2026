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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_04919.Homology
public import Papers.arxiv_2604_04919.SchurKernelCokernel
import Mathlib.Tactic.Ring

/-!
# Subnetworks, Internal/External Block Splittings, and Reduction Morphisms

This file formalizes chemical reaction subnetworks $\gamma = (V_\gamma, E_\gamma)$,
output-completeness, internal/external Euclidean block decompositions of the stoichiometric linear
operator, and both strict and net-stoichiometric reduction morphisms in Lean with standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2604_04919.CRN.Subnetwork`, `Papers.arxiv_2604_04919.CRN.Subnetwork.toCRN`,
  `Papers.arxiv_2604_04919.CRN.Subnetwork.IsOutputComplete`: subnetworks, restricted networks,
  and output-completeness.
- `Papers.arxiv_2604_04919.C₁int`, `Papers.arxiv_2604_04919.C₁ext`,
  `Papers.arxiv_2604_04919.C₀int`, `Papers.arxiv_2604_04919.C₀ext`,
  `Papers.arxiv_2604_04919.chain0SplitEquiv`, `Papers.arxiv_2604_04919.chain1SplitEquiv`,
  `Papers.arxiv_2604_04919.subnetworkBlock₁₁`, `Papers.arxiv_2604_04919.subnetworkBlock₁₂`,
  `Papers.arxiv_2604_04919.subnetworkBlock₂₁`, `Papers.arxiv_2604_04919.subnetworkBlock₂₂`,
  `Papers.arxiv_2604_04919.stoichArrowIsoBlockArrow`,
  `Papers.arxiv_2604_04919.subnetworkBlock₁₁ArrowIso`: internal/external chain-space splittings
  and block decomposition of `stoichArrowFunctor.obj Γ`.
- `Papers.arxiv_2604_04919.CRN.IsReductionMorphism`,
  `Papers.arxiv_2604_04919.CRN.StoichReductionMorphism`,
  `Papers.arxiv_2604_04919.CRN.StoichReductionMorphism.toStoichArrowHom`: strict and
  net-stoichiometric reduction morphisms.

## Source correspondence

- Chapter 4, lines 380–394 (`cat_crn.tex`, `arXiv:2604.04919v1`): `CRN.Subnetwork`,
  `CRN.Subnetwork.IsOutputComplete`, `CRN.IsReductionMorphism`, `CRN.StoichReductionMorphism`.
- Chapter 4, lines 524–649 (`cat_crn.tex`, `arXiv:2604.04919v1`): internal/external block
  decomposition `stoichArrowIsoBlockArrow`, `subnetworkBlock₁₁ArrowIso`,
  `kerSubnetworkBlock₁₁Equiv`, `cokerSubnetworkBlock₁₁Equiv`.

## Formalization notes

See `Papers/arxiv_2604_04919/README.md` (`## Formalization Notes`) for reduction-morphism basepoint
and external-rewiring discrepancies (`arXiv:2604.04919v1`, lines 380–486), proved in
`ReductionChainExample.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2604_04919

open CategoryTheory

universe u

/-! ### 1. Subnetworks, Output-Completeness, and Internal/External Block Splittings -/

namespace CRN

/-- A subnetwork $\gamma = (V_\gamma, E_\gamma)$ of a chemical reaction network $\Gamma$. -/
@[ext]
structure Subnetwork (Γ : CRN.{u}) : Type u where
  /-- Subset $V_\gamma \subseteq V$ of internal chemical species. -/
  Vγ : Set Γ.V
  /-- Subset $E_\gamma \subseteq E$ of internal chemical reactions. -/
  Eγ : Set Γ.E

namespace Subnetwork

/-- The restricted chemical reaction network on species $V_\gamma$ and reactions $E_\gamma$. -/
def toCRN {Γ : CRN.{u}} (γ : Γ.Subnetwork) : CRN.{u} :=
  { V := ↑γ.Vγ, E := ↑γ.Eγ, s := fun o v ↦ Γ.s (o.map Subtype.val) v.1,
    t := fun o v ↦ Γ.t (o.map Subtype.val) v.1,
    s_none := funext fun v ↦ Γ.s_none_apply v.1, t_none := funext fun v ↦ Γ.t_none_apply v.1 }

/-- Vertex type of `γ.toCRN`. -/
@[simp, grind =]
theorem toCRN_V {Γ : CRN.{u}} (γ : Γ.Subnetwork) : γ.toCRN.V = ↑γ.Vγ := rfl

/-- Reaction type of `γ.toCRN`. -/
@[simp, grind =]
theorem toCRN_E {Γ : CRN.{u}} (γ : Γ.Subnetwork) : γ.toCRN.E = ↑γ.Eγ := rfl

/-- Entrywise stoichiometry matrix of `γ.toCRN` restricts `Γ.stoichMatrix`. -/
@[simp, grind =]
theorem toCRN_stoichMatrix_apply {Γ : CRN.{u}} (γ : Γ.Subnetwork) (v : ↑γ.Vγ) (e : ↑γ.Eγ) :
    γ.toCRN.stoichMatrix v e = Γ.stoichMatrix v.1 e.1 := rfl

/-- Matrix identity for the stoichiometry matrix of `γ.toCRN`. -/
theorem toCRN_stoichMatrix {Γ : CRN.{u}} (γ : Γ.Subnetwork) :
    γ.toCRN.stoichMatrix = fun v e ↦ Γ.stoichMatrix v.1 e.1 := rfl

/-- Output-completeness: $s(e)(v) = 0$ for all $e \notin E_\gamma$ and $v \in V_\gamma$. -/
def IsOutputComplete {Γ : CRN.{u}} (γ : Γ.Subnetwork) : Prop :=
  ∀ e : Γ.E, e ∉ γ.Eγ → ∀ v ∈ γ.Vγ, Γ.s (some e) v = 0

/-- Unfolding characterization of `CRN.Subnetwork.IsOutputComplete`. -/
theorem isOutputComplete_def {Γ : CRN.{u}} (γ : Γ.Subnetwork) :
    γ.IsOutputComplete = ∀ e : Γ.E, e ∉ γ.Eγ → ∀ v ∈ γ.Vγ, Γ.s (some e) v = 0 := rfl

/-- Logical equivalence characterizing `CRN.Subnetwork.IsOutputComplete`. -/
@[simp, grind =]
theorem isOutputComplete_iff {Γ : CRN.{u}} (γ : Γ.Subnetwork) :
    γ.IsOutputComplete ↔ ∀ e : Γ.E, e ∉ γ.Eγ → ∀ v ∈ γ.Vγ, Γ.s (some e) v = 0 := Iff.rfl

/-- Under output-completeness, $S_{v, e} = t(e)(v)$ for $v \in V_\gamma$ and $e \notin E_\gamma$. -/
theorem stoichMatrix_eq_t_of_isOutputComplete {Γ : CRN.{u}} {γ : Γ.Subnetwork}
    (hγ : γ.IsOutputComplete) {e : Γ.E} (he : e ∉ γ.Eγ) {v : Γ.V} (hv : v ∈ γ.Vγ) :
    Γ.stoichMatrix v e = Γ.t (some e) v := by
  rw [CRN.stoichMatrix_apply, hγ e he v hv, sub_zero]

end Subnetwork
end CRN

/-- Internal 1-chain space $C_1^{\mathrm{int}} = \mathbb{R}^{E_\gamma}$. -/
abbrev C₁int (Γ : CRN.{u}) (γ : Γ.Subnetwork) : Type u := EuclideanSpace ℝ ↑γ.Eγ

/-- External 1-chain space $C_1^{\mathrm{ext}} = \mathbb{R}^{E \setminus E_\gamma}$. -/
abbrev C₁ext (Γ : CRN.{u}) (γ : Γ.Subnetwork) : Type u := EuclideanSpace ℝ ↑γ.Eγᶜ

/-- Internal 0-chain space $C_0^{\mathrm{int}} = \mathbb{R}^{V_\gamma}$. -/
abbrev C₀int (Γ : CRN.{u}) (γ : Γ.Subnetwork) : Type u := EuclideanSpace ℝ ↑γ.Vγ

/-- External 0-chain space $C_0^{\mathrm{ext}} = \mathbb{R}^{V \setminus V_\gamma}$. -/
abbrev C₀ext (Γ : CRN.{u}) (γ : Γ.Subnetwork) : Type u := EuclideanSpace ℝ ↑γ.Vγᶜ

/-- Splitting equivalence $(α \to \mathbb{R}) \simeq_{\mathbb{R}} \mathbb{R}^s \times
\mathbb{R}^{s^\complement}$ into `EuclideanSpace` blocks. -/
noncomputable def subsetSplitEuclideanEquiv (α : Type u) (s : Set α) :
    (α → ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ ↑s × EuclideanSpace ℝ ↑sᶜ) where
  toFun f := (WithLp.toLp 2 fun x : ↑s ↦ f x.1, WithLp.toLp 2 fun x : ↑sᶜ ↦ f x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p a :=
    have := Classical.propDecidable
    if ha : a ∈ s then p.1.ofLp ⟨a, ha⟩ else p.2.ofLp ⟨a, ha⟩
  left_inv f := by classical ext a; dsimp only; split_ifs <;> rfl
  right_inv p := by
    classical rcases p with ⟨p₁, p₂⟩
    refine Prod.ext (by ext ⟨a, ha⟩; dsimp only; split_ifs; rfl) ?_
    ext ⟨a, ha⟩; dsimp only; split_ifs with h
    · exact absurd h ha
    · rfl

/-- First coordinate of `subsetSplitEuclideanEquiv`. -/
@[simp, grind =]
theorem subsetSplitEuclideanEquiv_fst_apply (α : Type u) (s : Set α) (f : α → ℝ) (x : ↑s) :
    (subsetSplitEuclideanEquiv α s f).1.ofLp x = f x.1 := rfl

/-- Second coordinate of `subsetSplitEuclideanEquiv`. -/
@[simp, grind =]
theorem subsetSplitEuclideanEquiv_snd_apply (α : Type u) (s : Set α) (f : α → ℝ) (x : ↑sᶜ) :
    (subsetSplitEuclideanEquiv α s f).2.ofLp x = f x.1 := rfl

/-- Evaluation of `(subsetSplitEuclideanEquiv α s).symm` inside `s`. -/
theorem subsetSplitEuclideanEquiv_symm_apply_of_mem (α : Type u) (s : Set α)
    (p : EuclideanSpace ℝ ↑s × EuclideanSpace ℝ ↑sᶜ) {a : α} (ha : a ∈ s) :
    (subsetSplitEuclideanEquiv α s).symm p a = p.1.ofLp ⟨a, ha⟩ := by
  let inst := Classical.propDecidable
  change @dite ℝ (a ∈ s) (inst (a ∈ s)) (fun h ↦ p.1.ofLp ⟨a, h⟩)
    (fun h ↦ p.2.ofLp ⟨a, h⟩) = p.1.ofLp ⟨a, ha⟩
  cases inst (a ∈ s) with | isTrue _ => rfl | isFalse h => exact absurd ha h

/-- Evaluation of `(subsetSplitEuclideanEquiv α s).symm` outside `s`. -/
theorem subsetSplitEuclideanEquiv_symm_apply_of_notMem (α : Type u) (s : Set α)
    (p : EuclideanSpace ℝ ↑s × EuclideanSpace ℝ ↑sᶜ) {a : α} (ha : a ∉ s) :
    (subsetSplitEuclideanEquiv α s).symm p a = p.2.ofLp ⟨a, ha⟩ := by
  let inst := Classical.propDecidable
  change @dite ℝ (a ∈ s) (inst (a ∈ s)) (fun h ↦ p.1.ofLp ⟨a, h⟩)
    (fun h ↦ p.2.ofLp ⟨a, h⟩) = p.2.ofLp ⟨a, ha⟩
  cases inst (a ∈ s) with | isFalse _ => rfl | isTrue h => exact absurd h ha

/-- Canonical splitting
$C_0(\Gamma) \simeq_{\mathbb{R}} C_0^{\mathrm{int}} \times C_0^{\mathrm{ext}}$. -/
noncomputable abbrev chain0SplitEquiv (Γ : CRN.{u}) (γ : Γ.Subnetwork) :
    (Γ.V → ℝ) ≃ₗ[ℝ] (C₀int Γ γ × C₀ext Γ γ) := subsetSplitEuclideanEquiv Γ.V γ.Vγ

/-- Canonical splitting
$(E \to \mathbb{R}) \simeq_{\mathbb{R}} C_1^{\mathrm{int}} \times C_1^{\mathrm{ext}}$. -/
noncomputable abbrev chain1FunSplitEquiv (Γ : CRN.{u}) (γ : Γ.Subnetwork) :
    (Γ.E → ℝ) ≃ₗ[ℝ] (C₁int Γ γ × C₁ext Γ γ) := subsetSplitEuclideanEquiv Γ.E γ.Eγ

/-- Canonical splitting
$C_1(\Gamma) \simeq_{\mathbb{R}} C_1^{\mathrm{int}} \times C_1^{\mathrm{ext}}$. -/
noncomputable def chain1SplitEquiv (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    (Γ.E →₀ ℝ) ≃ₗ[ℝ] (C₁int Γ γ × C₁ext Γ γ) :=
  Γ.chain1EquivFun.trans (chain1FunSplitEquiv Γ γ)

/-- Unfolding identity for `chain1SplitEquiv`. -/
theorem chain1SplitEquiv_apply (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) (c : Γ.E →₀ ℝ) :
    chain1SplitEquiv Γ γ c = chain1FunSplitEquiv Γ γ (Γ.chain1EquivFun c) := rfl

/-- Euclidean block linear map induced by restricting `Γ.stoichMatrix` to `sV × sE`. -/
noncomputable def subnetworkBlockLinAux (Γ : CRN.{u}) [Fintype Γ.E] (sV : Set Γ.V)
    (sE : Set Γ.E) : EuclideanSpace ℝ ↑sE →ₗ[ℝ] EuclideanSpace ℝ ↑sV :=
  have := Classical.propDecidable
  { toFun := fun x ↦ WithLp.toLp 2 fun v : ↑sV ↦ ∑ e : ↑sE, Γ.stoichMatrix v.1 e.1 * x.ofLp e
    map_add' := fun x y ↦ by ext v; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun r x ↦ by
      ext v
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- Coordinatewise sum formula for `subnetworkBlockLinAux`. -/
theorem subnetworkBlockLinAux_apply_sum (Γ : CRN.{u}) [Fintype Γ.E] (sV : Set Γ.V) (sE : Set Γ.E)
    [inst : Fintype ↑sE] (x : EuclideanSpace ℝ ↑sE) (v : ↑sV) :
    (subnetworkBlockLinAux Γ sV sE x).ofLp v = ∑ e : ↑sE, Γ.stoichMatrix v.1 e.1 * x.ofLp e := by
  let inst₀ : Fintype ↑sE := @Subtype.fintype _ (· ∈ sE) (Classical.decPred _) ‹Fintype Γ.E›
  have hinst : inst₀ = inst := Subsingleton.elim _ _
  change @Finset.sum ↑sE ℝ _ (@Finset.univ ↑sE inst₀)
      (fun e ↦ Γ.stoichMatrix v.1 e.1 * x.ofLp e) =
    @Finset.sum ↑sE ℝ _ (@Finset.univ ↑sE inst) (fun e ↦ Γ.stoichMatrix v.1 e.1 * x.ofLp e)
  rw [hinst]

/-- Internal-to-internal stoichiometric block $a_{11}$. -/
noncomputable def subnetworkBlock₁₁ (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    C₁int Γ γ →ₗ[ℝ] C₀int Γ γ := subnetworkBlockLinAux Γ γ.Vγ γ.Eγ

/-- External-to-internal stoichiometric block $a_{12}$. -/
noncomputable def subnetworkBlock₁₂ (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    C₁ext Γ γ →ₗ[ℝ] C₀int Γ γ := subnetworkBlockLinAux Γ γ.Vγ γ.Eγᶜ

/-- Internal-to-external stoichiometric block $a_{21}$. -/
noncomputable def subnetworkBlock₂₁ (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    C₁int Γ γ →ₗ[ℝ] C₀ext Γ γ := subnetworkBlockLinAux Γ γ.Vγᶜ γ.Eγ

/-- External-to-external stoichiometric block $a_{22}$. -/
noncomputable def subnetworkBlock₂₂ (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    C₁ext Γ γ →ₗ[ℝ] C₀ext Γ γ := subnetworkBlockLinAux Γ γ.Vγᶜ γ.Eγᶜ

/-- Coordinatewise sum formula for `subnetworkBlock₁₁`. -/
theorem subnetworkBlock₁₁_apply_sum (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork)
    [Fintype ↑γ.Eγ] (x : C₁int Γ γ) (v : ↑γ.Vγ) :
    (subnetworkBlock₁₁ Γ γ x).ofLp v = ∑ e : ↑γ.Eγ, Γ.stoichMatrix v.1 e.1 * x.ofLp e :=
  subnetworkBlockLinAux_apply_sum Γ γ.Vγ γ.Eγ x v

/-- Coordinatewise sum formula for `subnetworkBlock₁₂`. -/
theorem subnetworkBlock₁₂_apply_sum (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork)
    [Fintype ↑γ.Eγᶜ] (x : C₁ext Γ γ) (v : ↑γ.Vγ) :
    (subnetworkBlock₁₂ Γ γ x).ofLp v = ∑ e : ↑γ.Eγᶜ, Γ.stoichMatrix v.1 e.1 * x.ofLp e :=
  subnetworkBlockLinAux_apply_sum Γ γ.Vγ γ.Eγᶜ x v

/-- Coordinatewise sum formula for `subnetworkBlock₂₁`. -/
theorem subnetworkBlock₂₁_apply_sum (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork)
    [Fintype ↑γ.Eγ] (x : C₁int Γ γ) (v : ↑γ.Vγᶜ) :
    (subnetworkBlock₂₁ Γ γ x).ofLp v = ∑ e : ↑γ.Eγ, Γ.stoichMatrix v.1 e.1 * x.ofLp e :=
  subnetworkBlockLinAux_apply_sum Γ γ.Vγᶜ γ.Eγ x v

/-- Coordinatewise sum formula for `subnetworkBlock₂₂`. -/
theorem subnetworkBlock₂₂_apply_sum (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork)
    [Fintype ↑γ.Eγᶜ] (x : C₁ext Γ γ) (v : ↑γ.Vγᶜ) :
    (subnetworkBlock₂₂ Γ γ x).ofLp v = ∑ e : ↑γ.Eγᶜ, Γ.stoichMatrix v.1 e.1 * x.ofLp e :=
  subnetworkBlockLinAux_apply_sum Γ γ.Vγᶜ γ.Eγᶜ x v

/-- `Γ.stoichFunLin` intertwines with `blockLin` across the internal/external splittings. -/
theorem chain0SplitEquiv_comp_stoichFunLin (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    (chain0SplitEquiv Γ γ).toLinearMap ∘ₗ Γ.stoichFunLin =
      blockLin (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
          (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) ∘ₗ
        (chain1FunSplitEquiv Γ γ).toLinearMap := by
  classical
  have hsum : ∀ v : Γ.V, ∀ r : Γ.E → ℝ, ∑ e : Γ.E, Γ.stoichMatrix v e * r e =
      (∑ e : ↑γ.Eγ, Γ.stoichMatrix v e.1 * r e.1) +
        (∑ e : ↑γ.Eγᶜ, Γ.stoichMatrix v e.1 * r e.1) := fun v r ↦ by
    have h := (Equiv.Set.sumCompl γ.Eγ).sum_comp fun e ↦ Γ.stoichMatrix v e * r e
    rw [Fintype.sum_sum_type] at h; exact h.symm
  refine LinearMap.ext fun r ↦ Prod.ext (by
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, subsetSplitEuclideanEquiv_fst_apply,
      CRN.stoichFunLin_apply, blockLin_apply, WithLp.ofLp_add, Pi.add_apply,
      subnetworkBlock₁₁_apply_sum, subnetworkBlock₁₂_apply_sum,
      subsetSplitEuclideanEquiv_snd_apply]
    exact hsum v.1 r) (by
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, subsetSplitEuclideanEquiv_snd_apply,
      CRN.stoichFunLin_apply, blockLin_apply, WithLp.ofLp_add, Pi.add_apply,
      subnetworkBlock₂₁_apply_sum, subnetworkBlock₂₂_apply_sum,
      subsetSplitEuclideanEquiv_fst_apply]
    exact hsum v.1 r)

/-- `Γ.stoichLin` intertwines with `blockLin` across `chain1SplitEquiv` and `chain0SplitEquiv`. -/
theorem chain0SplitEquiv_comp_stoichLin (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    (chain0SplitEquiv Γ γ).toLinearMap ∘ₗ Γ.stoichLin =
      blockLin (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
          (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) ∘ₗ
        (chain1SplitEquiv Γ γ).toLinearMap := by
  rw [← CRN.stoichFunLin_comp_chain1EquivFun, ← LinearMap.comp_assoc,
    chain0SplitEquiv_comp_stoichFunLin]; rfl

/-- Isomorphism in `Arrow (ModuleCat.{u} ℝ)` identifying `stoichArrowFunctor.obj Γ` with the
$2 \times 2$ internal/external block arrow. -/
noncomputable def stoichArrowIsoBlockArrow (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    stoichArrowFunctor.obj Γ ≅
      arrowOfLin (blockLin (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
        (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ)) :=
  Arrow.isoMk (chain1SplitEquiv Γ γ).toModuleIso (chain0SplitEquiv Γ γ).toModuleIso
    (by apply ModuleCat.hom_ext; exact (chain0SplitEquiv_comp_stoichLin Γ γ).symm)

/-- Isomorphism in `Arrow (ModuleCat.{u} ℝ)` identifying `arrowOfLin (subnetworkBlock₁₁ Γ γ)` with
`stoichArrowFunctor.obj γ.toCRN`. -/
noncomputable def subnetworkBlock₁₁ArrowIso (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    arrowOfLin (subnetworkBlock₁₁ Γ γ) ≅ stoichArrowFunctor.obj γ.toCRN := by
  classical
  let _ : Fintype γ.toCRN.E := Subtype.fintype _
  exact Arrow.isoMk
    ((WithLp.linearEquiv 2 ℝ (↑γ.Eγ → ℝ)).trans γ.toCRN.chain1EquivFun.symm).toModuleIso
    (WithLp.linearEquiv 2 ℝ (↑γ.Vγ → ℝ)).toModuleIso
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (x : C₁int Γ γ) ↦ funext fun (v : ↑γ.Vγ) ↦ ?_
      have h1 := congrFun (CRN.stoichLin_chain1EquivFun_symm γ.toCRN x.ofLp) v
      change γ.toCRN.stoichLin (γ.toCRN.chain1EquivFun.symm x.ofLp) v =
        (subnetworkBlock₁₁ Γ γ x).ofLp v
      rw [h1, subnetworkBlock₁₁_apply_sum]
      exact Finset.sum_equiv (Equiv.refl ↑γ.Eγ)
        (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩) (fun _ _ ↦ rfl))

/-- Canonical linear equivalence identifying $\ker(a_{11})$ with $H_1(\gamma) = \ker S_\gamma$. -/
noncomputable def kerSubnetworkBlock₁₁Equiv (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≃ₗ[ℝ] LinearMap.ker γ.toCRN.stoichLin :=
  (arrowH1Functor.mapIso (subnetworkBlock₁₁ArrowIso Γ γ)).toLinearEquiv

/-- Canonical linear equivalence identifying $\mathrm{coker}(a_{11})$ with
$\mathrm{coker}\,S_\gamma$. -/
noncomputable def cokerSubnetworkBlock₁₁Equiv (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    (C₀int Γ γ ⧸ LinearMap.range (subnetworkBlock₁₁ Γ γ)) ≃ₗ[ℝ]
      ((↑γ.Vγ → ℝ) ⧸ LinearMap.range γ.toCRN.stoichLin) :=
  (arrowH0Functor.mapIso (subnetworkBlock₁₁ArrowIso Γ γ)).toLinearEquiv

/-! ### 2. Reduction Morphisms -/

namespace CRN

/-- A CRN morphism $\varphi : \Gamma \to \Gamma'$ is a reduction morphism associated to $\gamma$
along an external species embedding $\mathrm{incl} : V' \hookrightarrow V$ disjoint from
$V_\gamma$. -/
structure IsReductionMorphism {Γ Γ' : CRN.{u}} (γ : Γ.Subnetwork) (φ : Γ ⟶ Γ')
    (incl : Γ'.V ↪ Γ.V) : Prop where
  /-- Every species of $\Gamma'$ embeds outside $V_\gamma$. -/
  incl_notMem : ∀ v' : Γ'.V, incl v' ∉ γ.Vγ
  /-- Every internal reaction $e \in E_\gamma$ has stoichiometrically degenerate image. -/
  degenerate_on_int : ∀ e ∈ γ.Eγ, φ.φ₀ (Γ.s (some e)) = φ.φ₀ (Γ.t (some e))
  /-- $\varphi_1$ maps $E \setminus E_\gamma$ bijectively onto an external reaction subset
  $E'_{\mathrm{ext}} \subseteq E'$ disjoint from $\varphi_1(E_\gamma)$, while every edge in
  $E' \setminus E'_{\mathrm{ext}}$ is the image of some internal reaction in $E_\gamma$ (hence has
  $s' = t'$ by `degenerate_on_int`). -/
  bijOn_ext : ∃ (E'ext : Set Γ'.E) (eqv : ↑γ.Eγᶜ ≃ ↑E'ext),
    (∀ e : ↑γ.Eγᶜ, φ.φ₁.toFun (some e.1) = some (eqv e).1) ∧
    (∀ e ∈ γ.Eγ, ∀ e' ∈ E'ext, φ.φ₁.toFun (some e) ≠ some e') ∧
    (∀ e' : Γ'.E, e' ∉ E'ext → ∃ e ∈ γ.Eγ, φ.φ₁.toFun (some e) = some e')
  /-- $\varphi_0$ fixes species vectors supported outside $V_\gamma$ along `incl`. -/
  id_on_ext : ∀ x : Γ.V → ℝ, (∀ v ∈ γ.Vγ, x v = 0) → ∀ v' : Γ'.V, φ.φ₀ x v' = x (incl v')

/-- Under `IsReductionMorphism`, every $e \in E_\gamma$ maps to an edge with zero net
stoichiometry. -/
theorem IsReductionMorphism.pointedStoich_eq_zero_of_mem {Γ Γ' : CRN.{u}} {γ : Γ.Subnetwork}
    {φ : Γ ⟶ Γ'} {incl : Γ'.V ↪ Γ.V} (hφ : IsReductionMorphism γ φ incl) {e : Γ.E}
    (he : e ∈ γ.Eγ) : Γ'.pointedStoich (φ.φ₁.toFun (some e)) = 0 := by
  rw [← φ.comm_pointedStoich, CRN.pointedStoich_def, map_sub, hφ.degenerate_on_int e he, sub_self]

/-- Under `IsReductionMorphism`, any edge in $\Gamma'$ lying in the image of $E_\gamma$ has
$s' = t'$. -/
theorem IsReductionMorphism.s_eq_t_of_image_int {Γ Γ' : CRN.{u}} {γ : Γ.Subnetwork}
    {φ : Γ ⟶ Γ'} {incl : Γ'.V ↪ Γ.V} (hφ : IsReductionMorphism γ φ incl) {e : Γ.E}
    (he : e ∈ γ.Eγ) {e' : Γ'.E} (he' : φ.φ₁.toFun (some e) = some e') :
    Γ'.s (some e') = Γ'.t (some e') := by
  rw [← he', ← φ.comm_s (some e), hφ.degenerate_on_int e he, φ.comm_t (some e)]

/-- Output-complete reduction morphisms preserve $s(e)$ along `incl` for $e \notin E_\gamma$. -/
theorem IsReductionMorphism.map_s_of_isOutputComplete {Γ Γ' : CRN.{u}} {γ : Γ.Subnetwork}
    {φ : Γ ⟶ Γ'} {incl : Γ'.V ↪ Γ.V} (hφ : IsReductionMorphism γ φ incl)
    (hγ : γ.IsOutputComplete) {e : Γ.E} (he : e ∉ γ.Eγ) (v' : Γ'.V) :
    φ.φ₀ (Γ.s (some e)) v' = Γ.s (some e) (incl v') := hφ.id_on_ext (Γ.s (some e)) (hγ e he) v'

/-- A stoichiometric reduction morphism from $\Gamma$ (relative to $\gamma$) to $\Gamma'$,
intertwining net stoichiometry $t - s$ and collapsing internal reactions in $E_\gamma$ to `none`. -/
structure StoichReductionMorphism {Γ : CRN.{u}} (γ : Γ.Subnetwork) (Γ' : CRN.{u}) : Type u where
  /-- Species-space linear map $\varphi_0 : \mathbb{R}^V \to \mathbb{R}^{V'}$. -/
  φ₀ : (Γ.V → ℝ) →ₗ[ℝ] (Γ'.V → ℝ)
  /-- Pointed reaction map $\varphi_1 : E_* \to E'_*$. -/
  φ₁ : Γ.pointedEdges ⟶ Γ'.pointedEdges
  /-- Embedding identifying species of $\Gamma'$ with external species of $\Gamma$. -/
  incl : Γ'.V ↪ Γ.V
  /-- Reduced species lie outside $V_\gamma$. -/
  incl_notMem : ∀ v' : Γ'.V, incl v' ∉ γ.Vγ
  /-- Commutativity with pointed net stoichiometry $t - s$. -/
  comm_pointedStoich : ∀ e : Option Γ.E, φ₀ (Γ.pointedStoich e) = Γ'.pointedStoich (φ₁.toFun e)
  /-- Every internal reaction $e \in E_\gamma$ is sent to `none`. -/
  map_int_eq_none : ∀ e ∈ γ.Eγ, φ₁.toFun (some e) = none
  /-- Bijection between external reactions $E \setminus E_\gamma$ and reactions of $\Gamma'$. -/
  extEquiv : ↑γ.Eγᶜ ≃ Γ'.E
  /-- Action of $\varphi_1$ on external reactions agrees with `extEquiv`. -/
  map_ext_eq_some : ∀ e : ↑γ.Eγᶜ, φ₁.toFun (some e.1) = some (extEquiv e)
  /-- $\varphi_0$ fixes species vectors supported outside $V_\gamma$ along `incl`. -/
  id_on_ext : ∀ x : Γ.V → ℝ, (∀ v ∈ γ.Vγ, x v = 0) → ∀ v' : Γ'.V, φ₀ x v' = x (incl v')

namespace StoichReductionMorphism

/-- Stoichiometric reduction morphisms equate $\varphi_0(s(e))$ and $\varphi_0(t(e))$ on
$E_\gamma$. -/
theorem map_s_eq_map_t_of_mem {Γ Γ' : CRN.{u}} {γ : Γ.Subnetwork}
    (ψ : StoichReductionMorphism γ Γ') {e : Γ.E} (he : e ∈ γ.Eγ) :
    ψ.φ₀ (Γ.s (some e)) = ψ.φ₀ (Γ.t (some e)) := by
  have h := ψ.comm_pointedStoich (some e)
  rw [ψ.map_int_eq_none e he, CRN.pointedStoich_none, CRN.pointedStoich_def, map_sub] at h
  exact (sub_eq_zero.mp h).symm

/-- Every stoichiometric reduction morphism intertwines $S_\Gamma$ and $S_{\Gamma'}$. -/
theorem stoichLin_comm {Γ Γ' : CRN.{u}} {γ : Γ.Subnetwork} (ψ : StoichReductionMorphism γ Γ') :
    ψ.φ₀ ∘ₗ Γ.stoichLin = Γ'.stoichLin ∘ₗ pointedPushforward ψ.φ₁ := by
  let f₁ : (⟨Option Γ.E, none⟩ : Pointed.{u}) ⟶ ⟨Option Γ'.E, none⟩ := ψ.φ₁
  change ψ.φ₀ ∘ₗ Γ.stoichLin = Γ'.stoichLin ∘ₗ pointedPushforward f₁
  refine Finsupp.lhom_ext fun a c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, CRN.stoichLin_single, map_smul,
    ψ.comm_pointedStoich (some a), pointedPushforward_single]
  change c • Γ'.pointedStoich (f₁.toFun (some a)) =
    Γ'.stoichLin ((f₁.toFun (some a)).elim 0 fun b ↦ Finsupp.single b c)
  cases f₁.toFun (some a) <;> simp

/-- Morphism `stoichArrowFunctor.obj Γ ⟶ stoichArrowFunctor.obj Γ'` from a
`StoichReductionMorphism`. -/
noncomputable def toStoichArrowHom {Γ Γ' : CRN.{u}} {γ : Γ.Subnetwork}
    (ψ : StoichReductionMorphism γ Γ') : stoichArrowFunctor.obj Γ ⟶ stoichArrowFunctor.obj Γ' :=
  Arrow.homMk (ModuleCat.ofHom (pointedPushforward ψ.φ₁)) (ModuleCat.ofHom ψ.φ₀)
    (ModuleCat.hom_ext ψ.stoichLin_comm.symm)

end StoichReductionMorphism
end CRN

end Papers.arxiv_2604_04919
