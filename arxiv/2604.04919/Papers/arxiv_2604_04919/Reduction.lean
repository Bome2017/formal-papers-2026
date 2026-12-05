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

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2604_04919.Subnetwork
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
# Buffering Index, Schur-Reduced Networks, and Categorical Schur Decomposition

This file formalizes the buffering index $\lambda(\gamma)$, the Schur-reduced chemical reaction
network associated to a subnetwork $\gamma$, the repaired categorical Schur decomposition and
Hirono homology reduction theorems under block compatibility, and the exact characterizations of
$\lambda(\gamma) = 0$ when $a_{11}$ is surjective in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_04919.supportedKer`, `Papers.arxiv_2604_04919.mem_supportedKer`,
  `Papers.arxiv_2604_04919.stoichTransposeLin`,
  `Papers.arxiv_2604_04919.stoichTransposeLin_apply`,
  `Papers.arxiv_2604_04919.finrank_ker_stoichTransposeLin_eq_finrank_coker`,
  `Papers.arxiv_2604_04919.speciesRestrictLin`, `Papers.arxiv_2604_04919.projectedCoker`,
  `Papers.arxiv_2604_04919.projectedCoker_eq_bot_of_surjective`,
  `Papers.arxiv_2604_04919.bufferingIndex`, `Papers.arxiv_2604_04919.bufferingIndex_def`:
  supported steady states, transpose stoichiometry, projected cokernel, and the buffering index.
- `Papers.arxiv_2604_04919.subnetworkMoorePenroseInverse`,
  `Papers.arxiv_2604_04919.subnetworkSchurComplement`,
  `Papers.arxiv_2604_04919.schurReducedMatrixEntry`,
  `Papers.arxiv_2604_04919.schurReducedCRN`,
  `Papers.arxiv_2604_04919.stoichArrowIsoSchurReducedCRN`,
  `Papers.arxiv_2604_04919.schurReductionSpeciesMap`,
  `Papers.arxiv_2604_04919.schurStoichReductionMorphism`,
  `Papers.arxiv_2604_04919.catSchur_decomposition`,
  `Papers.arxiv_2604_04919.hirono_homology_reduction`: Moore–Penrose Schur complement,
  Schur-reduced CRN, stoichiometric reduction morphism, categorical Schur decomposition, and
  homology reduction under block compatibility.
- `Papers.arxiv_2604_04919.supportedKerEquivInfKer`,
  `Papers.arxiv_2604_04919.bufferingIndex_eq_zero_iff_of_surjective_block₁₁`,
  `Papers.arxiv_2604_04919.bufferingIndex_eq_zero_iff_ker_le_of_projectedCoker_eq_bot`,
  `Papers.arxiv_2604_04919.bufferingIndex_eq_zero_iff_ker_le_of_surjective`,
  `Papers.arxiv_2604_04919.catSchur_of_surjective_of_bufferingIndex_eq_zero`,
  `Papers.arxiv_2604_04919.hirono_homology_reduction_of_surjective_of_bufferingIndex_eq_zero`:
  characterizations of $\lambda(\gamma) = 0$ under surjectivity of $a_{11}$ (equating
  $\lambda(\gamma) = 0$ with $\ker(a_{11}) \le \ker(a_{21})$ and
  $P_\gamma(\ker S_\Gamma^{\mathsf{T}}) = 0$), together with categorical Schur decomposition and
  Hirono homology reduction requiring only `Surjective (subnetworkBlock₁₁ Γ γ)` and
  $\lambda(\gamma) = 0$ (without assuming surjectivity of $S_\Gamma$).

## Source correspondence

- Chapter 4, lines 508–649 (`cat_crn.tex`, `arXiv:2604.04919v1`): `bufferingIndex`,
  `schurReducedCRN`, `catSchur_decomposition`, `hirono_homology_reduction`,
  `bufferingIndex_eq_zero_iff_of_surjective_block₁₁`, and
  `bufferingIndex_eq_zero_iff_ker_le_of_surjective`.

## Formalization notes

See `Papers/arxiv_2604_04919/BufferingCounterexample.lean` and `Papers/arxiv_2604_04919/README.md`
(`## Formalization Notes`) for the monomolecular counterexample (`arXiv:2604.04919v1`, lines
508–522, 643–649) showing that output-completeness and $\lambda(\gamma) = 0$ alone do not imply
block compatibility, categorical Schur decomposition, or homology quotient isomorphisms.
-/

@[expose] public section

namespace Papers.arxiv_2604_04919

open CategoryTheory

universe u

/-! ### 1. Buffering Index $\lambda(\gamma)$ and Cokernel Dimension -/

/-- Submodule $(\ker S)_{\mathrm{supp}\,\gamma} \le \mathbb{R}^E$ of steady states supported in
$E_\gamma$. -/
def supportedKer (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) : Submodule ℝ (Γ.E → ℝ) where
  carrier := {r : Γ.E → ℝ | Γ.stoichFunLin r = 0 ∧ ∀ e : Γ.E, e ∉ γ.Eγ → r e = 0}
  add_mem' {r₁ r₂} hr₁ hr₂ :=
    ⟨by rw [map_add, hr₁.1, hr₂.1, add_zero], fun e he ↦ by simp [hr₁.2 e he, hr₂.2 e he]⟩
  zero_mem' := ⟨map_zero _, fun _ _ ↦ rfl⟩
  smul_mem' c {r} hr :=
    ⟨by rw [map_smul, hr.1, smul_zero], fun e he ↦ by simp [hr.2 e he]⟩

/-- Membership characterization for `supportedKer`. -/
@[simp, grind =]
theorem mem_supportedKer (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) (r : Γ.E → ℝ) :
    r ∈ supportedKer Γ γ ↔ Γ.stoichFunLin r = 0 ∧ ∀ e : Γ.E, e ∉ γ.Eγ → r e = 0 := Iff.rfl

/-- Transpose stoichiometric map
$S_\Gamma^{\mathsf{T}} : \mathbb{R}^V \to_{\mathbb{R}} \mathbb{R}^E$. -/
def stoichTransposeLin (Γ : CRN.{u}) [Fintype Γ.V] : (Γ.V → ℝ) →ₗ[ℝ] (Γ.E → ℝ) where
  toFun y e := ∑ v : Γ.V, Γ.stoichMatrix v e * y v
  map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation of `stoichTransposeLin` at reaction $e \in E$. -/
@[simp, grind =]
theorem stoichTransposeLin_apply (Γ : CRN.{u}) [Fintype Γ.V] (y : Γ.V → ℝ) (e : Γ.E) :
    stoichTransposeLin Γ y e = ∑ v : Γ.V, Γ.stoichMatrix v e * y v := rfl

/-- `stoichTransposeLin Γ` equals multiplication by the transpose matrix
`Γ.stoichMatrix.transpose`. -/
theorem stoichTransposeLin_eq_mulVecLin_transpose (Γ : CRN.{u}) [Fintype Γ.V] :
    stoichTransposeLin Γ = Matrix.mulVecLin Γ.stoichMatrix.transpose :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ rfl

/-- The ranges of `Γ.stoichFunLin` and `Γ.stoichLin` coincide when `Γ.E` is finite. -/
theorem range_stoichFunLin_eq_range_stoichLin (Γ : CRN.{u}) [Fintype Γ.E] :
    LinearMap.range Γ.stoichFunLin = LinearMap.range Γ.stoichLin := by
  rw [← CRN.stoichFunLin_comp_chain1EquivFun, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr Γ.chain1EquivFun.surjective, Submodule.map_top]

/-- Dimension identity
$\dim(\ker S_\Gamma^{\mathsf{T}}) = \dim(\mathrm{coker}\,S_\Gamma)$. -/
theorem finrank_ker_stoichTransposeLin_eq_finrank_coker (Γ : CRN.{u}) [Fintype Γ.V]
    [Fintype Γ.E] :
    Module.finrank ℝ (LinearMap.ker (stoichTransposeLin Γ)) =
      Module.finrank ℝ ((Γ.V → ℝ) ⧸ LinearMap.range Γ.stoichFunLin) := by
  have hrank :
      Module.finrank ℝ (LinearMap.range (stoichTransposeLin Γ)) =
        Module.finrank ℝ (LinearMap.range Γ.stoichFunLin) := by
    rw [stoichTransposeLin_eq_mulVecLin_transpose, CRN.stoichFunLin_def]
    exact Matrix.rank_transpose Γ.stoichMatrix
  have h1 := LinearMap.finrank_range_add_finrank_ker (stoichTransposeLin Γ)
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range Γ.stoichFunLin)
  omega

/-- Coordinate restriction linear map
$P_\gamma : \mathbb{R}^V \to_{\mathbb{R}} \mathbb{R}^{V_\gamma}$. -/
def speciesRestrictLin (Γ : CRN.{u}) (γ : Γ.Subnetwork) : (Γ.V → ℝ) →ₗ[ℝ] (↑γ.Vγ → ℝ) :=
  { toFun := fun y v ↦ y v.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `speciesRestrictLin` at an internal species $v \in V_\gamma$. -/
@[simp, grind =]
theorem speciesRestrictLin_apply (Γ : CRN.{u}) (γ : Γ.Subnetwork) (y : Γ.V → ℝ) (v : ↑γ.Vγ) :
    speciesRestrictLin Γ γ y v = y v.1 := rfl

/-- Projected conserved-moiety space
$P_\gamma(\ker S_\Gamma^{\mathsf{T}}) \le \mathbb{R}^{V_\gamma}$. -/
def projectedCoker (Γ : CRN.{u}) [Fintype Γ.V] (γ : Γ.Subnetwork) : Submodule ℝ (↑γ.Vγ → ℝ) :=
  Submodule.map (speciesRestrictLin Γ γ) (LinearMap.ker (stoichTransposeLin Γ))

/-- Unfolding characterization of `projectedCoker`. -/
theorem projectedCoker_def (Γ : CRN.{u}) [Fintype Γ.V] (γ : Γ.Subnetwork) :
    projectedCoker Γ γ =
      Submodule.map (speciesRestrictLin Γ γ) (LinearMap.ker (stoichTransposeLin Γ)) := rfl

/-- Membership characterization for `projectedCoker`. -/
@[simp, grind =]
theorem mem_projectedCoker (Γ : CRN.{u}) [Fintype Γ.V] (γ : Γ.Subnetwork) (z : ↑γ.Vγ → ℝ) :
    z ∈ projectedCoker Γ γ ↔
      ∃ y : Γ.V → ℝ, stoichTransposeLin Γ y = 0 ∧ speciesRestrictLin Γ γ y = z := by
  rw [projectedCoker_def, Submodule.mem_map]; simp

/-- Whenever `Γ.stoichFunLin` is surjective, `projectedCoker Γ γ` vanishes. -/
theorem projectedCoker_eq_bot_of_surjective (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) (hS : Function.Surjective Γ.stoichFunLin) : projectedCoker Γ γ = ⊥ := by
  suffices hker : LinearMap.ker (stoichTransposeLin Γ) = ⊥ by
    rw [projectedCoker_def, hker, Submodule.map_bot]
  rw [eq_bot_iff]; intro y hy; rw [LinearMap.mem_ker] at hy; obtain ⟨r, hr⟩ := hS y
  have hdot : ∑ v : Γ.V, y v * y v = 0 := by
    calc ∑ v : Γ.V, y v * y v
        = ∑ v : Γ.V, (∑ e : Γ.E, Γ.stoichMatrix v e * r e) * y v :=
            Finset.sum_congr rfl fun v _ ↦ by rw [← congrFun hr v, CRN.stoichFunLin_apply]
      _ = ∑ v : Γ.V, ∑ e : Γ.E, r e * (Γ.stoichMatrix v e * y v) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ e : Γ.E, r e * (∑ v : Γ.V, Γ.stoichMatrix v e * y v) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ e : Γ.E, r e * 0 :=
            Finset.sum_congr rfl fun e _ ↦ by rw [← stoichTransposeLin_apply, hy, Pi.zero_apply]
      _ = 0 := by simp
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_self_nonneg (y v)).mp hdot
  ext v; exact mul_self_eq_zero.mp (hall v (Finset.mem_univ v))

/-- Buffering index
$\lambda(\gamma) = -|V_\gamma| + |E_\gamma| - \dim(\ker S)_{\mathrm{supp}\,\gamma} +
\dim P_\gamma(\mathrm{coker}\,S)$. -/
noncomputable def bufferingIndex (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork) :
    ℤ :=
  -(Nat.card γ.Vγ : ℤ) + (Nat.card γ.Eγ : ℤ) -
    (Module.finrank ℝ (supportedKer Γ γ) : ℤ) + (Module.finrank ℝ (projectedCoker Γ γ) : ℤ)

/-- Unfolding characterization of `bufferingIndex`. -/
theorem bufferingIndex_def (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork) :
    bufferingIndex Γ γ = -(Nat.card γ.Vγ : ℤ) + (Nat.card γ.Eγ : ℤ) -
      (Module.finrank ℝ (supportedKer Γ γ) : ℤ) + (Module.finrank ℝ (projectedCoker Γ γ) : ℤ) :=
  rfl

/-! ### 2. Schur-Reduced CRN, Categorical Schur Decomposition, and Homology Reduction -/

/-- Moore–Penrose pseudoinverse
$a_{11}^+ : C_0^{\mathrm{int}} \to_{\mathbb{R}} C_1^{\mathrm{int}}$. -/
noncomputable def subnetworkMoorePenroseInverse (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) : C₀int Γ γ →ₗ[ℝ] C₁int Γ γ :=
  have := Classical.propDecidable; (subnetworkBlock₁₁ Γ γ).moorePenroseInverse

/-- `subnetworkMoorePenroseInverse Γ γ` satisfies $a_{11} a_{11}^+ a_{11} = a_{11}$. -/
theorem subnetworkBlock₁₁_comp_moorePenrose_comp_self (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) :
    subnetworkBlock₁₁ Γ γ ∘ₗ subnetworkMoorePenroseInverse Γ γ ∘ₗ subnetworkBlock₁₁ Γ γ =
      subnetworkBlock₁₁ Γ γ := by
  classical exact (subnetworkBlock₁₁ Γ γ).isMoorePenroseInverse_moorePenroseInverse.comp_comp_self

/-- Agreement of `subnetworkMoorePenroseInverse` with `LinearMap.moorePenroseInverse`. -/
theorem subnetworkMoorePenroseInverse_eq (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) [instV : Fintype ↑γ.Vγ] [instE : Fintype ↑γ.Eγ] :
    subnetworkMoorePenroseInverse Γ γ = (subnetworkBlock₁₁ Γ γ).moorePenroseInverse := by
  have hV : (@Subtype.fintype _ (· ∈ γ.Vγ) (Classical.decPred _) ‹Fintype Γ.V›) = instV :=
    Subsingleton.elim _ _
  have hE : (@Subtype.fintype _ (· ∈ γ.Eγ) (Classical.decPred _) ‹Fintype Γ.E›) = instE :=
    Subsingleton.elim _ _
  unfold subnetworkMoorePenroseInverse; cases hV; cases hE; rfl

/-- Moore–Penrose Schur complement $\sigma = a_{22} - a_{21} a_{11}^+ a_{12}$. -/
noncomputable def subnetworkSchurComplement (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) : C₁ext Γ γ →ₗ[ℝ] C₀ext Γ γ :=
  genSchurComplement (subnetworkMoorePenroseInverse Γ γ) (subnetworkBlock₁₂ Γ γ)
    (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ)

/-- Agreement of `subnetworkSchurComplement` with `moorePenroseSchurComplement`. -/
theorem subnetworkSchurComplement_eq_moorePenrose (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) [Fintype ↑γ.Vγ] [Fintype ↑γ.Eγ] :
    subnetworkSchurComplement Γ γ = moorePenroseSchurComplement (subnetworkBlock₁₁ Γ γ)
      (subnetworkBlock₁₂ Γ γ) (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) := by
  rw [subnetworkSchurComplement, subnetworkMoorePenroseInverse_eq]; rfl

/-- Matrix entry $\sigma_{v, e}$ of `subnetworkSchurComplement Γ γ`. -/
noncomputable def schurReducedMatrixEntry (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) (v : ↑γ.Vγᶜ) (e : ↑γ.Eγᶜ) : ℝ :=
  (subnetworkSchurComplement Γ γ (WithLp.toLp 2 (CRN.diracVec (V := ↑γ.Eγᶜ) e))).ofLp v

/-- Unfolding characterization of `schurReducedMatrixEntry`. -/
theorem schurReducedMatrixEntry_def (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) (v : ↑γ.Vγᶜ) (e : ↑γ.Eγᶜ) :
    schurReducedMatrixEntry Γ γ v e =
      (subnetworkSchurComplement Γ γ (WithLp.toLp 2 (CRN.diracVec (V := ↑γ.Eγᶜ) e))).ofLp v :=
  rfl

/-- The Schur-reduced CRN on $(V \setminus V_\gamma, E \setminus E_\gamma)$. -/
noncomputable def schurReducedCRN (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) : CRN.{u} :=
  { V := ↑γ.Vγᶜ, E := ↑γ.Eγᶜ,
    s := fun o v ↦ o.elim 0 fun e ↦ max (-schurReducedMatrixEntry Γ γ v e) 0,
    t := fun o v ↦ o.elim 0 fun e ↦ max (schurReducedMatrixEntry Γ γ v e) 0,
    s_none := rfl, t_none := rfl }

/-- Vertex type of `schurReducedCRN Γ γ`. -/
@[simp, grind =]
theorem schurReducedCRN_V (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork) :
    (schurReducedCRN Γ γ).V = ↑γ.Vγᶜ := rfl

/-- Reaction type of `schurReducedCRN Γ γ`. -/
@[simp, grind =]
theorem schurReducedCRN_E (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork) :
    (schurReducedCRN Γ γ).E = ↑γ.Eγᶜ := rfl

/-- Source map of `schurReducedCRN Γ γ`. -/
@[simp, grind =]
theorem schurReducedCRN_s (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork)
    (o : Option ↑γ.Eγᶜ) (v : ↑γ.Vγᶜ) :
    (schurReducedCRN Γ γ).s o v =
      o.elim 0 fun e ↦ max (-schurReducedMatrixEntry Γ γ v e) 0 := rfl

/-- Target map of `schurReducedCRN Γ γ`. -/
@[simp, grind =]
theorem schurReducedCRN_t (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork)
    (o : Option ↑γ.Eγᶜ) (v : ↑γ.Vγᶜ) :
    (schurReducedCRN Γ γ).t o v =
      o.elim 0 fun e ↦ max (schurReducedMatrixEntry Γ γ v e) 0 := rfl

/-- The stoichiometry matrix of `schurReducedCRN Γ γ` equals `schurReducedMatrixEntry Γ γ`. -/
theorem schurReducedCRN_stoichMatrix_apply (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) (v : (schurReducedCRN Γ γ).V) (e : (schurReducedCRN Γ γ).E) :
    (schurReducedCRN Γ γ).stoichMatrix v e = schurReducedMatrixEntry Γ γ v e := by
  change max (schurReducedMatrixEntry Γ γ v e) 0 -
    max (-schurReducedMatrixEntry Γ γ v e) 0 = schurReducedMatrixEntry Γ γ v e
  rcases le_total 0 (schurReducedMatrixEntry Γ γ v e) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- `(schurReducedCRN Γ γ).stoichLin` intertwines with `subnetworkSchurComplement Γ γ`. -/
theorem toLp_comp_schurReducedCRN_stoichLin (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) [Fintype (schurReducedCRN Γ γ).E] :
    (WithLp.linearEquiv 2 ℝ ((schurReducedCRN Γ γ).V → ℝ)).symm.toLinearMap ∘ₗ
        (schurReducedCRN Γ γ).stoichLin = subnetworkSchurComplement Γ γ ∘ₗ
        ((schurReducedCRN Γ γ).chain1EquivFun.trans
          (WithLp.linearEquiv 2 ℝ ((schurReducedCRN Γ γ).E → ℝ)).symm).toLinearMap := by
  refine Finsupp.lhom_ext fun e c ↦ ?_
  have hsingle :
      (schurReducedCRN Γ γ).chain1EquivFun (Finsupp.single e c) = c • CRN.diracVec e := by
    ext e'; by_cases h : e' = e
    · subst h; rw [CRN.chain1EquivFun_apply, Finsupp.single_eq_same, Pi.smul_apply, smul_eq_mul,
        CRN.diracVec_self, mul_one]
    · rw [CRN.chain1EquivFun_apply, Finsupp.single_eq_of_ne h, Pi.smul_apply, smul_eq_mul,
        CRN.diracVec_of_ne h, mul_zero]
  have hlp : (WithLp.linearEquiv 2 ℝ ((schurReducedCRN Γ γ).E → ℝ)).symm
      ((schurReducedCRN Γ γ).chain1EquivFun (Finsupp.single e c)) =
      c • WithLp.toLp 2 (CRN.diracVec (V := ↑γ.Eγᶜ) e) := by rw [hsingle, map_smul]; rfl
  ext v; change (schurReducedCRN Γ γ).stoichLin (Finsupp.single e c) v =
    (subnetworkSchurComplement Γ γ ((WithLp.linearEquiv 2 ℝ ((schurReducedCRN Γ γ).E → ℝ)).symm
      ((schurReducedCRN Γ γ).chain1EquivFun (Finsupp.single e c)))).ofLp v
  rw [hlp, map_smul, CRN.stoichLin_single_apply, schurReducedCRN_stoichMatrix_apply]; rfl

/-- Isomorphism `stoichArrowFunctor.obj (schurReducedCRN Γ γ) ≅ arrowOfLin σ`. -/
noncomputable def stoichArrowIsoSchurReducedCRN (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) :
    stoichArrowFunctor.obj (schurReducedCRN Γ γ) ≅ arrowOfLin (subnetworkSchurComplement Γ γ) := by
  classical
  let _ : Fintype (schurReducedCRN Γ γ).E := Subtype.fintype _
  exact Arrow.isoMk
    ((schurReducedCRN Γ γ).chain1EquivFun.trans
      (WithLp.linearEquiv 2 ℝ ((schurReducedCRN Γ γ).E → ℝ)).symm).toModuleIso
    (WithLp.linearEquiv 2 ℝ ((schurReducedCRN Γ γ).V → ℝ)).symm.toModuleIso
    (by apply ModuleCat.hom_ext; exact (toLp_comp_schurReducedCRN_stoichLin Γ γ).symm)

/-- Linear equivalence identifying $\ker S_{\Gamma'}$ of `schurReducedCRN Γ γ` with
$\ker \sigma$. -/
noncomputable def kerSchurReducedCRNEquiv (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) :
    LinearMap.ker (schurReducedCRN Γ γ).stoichLin ≃ₗ[ℝ]
      LinearMap.ker (subnetworkSchurComplement Γ γ) :=
  (arrowH1Functor.mapIso (stoichArrowIsoSchurReducedCRN Γ γ)).toLinearEquiv

/-- Linear equivalence identifying $\mathrm{coker}\,S_{\Gamma'}$ of `schurReducedCRN Γ γ` with
$\mathrm{coker}\,\sigma$. -/
noncomputable def cokerSchurReducedCRNEquiv (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) :
    (((schurReducedCRN Γ γ).V → ℝ) ⧸ LinearMap.range (schurReducedCRN Γ γ).stoichLin) ≃ₗ[ℝ]
      (C₀ext Γ γ ⧸ LinearMap.range (subnetworkSchurComplement Γ γ)) :=
  (arrowH0Functor.mapIso (stoichArrowIsoSchurReducedCRN Γ γ)).toLinearEquiv

/-- Canonical species reduction map
$\varphi_0 = \begin{bmatrix} -a_{21} a_{11}^+ & I \end{bmatrix}$. -/
noncomputable def schurReductionSpeciesMap (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) : (Γ.V → ℝ) →ₗ[ℝ] ((schurReducedCRN Γ γ).V → ℝ) :=
  (WithLp.linearEquiv 2 ℝ ((schurReducedCRN Γ γ).V → ℝ)).toLinearMap ∘ₗ
    LinearMap.snd ℝ (C₀int Γ γ) (C₀ext Γ γ) ∘ₗ
    (genSchurRightEquiv (subnetworkBlock₂₁ Γ γ) (subnetworkMoorePenroseInverse Γ γ)).toLinearMap ∘ₗ
    (chain0SplitEquiv Γ γ).toLinearMap

/-- Pointwise formula $\varphi_0(x) = x_{\mathrm{ext}} - a_{21}(a_{11}^+ x_{\mathrm{int}})$. -/
theorem schurReductionSpeciesMap_apply (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) (x : Γ.V → ℝ) (v : (schurReducedCRN Γ γ).V) :
    schurReductionSpeciesMap Γ γ x v = x v.1 -
      (subnetworkBlock₂₁ Γ γ
        (subnetworkMoorePenroseInverse Γ γ (chain0SplitEquiv Γ γ x).1)).ofLp v := by
  change (genSchurRightEquiv (subnetworkBlock₂₁ Γ γ) (subnetworkMoorePenroseInverse Γ γ)
    (chain0SplitEquiv Γ γ x)).2.ofLp v = _; rw [genSchurRightEquiv_apply]; rfl

/-- Stoichiometric reduction morphism onto `schurReducedCRN Γ γ` under
$\ker(a_{11}) \le \ker(a_{21})$. -/
noncomputable def schurStoichReductionMorphism (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ)) :
    CRN.StoichReductionMorphism γ (schurReducedCRN Γ γ) where
  φ₀ := schurReductionSpeciesMap Γ γ
  φ₁ :=
    { toFun := fun o ↦
        have := Classical.propDecidable
        o.bind fun e ↦ if he : e ∈ γ.Eγ then none else some (⟨e, he⟩ : (schurReducedCRN Γ γ).E)
      map_point := rfl }
  incl := ⟨Subtype.val, Subtype.val_injective⟩
  incl_notMem v' := v'.2
  comm_pointedStoich o := by
    classical cases o with
    | none => rw [CRN.pointedStoich_none, map_zero]; exact (CRN.pointedStoich_none _).symm
    | some e =>
      dsimp only [Option.bind_some]
      have hcol : Γ.pointedStoich (some e) = Γ.stoichFunLin (CRN.diracVec e) := by
        rw [CRN.diracVec_eq_single]; ext v
        rw [CRN.pointedStoich_some, CRN.stoichFunLin_apply, Finset.sum_eq_single e]
        · simp
        · intro b _ hbe; simp [Pi.single_eq_of_ne hbe]
        · intro h; exact absurd (Finset.mem_univ e) h
      split_ifs with he
      · rw [CRN.pointedStoich_none, hcol]
        let de : C₁int Γ γ := WithLp.toLp 2 (CRN.diracVec (V := ↑γ.Eγ) ⟨e, he⟩)
        have hsplit : chain1FunSplitEquiv Γ γ (CRN.diracVec e) = (de, 0) :=
          Prod.ext (by
            ext ⟨b, hb⟩; rw [subsetSplitEuclideanEquiv_fst_apply]; by_cases hbe : b = e
            · subst hbe; change CRN.diracVec b b = CRN.diracVec (V := ↑γ.Eγ) ⟨b, hb⟩ ⟨b, hb⟩
              rw [CRN.diracVec_self, CRN.diracVec_self]
            · change CRN.diracVec e b = CRN.diracVec (V := ↑γ.Eγ) ⟨e, he⟩ ⟨b, hb⟩
              rw [CRN.diracVec_of_ne hbe,
                CRN.diracVec_of_ne fun h ↦ hbe (congrArg Subtype.val h)])
            (by ext ⟨b, hb⟩; rw [subsetSplitEuclideanEquiv_snd_apply]
                exact CRN.diracVec_of_ne fun h : b = e ↦ by subst h; exact hb he)
        have hblk := LinearMap.congr_fun (chain0SplitEquiv_comp_stoichFunLin Γ γ) (CRN.diracVec e)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsplit, blockLin_apply, map_zero,
          add_zero] at hblk
        have h21 := LinearMap.congr_fun (comp_genInverse_comp_eq_of_ker_le
          (subnetworkBlock₁₁_comp_moorePenrose_comp_self Γ γ) hker) de
        ext v; rw [schurReductionSpeciesMap_apply, Pi.zero_apply, congrArg Prod.fst hblk]
        have hv2 : Γ.stoichFunLin (CRN.diracVec e) v.1 = (subnetworkBlock₂₁ Γ γ de).ofLp v :=
          congrFun (congrArg WithLp.ofLp (congrArg Prod.snd hblk)) v
        change Γ.stoichFunLin (CRN.diracVec e) v.1 -
          ((subnetworkBlock₂₁ Γ γ ∘ₗ subnetworkMoorePenroseInverse Γ γ ∘ₗ
            subnetworkBlock₁₁ Γ γ) de).ofLp v = 0; rw [hv2, h21, sub_self]
      · rw [hcol]; let e' : (schurReducedCRN Γ γ).E := ⟨e, he⟩
        let de : C₁ext Γ γ := WithLp.toLp 2 (CRN.diracVec (V := ↑γ.Eγᶜ) e')
        have hsplit : chain1FunSplitEquiv Γ γ (CRN.diracVec e) = (0, de) :=
          Prod.ext (by ext ⟨b, hb⟩; rw [subsetSplitEuclideanEquiv_fst_apply]
                       exact CRN.diracVec_of_ne fun h : b = e ↦ by subst h; exact he hb)
            (by ext ⟨b, hb⟩; rw [subsetSplitEuclideanEquiv_snd_apply]; by_cases hbe : b = e
                · subst hbe; change CRN.diracVec b b = CRN.diracVec (V := ↑γ.Eγᶜ) ⟨b, hb⟩ ⟨b, hb⟩
                  rw [CRN.diracVec_self, CRN.diracVec_self]
                · change CRN.diracVec e b = CRN.diracVec (V := ↑γ.Eγᶜ) e' ⟨b, hb⟩
                  rw [CRN.diracVec_of_ne hbe,
                    CRN.diracVec_of_ne fun h ↦ hbe (congrArg Subtype.val h)])
        have hblk := LinearMap.congr_fun (chain0SplitEquiv_comp_stoichFunLin Γ γ) (CRN.diracVec e)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsplit, blockLin_apply, map_zero,
          zero_add] at hblk
        ext v; change schurReductionSpeciesMap Γ γ (Γ.stoichFunLin (CRN.diracVec e)) v =
          (schurReducedCRN Γ γ).pointedStoich (some e') v
        rw [CRN.pointedStoich_some, schurReducedCRN_stoichMatrix_apply,
          schurReductionSpeciesMap_apply, congrArg Prod.fst hblk]
        have hv2 : Γ.stoichFunLin (CRN.diracVec e) v.1 = (subnetworkBlock₂₂ Γ γ de).ofLp v :=
          congrFun (congrArg WithLp.ofLp (congrArg Prod.snd hblk)) v; rw [hv2]; rfl
  map_int_eq_none e he := by classical dsimp only [Option.bind_some]; split_ifs; rfl
  extEquiv := Equiv.refl _
  map_ext_eq_some e := by
    classical dsimp only [Option.bind_some]; split_ifs with h
    · exact absurd h e.2
    · rfl
  id_on_ext x hx v' := by
    have hx1 : (chain0SplitEquiv Γ γ x).1 = 0 := by ext v; exact hx v.1 v.2
    rw [schurReductionSpeciesMap_apply, hx1, map_zero, map_zero]
    change x v'.1 - 0 = x v'.1; exact sub_zero _

/-- Categorical Schur arrow isomorphism `stoichArrowFunctor.obj Γ ≅ arrowDirectSum a₁₁ σ`. -/
noncomputable def catSchurArrowIso (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ))
    (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ)) :
    stoichArrowFunctor.obj Γ ≅
      arrowDirectSum (subnetworkBlock₁₁ Γ γ) (subnetworkSchurComplement Γ γ) :=
  stoichArrowIsoBlockArrow Γ γ ≪≫
    arrowGenSchurIso (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
      (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) (subnetworkMoorePenroseInverse Γ γ)
      (subnetworkBlock₁₁_comp_moorePenrose_comp_self Γ γ) hker hrange

/-- Categorical Schur quiver-representation isomorphism in `Fin 2 ⥤ ModuleCat.{u} ℝ`. -/
noncomputable def catSchurQuiverIso (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ))
    (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ)) :
    stoichFunctor.obj Γ ≅ arrowToQuiverRep.obj
      (arrowDirectSum (subnetworkBlock₁₁ Γ γ) (subnetworkSchurComplement Γ γ)) :=
  arrowToQuiverRep.mapIso (catSchurArrowIso Γ γ hker hrange)

/-- Repaired categorical Schur decomposition under block compatibility. -/
theorem catSchur_decomposition (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ))
    (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ)) :
    Nonempty (stoichArrowFunctor.obj Γ ≅
        arrowDirectSum (subnetworkBlock₁₁ Γ γ) (subnetworkSchurComplement Γ γ)) ∧
      Nonempty (stoichFunctor.obj Γ ≅ arrowToQuiverRep.obj
        (arrowDirectSum (subnetworkBlock₁₁ Γ γ) (subnetworkSchurComplement Γ γ))) ∧
      Nonempty (stoichArrowFunctor.obj (schurReducedCRN Γ γ) ≅
        arrowOfLin (subnetworkSchurComplement Γ γ)) ∧
      Nonempty (CRN.StoichReductionMorphism γ (schurReducedCRN Γ γ)) :=
  ⟨⟨catSchurArrowIso Γ γ hker hrange⟩, ⟨catSchurQuiverIso Γ γ hker hrange⟩,
   ⟨stoichArrowIsoSchurReducedCRN Γ γ⟩, ⟨schurStoichReductionMorphism Γ γ hker⟩⟩

/-- Submodule pullback equivalence `p ≃ₗ[ℝ] Submodule.comap e.toLinearMap p`. -/
noncomputable def submoduleEquivComap {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (e : M ≃ₗ[ℝ] N) (p : Submodule ℝ N) :
    p ≃ₗ[ℝ] Submodule.comap e.toLinearMap p :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (Submodule.comap e.toLinearMap p) (e.symm.toLinearMap ∘ₗ p.subtype)
      fun z ↦ by rw [Submodule.mem_comap]; simp [z.2])
    ⟨fun x y hxy ↦ Subtype.ext <| e.symm.injective (congrArg Subtype.val hxy),
     fun ⟨m, hm⟩ ↦ ⟨⟨e m, hm⟩, Subtype.ext (e.left_inv m)⟩⟩

/-- Linear equivalence identifying `LinearMap.ker Γ.stoichLin` with
`LinearMap.ker (blockLin ...)`. -/
noncomputable def kerStoichEquivBlockKer (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    LinearMap.ker Γ.stoichLin ≃ₗ[ℝ] LinearMap.ker (blockLin (subnetworkBlock₁₁ Γ γ)
      (subnetworkBlock₁₂ Γ γ) (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ)) :=
  (arrowH1Functor.mapIso (stoichArrowIsoBlockArrow Γ γ)).toLinearEquiv

/-- Embedded internal $H_1$ submodule of $\ker S_\Gamma$ supported on $E_\gamma$. -/
noncomputable def kerStoichSubnetworkSubmodule (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ)) :
    Submodule ℝ (LinearMap.ker Γ.stoichLin) :=
  Submodule.comap (kerStoichEquivBlockKer Γ γ).toLinearMap
    (internalKerSubmodule (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
      (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) hker)

/-- Linear equivalence identifying $\ker S_\gamma$ with
`kerStoichSubnetworkSubmodule Γ γ hker`. -/
noncomputable def kerSubnetworkEquivSubmodule (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ)) :
    LinearMap.ker γ.toCRN.stoichLin ≃ₗ[ℝ] kerStoichSubnetworkSubmodule Γ γ hker :=
  (kerSubnetworkBlock₁₁Equiv Γ γ).symm.trans <|
    (internalKerEquiv (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
      (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) hker).trans <|
    submoduleEquivComap (kerStoichEquivBlockKer Γ γ) _

/-- First-homology quotient isomorphism $\ker S_\Gamma / \ker S_\gamma \simeq_{\mathbb{R}}
\ker S_{\Gamma'}$ onto `schurReducedCRN Γ γ`. -/
noncomputable def hirono_H1_reductionEquiv (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ))
    (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ)) :
    (LinearMap.ker Γ.stoichLin ⧸ kerStoichSubnetworkSubmodule Γ γ hker) ≃ₗ[ℝ]
      LinearMap.ker (schurReducedCRN Γ γ).stoichLin :=
  (Submodule.Quotient.equiv _ _ (kerStoichEquivBlockKer Γ γ)
    (Submodule.map_comap_eq_of_surjective (kerStoichEquivBlockKer Γ γ).surjective _)).trans <|
    (ker_blockLin_quot_equiv (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
      (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) (subnetworkMoorePenroseInverse Γ γ)
      (subnetworkBlock₁₁_comp_moorePenrose_comp_self Γ γ) hker hrange).trans
      (kerSchurReducedCRNEquiv Γ γ).symm

/-- Linear equivalence identifying $\mathrm{coker}\,S_\Gamma$ with
$\mathrm{coker}(\mathrm{blockLin})$. -/
noncomputable def cokerStoichEquivBlockCoker (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    ((Γ.V → ℝ) ⧸ LinearMap.range Γ.stoichLin) ≃ₗ[ℝ] ((C₀int Γ γ × C₀ext Γ γ) ⧸
      LinearMap.range (blockLin (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
        (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ))) :=
  (arrowH0Functor.mapIso (stoichArrowIsoBlockArrow Γ γ)).toLinearEquiv

/-- Embedded internal $H_0$ submodule inside $\mathrm{coker}\,S_\Gamma$. -/
noncomputable def cokerStoichSubnetworkSubmodule (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ))
    (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ)) :
    Submodule ℝ ((Γ.V → ℝ) ⧸ LinearMap.range Γ.stoichLin) :=
  Submodule.comap (cokerStoichEquivBlockCoker Γ γ).toLinearMap
    (internalCokerSubmodule (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
      (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) (subnetworkMoorePenroseInverse Γ γ)
      (subnetworkBlock₁₁_comp_moorePenrose_comp_self Γ γ) hker hrange)

/-- Linear equivalence identifying $\mathrm{coker}\,S_\gamma$ with
`cokerStoichSubnetworkSubmodule`. -/
noncomputable def cokerSubnetworkEquivSubmodule (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ))
    (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ)) :
    ((↑γ.Vγ → ℝ) ⧸ LinearMap.range γ.toCRN.stoichLin) ≃ₗ[ℝ]
      cokerStoichSubnetworkSubmodule Γ γ hker hrange :=
  (cokerSubnetworkBlock₁₁Equiv Γ γ).symm.trans <|
    (internalCokerEquiv (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
      (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) (subnetworkMoorePenroseInverse Γ γ)
      (subnetworkBlock₁₁_comp_moorePenrose_comp_self Γ γ) hker hrange).trans <|
    submoduleEquivComap (cokerStoichEquivBlockCoker Γ γ) _

/-- Zeroth-homology quotient isomorphism $\mathrm{coker}\,S_\Gamma / \mathrm{coker}\,S_\gamma
\simeq_{\mathbb{R}} \mathrm{coker}\,S_{\Gamma'}$ onto `schurReducedCRN Γ γ`. -/
noncomputable def hirono_H0_reductionEquiv (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ))
    (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ)) :
    (((Γ.V → ℝ) ⧸ LinearMap.range Γ.stoichLin) ⧸
      cokerStoichSubnetworkSubmodule Γ γ hker hrange) ≃ₗ[ℝ]
      (((schurReducedCRN Γ γ).V → ℝ) ⧸ LinearMap.range (schurReducedCRN Γ γ).stoichLin) :=
  (Submodule.Quotient.equiv _ _ (cokerStoichEquivBlockCoker Γ γ)
    (Submodule.map_comap_eq_of_surjective (cokerStoichEquivBlockCoker Γ γ).surjective _)).trans <|
    (coker_blockLin_quot_equiv (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
      (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ) (subnetworkMoorePenroseInverse Γ γ)
      (subnetworkBlock₁₁_comp_moorePenrose_comp_self Γ γ) hker hrange).trans
      (cokerSchurReducedCRNEquiv Γ γ).symm

/-- Repaired Hirono homology reduction theorem under block compatibility. -/
theorem hirono_homology_reduction (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ))
    (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ)) :
    Nonempty (LinearMap.ker γ.toCRN.stoichLin ≃ₗ[ℝ] kerStoichSubnetworkSubmodule Γ γ hker) ∧
      Nonempty ((LinearMap.ker Γ.stoichLin ⧸ kerStoichSubnetworkSubmodule Γ γ hker) ≃ₗ[ℝ]
        LinearMap.ker (schurReducedCRN Γ γ).stoichLin) ∧
      Nonempty (((↑γ.Vγ → ℝ) ⧸ LinearMap.range γ.toCRN.stoichLin) ≃ₗ[ℝ]
        cokerStoichSubnetworkSubmodule Γ γ hker hrange) ∧
      Nonempty ((((Γ.V → ℝ) ⧸ LinearMap.range Γ.stoichLin) ⧸
        cokerStoichSubnetworkSubmodule Γ γ hker hrange) ≃ₗ[ℝ]
        (((schurReducedCRN Γ γ).V → ℝ) ⧸ LinearMap.range (schurReducedCRN Γ γ).stoichLin)) :=
  ⟨⟨kerSubnetworkEquivSubmodule Γ γ hker⟩, ⟨hirono_H1_reductionEquiv Γ γ hker hrange⟩,
   ⟨cokerSubnetworkEquivSubmodule Γ γ hker hrange⟩, ⟨hirono_H0_reductionEquiv Γ γ hker hrange⟩⟩

/-! ### 3. Exact Characterization of $\lambda(\gamma) = 0$ under Surjective $a_{11}$ -/

/-- `supportedKer Γ γ` is linearly equivalent to $\ker(a_{11}) \sqcap \ker(a_{21})$. -/
noncomputable def supportedKerEquivInfKer (Γ : CRN.{u}) [Fintype Γ.E] (γ : Γ.Subnetwork) :
    (LinearMap.ker (subnetworkBlock₁₁ Γ γ) ⊓
      LinearMap.ker (subnetworkBlock₂₁ Γ γ) : Submodule ℝ (C₁int Γ γ)) ≃ₗ[ℝ]
      supportedKer Γ γ where
  toFun u := ⟨(chain1FunSplitEquiv Γ γ).symm (u.1, 0), by
    rw [mem_supportedKer]; refine ⟨?_, fun e he ↦ ?_⟩
    · apply (chain0SplitEquiv Γ γ).injective; rw [map_zero]
      have h := LinearMap.congr_fun (chain0SplitEquiv_comp_stoichFunLin Γ γ)
        ((chain1FunSplitEquiv Γ γ).symm (u.1, 0))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        blockLin_apply, LinearMap.mem_ker.mp u.2.1, LinearMap.mem_ker.mp u.2.2, map_zero,
        add_zero] at h; exact h
    · rw [subsetSplitEuclideanEquiv_symm_apply_of_notMem Γ.E γ.Eγ (u.1, 0) he]; rfl⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext
    have hpair : ((u₁ + u₂).1, (0 : C₁ext Γ γ)) = (u₁.1, 0) + (u₂.1, 0) :=
      Prod.ext rfl (add_zero 0).symm
    change (chain1FunSplitEquiv Γ γ).symm ((u₁ + u₂).1, 0) =
      (chain1FunSplitEquiv Γ γ).symm (u₁.1, 0) + (chain1FunSplitEquiv Γ γ).symm (u₂.1, 0)
    rw [hpair, map_add]
  map_smul' c u := by
    apply Subtype.ext
    have hpair : ((c • u).1, (0 : C₁ext Γ γ)) = c • (u.1, 0) := Prod.ext rfl (smul_zero c).symm
    change (chain1FunSplitEquiv Γ γ).symm ((c • u).1, 0) =
      c • (chain1FunSplitEquiv Γ γ).symm (u.1, 0); rw [hpair, map_smul]
  invFun r := ⟨(chain1FunSplitEquiv Γ γ r.1).1, by
    have hr2 : (chain1FunSplitEquiv Γ γ r.1).2 = 0 := by
      ext ⟨e, he⟩; rw [subsetSplitEuclideanEquiv_snd_apply]; exact r.2.2 e he
    have h := LinearMap.congr_fun (chain0SplitEquiv_comp_stoichFunLin Γ γ) r.1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, r.2.1, map_zero] at h
    have h' : blockLin (subnetworkBlock₁₁ Γ γ) (subnetworkBlock₁₂ Γ γ)
        (subnetworkBlock₂₁ Γ γ) (subnetworkBlock₂₂ Γ γ)
        ((chain1FunSplitEquiv Γ γ r.1).1, 0) = 0 := by rw [← hr2, Prod.mk.eta]; exact h.symm
    exact ⟨LinearMap.mem_ker.mpr (by simpa using congrArg Prod.fst h'),
      LinearMap.mem_ker.mpr (by simpa using congrArg Prod.snd h')⟩⟩
  left_inv u := Subtype.ext (congrArg Prod.fst ((chain1FunSplitEquiv Γ γ).right_inv (u.1, 0)))
  right_inv r := by
    apply Subtype.ext
    have hr2 : (chain1FunSplitEquiv Γ γ r.1).2 = 0 := by
      ext ⟨e, he⟩; rw [subsetSplitEuclideanEquiv_snd_apply]; exact r.2.2 e he
    calc (chain1FunSplitEquiv Γ γ).symm ((chain1FunSplitEquiv Γ γ r.1).1, 0)
        = (chain1FunSplitEquiv Γ γ).symm (chain1FunSplitEquiv Γ γ r.1) := by
          rw [← hr2, Prod.mk.eta]
      _ = r.1 := (chain1FunSplitEquiv Γ γ).left_inv r.1

/-- Under `hker : ker a₁₁ ≤ ker a₂₁`, `supportedKer Γ γ` has the same dimension as
$\ker a_{11}$. -/
theorem finrank_supportedKer_eq_finrank_ker_of_ker_le (Γ : CRN.{u}) [Fintype Γ.E]
    (γ : Γ.Subnetwork)
    (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ)) :
    Module.finrank ℝ (supportedKer Γ γ) =
      Module.finrank ℝ (LinearMap.ker (subnetworkBlock₁₁ Γ γ)) := by
  rw [← (supportedKerEquivInfKer Γ γ).finrank_eq, inf_of_le_left hker]

/-- When $a_{11}$ is surjective, `range a₁₂ ≤ range a₁₁` holds automatically,
$\lambda(\gamma) \ge 0$, and $\lambda(\gamma) = 0 \iff \ker(a_{11}) \le \ker(a_{21}) \land
P_\gamma(\ker S_\Gamma^{\mathsf{T}}) = \bot$. -/
theorem bufferingIndex_eq_zero_iff_of_surjective_block₁₁ (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) (ha₁₁ : Function.Surjective (subnetworkBlock₁₁ Γ γ)) :
    LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ) ∧
      0 ≤ bufferingIndex Γ γ ∧
      (bufferingIndex Γ γ = 0 ↔
        LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ) ∧
        projectedCoker Γ γ = ⊥) := by
  classical
  have hrange :
      LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ) := by
    rw [LinearMap.range_eq_top.mpr ha₁₁]; exact le_top
  have hcardV : Module.finrank ℝ (C₀int Γ γ) = Nat.card γ.Vγ := by
    rw [(WithLp.linearEquiv 2 ℝ (↑γ.Vγ → ℝ)).finrank_eq, Module.finrank_pi,
      Fintype.card_eq_nat_card]
  have hcardE : Module.finrank ℝ (C₁int Γ γ) = Nat.card γ.Eγ := by
    rw [(WithLp.linearEquiv 2 ℝ (↑γ.Eγ → ℝ)).finrank_eq, Module.finrank_pi,
      Fintype.card_eq_nat_card]
  have hrn := LinearMap.finrank_range_add_finrank_ker (subnetworkBlock₁₁ Γ γ)
  rw [LinearMap.range_eq_top.mpr ha₁₁, finrank_top, hcardV, hcardE] at hrn
  have hsupp_dim : Module.finrank ℝ (supportedKer Γ γ) = Module.finrank ℝ
      (LinearMap.ker (subnetworkBlock₁₁ Γ γ) ⊓
        LinearMap.ker (subnetworkBlock₂₁ Γ γ) : Submodule ℝ (C₁int Γ γ)) :=
    (supportedKerEquivInfKer Γ γ).symm.finrank_eq
  have hbuf : bufferingIndex Γ γ =
      ((Module.finrank ℝ (LinearMap.ker (subnetworkBlock₁₁ Γ γ)) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (subnetworkBlock₁₁ Γ γ) ⊓
          LinearMap.ker (subnetworkBlock₂₁ Γ γ) : Submodule ℝ (C₁int Γ γ)) : ℤ)) +
        (Module.finrank ℝ (projectedCoker Γ γ) : ℤ) := by
    rw [bufferingIndex_def, hsupp_dim]; omega
  have hmono := Submodule.finrank_mono
    (inf_le_left : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ⊓
      LinearMap.ker (subnetworkBlock₂₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₁₁ Γ γ))
  refine ⟨hrange, by omega, ?_⟩; rw [hbuf]; constructor
  · intro h0
    have hdim_eq : Module.finrank ℝ
        (LinearMap.ker (subnetworkBlock₁₁ Γ γ) ⊓
          LinearMap.ker (subnetworkBlock₂₁ Γ γ) : Submodule ℝ (C₁int Γ γ)) =
        Module.finrank ℝ (LinearMap.ker (subnetworkBlock₁₁ Γ γ)) := by omega
    have hproj_eq : Module.finrank ℝ (projectedCoker Γ γ) = 0 := by omega
    exact ⟨inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left hdim_eq),
      (Submodule.eq_of_le_of_finrank_eq bot_le (by simp [hproj_eq])).symm⟩
  · rintro ⟨hle, hproj⟩
    rw [inf_eq_left.mpr hle, hproj]
    simp

/-- When $a_{11}$ is surjective and $P_\gamma(\ker S_\Gamma^{\mathsf{T}}) = \bot$,
`range a₁₂ ≤ range a₁₁` holds automatically, $\lambda(\gamma) \ge 0$, and
$\lambda(\gamma) = 0 \iff \ker(a_{11}) \le \ker(a_{21})$. -/
theorem bufferingIndex_eq_zero_iff_ker_le_of_projectedCoker_eq_bot (Γ : CRN.{u}) [Fintype Γ.V]
    [Fintype Γ.E] (γ : Γ.Subnetwork) (ha₁₁ : Function.Surjective (subnetworkBlock₁₁ Γ γ))
    (hproj : projectedCoker Γ γ = ⊥) :
    LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ) ∧
      0 ≤ bufferingIndex Γ γ ∧
      (bufferingIndex Γ γ = 0 ↔
        LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ)) := by
  obtain ⟨hrange, hnonneg, hiff⟩ := bufferingIndex_eq_zero_iff_of_surjective_block₁₁ Γ γ ha₁₁
  exact ⟨hrange, hnonneg, hiff.trans (and_iff_left hproj)⟩

/-- In the surjective regime (`Surjective a₁₁` and `Surjective Γ.stoichFunLin`), `range a₁₂ ≤
range a₁₁` holds automatically, $\lambda(\gamma) \ge 0$, and
$\lambda(\gamma) = 0 \iff \ker(a_{11}) \le \ker(a_{21})$. -/
theorem bufferingIndex_eq_zero_iff_ker_le_of_surjective (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) (ha₁₁ : Function.Surjective (subnetworkBlock₁₁ Γ γ))
    (hS : Function.Surjective Γ.stoichFunLin) :
    LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ) ∧
      0 ≤ bufferingIndex Γ γ ∧
      (bufferingIndex Γ γ = 0 ↔
        LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ)) :=
  bufferingIndex_eq_zero_iff_ker_le_of_projectedCoker_eq_bot Γ γ ha₁₁
    (projectedCoker_eq_bot_of_surjective Γ γ hS)

/-- Categorical Schur corollary under surjective $a_{11}$ and $\lambda(\gamma) = 0$. -/
theorem catSchur_of_surjective_of_bufferingIndex_eq_zero (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E]
    (γ : Γ.Subnetwork) (ha₁₁ : Function.Surjective (subnetworkBlock₁₁ Γ γ))
    (hbuf : bufferingIndex Γ γ = 0) :
    Nonempty (stoichArrowFunctor.obj Γ ≅
        arrowDirectSum (subnetworkBlock₁₁ Γ γ) (subnetworkSchurComplement Γ γ)) ∧
      Nonempty (stoichFunctor.obj Γ ≅ arrowToQuiverRep.obj
        (arrowDirectSum (subnetworkBlock₁₁ Γ γ) (subnetworkSchurComplement Γ γ))) ∧
      Nonempty (stoichArrowFunctor.obj (schurReducedCRN Γ γ) ≅
        arrowOfLin (subnetworkSchurComplement Γ γ)) ∧
      Nonempty (CRN.StoichReductionMorphism γ (schurReducedCRN Γ γ)) := by
  obtain ⟨hrange, _, hiff⟩ := bufferingIndex_eq_zero_iff_of_surjective_block₁₁ Γ γ ha₁₁
  exact catSchur_decomposition Γ γ (hiff.mp hbuf).1 hrange

/-- Hirono homology reduction corollary under surjective $a_{11}$ and $\lambda(\gamma) = 0$. -/
theorem hirono_homology_reduction_of_surjective_of_bufferingIndex_eq_zero
    (Γ : CRN.{u}) [Fintype Γ.V] [Fintype Γ.E] (γ : Γ.Subnetwork)
    (ha₁₁ : Function.Surjective (subnetworkBlock₁₁ Γ γ)) (hbuf : bufferingIndex Γ γ = 0) :
    ∃ (hker : LinearMap.ker (subnetworkBlock₁₁ Γ γ) ≤ LinearMap.ker (subnetworkBlock₂₁ Γ γ))
      (hrange : LinearMap.range (subnetworkBlock₁₂ Γ γ) ≤ LinearMap.range (subnetworkBlock₁₁ Γ γ)),
      Nonempty ((LinearMap.ker Γ.stoichLin ⧸ kerStoichSubnetworkSubmodule Γ γ hker) ≃ₗ[ℝ]
        LinearMap.ker (schurReducedCRN Γ γ).stoichLin) ∧
      Nonempty ((((Γ.V → ℝ) ⧸ LinearMap.range Γ.stoichLin) ⧸
        cokerStoichSubnetworkSubmodule Γ γ hker hrange) ≃ₗ[ℝ]
        (((schurReducedCRN Γ γ).V → ℝ) ⧸ LinearMap.range (schurReducedCRN Γ γ).stoichLin)) := by
  obtain ⟨hrange, _, hiff⟩ := bufferingIndex_eq_zero_iff_of_surjective_block₁₁ Γ γ ha₁₁
  have hker := (hiff.mp hbuf).1
  exact ⟨hker, hrange, ⟨hirono_H1_reductionEquiv Γ γ hker hrange⟩,
    ⟨hirono_H0_reductionEquiv Γ γ hker hrange⟩⟩

end Papers.arxiv_2604_04919
