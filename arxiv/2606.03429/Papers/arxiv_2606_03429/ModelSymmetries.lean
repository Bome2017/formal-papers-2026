module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2606_03429.GaugeTransformations
public import Papers.arxiv_2606_03429.LoopExpansion
public import Papers.arxiv_2606_03429.ModelRankDim
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.FieldTheory.Finiteness

/-!
# Linear Map Representation, Fisher Information Matrix, Equivalence Classes, and Symmetries

This module formalizes Sections 4.5–4.7 and Appendix C.2–C.3 of Aaron De Clercq, Merijn Moody, and
Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"*
(`arXiv:2606.03429v1`).

## Main declarations

* `modelLinearMap`, `modelLinearMap_single`, `modelState`, `colorDot_modelState`,
  `spinOp_modelState`, `loopSet_eq_ker_modelLinearMap`, `coe_loopSet_eq_ker_modelLinearMap`,
  `modelRank_eq_finrank_range_modelLinearMap`, `finrank_ker_modelLinearMap`,
  `card_ker_modelLinearMap_prime`, `card_reducedLoopSet_empty_prime`,
  `fig4_loop_generators_verified`: linear map representation
  $f_{\mathcal{M}} : (\mathbb{Z}/q\mathbb{Z})^K \to (\mathbb{Z}/q\mathbb{Z})^n$, model state
  duality, identification of the loop structure with $\ker(f_{\mathcal{M}})$, equality
  $\mathrm{rank}(\mathcal{M}) = \mathrm{rank}(f_{\mathcal{M}})$, and vector space dimension
  $\lambda = K - \mathrm{rank}(f_{\mathcal{M}})$ for prime $q$.
* `spinModelProb_gtModel`, `partitionFunction_gtModel`, `realPartitionFunction_gtModel`,
  `spinModelFIM`, `hasDerivAt_log_partitionFunction_addSingle`, `hasDerivAt_spinMoment_addSingle`,
  `deriv_deriv_log_partitionFunction_eq_spinModelFIM`,
  `neg_ensembleAvg_deriv_deriv_logProb_eq_spinModelFIM`, `spinModelFIM_gtModel`,
  `isIndependentOpSet_gtModel_iff`, `modelRank_gtModel`, `modelDim_gtModel`,
  `IsGaugeEquivalent`, `isGaugeEquivalent_equivalence`: statistical and algebraic invariants of
  equivalence classes of spin models and the log-partition Hessian characterization of the Fisher
  Information Matrix.
* `IsDataSymmetry`, `IsModelSymmetry`, `IsStrongModelSymmetry`,
  `isStrongModelSymmetry_of_modelSymmetry_and_param`, `isModelSymmetry_conjugate`: generalized
  symmetries of discrete data and spin models under gauge transformations.

## Source correspondence

* Section 4.5 (`def:linearmap`, `eq:def:f_M`, `ppty:linear-map`): `modelLinearMap`,
  `modelLinearMap_single`, `modelState`, `colorDot_modelState`, `spinOp_modelState`,
  `toMatrix_modelLinearMap`, `loopSet_eq_ker_modelLinearMap`, `coe_loopSet_eq_ker_modelLinearMap`,
  `modelRank_eq_finrank_range_modelLinearMap`, `finrank_ker_modelLinearMap`,
  `card_ker_modelLinearMap_prime`, `card_reducedLoopSet_empty_prime`,
  `fig4_loop_generators_verified`.
* Section 4.6 (`GT:def_on_model`, `def:FIM`, `ppty:class:invariants-statistical`,
  `ppty:class:invariants-algebraic`): `spinModelProb_gtModel`, `partitionFunction_gtModel`,
  `realPartitionFunction_gtModel`, `spinModelFIM`, `hasDerivAt_log_partitionFunction_addSingle`,
  `hasDerivAt_spinMoment_addSingle`, `deriv_deriv_log_partitionFunction_eq_spinModelFIM`,
  `neg_ensembleAvg_deriv_deriv_logProb_eq_spinModelFIM`, `spinModelFIM_gtModel`,
  `isIndependentOpSet_gtModel_iff`, `modelRank_gtModel`, `modelDim_gtModel`,
  `ker_modelLinearMap_gtOpVec`, `IsGaugeEquivalent`, `isGaugeEquivalent_equivalence`.
* Section 4.7 (`def:symmetry:data`): `IsDataSymmetry`, `IsModelSymmetry`,
  `IsStrongModelSymmetry`, `isStrongModelSymmetry_of_modelSymmetry_and_param`,
  `isModelSymmetry_conjugate`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Section 4.5: Linear map representation of spin models and loop kernel structure -/

/-- The $\mathbb{Z}/q\mathbb{Z}$-linear map representation
$f_{\mathcal{M}} : (\mathbb{Z}/q\mathbb{Z})^K \to (\mathbb{Z}/q\mathbb{Z})^n$ of a spin model with
$K$ indexed operators $\boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_K$, sending
$\boldsymbol{u} \in (\mathbb{Z}/q\mathbb{Z})^K$ to $\boldsymbol{M}\boldsymbol{u} =
\sum_{k=1}^K u_k \boldsymbol{\mu}_k$. -/
def modelLinearMap {q n K : ℕ} (μ : Fin K → InteractionVec q n) :
    (Fin K → ZMod q) →ₗ[ZMod q] (Fin n → ZMod q) := Matrix.mulVecLin (modelMatrix μ)

theorem modelLinearMap_def {q n K : ℕ} (μ : Fin K → InteractionVec q n) :
    modelLinearMap μ = Matrix.mulVecLin (modelMatrix μ) := by rfl

/-- Explicit linear combination formula for $f_{\mathcal{M}}(\boldsymbol{u}) =
\sum_{k=1}^K u_k \boldsymbol{\mu}_k$. -/
theorem modelLinearMap_apply {q n K : ℕ} (μ : Fin K → InteractionVec q n)
    (u : Fin K → ZMod q) : modelLinearMap μ u = ∑ k : Fin K, u k • μ k := by
  ext i
  simp only [modelLinearMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, modelMatrix_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The linear map $f_{\mathcal{M}}$ sends the $k$-th standard basis vector
$\boldsymbol{u}_k \in (\mathbb{Z}/q\mathbb{Z})^K$ to the $k$-th model operator
$\boldsymbol{\mu}_k \in (\mathbb{Z}/q\mathbb{Z})^n$. -/
@[simp] theorem modelLinearMap_single {q n K : ℕ} (μ : Fin K → InteractionVec q n) (k : Fin K) :
    modelLinearMap μ (Pi.single k 1) = μ k := by
  rw [modelLinearMap_apply, Finset.sum_eq_single k
    (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

/-- The matrix representation of $f_{\mathcal{M}}$ with respect to the standard bases of
$(\mathbb{Z}/q\mathbb{Z})^K$ and $(\mathbb{Z}/q\mathbb{Z})^n$ is the model matrix
$\boldsymbol{M}$. -/
@[simp] theorem toMatrix_modelLinearMap {q n K : ℕ} (μ : Fin K → InteractionVec q n) :
    LinearMap.toMatrix (Pi.basisFun (ZMod q) (Fin K)) (Pi.basisFun (ZMod q) (Fin n))
      (modelLinearMap μ) = modelMatrix μ := by
  ext i k; simp [modelLinearMap]

/-- The model state vector $\boldsymbol{m} = \boldsymbol{\alpha}\boldsymbol{M} \in
(\mathbb{Z}/q\mathbb{Z})^K$ recording the color $m_k = \boldsymbol{\alpha} \cdot
\boldsymbol{\mu}_k$ of each of the $K$ operators when the system is in state
$\boldsymbol{\alpha}$. -/
def modelState {q n K : ℕ} (μ : Fin K → InteractionVec q n) (α : ColorState q n) :
    Fin K → ZMod q := Matrix.vecMul α (modelMatrix μ)

theorem modelState_def {q n K : ℕ} (μ : Fin K → InteractionVec q n) (α : ColorState q n) :
    modelState μ α = Matrix.vecMul α (modelMatrix μ) := by rfl

@[simp] theorem modelState_apply {q n K : ℕ} (μ : Fin K → InteractionVec q n)
    (α : ColorState q n) (k : Fin K) : modelState μ α k = colorDot α (μ k) := by
  simp [modelState_def, colorDot_def, Matrix.vecMul, dotProduct]

/-- Duality between the model space $\mathcal{U} = (\mathbb{Z}/q\mathbb{Z})^K$ and the system space
$\mathcal{V} = (\mathbb{Z}/q\mathbb{Z})^n$:
$\boldsymbol{m} \cdot \boldsymbol{u} =
\boldsymbol{\alpha} \cdot f_{\mathcal{M}}(\boldsymbol{u})$. -/
@[simp] theorem colorDot_modelState {q n K : ℕ} (μ : Fin K → InteractionVec q n)
    (α : ColorState q n) (u : Fin K → ZMod q) :
    colorDot (modelState μ α) u = colorDot α (modelLinearMap μ u) := by
  have hdot : ∀ {m : ℕ} (x y : Fin m → ZMod q), colorDot x y = dotProduct x y :=
    fun x y ↦ colorDot_def x y
  rw [hdot, hdot, modelState_def, modelLinearMap_def, Matrix.mulVecLin_apply]
  exact (Matrix.dotProduct_mulVec α (modelMatrix μ) u).symm

/-- Any composite operator $\boldsymbol{u} \in (\mathbb{Z}/q\mathbb{Z})^K$ evaluated on the model
state $\boldsymbol{m} = \boldsymbol{\alpha}\boldsymbol{M}$ agrees with the system-space spin
operator $\phi^{f_{\mathcal{M}}(\boldsymbol{u})}(\boldsymbol{\alpha})$. -/
@[simp] theorem spinOp_modelState {q n K : ℕ} (μ : Fin K → InteractionVec q n)
    (α : ColorState q n) (u : Fin K → ZMod q) :
    spinOp u (modelState μ α) = spinOp (modelLinearMap μ u) α := by
  rw [spinOp_def, spinOp_def, colorDot_modelState]

/-- The set of loops $\mathcal{L}_q(\mathcal{M}) = \{\boldsymbol{\ell} \in
(\mathbb{Z}/q\mathbb{Z})^K \mid \sum_{k=1}^K \ell_k \boldsymbol{\mu}_k = \boldsymbol{0}\}$ of a
spin model coincides with the kernel $\ker(f_{\mathcal{M}})$ of its linear map representation. -/
theorem loopSet_eq_ker_modelLinearMap {q n K : ℕ} (μ : Fin K → InteractionVec q n) :
    {ℓ : Fin K → ZMod q | ∑ k : Fin K, ℓ k • μ k = 0} =
      (LinearMap.ker (modelLinearMap μ) : Set (Fin K → ZMod q)) := by
  ext ℓ; simp [LinearMap.mem_ker, modelLinearMap_apply]

/-- The `Finset` `loopSet μ` of a model coincides as a set with the kernel
$\ker(f_{\mathcal{M}})$ of its linear map representation. -/
theorem coe_loopSet_eq_ker_modelLinearMap {q n K : ℕ} [NeZero q]
    (μ : Fin K → InteractionVec q n) :
    (loopSet μ : Set (Fin K → ZMod q)) =
      (LinearMap.ker (modelLinearMap μ) : Set (Fin K → ZMod q)) := by
  ext ℓ; simp [mem_loopSet_iff, LinearMap.mem_ker, modelLinearMap_apply]

/-- The range of $f_{\mathcal{M}}$ equals the $\mathbb{Z}/q\mathbb{Z}$-linear span of the
operators of $\mathcal{M}$. -/
theorem range_modelLinearMap_eq_span {q n K : ℕ} (μ : Fin K → InteractionVec q n) :
    LinearMap.range (modelLinearMap μ) =
      Submodule.span (ZMod q) ((Finset.univ.image μ : Finset (InteractionVec q n)) :
        Set (InteractionVec q n)) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    rw [modelLinearMap_apply]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (u k)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem μ (Finset.mem_univ k))))
  · rw [Submodule.span_le]
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, _, rfl⟩
    exact ⟨Pi.single k 1, modelLinearMap_single μ k⟩

/-- For prime $q$, the rank $\mathrm{rank}(\mathcal{M})$ of a spin model coincides with the rank
$\dim(\mathrm{range}(f_{\mathcal{M}}))$ of its linear map representation. -/
theorem modelRank_eq_finrank_range_modelLinearMap {q n K : ℕ} [Fact (Nat.Prime q)]
    (μ : Fin K → InteractionVec q n) :
    modelRank (Finset.univ.image μ) =
      Module.finrank (ZMod q) (LinearMap.range (modelLinearMap μ)) := by
  classical
  let M : Finset (InteractionVec q n) := Finset.univ.image μ
  let V := LinearMap.range (modelLinearMap μ)
  have hV : V = Submodule.span (ZMod q) (M : Set (InteractionVec q n)) :=
    range_modelLinearMap_eq_span μ
  have hle : modelRank M ≤ Module.finrank (ZMod q) V := by
    rw [modelRank_def]
    refine csSup_le ⟨0, ∅, Finset.empty_subset M, isIndependentOpSet_empty, Finset.card_empty⟩ ?_
    rintro k ⟨S, hSM, hS, rfl⟩
    rw [IsIndependentOpSet_def] at hS
    have hSinV : ∀ x : S, (x : InteractionVec q n) ∈ V := fun x ↦ by
      rw [hV]; exact Submodule.subset_span (Finset.coe_subset.mpr hSM x.2)
    let f : S → V := fun x ↦ ⟨x.1, hSinV x⟩
    have hf : LinearIndependent (ZMod q) f :=
      LinearIndependent.of_comp V.subtype (by simpa [Function.comp_def] using hS)
    have hcard := hf.fintype_card_le_finrank
    rwa [Fintype.card_coe] at hcard
  have hge : Module.finrank (ZMod q) V ≤ modelRank M := by
    obtain ⟨b, hbM, hbspan, hbli⟩ :=
      exists_linearIndependent (ZMod q) (M : Set (InteractionVec q n))
    let B : Finset (InteractionVec q n) := b.toFinset
    have hBM : B ⊆ M := fun x hx ↦ Finset.mem_coe.mp (hbM (Set.mem_toFinset.mp hx))
    have hBind_li : LinearIndependent (ZMod q) (fun x : B ↦ (x : InteractionVec q n)) :=
      hbli.comp (fun x : B ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩)
        (fun _ _ h ↦ Subtype.ext (congrArg (fun z : b ↦ z.1) h))
    have hBind : IsIndependentOpSet B := (IsIndependentOpSet_def B).mpr hBind_li
    have hVspan :
        V = Submodule.span (ZMod q) (Set.range (fun x : B ↦ (x : InteractionVec q n))) := by
      have hBcoe : (B : Set (InteractionVec q n)) = b := Set.coe_toFinset b
      have hrange : Set.range (fun x : B ↦ (x : InteractionVec q n)) =
          (B : Set (InteractionVec q n)) := Subtype.range_coe
      rw [hrange, hBcoe, hbspan, hV]
    have hfin := finrank_span_eq_card (R := ZMod q) hBind_li
    rw [← hVspan, Fintype.card_coe] at hfin
    rw [hfin, modelRank_def]
    exact le_csSup ⟨M.card, by rintro m ⟨S, hSM, _, rfl⟩; exact Finset.card_le_card hSM⟩
      ⟨B, hBM, hBind, rfl⟩
  exact le_antisymm hle hge

/-- For prime $q$, the embedding dimension $\dim(\mathcal{M})$ equals
$\dim(\mathrm{range}(f_{\mathcal{M}}))$. -/
theorem modelDim_eq_finrank_range_modelLinearMap {q n K : ℕ} [Fact (Nat.Prime q)]
    (μ : Fin K → InteractionVec q n) :
    modelDim (Finset.univ.image μ) =
      Module.finrank (ZMod q) (LinearMap.range (modelLinearMap μ)) := by
  rw [← modelRank_eq_modelDim_of_prime, modelRank_eq_finrank_range_modelLinearMap]

/-- For prime $q$, the loop space $\ker(f_{\mathcal{M}})$ is a vector subspace of
$(\mathbb{Z}/q\mathbb{Z})^K$ of dimension
$\lambda = K - \mathrm{dim}(\mathrm{range}(f_{\mathcal{M}}))$. -/
theorem finrank_ker_modelLinearMap {q n K : ℕ} [Fact (Nat.Prime q)]
    (μ : Fin K → InteractionVec q n) :
    Module.finrank (ZMod q) (LinearMap.ker (modelLinearMap μ)) =
      K - Module.finrank (ZMod q) (LinearMap.range (modelLinearMap μ)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (modelLinearMap μ)
  rw [Module.finrank_pi, Fintype.card_fin] at hrn; omega

/-- For prime $q$, the total number of loops in $\ker(f_{\mathcal{M}})$ is
$|\mathcal{L}_q(\mathcal{M})| = q^{\lambda}$ with
$\lambda = K - \mathrm{dim}(\mathrm{range}(f_{\mathcal{M}}))$. -/
theorem card_ker_modelLinearMap_prime {q n K : ℕ} [Fact (Nat.Prime q)]
    (μ : Fin K → InteractionVec q n) [Fintype (LinearMap.ker (modelLinearMap μ))] :
    Fintype.card (LinearMap.ker (modelLinearMap μ)) =
      q ^ (K - Module.finrank (ZMod q) (LinearMap.range (modelLinearMap μ))) := by
  rw [Module.card_eq_pow_finrank (K := ZMod q) (V := LinearMap.ker (modelLinearMap μ)),
    ZMod.card, finrank_ker_modelLinearMap]

/-- For a real-valued model with $\mathcal{M}_0 = \emptyset$ and reduced representation
$\boldsymbol{\mu}_1 : \mathrm{Fin}\,K_1 \to (\mathbb{Z}/q\mathbb{Z})^n$, the reduced loop set
$\mathcal{L}_q^{cc}(\emptyset, \mathcal{M}_1)$ corresponds bijectively to the kernel
$\ker(f_{\mathcal{M}_1})$ of the reduced linear map (Section 4.5, Appendix C.3). -/
theorem mem_reducedLoopSet_empty_iff_mem_ker {q n K₁ : ℕ} [NeZero q]
    (μ₁ : Fin K₁ → InteractionVec q n) (ℓ₀ : Fin 0 → ZMod 2) (ℓ₁ : Fin K₁ → ZMod q) :
    (ℓ₀, ℓ₁) ∈ reducedLoopSet (Fin.elim0 : Fin 0 → InteractionVec q n) μ₁ ↔
      ℓ₁ ∈ LinearMap.ker (modelLinearMap μ₁) := by
  rw [mem_reducedLoopSet_iff, LinearMap.mem_ker, modelLinearMap_apply]
  simp

/-- For prime $q$, the cardinality of the reduced loop set $\mathcal{L}_q^{cc}(\emptyset,
\mathcal{M}_1)$ equals $q^{K_1 - \mathrm{rank}(\mathcal{M}_1)}$. -/
theorem card_reducedLoopSet_empty_prime {q n K₁ : ℕ} [Fact (Nat.Prime q)]
    (μ₁ : Fin K₁ → InteractionVec q n) :
    (reducedLoopSet (Fin.elim0 : Fin 0 → InteractionVec q n) μ₁).card =
      q ^ (K₁ - modelRank (Finset.univ.image μ₁)) := by
  classical
  let L := reducedLoopSet (Fin.elim0 : Fin 0 → InteractionVec q n) μ₁
  let e : LinearMap.ker (modelLinearMap μ₁) ≃ L :=
    { toFun := fun ℓ ↦ ⟨(0, ℓ.1), (mem_reducedLoopSet_empty_iff_mem_ker μ₁ 0 ℓ.1).mpr ℓ.2⟩
      invFun := fun p ↦ ⟨p.1.2, (mem_reducedLoopSet_empty_iff_mem_ker μ₁ p.1.1 p.1.2).mp p.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl) }
  have hcard : Fintype.card (LinearMap.ker (modelLinearMap μ₁)) = L.card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [← hcard, card_ker_modelLinearMap_prime, modelRank_eq_finrank_range_modelLinearMap]

/-- First reduced loop generator $\boldsymbol{\ell}_a = (1, 1, 2, 0, 0)$ for the $q = 3, n = 3$
model $\mathcal{M}_1$ in Section 4.5. -/
def fig4LoopGenA : Fin 5 → ZMod 3 := ![1, 1, 2, 0, 0]

/-- Second reduced loop generator $\boldsymbol{\ell}_b = (0, 0, 1, 2, 2)$ for the $q = 3, n = 3$
model $\mathcal{M}_1$ in Section 4.5. -/
def fig4LoopGenB : Fin 5 → ZMod 3 := ![0, 0, 1, 2, 2]

/-- Verification of the reduced loop structure of the $q = 3, n = 3$ model $\mathcal{M}_1$ from
Section 4.5: $\boldsymbol{\ell}_a$ and $\boldsymbol{\ell}_b$ belong to $\ker(f_{\mathcal{M}_1})$,
their combinations $\boldsymbol{\ell}_a + \boldsymbol{\ell}_b = (1, 1, 0, 2, 2)$ and
$\boldsymbol{\ell}_a + 2\boldsymbol{\ell}_b = (1, 1, 1, 1, 1)$ match the diagram in Figure 4b,
and all $3^2 = 9$ linear combinations $c_a \boldsymbol{\ell}_a + c_b \boldsymbol{\ell}_b$ are
distinct loops in $\ker(f_{\mathcal{M}_1})$. -/
theorem fig4_loop_generators_verified :
    modelLinearMap fig4ReducedOps fig4LoopGenA = 0 ∧
      modelLinearMap fig4ReducedOps fig4LoopGenB = 0 ∧
      fig4LoopGenA + fig4LoopGenB = ![1, 1, 0, 2, 2] ∧
      fig4LoopGenA + (2 : ZMod 3) • fig4LoopGenB = ![1, 1, 1, 1, 1] ∧
      (∀ c₁ c₂ : ZMod 3,
        modelLinearMap fig4ReducedOps (c₁ • fig4LoopGenA + c₂ • fig4LoopGenB) = 0) ∧
      (∀ c₁ c₂ d₁ d₂ : ZMod 3,
        c₁ • fig4LoopGenA + c₂ • fig4LoopGenB = d₁ • fig4LoopGenA + d₂ • fig4LoopGenB →
          c₁ = d₁ ∧ c₂ = d₂) := by
  simp_rw [modelLinearMap_apply, fig4ReducedOps_def]; decide

/-! ### Section 4.6 & Appendix C.2: Equivalence classes and statistical/algebraic invariants -/

/-- Models related by a gauge transformation have identical complex partition functions:
$Z_{\mathcal{T}[\mathcal{M}]}(\mathcal{T}[\boldsymbol{g}]) = Z_{\mathcal{M}}(\boldsymbol{g})$
(Appendix C.2). -/
@[simp] theorem partitionFunction_gtModel {q n : ℕ} [NeZero q] (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ) :
    partitionFunction (gtModel T M) (gtParam T g) = partitionFunction M g := by
  rw [partitionFunction_def, partitionFunction_def, ← Equiv.sum_comp (gtColorEquiv T)]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [gtColorEquiv_apply, complexEnergy_gtModel]

/-- Models related by a gauge transformation have identical real partition functions:
$Z_{\mathcal{T}[\mathcal{M}]}(\mathcal{T}[\boldsymbol{g}]) = Z_{\mathcal{M}}(\boldsymbol{g})$. -/
@[simp] theorem realPartitionFunction_gtModel {q n : ℕ} [NeZero q] (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ) :
    realPartitionFunction (gtModel T M) (gtParam T g) = realPartitionFunction M g := by
  rw [realPartitionFunction_def, realPartitionFunction_def, ← Equiv.sum_comp (gtColorEquiv T)]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [gtColorEquiv_apply, realEnergy_gtModel]

/-- Under a gauge transformation, the model probability of state $\boldsymbol{\alpha}$ in
$(\mathcal{M}, \boldsymbol{g})$ equals the model probability of state
$\boldsymbol{\alpha}' = \boldsymbol{\alpha}\boldsymbol{T}$ in
$(\mathcal{T}[\mathcal{M}], \mathcal{T}[\boldsymbol{g}])$. -/
@[simp] theorem spinModelProb_gtModel {q n : ℕ} [NeZero q] (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    spinModelProb (gtModel T M) (gtParam T g) (gtColor T α) = spinModelProb M g α := by
  rw [spinModelProb_def, spinModelProb_def, complexEnergy_gtModel, partitionFunction_gtModel]

/-- Real model probability equivariance under a gauge transformation:
$p(\boldsymbol{\alpha}\boldsymbol{T} \mid \mathcal{T}[\mathcal{M}], \mathcal{T}[\boldsymbol{g}]) =
p(\boldsymbol{\alpha} \mid \mathcal{M}, \boldsymbol{g})$. -/
@[simp] theorem realSpinModelProb_gtModel {q n : ℕ} [NeZero q] (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ) (α : ColorState q n) :
    realSpinModelProb (gtModel T M) (gtParam T g) (gtColor T α) = realSpinModelProb M g α := by
  rw [realSpinModelProb_def, realSpinModelProb_def, realEnergy_gtModel,
    realPartitionFunction_gtModel]

/-- Invariance of multivariate spin moments under a gauge transformation:
$\langle \phi^{\boldsymbol{T}^{-1}\boldsymbol{\mu}} \rangle_{\mathcal{T}[\mathcal{M}],
\mathcal{T}[\boldsymbol{g}]} = \langle \phi^{\boldsymbol{\mu}} \rangle_{\mathcal{M},
\boldsymbol{g}}$. -/
@[simp] theorem spinMoment_gtModel {q n : ℕ} [NeZero q] (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ) (μ : InteractionVec q n) :
    spinMoment (spinModelProb (gtModel T M) (gtParam T g)) (gtOpVec T μ) =
      spinMoment (spinModelProb M g) μ := by
  rw [spinMoment_def, spinMoment_def, ensembleAvg_def, ensembleAvg_def,
    ← Equiv.sum_comp (gtColorEquiv T)]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [gtColorEquiv_apply, spinModelProb_gtModel, spinOp_gtOpVec_gtColor]

/-- Normalization of `spinModelProb` whenever the partition function is nonzero. -/
theorem sum_spinModelProb {q n : ℕ} [NeZero q] {M : Finset (InteractionVec q n)}
    {g : InteractionVec q n → ℂ} (hZ : partitionFunction M g ≠ 0) :
    (∑ α : ColorState q n, spinModelProb M g α) = 1 := by
  simp_rw [spinModelProb_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← partitionFunction_def, mul_inv_cancel₀ hZ]

/-- The Fisher Information Matrix entry
$[\boldsymbol{I}_{\mathcal{M}}(\boldsymbol{g})]_{\boldsymbol{\mu},\boldsymbol{\nu}} =
\partial_{g_{\boldsymbol{\mu}}}\partial_{g_{\boldsymbol{\nu}}} \log Z_{\mathcal{M}}(\boldsymbol{g})
= \langle (\phi^{\boldsymbol{\mu}} - \langle \phi^{\boldsymbol{\mu}} \rangle)
(\phi^{\boldsymbol{\nu}} - \langle \phi^{\boldsymbol{\nu}} \rangle) \rangle$ of a $q$-state spin
model. -/
noncomputable def spinModelFIM {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (μ ν : InteractionVec q n) : ℂ :=
  ensembleAvg (spinModelProb M g) fun α ↦
    (spinOp μ α - spinMoment (spinModelProb M g) μ) *
      (spinOp ν α - spinMoment (spinModelProb M g) ν)

theorem spinModelFIM_def {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (μ ν : InteractionVec q n) :
    spinModelFIM M g μ ν =
      ensembleAvg (spinModelProb M g) fun α ↦
        (spinOp μ α - spinMoment (spinModelProb M g) μ) *
          (spinOp ν α - spinMoment (spinModelProb M g) ν) := by rfl

/-- Covariance identity for the Fisher Information Matrix:
$[\boldsymbol{I}_{\mathcal{M}}(\boldsymbol{g})]_{\boldsymbol{\mu},\boldsymbol{\nu}} =
\langle \phi^{\boldsymbol{\mu}} \phi^{\boldsymbol{\nu}} \rangle -
\langle \phi^{\boldsymbol{\mu}} \rangle \langle \phi^{\boldsymbol{\nu}} \rangle$. -/
theorem spinModelFIM_eq_moment_mul_sub {q n : ℕ} [NeZero q] {M : Finset (InteractionVec q n)}
    {g : InteractionVec q n → ℂ} (hZ : partitionFunction M g ≠ 0) (μ ν : InteractionVec q n) :
    spinModelFIM M g μ ν =
      (∑ α : ColorState q n, spinModelProb M g α * (spinOp μ α * spinOp ν α)) -
        spinMoment (spinModelProb M g) μ * spinMoment (spinModelProb M g) ν := by
  rw [spinModelFIM_def, ensembleAvg_def]
  have hterm : ∀ α : ColorState q n,
      spinModelProb M g α *
          ((spinOp μ α - spinMoment (spinModelProb M g) μ) *
            (spinOp ν α - spinMoment (spinModelProb M g) ν)) =
        spinModelProb M g α * (spinOp μ α * spinOp ν α) -
          (spinModelProb M g α * spinOp μ α) * spinMoment (spinModelProb M g) ν -
          spinMoment (spinModelProb M g) μ * (spinModelProb M g α * spinOp ν α) +
          spinModelProb M g α *
            (spinMoment (spinModelProb M g) μ * spinMoment (spinModelProb M g) ν) := by
    intro α; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_spinModelProb hZ, one_mul, ← ensembleAvg_def, ← spinMoment_def]
  ring

private theorem sum_div_const {ι : Type*} (s : Finset ι) (f : ι → ℂ) (Z : ℂ) :
    (∑ i ∈ s, f i) / Z = ∑ i ∈ s, f i / Z := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

/-- Derivative of the complex energy with respect to parameter $g_{\boldsymbol{\mu}}$
($\boldsymbol{\mu} \in \mathcal{M}$). -/
theorem hasDerivAt_complexEnergy_addSingle {q n : ℕ} {M : Finset (InteractionVec q n)}
    {g : InteractionVec q n → ℂ} {μ : InteractionVec q n} (hμ : μ ∈ M)
    (α : ColorState q n) (t : ℂ) :
    HasDerivAt (fun s : ℂ ↦ complexEnergy M (g + s • Pi.single μ (1 : ℂ)) α)
      (spinOp μ α) t := by
  have hsum : (fun s : ℂ ↦ complexEnergy M (g + s • Pi.single μ (1 : ℂ)) α) =
      fun s ↦ ∑ κ ∈ M, (g κ + s * (Pi.single μ (1 : ℂ) : InteractionVec q n → ℂ) κ) *
        spinOp κ α := by
    funext s; simp [complexEnergy_def]
  rw [hsum]
  have hd : ∀ κ ∈ M,
      HasDerivAt
        (fun s : ℂ ↦ (g κ + s * (Pi.single μ (1 : ℂ) : InteractionVec q n → ℂ) κ) *
          spinOp κ α)
        ((Pi.single μ (1 : ℂ) : InteractionVec q n → ℂ) κ * spinOp κ α) t := fun κ _ ↦ by
    have h1 : HasDerivAt
        (fun s : ℂ ↦ g κ + s * (Pi.single μ (1 : ℂ) : InteractionVec q n → ℂ) κ)
        ((Pi.single μ (1 : ℂ) : InteractionVec q n → ℂ) κ) t := by
      simpa using (hasDerivAt_const t (g κ)).fun_add
        ((hasDerivAt_id t).mul_const ((Pi.single μ (1 : ℂ) : InteractionVec q n → ℂ) κ))
    exact h1.mul_const _
  convert HasDerivAt.fun_sum hd
  rw [Finset.sum_eq_single μ]
  · simp
  · intro κ _ hκ; simp [Pi.single_eq_of_ne hκ]
  · intro h; exact absurd hμ h

/-- Derivative of the complex partition function $Z_{\mathcal{M}}(\boldsymbol{g})$ with respect
to $g_{\boldsymbol{\mu}}$ ($\boldsymbol{\mu} \in \mathcal{M}$). -/
theorem hasDerivAt_partitionFunction_addSingle {q n : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} {g : InteractionVec q n → ℂ}
    {μ : InteractionVec q n} (hμ : μ ∈ M) (t : ℂ) :
    HasDerivAt (fun s : ℂ ↦ partitionFunction M (g + s • Pi.single μ (1 : ℂ)))
      (∑ α : ColorState q n,
        spinOp μ α * Complex.exp (complexEnergy M (g + t • Pi.single μ (1 : ℂ)) α)) t := by
  have hsum : (fun s : ℂ ↦ partitionFunction M (g + s • Pi.single μ (1 : ℂ))) =
      fun s ↦ ∑ α : ColorState q n,
        Complex.exp (complexEnergy M (g + s • Pi.single μ (1 : ℂ)) α) := by
    funext s; rw [partitionFunction_def]
  have hd : ∀ α ∈ (Finset.univ : Finset (ColorState q n)),
      HasDerivAt (fun s : ℂ ↦ Complex.exp (complexEnergy M (g + s • Pi.single μ (1 : ℂ)) α))
        (spinOp μ α * Complex.exp (complexEnergy M (g + t • Pi.single μ (1 : ℂ)) α)) t := by
    intro α _
    rw [mul_comm]
    exact (hasDerivAt_complexEnergy_addSingle hμ α t).cexp
  rw [hsum]
  exact HasDerivAt.fun_sum hd

/-- First derivative of $\log Z_{\mathcal{M}}(\boldsymbol{g})$ with respect to
$g_{\boldsymbol{\mu}}$ ($\boldsymbol{\mu} \in \mathcal{M}$):
$\partial_{g_{\boldsymbol{\mu}}} \log Z_{\mathcal{M}}(\boldsymbol{g}) =
\langle \phi^{\boldsymbol{\mu}} \rangle_{\mathcal{M}, \boldsymbol{g}}$. -/
theorem hasDerivAt_log_partitionFunction_addSingle {q n : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} {g : InteractionVec q n → ℂ}
    {μ : InteractionVec q n} (hμ : μ ∈ M) (t : ℂ)
    (hZ : partitionFunction M (g + t • Pi.single μ (1 : ℂ)) ∈ Complex.slitPlane) :
    HasDerivAt (fun s : ℂ ↦ Complex.log (partitionFunction M (g + s • Pi.single μ (1 : ℂ))))
      (spinMoment (spinModelProb M (g + t • Pi.single μ (1 : ℂ))) μ) t := by
  have hd := (hasDerivAt_partitionFunction_addSingle hμ t).clog hZ
  convert hd using 1
  rw [spinMoment_def, ensembleAvg_def, sum_div_const]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [spinModelProb_def]; ring

/-- Derivative of the spin moment $\langle \phi^{\boldsymbol{\mu}} \rangle$ with respect to
parameter $g_{\boldsymbol{\nu}}$ ($\boldsymbol{\nu} \in \mathcal{M}$), yielding the covariance
entry $[\boldsymbol{I}_{\mathcal{M}}(\boldsymbol{g})]_{\boldsymbol{\mu},\boldsymbol{\nu}}$. -/
theorem hasDerivAt_spinMoment_addSingle {q n : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} {g : InteractionVec q n → ℂ}
    (μ : InteractionVec q n) {ν : InteractionVec q n} (hν : ν ∈ M) (u : ℂ)
    (hZ : partitionFunction M (g + u • Pi.single ν (1 : ℂ)) ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ spinMoment (spinModelProb M (g + s • Pi.single ν (1 : ℂ))) μ)
      (spinModelFIM M (g + u • Pi.single ν (1 : ℂ)) μ ν) u := by
  have hnum :
      HasDerivAt
        (fun s : ℂ ↦ ∑ α : ColorState q n,
          spinOp μ α * Complex.exp (complexEnergy M (g + s • Pi.single ν (1 : ℂ)) α))
        (∑ α : ColorState q n,
          spinOp μ α * (Complex.exp (complexEnergy M (g + u • Pi.single ν (1 : ℂ)) α) *
            spinOp ν α)) u := by
    refine HasDerivAt.fun_sum fun α _ ↦ ?_
    exact (hasDerivAt_complexEnergy_addSingle hν α u).cexp.const_mul (spinOp μ α)
  have hdiv := hnum.div (hasDerivAt_partitionFunction_addSingle hν u) hZ
  have heq : (fun s : ℂ ↦ spinMoment (spinModelProb M (g + s • Pi.single ν (1 : ℂ))) μ) =
      fun s ↦ (∑ α : ColorState q n,
          spinOp μ α * Complex.exp (complexEnergy M (g + s • Pi.single ν (1 : ℂ)) α)) /
        partitionFunction M (g + s • Pi.single ν (1 : ℂ)) := by
    funext s
    rw [spinMoment_def, ensembleAvg_def, sum_div_const]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [spinModelProb_def]; ring
  rw [heq]
  convert hdiv using 1
  rw [spinModelFIM_eq_moment_mul_sub hZ μ ν]
  set Z := partitionFunction M (g + u • Pi.single ν (1 : ℂ))
  have h1 :
      (∑ α : ColorState q n,
          spinModelProb M (g + u • Pi.single ν (1 : ℂ)) α * (spinOp μ α * spinOp ν α)) =
        (∑ α : ColorState q n,
          spinOp μ α * (Complex.exp (complexEnergy M (g + u • Pi.single ν (1 : ℂ)) α) *
            spinOp ν α)) / Z := by
    rw [sum_div_const]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [spinModelProb_def]; ring
  have h2 :
      spinMoment (spinModelProb M (g + u • Pi.single ν (1 : ℂ))) μ =
        (∑ α : ColorState q n,
          spinOp μ α * Complex.exp (complexEnergy M (g + u • Pi.single ν (1 : ℂ)) α)) / Z := by
    rw [spinMoment_def, ensembleAvg_def, sum_div_const]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [spinModelProb_def]; ring
  have h3 :
      spinMoment (spinModelProb M (g + u • Pi.single ν (1 : ℂ))) ν =
        (∑ α : ColorState q n,
          spinOp ν α * Complex.exp (complexEnergy M (g + u • Pi.single ν (1 : ℂ)) α)) / Z := by
    rw [spinMoment_def, ensembleAvg_def, sum_div_const]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [spinModelProb_def]; ring
  rw [h1, h2, h3]
  field_simp [hZ]

/-- Log-partition Hessian identity for the Fisher Information Matrix (Eq. `def:FIM`):
$\partial_{g_{\boldsymbol{\nu}}} \partial_{g_{\boldsymbol{\mu}}}
\log Z_{\mathcal{M}}(\boldsymbol{g}) =
[\boldsymbol{I}_{\mathcal{M}}(\boldsymbol{g})]_{\boldsymbol{\mu},\boldsymbol{\nu}}$. -/
theorem deriv_deriv_log_partitionFunction_eq_spinModelFIM {q n : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} {g : InteractionVec q n → ℂ}
    {μ ν : InteractionVec q n} (hμ : μ ∈ M) (hν : ν ∈ M)
    (hZ : partitionFunction M g ∈ Complex.slitPlane) :
    deriv (fun u : ℂ ↦
      deriv (fun t : ℂ ↦
        Complex.log (partitionFunction M (g + u • Pi.single ν (1 : ℂ) + t • Pi.single μ (1 : ℂ))))
        0) 0 =
      spinModelFIM M g μ ν := by
  have hZ0 : partitionFunction M g ≠ 0 := Complex.slitPlane_ne_zero hZ
  have hcont : ContinuousAt (fun u : ℂ ↦ partitionFunction M (g + u • Pi.single ν (1 : ℂ))) 0 :=
    (hasDerivAt_partitionFunction_addSingle hν 0).continuousAt
  have hmem : ∀ᶠ u in nhds (0 : ℂ),
      partitionFunction M (g + u • Pi.single ν (1 : ℂ)) ∈ Complex.slitPlane :=
    hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by simpa using hZ))
  have hev :
      (fun u : ℂ ↦ deriv (fun t : ℂ ↦
          Complex.log (partitionFunction M
            (g + u • Pi.single ν (1 : ℂ) + t • Pi.single μ (1 : ℂ)))) 0) =ᶠ[nhds (0 : ℂ)]
        fun u ↦ spinMoment (spinModelProb M (g + u • Pi.single ν (1 : ℂ))) μ := by
    filter_upwards [hmem] with u hu
    have hu' : partitionFunction M (g + u • Pi.single ν (1 : ℂ) + (0 : ℂ) • Pi.single μ (1 : ℂ)) ∈
        Complex.slitPlane := by simpa using hu
    simpa using (hasDerivAt_log_partitionFunction_addSingle hμ 0 hu').deriv
  rw [hev.deriv_eq]
  simpa using (hasDerivAt_spinMoment_addSingle μ hν 0 (by simpa using hZ0)).deriv

/-- Negative expected log-probability Hessian identity for the Fisher Information Matrix
(Eq. `def:FIM`): setting $\log \tilde{p}(\boldsymbol{\alpha} \mid \mathcal{M}, \boldsymbol{g}) =
H_{\mathrm{neg}}(\boldsymbol{\alpha} \mid \mathcal{M}, \boldsymbol{g}) -
\log Z_{\mathcal{M}}(\boldsymbol{g})$ (so $\exp(\log \tilde{p}) = p$), we have
$-\langle \partial_{g_{\boldsymbol{\nu}}} \partial_{g_{\boldsymbol{\mu}}}
\log \tilde{p} \rangle =
[\boldsymbol{I}_{\mathcal{M}}(\boldsymbol{g})]_{\boldsymbol{\mu},\boldsymbol{\nu}}$. -/
theorem neg_ensembleAvg_deriv_deriv_logProb_eq_spinModelFIM {q n : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} {g : InteractionVec q n → ℂ}
    {μ ν : InteractionVec q n} (hμ : μ ∈ M) (hν : ν ∈ M)
    (hZ : partitionFunction M g ∈ Complex.slitPlane) :
    -ensembleAvg (spinModelProb M g) (fun α ↦
      deriv (fun u : ℂ ↦
        deriv (fun t : ℂ ↦
          complexEnergy M (g + u • Pi.single ν (1 : ℂ) + t • Pi.single μ (1 : ℂ)) α -
            Complex.log (partitionFunction M
              (g + u • Pi.single ν (1 : ℂ) + t • Pi.single μ (1 : ℂ)))) 0) 0) =
      spinModelFIM M g μ ν := by
  have hZ0 : partitionFunction M g ≠ 0 := Complex.slitPlane_ne_zero hZ
  have hcont : ContinuousAt (fun u : ℂ ↦ partitionFunction M (g + u • Pi.single ν (1 : ℂ))) 0 :=
    (hasDerivAt_partitionFunction_addSingle hν 0).continuousAt
  have hmem : ∀ᶠ u in nhds (0 : ℂ),
      partitionFunction M (g + u • Pi.single ν (1 : ℂ)) ∈ Complex.slitPlane :=
    hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by simpa using hZ))
  have hα : ∀ α : ColorState q n,
      deriv (fun u : ℂ ↦
        deriv (fun t : ℂ ↦
          complexEnergy M (g + u • Pi.single ν (1 : ℂ) + t • Pi.single μ (1 : ℂ)) α -
            Complex.log (partitionFunction M
              (g + u • Pi.single ν (1 : ℂ) + t • Pi.single μ (1 : ℂ)))) 0) 0 =
        -spinModelFIM M g μ ν := by
    intro α
    have hev :
        (fun u : ℂ ↦ deriv (fun t : ℂ ↦
            complexEnergy M (g + u • Pi.single ν (1 : ℂ) + t • Pi.single μ (1 : ℂ)) α -
              Complex.log (partitionFunction M
                (g + u • Pi.single ν (1 : ℂ) + t • Pi.single μ (1 : ℂ)))) 0) =ᶠ[nhds (0 : ℂ)]
          fun u ↦ spinOp μ α -
            spinMoment (spinModelProb M (g + u • Pi.single ν (1 : ℂ))) μ := by
      filter_upwards [hmem] with u hu
      have hu' : partitionFunction M
          (g + u • Pi.single ν (1 : ℂ) + (0 : ℂ) • Pi.single μ (1 : ℂ)) ∈
          Complex.slitPlane := by simpa using hu
      have hd1 := hasDerivAt_complexEnergy_addSingle (g := g + u • Pi.single ν (1 : ℂ)) hμ α 0
      have hd2 := hasDerivAt_log_partitionFunction_addSingle
        (g := g + u • Pi.single ν (1 : ℂ)) hμ 0 hu'
      simpa using (hd1.fun_sub hd2).deriv
    rw [hev.deriv_eq]
    have hd_rhs := (hasDerivAt_const (0 : ℂ) (spinOp μ α)).fun_sub
      (hasDerivAt_spinMoment_addSingle μ hν 0 (by simpa using hZ0))
    simpa using hd_rhs.deriv
  simp_rw [hα, ensembleAvg_def, ← Finset.sum_mul, sum_spinModelProb hZ0, one_mul, neg_neg]

/-- Invariance of the Fisher Information Matrix under a gauge transformation:
$[\boldsymbol{I}_{\mathcal{T}[\mathcal{M}]}(\mathcal{T}[\boldsymbol{g}])]_{
\mathcal{T}[\boldsymbol{\mu}], \mathcal{T}[\boldsymbol{\nu}]} =
[\boldsymbol{I}_{\mathcal{M}}(\boldsymbol{g})]_{\boldsymbol{\mu},\boldsymbol{\nu}}$. -/
@[simp] theorem spinModelFIM_gtModel {q n : ℕ} [NeZero q] (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ)
    (μ ν : InteractionVec q n) :
    spinModelFIM (gtModel T M) (gtParam T g) (gtOpVec T μ) (gtOpVec T ν) =
      spinModelFIM M g μ ν := by
  rw [spinModelFIM_def, spinModelFIM_def, ensembleAvg_def, ensembleAvg_def,
    ← Equiv.sum_comp (gtColorEquiv T)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [gtColorEquiv_apply, spinModelProb_gtModel, spinOp_gtOpVec_gtColor, spinOp_gtOpVec_gtColor,
    spinMoment_gtModel, spinMoment_gtModel]

/-- Invariance of the loop kernel $\mathcal{L}_q(\mathcal{M}) = \ker(f_{\mathcal{M}})$ under any
gauge transformation $\boldsymbol{T} \in \mathcal{G}_q(n)$. -/
@[simp] theorem ker_modelLinearMap_gtOpVec {q n K : ℕ} (T : GaugeTransform q n)
    (μ : Fin K → InteractionVec q n) :
    LinearMap.ker (modelLinearMap fun k ↦ gtOpVec T (μ k)) =
      LinearMap.ker (modelLinearMap μ) := by
  ext ℓ; simp only [LinearMap.mem_ker, modelLinearMap_apply]
  have hmap :
      (∑ k : Fin K, ℓ k • gtOpVec T (μ k)) =
        gtOpVecLinearEquiv T (∑ k : Fin K, ℓ k • μ k) := by
    rw [map_sum (gtOpVecLinearEquiv T)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [gtOpVecLinearEquiv_apply, gtOpVec_smul]
  rw [hmap, (gtOpVecLinearEquiv T).map_eq_zero_iff]

/-- Gauge transformations preserve linear independence of operator sets:
$\mathcal{T}[\mathcal{S}]$ is independent if and only if $\mathcal{S}$ is independent. -/
@[simp] theorem isIndependentOpSet_gtModel_iff {q n : ℕ} (T : GaugeTransform q n)
    (S : Finset (InteractionVec q n)) :
    IsIndependentOpSet (gtModel T S) ↔ IsIndependentOpSet S := by
  rw [isIndependentOpSet_iff_sum, isIndependentOpSet_iff_sum]
  constructor
  · intro h r hr μ hμ
    let r' : InteractionVec q n → ZMod q := fun μ' ↦ r (gtOpVec T⁻¹ μ')
    have hr' : ∑ μ' ∈ gtModel T S, r' μ' • μ' = 0 := by
      rw [gtModel_def, Finset.sum_image fun _ _ _ _ hEq ↦ gtOpVec_injective T hEq]
      have hmap : (∑ x ∈ S, r' (gtOpVec T x) • gtOpVec T x) = gtOpVec T (∑ x ∈ S, r x • x) := by
        rw [← gtOpVecLinearEquiv_apply T, map_sum (gtOpVecLinearEquiv T)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [r']
        rw [gtOpVec_inv_gtOpVec, gtOpVecLinearEquiv_apply, gtOpVec_smul]
      rw [hmap, hr, gtOpVec_zero]
    have happ := h r' hr' (gtOpVec T μ) ((gtOpVec_mem_gtModel_iff T S μ).mpr hμ)
    dsimp [r'] at happ; rwa [gtOpVec_inv_gtOpVec] at happ
  · intro h r' hr' μ' hμ'
    let r : InteractionVec q n → ZMod q := fun μ ↦ r' (gtOpVec T μ)
    have hr : ∑ μ ∈ S, r μ • μ = 0 := by
      apply gtOpVec_injective T; rw [gtOpVec_zero, ← gtOpVecLinearEquiv_apply T,
        map_sum (gtOpVecLinearEquiv T)]
      have hmap : (∑ x ∈ S, gtOpVecLinearEquiv T (r x • x)) = ∑ μ' ∈ gtModel T S, r' μ' • μ' := by
        rw [gtModel_def, Finset.sum_image fun _ _ _ _ hEq ↦ gtOpVec_injective T hEq]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [gtOpVecLinearEquiv_apply, gtOpVec_smul]
      rw [hmap, hr']
    have happ := h r hr (gtOpVec T⁻¹ μ') ((mem_gtModel_iff T S μ').mp hμ')
    dsimp [r] at happ; rwa [gtOpVec_gtOpVec_inv] at happ

/-- The rank of a spin model is invariant under any gauge transformation:
$\mathrm{rank}(\mathcal{T}[\mathcal{M}]) = \mathrm{rank}(\mathcal{M})$. -/
@[simp] theorem modelRank_gtModel {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) : modelRank (gtModel T M) = modelRank M := by
  rw [modelRank_def, modelRank_def]; congr 1; ext k; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S', hS'M, hS'_ind, rfl⟩
    refine ⟨gtModel T⁻¹ S', ?_, (isIndependentOpSet_gtModel_iff T⁻¹ S').mpr hS'_ind,
      card_gtModel T⁻¹ S'⟩
    intro μ hμ; rw [mem_gtModel_iff, inv_inv] at hμ
    exact (gtOpVec_mem_gtModel_iff T M μ).mp (hS'M hμ)
  · rintro ⟨S, hSM, hS_ind, rfl⟩
    refine ⟨gtModel T S, ?_, (isIndependentOpSet_gtModel_iff T S).mpr hS_ind, card_gtModel T S⟩
    rw [gtModel_def, gtModel_def]; exact Finset.image_subset_image hSM

/-- The embedding dimension of a spin model is invariant under any gauge transformation:
$\mathrm{dim}(\mathcal{T}[\mathcal{M}]) = \mathrm{dim}(\mathcal{M})$. -/
@[simp] theorem modelDim_gtModel {q n : ℕ} (T : GaugeTransform q n)
    (M : Finset (InteractionVec q n)) : modelDim (gtModel T M) = modelDim M := by
  have hsub : ∀ (T : GaugeTransform q n) (M B : Finset (InteractionVec q n)),
      (M : Set (InteractionVec q n)) ⊆ Submodule.span (ZMod q) (B : Set (InteractionVec q n)) →
        (gtModel T M : Set (InteractionVec q n)) ⊆
          Submodule.span (ZMod q) (gtModel T B : Set (InteractionVec q n)) := by
    intro T M B hMB μ' hμ'
    have hmem : gtOpVec T⁻¹ μ' ∈ Submodule.span (ZMod q) (B : Set (InteractionVec q n)) :=
      hMB ((mem_gtModel_iff T M μ').mp hμ')
    have himg : (gtOpVecLinearEquiv T).toLinearMap '' (B : Set (InteractionVec q n)) =
        (gtModel T B : Set (InteractionVec q n)) := by
      ext x; simp [gtModel_def, gtOpVecLinearEquiv_apply]
    have hmem2 : μ' ∈ Submodule.map (gtOpVecLinearEquiv T).toLinearMap
        (Submodule.span (ZMod q) (B : Set (InteractionVec q n))) :=
      Submodule.mem_map.mpr ⟨gtOpVec T⁻¹ μ', hmem,
        by change gtOpVecLinearEquiv T (gtOpVec T⁻¹ μ') = μ'; simp⟩
    rw [LinearMap.map_span, himg] at hmem2; exact hmem2
  rw [modelDim_def, modelDim_def]; congr 1; ext k; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B', hB'_ind, hB'_span, rfl⟩
    refine ⟨gtModel T⁻¹ B', (isIndependentOpSet_gtModel_iff T⁻¹ B').mpr hB'_ind,
      by simpa using hsub T⁻¹ (gtModel T M) B' hB'_span, card_gtModel T⁻¹ B'⟩
  · rintro ⟨B, hB_ind, hB_span, rfl⟩
    exact ⟨gtModel T B, (isIndependentOpSet_gtModel_iff T B).mpr hB_ind,
      hsub T M B hB_span, card_gtModel T B⟩

/-- Two $q$-state spin models $\mathcal{M}_1, \mathcal{M}_2 \subseteq (\mathbb{Z}/q\mathbb{Z})^n$
are gauge-equivalent if there exists a gauge transformation $\boldsymbol{T} \in \mathcal{G}_q(n)$
such that $\mathcal{T}[\mathcal{M}_1] = \mathcal{M}_2$. -/
def IsGaugeEquivalent {q n : ℕ} (M₁ M₂ : Finset (InteractionVec q n)) : Prop :=
  ∃ T : GaugeTransform q n, gtModel T M₁ = M₂

theorem IsGaugeEquivalent_def {q n : ℕ} (M₁ M₂ : Finset (InteractionVec q n)) :
    IsGaugeEquivalent M₁ M₂ ↔ ∃ T : GaugeTransform q n, gtModel T M₁ = M₂ := Iff.rfl

@[refl] theorem IsGaugeEquivalent.refl {q n : ℕ} (M : Finset (InteractionVec q n)) :
    IsGaugeEquivalent M M := ⟨1, gtModel_one M⟩

@[symm] theorem IsGaugeEquivalent.symm {q n : ℕ} {M₁ M₂ : Finset (InteractionVec q n)}
    (h : IsGaugeEquivalent M₁ M₂) : IsGaugeEquivalent M₂ M₁ := by
  rcases h with ⟨T, rfl⟩; exact ⟨T⁻¹, gtModel_inv_gtModel T M₁⟩

@[trans] theorem IsGaugeEquivalent.trans {q n : ℕ} {M₁ M₂ M₃ : Finset (InteractionVec q n)}
    (h₁₂ : IsGaugeEquivalent M₁ M₂) (h₂₃ : IsGaugeEquivalent M₂ M₃) :
    IsGaugeEquivalent M₁ M₃ := by
  rcases h₁₂ with ⟨T₁, rfl⟩; rcases h₂₃ with ⟨T₂, rfl⟩; exact ⟨T₁ * T₂, gtModel_mul T₁ T₂ M₁⟩

/-- Gauge equivalence is an equivalence relation on the space of $q$-state spin models. -/
theorem isGaugeEquivalent_equivalence (q n : ℕ) : Equivalence (@IsGaugeEquivalent q n) :=
  ⟨IsGaugeEquivalent.refl, IsGaugeEquivalent.symm, IsGaugeEquivalent.trans⟩

/-- The `Setoid` of $q$-state spin models modulo gauge transformations, partitioning models into
complexity equivalence classes. -/
def gaugeEquivalentSetoid (q n : ℕ) : Setoid (Finset (InteractionVec q n)) where
  r := IsGaugeEquivalent
  iseqv := isGaugeEquivalent_equivalence q n

/-- Models in the same gauge equivalence class have the same number of operators, rank,
embedding dimension, and (up to parameter permutation) partition function. -/
theorem IsGaugeEquivalent.invariants_eq {q n : ℕ} [NeZero q]
    {M₁ M₂ : Finset (InteractionVec q n)} (h : IsGaugeEquivalent M₁ M₂) :
    M₁.card = M₂.card ∧ modelRank M₁ = modelRank M₂ ∧
      modelDim M₁ = modelDim M₂ ∧
      ∀ g : InteractionVec q n → ℂ, ∃ g' : InteractionVec q n → ℂ,
        partitionFunction M₂ g' = partitionFunction M₁ g := by
  rcases h with ⟨T, rfl⟩
  exact ⟨(card_gtModel T M₁).symm, (modelRank_gtModel T M₁).symm, (modelDim_gtModel T M₁).symm,
    fun g ↦ ⟨gtParam T g, partitionFunction_gtModel T M₁ g⟩⟩

/-! ### Section 4.7: Generalized symmetries of discrete data and spin models -/

/-- A gauge transformation $\boldsymbol{T} \in \mathcal{G}_q(n)$ is a generalized symmetry of a
stationary discrete dataset with empirical distribution $P_{\mathrm{emp}}$ if $P_{\mathrm{emp}}$ is
invariant under $\boldsymbol{T}$. -/
def IsDataSymmetry {q n : ℕ} (P_emp : ColorState q n → ℝ) (T : GaugeTransform q n) : Prop :=
  ∀ α : ColorState q n, P_emp (gtColor T α) = P_emp α

theorem IsDataSymmetry_def {q n : ℕ} (P_emp : ColorState q n → ℝ) (T : GaugeTransform q n) :
    IsDataSymmetry P_emp T ↔ ∀ α : ColorState q n, P_emp (gtColor T α) = P_emp α := Iff.rfl

/-- A gauge transformation $\boldsymbol{T} \in \mathcal{G}_q(n)$ is a generalized symmetry of a
$q$-state spin model $\mathcal{M}$ if it leaves the model architecture (operator set) invariant:
$\mathcal{T}[\mathcal{M}] = \mathcal{M}$. -/
def IsModelSymmetry {q n : ℕ} (M : Finset (InteractionVec q n)) (T : GaugeTransform q n) : Prop :=
  gtModel T M = M

theorem IsModelSymmetry_def {q n : ℕ} (M : Finset (InteractionVec q n))
    (T : GaugeTransform q n) : IsModelSymmetry M T ↔ gtModel T M = M := Iff.rfl

/-- A gauge transformation $\boldsymbol{T} \in \mathcal{G}_q(n)$ is a strong symmetry of a
parametric $q$-state spin model $(\mathcal{M}, \boldsymbol{g})$ if it leaves the model probability
distribution invariant. -/
def IsStrongModelSymmetry {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (T : GaugeTransform q n) : Prop :=
  ∀ α : ColorState q n, spinModelProb M g (gtColor T α) = spinModelProb M g α

theorem IsStrongModelSymmetry_def {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (g : InteractionVec q n → ℂ) (T : GaugeTransform q n) :
    IsStrongModelSymmetry M g T ↔
      ∀ α : ColorState q n, spinModelProb M g (gtColor T α) = spinModelProb M g α := Iff.rfl

/-- If a gauge transformation $\boldsymbol{T}$ leaves the model architecture $\mathcal{M}$
invariant ($\mathcal{T}[\mathcal{M}] = \mathcal{M}$) and the model parameters are degenerate on the
orbits of $\boldsymbol{T}$ inside $\mathcal{M}$ ($g_{\mathcal{T}[\boldsymbol{\mu}]} =
g_{\boldsymbol{\mu}}$ for all $\boldsymbol{\mu} \in \mathcal{M}$), then $\boldsymbol{T}$ is a
strong symmetry of the spin model $(\mathcal{M}, \boldsymbol{g})$. -/
theorem isStrongModelSymmetry_of_modelSymmetry_and_param {q n : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} {g : InteractionVec q n → ℂ} {T : GaugeTransform q n}
    (hM : IsModelSymmetry M T) (hg : ∀ μ ∈ M, g (gtOpVec T μ) = g μ) :
    IsStrongModelSymmetry M g T := by
  have henergy : ∀ β : ColorState q n, complexEnergy M (gtParam T g) β = complexEnergy M g β := by
    intro β; rw [complexEnergy_def, complexEnergy_def]
    refine Finset.sum_congr rfl fun μ' hμ' ↦ ?_
    have hmem : gtOpVec T⁻¹ μ' ∈ M := by rw [← mem_gtModel_iff T M μ', hM]; exact hμ'
    have h1 := hg (gtOpVec T⁻¹ μ') hmem
    rw [gtOpVec_gtOpVec_inv] at h1
    rw [gtParam_def, h1]
  have hZ : partitionFunction M (gtParam T g) = partitionFunction M g := by
    rw [partitionFunction_def, partitionFunction_def]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [henergy β]
  intro α; have hprob := spinModelProb_gtModel T M g α
  rw [hM] at hprob; rw [← hprob, spinModelProb_def, spinModelProb_def, henergy, hZ]

/-- Conjugation law for model symmetries across an equivalence class: if $\mathcal{M}_1$ has
symmetry $\boldsymbol{T}_1$ ($\mathcal{T}_1[\mathcal{M}_1] = \mathcal{M}_1$) and
$\mathcal{M}_2 = \mathcal{T}[\mathcal{M}_1]$, then $\mathcal{M}_2$ has symmetry
$\boldsymbol{T}^{-1} \boldsymbol{T}_1 \boldsymbol{T}$. -/
theorem isModelSymmetry_conjugate {q n : ℕ} {M₁ : Finset (InteractionVec q n)}
    {T₁ : GaugeTransform q n} (h₁ : IsModelSymmetry M₁ T₁) (T : GaugeTransform q n) :
    IsModelSymmetry (gtModel T M₁) (T⁻¹ * T₁ * T) := by
  rw [IsModelSymmetry_def] at h₁ ⊢; rw [gtModel_mul, gtModel_mul, gtModel_inv_gtModel, h₁]

/-- Left-matrix form of the model symmetry conjugation law: if
$\mathcal{T}_1[\mathcal{M}_1] = \mathcal{M}_1$ and $\mathcal{M}_2 =
\mathcal{T}^{-1}[\mathcal{M}_1]$, then $\mathcal{M}_2$ is invariant under
$\boldsymbol{T}\boldsymbol{T}_1\boldsymbol{T}^{-1}$. -/
theorem isModelSymmetry_conjugate_inv {q n : ℕ} {M₁ : Finset (InteractionVec q n)}
    {T₁ : GaugeTransform q n} (h₁ : IsModelSymmetry M₁ T₁) (T : GaugeTransform q n) :
    IsModelSymmetry (gtModel T⁻¹ M₁) (T * T₁ * T⁻¹) := by
  simpa using isModelSymmetry_conjugate h₁ T⁻¹

end Papers.arxiv_2606_03429
